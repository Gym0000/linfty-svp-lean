import LinftySVP.Layered.Impl.Build.Sim

/-! Output-conditioned domination for the counted DFS model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Model Constructors Resources
variable {β γ : Type}

def Dom (m m' : Comp β) : Prop :=
  m.value = m'.value ∧ ∀ y k, (y,k) ∈ m.dist.support → ∃ j, (y,j) ∈ m'.dist.support ∧ k ≤ j

theorem Dom.refl (m : Comp β) : Dom m m := ⟨rfl, fun _ k hk => ⟨k,hk,le_rfl⟩⟩

theorem Dom.trans {m₁ m₂ m₃ : Comp β} (h : Dom m₁ m₂) (g : Dom m₂ m₃) : Dom m₁ m₃ := by
  refine ⟨h.1.trans g.1, fun y k hk => ?_⟩
  obtain ⟨i,hi,ki⟩ := h.2 y k hk
  obtain ⟨j,hj,ij⟩ := g.2 y i hi
  exact ⟨j,hj,ki.trans ij⟩

theorem Dom.bind {c c' : Comp β} {f f' : β → Comp γ} (hc : Dom c c')
    (hf : ∀ x ∈ c.value.support, Dom (f x) (f' x)) : Dom (c.bind f) (c'.bind f') := by
  constructor
  · rw [Comp.value_bind,Comp.value_bind,← hc.1]
    exact bind_congr_support _ _ _ fun x hx => (hf x hx).1
  · intro y k hk
    obtain ⟨⟨x,i⟩,hx,hs⟩ := (PMF.mem_support_bind_iff ..).mp hk
    obtain ⟨⟨z,j⟩,hz,he⟩ := (PMF.mem_support_map_iff ..).mp hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨i',hi',ii⟩ := hc.2 x i hx
    obtain ⟨j',hj',jj⟩ := (hf x ((PMF.mem_support_map_iff ..).mpr ⟨(x,i),hx,rfl⟩)).2 z j hz
    exact ⟨i'+j',(PMF.mem_support_bind_iff ..).mpr ⟨(x,i'),hi',
      (PMF.mem_support_map_iff ..).mpr ⟨(z,j'),hj',rfl⟩⟩,Nat.add_le_add ii jj⟩

theorem Dom.pay {k k' : ℕ} {c c' : Comp β} (le : k ≤ k') (h : Dom c c') :
    Dom (Comp.pay k c) (Comp.pay k' c') := by
  apply Dom.bind (c := Comp.tick k) (c' := Comp.tick k') _ (fun _ _ => h)
  refine ⟨by simp [Comp.value,Comp.tick,PMF.pure_map],?_⟩
  rintro x i hi
  obtain rfl := (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hi)).2
  exact ⟨k',(PMF.mem_support_pure_iff ..).mpr (by cases x; rfl),le⟩

theorem bind_pay (c : Comp β) (k : ℕ) (f : β → Comp γ) :
    (c.bind fun x => Comp.pay k (f x)) = Comp.pay k (c.bind f) := by
  simp [Comp.pay,Comp.bind,Comp.tick,PMF.map_bind,PMF.map_comp,Function.comp_def,
    Nat.add_left_comm]

theorem pay_bind (k : ℕ) (c : Comp β) (f : β → Comp γ) :
    (Comp.pay k c).bind f = Comp.pay k (c.bind f) := Comp.bind_assoc .. 

theorem pay_zero (c : Comp β) : Comp.pay 0 c = c := by
  change (Comp.pure ()).bind _ = c
  exact Comp.pure_bind .. 

theorem Dom.bind_pay_le {c : Comp β} {f : β → Comp γ} {cost : β → ℕ} {K : ℕ}
    (le : ∀ x ∈ c.value.support, cost x ≤ K) :
    Dom (c.bind fun x => Comp.pay (cost x) (f x)) (Comp.pay K (c.bind f)) := by
  rw [← bind_pay]
  exact (Dom.refl c).bind fun x hx => (Dom.refl (f x)).pay (le x hx)

variable {ctl U L : ℕ} {e : Envelope} {code : Stmt} {s : State} {m m' : Comp β}
  {post post' : β → Memory → Prop}

theorem Sim.dom (h : Sim ctl U L e code s m post) (d : Dom m m') :
    Sim ctl U L e code s m' post := h.weaken d.1 d.2 (fun _ _ _ => id)

theorem Sim.mono (h : Sim ctl U L e code s m post)
    (hp : ∀ y u, y ∈ m.value.support → post y u → post' y u) :
    Sim ctl U L e code s m post' := h.weaken rfl (Dom.refl m).2 hp

theorem comp_bind_congr (c : Comp β) {f g : β → Comp γ}
    (eqn : ∀ v ∈ c.value.support, f v = g v) : c.bind f = c.bind g := by
  unfold Comp.bind
  congr 1
  apply bind_congr_support
  intro p hp
  rw [eqn _ ((PMF.mem_support_map_iff ..).mpr ⟨p,hp,rfl⟩)]

/-- Recover a typed result from its wire encoding on the support of this call. -/
theorem Sim.comap {g : β → γ} {post₂ : γ → Memory → Prop}
    (inj : ∀ x y, x ∈ m.value.support → y ∈ m.value.support → g x = g y → x = y)
    (h : Sim ctl U L e code s (m.bind fun x => Comp.pure (g x)) post₂) :
    Sim ctl U L e code s m (fun x u => post₂ (g x) u) := by
  classical
  let inv (y : γ) : β := if h : ∃ x ∈ m.value.support, g x = y then h.choose
    else m.value.support_nonempty.choose
  have left (x) (hx : x ∈ m.value.support) : inv (g x) = x := by
    have ex : ∃ v ∈ m.value.support, g v = g x := ⟨x,hx,rfl⟩
    simp only [inv,dite_eq_left ex]
    exact inj _ x ex.choose_spec.1 hx ex.choose_spec.2
  have out := h.map (post₂ := fun x u => post₂ (g x) u) inv (by
    intro y u hy hu
    change y ∈ (mapC g m).value.support at hy
    rw [value_mapC] at hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    simpa only [left x hx] using hu)
  rw [Comp.bind_assoc] at out
  have he : (m.bind fun x => (Comp.pure (g x)).bind (fun y => Comp.pure (inv y))) = m.bind Comp.pure :=
    comp_bind_congr _ fun x hx => by simp [left x hx]
  rwa [he,Comp.bind_pure] at out

end LinftySVP.Layered.Main.Impl.Compose
