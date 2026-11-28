import LinftySVP.Layered.Impl.Build.Bounded
import LinftySVP.Layered.Impl.Build.Call

/-! Request-dependent uniform fuel for a child, independent of arbitrary values in
unused caller cells. The full-frame execution law agrees with this smaller certificate. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Model Kit
open private exact_array exactCells exact_sep from LinftySVP.Layered.Impl.Build.CallHeap

private theorem staged_entry {a : Input} {i j : Id} (p : Request a i) (q : Request a j)
    (w c : Window) (m : Memory) (gap : w.ptr+p.payload.length+1 < c.ptr) (top : c.hi = w.hi)
    (fit : sized c a q.levels q.payload) (st : StagedAt w c p.payload q.payload m) :
    holds (staged w c (localPre c a q.levels q.payload ∗ parked p w c [])) m := by
  let d := cellRange w.ptr (p.payload.length+1)
  let parkedD := d ∪ {c.ptr-1}
  let all := footprint c ∪ parkedD
  let view := m.update 0 c.ptr
  have above := w.above
  have high := c.above
  have up (k : ℕ) (h : k ≠ 0) : view k = m k := by simp [view,Finsupp.update_apply,h]
  have P : IsArray w.ptr ((p.payload.length : ℤ)::p.payload) = exactCells d view := by
    apply exact_array
    rintro (_|k) hi
    · simpa using (up w.ptr (by omega)).trans st.own
    · have hk : k < p.payload.length := by simpa using hi
      change view (w.ptr+(k+1)) = p.payload[k]'hk
      rw [up _ (by omega),show w.ptr+(k+1)=w.ptr+1+k by omega]
      exact st.kept k hk
  have nil (a : ℕ) : IsArray a [] = emp := by
    funext h; simp [IsArray,cellRange,emp,slice_empty]
  have b : ((c.ptr-1) ↦ₕ (w.ptr : ℤ)) (Heap.slice {c.ptr-1} view) := Heap.slice_congr
    (fun k hk => by obtain rfl := Finset.mem_singleton.mp hk; exact (up _ (by omega)).trans st.link)
  have park : parked p w c [] (Heap.slice parkedD view) := by
    unfold parked; rw [nil,emp_sep,P]
    apply slice_sep (d₁ := d) (d₂ := {c.ptr-1}) (v := (view : ℕ → ℤ)) _ (show exactCells d view _ from rfl) b
    apply Finset.disjoint_left.mpr
    intro k hk; simp only [d,cellRange,Finset.mem_Ico] at hk; simp; omega
  have room : c.ptr+q.payload.length+1 ≤ c.hi := (Nat.le_add_right ..).trans fit.1
  have data : PacketData c q.payload view := by
    refine ⟨by simp [view],(up 1 (by decide)).trans st.brkReg,(up 2 (by decide)).trans
      (st.top.trans (congrArg (fun i : ℕ => (i : ℤ)) top.symm)),(up 257 (by decide)).trans st.brk,
      room,(up _ (by omega)).trans st.head,fun k hk => (up _ (by omega)).trans (st.word k hk)⟩
  have apart : Disjoint (footprint c) parkedD := by
    apply Finset.disjoint_left.mpr
    intro k
    simp only [parkedD,d,cellRange,footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range,Finset.mem_singleton]; omega
  have reg (k : ℕ) (h : k < 258) : k ∈ all := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h))
  refine ⟨all,by simp [Heap.slice,reg 7 (by decide),st.ptr],by simp [Heap.slice,reg 8 (by decide),st.zero],
    by simp [Heap.slice,reg 0 (by decide),st.base],?_⟩
  rw [update_slice (reg 0 (by decide))]
  have same : Function.update (fun k => m k) 0 (c.ptr : ℤ) = fun i => view i := by
    funext k; simp [view,Finsupp.update_apply,Function.update_apply]
  rw [same]
  exact slice_sep apart (show localPre c a q.levels q.payload _ from ⟨fit,data.packet⟩) park

/-- The empty-saved certificate is fixed even when the untouched gap contains unbounded words. -/
theorem uniform_wire_call (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site)
    (call : s.CallAt r sm site) {a : Input} (w : Window) (p : Request a site.parent) (q : Request a site.child)
    (hp : s.available r p w) (hs : sized w a p.levels p.payload)
    (mode : site.mode q) (dom : q.domain r) (wd : q.widthOK)
    (small : site.child = .exactSmall → a.n < s.cutoff.value)
    {α : Type} (enc : α → List ℤ) (model : Comp α)
    (hq : ∀ c : Window, protocol r sm a c q = wireAt q c enc model) :
    ∃ K, ∀ t : State, t.halted = false →
      StagedAt w (childWindow p w (Site.spill p)) p.payload q.payload t.mem →
      Bounded Main.ctl (lowered (s.call site (s.text site.child))) t K
        (fun u => ∃ y ∈ model.value.support, ReturnedAt w (childWindow p w (Site.spill p)) (enc y) t.mem u) := by
  let c := childWindow p w (Site.spill p)
  have pos : ∀ {i} (q : Request a i), 0 < Site.spill q := by intro i q; cases q <;> simp [Site.spill]
  have pg : 0 < page a.n a.S := by unfold page pageFactor; positivity
  have room : 0 < Site.spill p*page a.n a.S := Nat.mul_pos (pos p) pg
  have top : c.hi = w.hi := by simp only [c,childWindow,Window.atOffset]
  have gap : w.ptr+p.payload.length+1 < c.ptr := (Nat.lt_add_of_pos_right room)
  obtain ⟨fit,contract⟩ := call a w p q hp hs mode dom wd small [] room s.limit le_rfl
  rw [hq] at contract
  obtain ⟨comp⟩ := contract ()
  refine ⟨comp.certificate.ceiling,?_⟩
  intro t live st
  let pre := staged w c (localPre c a q.levels q.payload ∗ parked p w c [])
  have entry : ∃ _ : Unit, holds pre t.mem := ⟨(),staged_entry p q w c t.mem gap top fit st⟩
  let cert := comp.certificate
  have bounded := (StopsWithin.ofReturning cert.exec t entry live).mono (cert.bounded _ entry)
  have owned : holds (Owns (footprint w) ∗ emp) t.mem := by
    rw [sep_emp]; exact ⟨_,t.mem,rfl⟩
  obtain ⟨j,stopped,val,post,_,_⟩ := callSim s r sm site call w p q hp hs mode dom wd small enc model hq
    s.limit le_rfl emp t live owned st
  refine ⟨cert.exec.law t,bounded,?_⟩
  intro z hz
  rw [StopsAt.unique (show StopsAt Main.ctl _ t _ from ⟨_,bounded⟩) stopped] at hz
  obtain ⟨qv,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  have ys : qv.2 ∈ (mapC enc model).value.support := by
    rw [Comp.value_pay] at val
    change j.map Prod.snd = (mapC enc model).value at val
    rw [← val]
    exact (PMF.mem_support_map_iff ..).mpr ⟨qv,hv,rfl⟩
  rw [value_mapC] at ys
  obtain ⟨y,hy,ey⟩ := (PMF.mem_support_map_iff ..).mp ys
  exact ⟨y,hy,ey ▸ (post qv hv).2⟩

end LinftySVP.Layered.Main.Impl.Compose
