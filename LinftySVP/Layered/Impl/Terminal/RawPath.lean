import LinftySVP.Layered.Impl.Terminal.GuardHalts

/-! For fuel alone, an arbitrary old word need not fit the caller's word
envelope. A finite deterministic memory trace still realizes a placed RAM
execution, and its step count is independent of the envelope witnessing it. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit Compose Model

inductive RawPath : Text → Memory → Memory → ℕ → Prop where
  | skip (m) : RawPath .skip m m 0
  | atom (m) (op : Named.Op (Fin 256)) (det : ∀ r, op.lower bank 0 ≠ .fairBit r) :
      RawPath (.atom op) m ((op.lower bank 0).eval m false) 1
  | seq {a b : Text} {m u v : Memory} {k j : ℕ} : RawPath a m u k → RawPath b u v j → RawPath (.seq a b) m v (k+j)
  | yes {m : Memory} {r : Fin 256} {a : Text} {u : Memory} {k : ℕ} {b : Text} :
      0 < m r.val → RawPath a m u k → RawPath (.ifPos r a b) m u (1+k)
  | no {m : Memory} {r : Fin 256} {b : Text} {u : Memory} {k : ℕ} {a : Text} :
      ¬0 < m r.val → RawPath b m u k → RawPath (.ifPos r a b) m (u.update ctl 1) (1+k+2)
  | done {m : Memory} {r : Fin 256} {b : Text} : ¬0 < m r.val → RawPath (.whilePos r b) m (m.update ctl 1) 3
  | more {m : Memory} {r : Fin 256} {b : Text} {u : Memory} {k : ℕ} {v : Memory} {j : ℕ} :
      0 < m r.val → RawPath b m u k → RawPath (.whilePos r b) (u.update ctl 1) v j →
      RawPath (.whilePos r b) m v (1+k+2+j)

private def envelope (cells width : ℕ) : Window := ⟨258,cells+258,width,by decide⟩

private theorem enlarge {w w' : Window} {t m u k} (h : Steps w t m u k)
    (cap : w.hi ≤ w'.hi) (width : w.width ≤ w'.width) : Steps w' t m u k := by
  intro st hm
  obtain ⟨v,mem,pc,hl,run⟩ := h st hm
  refine ⟨v,mem,pc,hl,fun prog live placed L lim => ?_⟩
  have a : addressBits (max w.hi L) ≤ addressBits (max w'.hi L) :=
    Nat.size_le_size (max_le_max cap le_rfl)
  have b : (w.env L).width ≤ (w'.env L).width := by
    change w.width+addressBits (max w.hi L)+2 ≤ w'.width+addressBits (max w'.hi L)+2; omega
  have pay : w.unit L ≤ w'.unit L := by
    unfold Window.unit price
    gcongr
  have path := run prog live placed L lim
  exact ⟨path.run,path.prefix.mono cap b,path.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ pay) _)⟩

private theorem accommodates (w : Window) (z : ℤ) :
    let big := envelope w.hi (max w.width (bits z))
    w.hi ≤ big.hi ∧ w.width ≤ big.width ∧ ctl < big.hi ∧ bits z ≤ (big.env 0).width := by
  simp [envelope,Window.env,show ctl=256 by rfl]; omega

private theorem combine (w v : Window) :
    let big := envelope (max w.hi v.hi) (max w.width v.width)
    w.hi ≤ big.hi ∧ v.hi ≤ big.hi ∧ w.width ≤ big.width ∧ v.width ≤ big.width := by
  simp [envelope]; omega

theorem RawPath.realize {t m u k} (h : RawPath t m u k) : ∃ w, Steps w t m u k := by
  induction h with
  | skip m => exact ⟨envelope 0 0,Steps.skip _ _⟩
  | atom m op det =>
    let inst := (op.lower bank 0).instruction
    let cells := memoryAddresses m inst
    let words := (operands m inst).map bits
    let w := envelope cells.sum words.sum
    refine ⟨w,Steps.atom op det ?_⟩
    constructor
    · intro i hi
      have := List.le_sum_of_mem (show i ∈ cells from hi)
      change i<cells.sum+258; omega
    · intro z hz
      have small := List.le_sum_of_mem (show bits z ∈ words from List.mem_map.mpr ⟨z,hz,rfl⟩)
      change bits z ≤ words.sum+addressBits _+2; omega
  | seq _ _ left right =>
    obtain ⟨w,a⟩ := left; obtain ⟨v,b⟩ := right
    obtain ⟨p,q,r,s⟩ := combine w v
    exact ⟨_,(enlarge a p r).seq (enlarge b q s)⟩
  | @yes m r a u k b pos _ ih =>
    obtain ⟨w,run⟩ := ih
    obtain ⟨p,q,reg,word⟩ := accommodates w (m r.val)
    exact ⟨_,Steps.ifTrue pos reg word (enlarge run p q)⟩
  | @no m r b u k a neg _ ih =>
    obtain ⟨w,run⟩ := ih
    obtain ⟨p,q,reg,word⟩ := accommodates w (m r.val)
    exact ⟨_,Steps.ifFalse neg reg word (enlarge run p q)⟩
  | @done m r b neg =>
    obtain ⟨_,_,reg,word⟩ := accommodates (envelope 0 0) (m r.val)
    exact ⟨_,Steps.whileDone neg reg word⟩
  | @more m r b u k v j pos _ _ i₁ i₂ =>
    obtain ⟨w,head⟩ := i₁; obtain ⟨x,tail⟩ := i₂
    obtain ⟨p,q,f,g⟩ := combine w x
    let both := envelope (max w.hi x.hi) (max w.width x.width)
    obtain ⟨c,d,reg,word⟩ := accommodates both (m r.val)
    exact ⟨_,Steps.whileMore pos reg word (enlarge head (p.trans c) (f.trans d)) (enlarge tail (q.trans c) (g.trans d))⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
