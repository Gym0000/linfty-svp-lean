import LinftySVP.Layered.Impl.ReduceBasis.LLLStart

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5

def owned (p m d : ℕ) := Finset.Icc 10 256 ∪ Finset.Ico p (limit p m d)

private theorem bounds {p m d} (hp : 257 < p) (bg : Store) (k : Key m d) :
    p ≤ (layout p m d hp bg).addr k ∧ (layout p m d hp bg).addr k+1 < limit p m d := by
  cases k with
  | inl k =>
    have old := SizePass.bounds (m := m) (d := d) hp (fun _ => none) k
    change p≤(SizePass.layout p m d hp (fun _ => none)).addr k ∧ _ < _
    change p≤(SizePass.layout p m d hp (fun _ => none)).addr k ∧ (SizePass.layout p m d hp (fun _ => none)).addr k+1 < limit p m d
    dsimp [limit,cacheBase,vBase,uBase]; omega
  | inr k =>
    have lo : p≤uBase p m d := by
      dsimp [uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,
        Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    change p≤uBase p m d+2*auxIndex k ∧ uBase p m d+2*auxIndex k+1 < _
    cases k with
    | current r j | next r j =>
      have high := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at high; have := r.isLt
      simp [limit,cacheBase,vBase,auxIndex]; omega
    | workspace i => have := i.isLt; simp [limit,cacheBase,vBase,auxIndex]; omega

theorem cover {p m d} (hp : 257 < p) (bg : Store) : Covers (owned p m d) (layout p m d hp bg) := by
  constructor
  · rintro (i|k|k)
    · have := i.high; have := i.reg.isLt; simp [Layout.physical,owned]; omega
    all_goals have b := bounds hp bg k; simp [Layout.physical,owned]; omega
  · intro i hi; simp [owned,temps,show ctl=256 from rfl] at *; omega

def decode (p m d : ℕ) (mem : Memory) : Run (Change d) :=
  ⟨fun i j => mem (uBase p m d+2*(j.val*d+i.val)),(mem (Port.reg 56).val).toNat,[],(mem (Port.reg 57).val).toNat⟩

theorem calls_nil {m d} (B : Mat m d) : (lll B).calls=[] := by
  rw [← fromBasis_eq]; exact noCalls .. 

theorem readback {p m d} (hp : 257 < p) (B : Mat m d) (mem : Memory) :
    let q := lll B
    let l := layout p m d hp (fun _ => none)
    Represents (l.store (active p m d 0 q.localOps q.peak (C5.width B)) (onlyU q.out)) mem →
      decode p m d mem=q := by
  intro q l post
  let h := active p m d 0 q.localOps q.peak (C5.width B)
  have ops : mem (Port.reg 56).val=(q.localOps : ℤ) := post _ _ (by change l.store h (onlyU q.out) _=_; simp [h,active])
  have peak : mem (Port.reg 57).val=(q.peak : ℤ) := post _ _ (by change l.store h (onlyU q.out) _=_; simp [h,active])
  have matrix : (fun (i j : Fin d) => mem (uBase p m d+2*(j.val*d+i.val)))=q.out := by
    funext i j
    have val := l.known h (a := onlyU q.out) (k := .inr (.current i j)) (x := (q.out i j : ℚ)) rfl
    have addr : l.addr (.inr (.current i j))=uBase p m d+2*(j.val*d+i.val) := rfl
    simpa only [addr,Rat.num_intCast] using post _ _ val.1
  change (⟨_,_,[],_⟩ : Run (Change d))=q
  conv_rhs => rw [show q=⟨q.out,q.localOps,q.calls,q.peak⟩ from rfl]
  rw [matrix,ops,peak,calls_nil]; simp

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
