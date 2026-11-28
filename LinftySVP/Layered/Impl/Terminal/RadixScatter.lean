import LinftySVP.Layered.Impl.Terminal.RadixWrite

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
open Algorithm Structured Kit Termination Search.Terminal

def bucketEnd (p : ℕ) (D : ℤ) (b : Bool) (xs : List Radix.Record) := p+2*(Radix.bucket D b xs).length
def scatterBank := insert 153 scatterRegs
def scatterWrites (D : ℤ) (z o : ℕ) (xs : List Radix.Record) :=
  scatterBank ∪ (Finset.Ico z (bucketEnd z D false xs) ∪ Finset.Ico o (bucketEnd o D true xs))

private theorem ends (D : ℤ) (z o : ℕ) (x : Radix.Record) (xs : List Radix.Record) :
    bucketEnd (nextZero D x z) D false xs=bucketEnd z D false (x::xs) ∧
    bucketEnd (nextOne D x o) D true xs=bucketEnd o D true (x::xs) := by
  rcases Radix.digit_cases D x with h|h <;>
    simp [bucketEnd,nextZero,nextOne,Radix.bucket,List.filter_cons,h,Nat.mul_succ] <;> omega

theorem scatter_cursor (D : ℤ) (z o : ℕ) (x : Radix.Record) (xs : List Radix.Record)
    (splitAt : bucketEnd z D false (x::xs) ≤ o) :
    let z' := nextZero D x z
    let o' := nextOne D x o
    let d := target D x z o
    z ≤ z' ∧ o ≤ o' ∧
      bucketEnd z' D false xs = bucketEnd z D false (x::xs) ∧
      bucketEnd o' D true xs = bucketEnd o D true (x::xs) ∧
      z ≤ d ∧ d+2 ≤ bucketEnd o D true (x::xs) ∧
      (Radix.digit D x = 0 → z+2 ≤ o) := by
  dsimp only
  have bounds := ends D z o x xs
  rcases Radix.digit_cases D x with h|h <;>
    simp [nextZero,nextOne,target,bucketEnd,Radix.bucket,h,Nat.mul_succ] at splitAt bounds ⊢ <;> omega

theorem scatter_bank_above {i : ℕ} (hi : 256 < i) : i ∉ scatterBank := fun h => by
  have := Finset.mem_range.mp ((by decide : scatterBank ⊆ Finset.range 257) h)
  omega

theorem scatter_advance {m v : Memory} {d p : ℕ} {xs : List Radix.Record}
    (f : SameOutside (scatterRegs ∪ {d,d+1}) m v) (data : Pairs m (p+2) xs) (low : 257 < p)
    (apart : p+2*(xs.length+1) ≤ d ∨ d+2 ≤ p) :
    let t := (v.update 153 xs.length).update ctl 1
    SameOutside (scatterBank ∪ {d,d+1}) m t ∧ Pairs t (p+2) xs := by
  have frame := ((f.mono (Finset.union_subset_union_left (Finset.subset_insert ..))).update
      (Finset.mem_union_left _ (Finset.mem_insert_self ..)) (xs.length : ℤ)).update
      (Finset.mem_union_left _ (by decide : ctl ∈ scatterBank)) 1
  refine ⟨frame,data.keep (fun i lo hi => frame i ?_)⟩
  exact Finset.notMem_union.mpr ⟨scatter_bank_above (by omega),by simp; omega⟩

theorem scatter_loop (xs : List Radix.Record) (D : ℤ) (m : Memory) (p z o : ℕ) (low : 257 < p) (zl : 257 < z)
    (splitAt : bucketEnd z D false xs ≤ o)
    (separate : p+2*xs.length ≤ z ∨ bucketEnd o D true xs ≤ p)
    (data : Pairs m p xs) (src : m 152=p) (zeroPtr : m 157=z) (onePtr : m 158=o)
    (div : m 151=D) (one : m 241=1) (two : m 242=2) (cnt : m 153=xs.length) :
    ∃ u k, RawPath (Machine.counted 153 scatterBody) m u k ∧ k ≤ 17*xs.length+3 ∧
      SameOutside (scatterWrites D z o xs) m u ∧ Pairs u z (Radix.bucket D false xs) ∧ Pairs u o (Radix.bucket D true xs) := by
  induction xs generalizing m p z o with
  | nil =>
    exact ⟨_,3,.done (r := (153 : Fin 256)) (by change ¬0 < m 153; rw [cnt]; decide),by simp,
      (SameOutside.refl _ _).update (by simp [scatterWrites,scatterBank,scatterRegs]) 1,trivial,trivial⟩
  | cons x xs ih =>
    let z' := nextZero D x z
    let o' := nextOne D x o
    let d := target D x z o
    obtain ⟨zle,ole,endZero,endOne,targetLow,targetEnd,spaceZero⟩ := scatter_cursor D z o x xs splitAt
    have highOne : 257 < o := zl.trans_le ((Nat.le_add_right ..).trans splitAt)
    obtain ⟨v,k,cell,b,f,key,id,newSrc,newZ,newO⟩ := scatter_one x src zeroPtr onePtr div one two data.1 data.2.1 low zl highOne
    change SameOutside (scatterRegs ∪ {d,d+1}) m v at f
    have reg (i : ℕ) (hi : i ≤ 256) (ne : i ∉ scatterRegs) := f i (by simp [ne]; omega)
    have count := (reg 153 (by decide) (by decide)).trans cnt
    have literal := (reg 241 (by decide) (by decide)).trans one
    let t := (v.update 153 xs.length).update ctl 1
    have dec : RawPath (.atom (.sub 153 153 Machine.one)) v (v.update 153 xs.length) 1 := by
      simpa [Named.Op.lower,bank,Op.eval,count,literal] using RawPath.atom v (.sub 153 153 Machine.one) (by intro d h; cases h)
    obtain ⟨first,tail⟩ := scatter_advance f data.2.2 low (by
      simp only [List.length_cons] at separate
      omega)
    have unchanged (i : ℕ) (ne : i≠153) (nc : i≠ctl) : t i=v i := by simp [t,Finsupp.update_apply,ne,nc]
    have reg' (i : ℕ) (small : i ≤ 256) (clean : i ∉ scatterBank) : t i=m i :=
      first i (by simp [clean]; omega)
    obtain ⟨u,j,run,bound,g,zeros,ones⟩ := ih t (p+2) z' o' (by omega) (by omega)
      ((endZero.le.trans splitAt).trans ole) (by simp only [List.length_cons] at separate; rw [endOne]; omega)
      tail ((unchanged 152 (by decide) (by decide)).trans newSrc) ((unchanged 157 (by decide) (by decide)).trans newZ)
      ((unchanged 158 (by decide) (by decide)).trans newO) ((reg' 151 (by decide) (by decide)).trans div)
      ((reg' 241 (by decide) (by decide)).trans one) ((reg' 242 (by decide) (by decide)).trans two)
      (by simp [t,Finsupp.update_apply,show ctl=256 by rfl])
    have saved (i : ℕ) (q : i=d ∨ i=d+1) : u i=v i := by
      have tailEnd : bucketEnd z' D false xs ≤ o := endZero.le.trans splitAt
      apply (g i ?_).trans (unchanged i (by omega) (by change i≠256; omega))
      simp only [scatterWrites,Finset.mem_union,Finset.mem_Ico,not_or,not_and]
      refine ⟨scatter_bank_above (by omega),?_,?_⟩
      all_goals rcases Radix.digit_cases D x with h|h
      all_goals first | have gap := spaceZero h | skip
      all_goals simp [d,target,z',nextZero,o',nextOne,h] at q tailEnd ⊢ <;> omega
    have writes : SameOutside (scatterWrites D z o (x::xs)) m u := (first.union_trans g).mono (by
      intro i hi
      simp only [scatterWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢
      rw [endZero,endOne] at hi
      rcases hi with (bank|e|e)|(bank|a|a)
      · exact .inl bank
      · right; rcases Radix.digit_cases D x with h|h <;> simp [d,target,h] at e
        · left; subst i; simp [bucketEnd,Radix.bucket,List.filter_cons,h,Nat.mul_succ]
        · right; subst i; simp [bucketEnd,Radix.bucket,List.filter_cons,h,Nat.mul_succ]
      · right; rcases Radix.digit_cases D x with h|h <;> simp [d,target,h] at e
        · left; subst i; simp [bucketEnd,Radix.bucket,List.filter_cons,h,Nat.mul_succ]
        · right; subst i; simp [bucketEnd,Radix.bucket,List.filter_cons,h,Nat.mul_succ]
      · exact .inl bank
      · exact .inr (.inl ⟨zle.trans a.1,a.2⟩)
      · exact .inr (.inr ⟨ole.trans a.1,a.2⟩))
    refine ⟨u,_,.more (r := (153 : Fin 256)) (by change 0 < m 153; rw [cnt]; simp) (cell.seq dec) run,
      by simp only [List.length_cons,Nat.mul_succ]; omega,writes,?_⟩
    have key' := (saved d (.inl rfl)).trans key
    have id' := (saved (d+1) (.inr rfl)).trans id
    rcases Radix.digit_cases D x with h|h
    · simpa [Radix.bucket,List.filter_cons,h,Pairs,d,target,z',o',nextZero,nextOne] using
        (show (u d=x.key ∧ u (d+1)=x.id ∧ Pairs u z' (Radix.bucket D false xs)) ∧ Pairs u o' (Radix.bucket D true xs) from ⟨⟨key',id',zeros⟩,ones⟩)
    · simpa [Radix.bucket,List.filter_cons,h,Pairs,d,target,z',o',nextZero,nextOne] using
        (show Pairs u z' (Radix.bucket D false xs) ∧ u d=x.key ∧ u (d+1)=x.id ∧ Pairs u o' (Radix.bucket D true xs) from ⟨zeros,key',id',ones⟩)

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
