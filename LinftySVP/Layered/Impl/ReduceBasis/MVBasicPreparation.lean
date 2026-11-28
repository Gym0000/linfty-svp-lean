import LinftySVP.Layered.Impl.ReduceBasis.MVLLLPlanes
import LinftySVP.Layered.Impl.ReduceBasis.MVBasisCopy
import LinftySVP.Layered.Impl.ReduceBasis.MVRankWork

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.BasicPreparation
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideInstall (Data)
open SlideWire (word changeGrid)
open ArrayAudit (facts)
set_option maxRecDepth 12000

def code : Text := .seq BasisCopy.code LLL.arrayCode
def scratch (p m d : ℕ) := p+2*(m*d)
def area (p m d : ℕ) : MVTrace.Area := ⟨scratch p m d, LLL.limit (scratch p m d) m d⟩

structure Output {m d} (q : ℕ) (B : Mat m d) (v : Memory) : Prop where
  rows : v 160=(m : ℤ)
  dim : v 161=(d : ℤ)
  stride : v 162=((2*d : ℕ) : ℤ)
  base : v 164=(q : ℤ)
  cache : v 183=(LLL.cacheBase q m d : ℤ)
  uPtr : v 194=(LLL.uBase q m d : ℤ)
  widthB : v 215=(C5.width B : ℤ)
  cash : Ledger v (lll B).localOps (lll B).peak
  transformed : Data (word (applyChange B (lll B).out)) q v
  change : Data (word (changeGrid (lll B).out)) (LLL.uBase q m d) v

theorem raw {m d} (q : ℕ) (hq : 257<q) (B : Mat m d) :
    Fragment LLL.arrayCode (LLL.owned q m d) (BasisCopy.Output B q) (Output q B) := by
  let l := LLL.layout q m d hq (fun _ => none)
  let a := LLL.bare B
  let t := lll B
  let h := LLL.active q m d 0 t.localOps t.peak (C5.width B)
  let result := LLL.initialData (applyChange B t.out) t.out
  let go := LLL.arrayPlanes hq B
  refine ⟨(Classical.choice (go (fun _ => none))).budget,fun w fit u pre => ?_⟩
  have input : Represents (l.store (LLL.basicHeaders q m d) a.grid) u := by
    apply SlideArray.entry l _ _ _ (SlideArray.heads u pre.rows pre.rank pre.src)
    rintro ((k|k)|k) z hit
    · cases k with
      | basis i j => obtain rfl : B i j=z := Option.some.inj hit; exact SlideWire.toPairs _ _ _ pre.words i j
      | _ => contradiction
    · cases k <;> simp [a,LLL.bare,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
    · cases k <;> contradiction
  obtain ⟨v,k,st,bd,fr,rep⟩ := returnFrame l (LLL.cover hq _) go w u fit input
  have port (i : Port) (z : ℤ) (val : h i=some z) : v i.reg.val=z := rep _ _ ((l.port h result.grid i).trans val)
  refine ⟨v,k,st,bd,fr,port 0 _ rfl,port 1 _ rfl,port 2 _ ?_,port 4 _ rfl,
    port 23 _ rfl,port 34 _ rfl,port 55 _ rfl,⟨port 56 _ rfl,port 57 _ rfl⟩,
    SlideWire.fromPairs _ _ _ ?_,SlideWire.fromPairs _ _ _ ?_⟩
  · simp [h,LLL.active,LLL.headers,SizePass.headers,Gram.headers]
  · intro i j
    have pair := l.known h (a := result.grid) (k := .inl (.inl (.basis i j)))
      (x := applyChange B t.out i j) rfl
    exact ⟨rep _ _ pair.1,rep _ _ pair.2⟩
  · intro j i
    have pair := l.known h (a := result.grid) (k := .inr (.current i j)) (x := (t.out i j : ℚ)) rfl
    exact ⟨rep _ _ pair.1,rep _ _ pair.2⟩

theorem seed {m d} (p : ℕ) (hp : 257<p) (B : Mat m d) {u : Memory}
    (h : Represents (facts (Rank.seed p B)) u) : BasisCopy.Input B p (scratch p m d) u := by
  obtain ⟨mat,ar⟩ := Rank.seeded p hp B h
  refine ⟨mat.height,mat.columns,mat.pitch,mat.first,?_,SlideWire.fromPairs _ _ _ ?_⟩
  · change u 168=((p+2*m*d : ℕ) : ℤ) at ar
    simpa only [scratch,Nat.mul_assoc] using ar
  · intro i j
    simpa only [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring] using mat.cell i j

theorem run {m d} (p : ℕ) (hp : 257<p) (B : Mat m d) :
    Fragment code (area p m d).cells (Represents (facts (Rank.seed p B))) (Output (scratch p m d) B) := by
  let q := scratch p m d
  have high : 257<q := by dsimp [q,scratch]; omega
  have last : q+BasisCopy.size m d≤LLL.limit q m d := by
    simp only [BasisCopy.size,LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,
      SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
    omega
  have first := (BasisCopy.run B p q hp high (Or.inr le_rfl)).weaken (fun _ h => seed p hp B h) (fun _ => id)
  have sub : BasisCopy.cells q (BasisCopy.size m d) ⊆ (area p m d).cells :=
    Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico le_rfl last)
  have sub' : LLL.owned q m d ⊆ (area p m d).cells := Finset.union_subset_union (by decide) (by rfl)
  exact (SlideCount.retain first sub (fun _ _ _ _ h => h)).seq
    (SlideCount.retain (raw q high B) sub' (fun _ _ _ _ h => h))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.BasicPreparation
