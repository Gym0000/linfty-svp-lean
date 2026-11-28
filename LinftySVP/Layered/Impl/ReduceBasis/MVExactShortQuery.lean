import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCopyAccess
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortMoveProvider

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Query
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideQuery StageContract PointerChart

extract_short_stage start from SlideQueryV2.paid using first
extract_short_stage copy from SlideQueryV2.paid using copy
extract_short_stage finish from SlideQueryV2.paid using last
private def tail : Text := .seq copyCode (.seq chargeCode recordCode)
private def row (null : Bool) : Row :=
  [(3,⟨.address,.any,false⟩),(4,⟨.address,.any,false⟩),(5,⟨.address,.any,false⟩),
   (6,⟨.nonneg,.any,false⟩),(7,⟨.nonneg,.any,false⟩),(146,if null then literal 0 else ⟨.address,.any,false⟩)]
private def tree : Bool → PointerChart.Tree
  | false => eval% (PointerChart.candidate tail (row false))
  | true => eval% (PointerChart.candidate tail (row true))
private theorem pass (b : Bool) : VisitAccess.verifyRows (borrowedAt (tree b).read) 0
    (fragment ctl (lowered tail) 0)=true := by cases b <;> decide +kernel

private theorem widthFree {m d src} (B : Mat m d) (z : Coeff d) (rp dst p ops pk : ℕ)
    (room : Room rp dst p d) (source : src=0 ∨ p+2*m*d ≤ src) {u : Memory} (h : Borrowed B z rp dst p src ops pk u)
    {v w j} (st : Steps w tail u v j) : PlacedFixed tail u j := by
  let b := decide (src=0)
  have rh := room.above; have ds := room.desc; have high := room.output
  have start : (tree b).read 0=row b := by cases b <;> rfl
  apply borrowedFixed (T := (tree b).read) (fp := 258) (by decide) (by decide +kernel) (pass b) _ st
  rw [start]
  intro i val mem _
  simp only [row,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp only [loc,show (3:ℕ) ≤ 256 by decide,show (4:ℕ) ≤ 256 by decide,
    show (5:ℕ) ≤ 256 by decide,show (6:ℕ) ≤ 256 by decide,show (7:ℕ) ≤ 256 by decide,
    show (146:ℕ) ≤ 256 by decide,ite_true,h.1.desc,h.1.answer,h.1.src,h.1.rows,h.1.rank,h.2.2.1]
  all_goals try (simp [Value.Valid,Floor.Valid,Tag.Valid] <;> omega)
  by_cases zero : src=0
  · subst src; simpa [b] using valid_literal 258 0
  · have large := source.resolve_left zero
    simp [b,zero,Value.Valid,Floor.Valid,Tag.Valid] <;> omega

theorem query {o : Oracle} (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} {m d} (B : Mat m d)
    (visit : Moves.CheckedVisit s hi B) (rp dst p : ℕ) (room : Room rp dst p d) :
    FixedPaid (SlideQueryV2.code s) (SlideQueryV2.area s rp dst p B)
      (fun u => Params u rp dst p m d ∧ Represents (ArrayAudit.facts (Rank.seed p B)) u)
      (Readback o B rp dst p) (((C5.query o B).work+SlideOracleV2.extra B)+SlideQuery.overhead B (o B).out) := by
  have hp := room.output
  have rd := room.above
  have gap := room.desc
  have first := start o s B visit.admissible rp dst p room
  have copy := Query.copy o s B visit.admissible rp dst p room
  have head := FixedPaid.mk first (fixed := fun u h => visit.pointers p (by omega) u h.2)
  have rest := FixedPaid.fromPlaced (copy.seq (finish o s B visit.admissible rp dst p room)) (by
    intro u v w j pre st
    obtain ⟨i,b⟩ := pre
    exact widthFree B (o B).out rp dst p (o B).work (o B).peak room i.property b st)
  exact head.seq rest

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Query
