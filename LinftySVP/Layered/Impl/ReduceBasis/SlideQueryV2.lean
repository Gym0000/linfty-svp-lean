import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQueryV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideQuery
open SlideOracleV2 (extra)
set_option maxRecDepth 6000
open ArrayAudit (facts)
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout
open private SlideQuery.paidReadyMeter from LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid

def code {o : Oracle} (s : SlideOracleV2.Interface o) : Text :=
  .seq s.code (.seq copyCode (.seq chargeCode recordCode))

def area {o : Oracle} {m d} (s : SlideOracleV2.Interface o) (rp dst p : ℕ) (B : Mat m d) :=
  (s.area p B).cells ∪ (bankCells ∪ words dst d) ∪ chargeCells ∪ recordCells rp

private theorem afterProvider {m d} (o : Oracle) (s : SlideOracleV2.Interface o)
    (B : Mat m d) (ad : SlideOracleV2.Admissible B) (rp dst p : ℕ) (r : Room rp dst p d) :
    let H := (s.area p B).hi
    let q := o B
    Paid s.code (s.area p B).cells (fun u => Params u rp dst p m d ∧ Represents (facts (Rank.seed p B)) u)
      (fun v => ∃ i : Pick H p m d, Borrowed B q.out rp dst p i.val.val q.work q.peak v)
      ((C5.query o B).work + extra B) := by
  intro H q
  have rh := r.above
  have gap := r.desc
  have sep := r.output
  have hp : 257 < p := by omega
  have lo := s.heap B hp
  refine ⟨s.budget p B,fun w fit u ⟨par,seed⟩ => ?_⟩
  obtain ⟨v,j,path,_,paid,frame,borrow,decoded,work,peak⟩ := s.returns p B ad hp w fit u seed
  have keep (i : ℕ) (small : i < 10) : v i = u i := frame _ (by simp [MVTrace.Area.cells]; omega)
  have params : Params v rp dst p m d :=
    ⟨(keep 3 (by decide)).trans par.desc,(keep 4 (by decide)).trans par.answer,(keep 5 (by decide)).trans par.src,
     (keep 6 (by decide)).trans par.rows,(keep 7 (by decide)).trans par.rank⟩
  have input : SlideArray.Basis v p B := by
    have bound : p+2*(m*d) ≤ (s.area p B).lo := by simpa only [Nat.mul_assoc] using lo
    intro i k
    have ix := Gram.index_lt i k
    exact keepPair frame (by simp [MVTrace.Area.cells]; omega) (by simp [MVTrace.Area.cells]; omega)
      (seedBasis p B u seed i k)
  have ans : SlideOracle.answer v d = q.out := congrArg Run.out decoded
  refine ⟨v,j,path,paid,frame,?_⟩
  rcases borrow with null | ⟨n,ptr,pos,start,stop⟩
  · refine ⟨⟨⟨0,by omega⟩,Or.inl rfl⟩,params,input,null,Or.inl ⟨rfl,?_⟩,work,peak⟩
    rw [← ans]; funext i; simp [SlideOracle.answer,null]
  · refine ⟨⟨⟨n,by dsimp only [H]; omega⟩,Or.inr (lo.trans start)⟩,params,input,ptr,
      Or.inr ⟨by change 257 < n; omega,?_⟩,work,peak⟩
    intro i
    simpa [SlideOracle.answer,ptr,show n ≠ 0 by omega] using congrFun ans i

/-- The two width meters and the five-word publication use the existing
paid fragments. Their postcondition reads every output from that very return. -/
private theorem finish {m d} (o : Oracle) (B : Mat m d) (rp dst p : ℕ) (r : Room rp dst p d) :
    let q := o B
    Paid (.seq chargeCode recordCode) (chargeCells ∪ recordCells rp) (Ready B q.out rp dst p q.work q.peak)
      (Readback o B rp dst p) (SlideMemory.queryMeterFee B q.out + 20) := by
  intro q
  let fee := arithmeticFee (width B + zwidth q.out)
  let pk := max q.peak (width B + zwidth q.out)
  let meter := SlideInstall.keepPaid (SlideQuery.paidReadyMeter B q.out rp dst p q.work q.peak r)
    (E := chargeCells ∪ recordCells rp) Finset.subset_union_left (fun _ h => h) (fun _ _ _ _ h => h)
  let publishStep := SlideInstall.keepPaid (recordBudget rp dst p m d q.work fee r.above)
    (E := chargeCells ∪ recordCells rp) Finset.subset_union_right
    (P' := fun v => Params v rp dst p m d ∧ v 218=(q.work : ℤ) ∧ MV.Ledger v fee pk)
    (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (fun _ _ _ _ h => h)
  obtain ⟨b,go⟩ := meter.seq publishStep
  refine ⟨b,fun w fit u ready => ?_⟩
  obtain ⟨v,j,path,bound,frame,_⟩ := go w fit u ready
  obtain ⟨c,measured,fc,bill⟩ := charged B q.out rp dst p q.work q.peak u ready
  have params : Params c rp dst p m d := ⟨(fc 3 (by decide)).trans ready.params.desc,
    (fc 4 (by decide)).trans ready.params.answer,(fc 5 (by decide)).trans ready.params.src,
    (fc 6 (by decide)).trans ready.params.rows,(fc 7 (by decide)).trans ready.params.rank⟩
  obtain ⟨z,last,fr,pub⟩ := publish c r.above params ((fc 218 (by decide)).trans ready.work) bill.1
  obtain rfl : v = z := (measured.seq last).memory path
  have rh := r.above
  have gap := r.desc
  have sep := r.output
  have bank : chargeCells ⊆ bankCells := by
    intro i h; simp [chargeCells,widthWrites,billWrites,locals,bankCells,show ctl=256 from rfl] at *; omega
  have keep (i : ℕ) (hi : rp+5 ≤ i) : v i = u i := frame _ (by
    have small : i ∉ chargeCells := fun h => by have hit := bank h; simp [bankCells] at hit; omega
    simp [recordCells,small]; omega)
  have bas : SlideArray.Basis v p B := by
    intro i k
    have cell := ready.basis.cell i k
    rw [show p+i.val*(2*d)+2*k.val=p+2*(i.val*d+k.val) by ring] at cell
    exact ⟨(keep _ (by omega)).trans cell.num,(keep _ (by omega)).trans cell.den⟩
  have vector : SlideInstall.Data q.out dst v := by
    obtain ⟨null,_⟩|⟨_,read⟩ := ready.answer
    · omega
    · exact fun i => (keep _ (by omega)).trans (read i)
  have ledger := bill.keep fr (by simp [recordCells,MV.ledger]; omega) (by simp [recordCells,MV.peak]; omega)
  refine ⟨v,j,path,bound,frame,SlideQuery.decode B q.out rp dst p q.work fee pk v r pub bas vector ledger,?_,
    pub.answer,pub.fields,pub.queries,pub.count,ledger,vector,bas⟩
  rw [pub.total,(SlideOracle.query_fields o B).2.2.1]
  simp [q,Nat.add_comm]

theorem paid {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (rp dst p : ℕ) (r : Room rp dst p d) :
    Paid (code s) (area s rp dst p B)
      (fun u => Params u rp dst p m d ∧ Represents (facts (Rank.seed p B)) u) (Readback o B rp dst p)
      (((C5.query o B).work + extra B) + SlideQuery.overhead B (o B).out) := by
  let E := area s rp dst p B
  let q := o B
  let first := SlideInstall.keepPaid (afterProvider o s B ad rp dst p r) (E := E)
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
    (fun _ h => h) (fun _ _ _ _ h => h)
  let copies := finitePaid (ι := Pick (s.area p B).hi p m d)
    (fun i => copyFixed B q.out rp dst p i.val.val q.work q.peak r i.property)
  let copy := SlideInstall.keepPaid copies (E := E)
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
    (fun _ h => h) (fun _ _ _ _ h => h)
  let last := SlideInstall.keepPaid (finish o B rp dst p r) (E := E)
    (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
    (fun _ h => h) (fun _ _ _ _ h => h)
  exact first.seq (copy.seq last)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQueryV2
