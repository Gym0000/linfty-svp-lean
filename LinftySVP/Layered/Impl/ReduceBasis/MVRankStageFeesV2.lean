import LinftySVP.Layered.Impl.ReduceBasis.MVRankNext
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBodyCountV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicRankVisitDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicEnvelopeV2

/-! The per-rank parent account along the same run as `next_path`. Filter
body, sort, compact copy and all rank control are settled; the only premise
left is the representatives stage of each rank at its own model work. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 12000

theorem subbasis_fullRank {m d} {B : Mat m d} (h : FullColRank B) (k : ℕ) (within : k≤d) :
    FullColRank (subbasis B k within) :=
  h.comp (fun j : Fin k => (⟨j.val,j.isLt.trans_le within⟩ : Fin d))
    (fun a b e => Fin.ext (by simpa using congrArg Fin.val e))

/-- Two setup instructions, `Layer.representatives` and four hand-over
instructions, beyond the model work of the representatives and the first
clear and empty scan (the latter is paid by this rank's sort fee). -/
def StageFees {m d} (B : Mat m d) (p : ℕ) : Prop :=
  ∀ (r : ℕ) (more : r<d) (v : Memory), Frame B p r more.le v → ∀ ops pk : ℕ, Ledger v ops pk →
    Executed.count (seqs (beginParts++[block filterSetup])) v ≤
      (C5.representatives (subbasis B (r+1) more) (prefixResult B r more.le).out).work+
        SlideOracleV2.initialScans (r+1)+6

/-- Every visit is paid without the outer allowance once the representatives
stages are. Half of each rank's sort fee covers the first scans, the actual
sort, the copy, the fifteen filter instructions and all rank control, including
the startup shortage `14+5d` of the final rank. -/
theorem visit_of_stages {m d} (B : Mat m d) (p allowance : ℕ) (rk : FullColRank B) (stages : StageFees B p) :
    VisitFees B p allowance := by
  intro r more v h cash0
  dsimp only
  have cash : Ledger v (0+(prefixResult B r more.le).localOps) (max 0 (prefixResult B r more.le).peak) := by
    simpa using cash0
  let C := subbasis B (r+1) more
  let V := (prefixResult B r more.le).out
  let L := C5.representatives C V
  let F := C5.filterFacets C L.out
  let q := r+1
  let sv := savedAt p m d
  let w := workAt p m d
  let cp := Layer.scratch w m q (2^q)
  let a := cp+L.out.length*q
  let D := stepArea p m d
  have sh : 257< sv := by have := h.raw.high; dsimp [sv,savedAt]; omega
  have sw : sv≤w := Nat.le_add_right ..
  have wc : w≤cp := by dsimp [cp,Layer.scratch]; omega
  have ca : cp≤a := Nat.le_add_right ..
  have room := (heap_bounds (p := p) (m := m) (r := r+1) more (representatives_size C V)).2
  obtain ⟨e,layer,ve,input,arenaE,bill,saveE,remE,workE⟩ := layer_path h more _ _ cash
  have stageC := stages r more v h _ _ cash
  have rkC : FullColRank C := subbasis_fullRank rk (r+1) more
  have correct := rankFacets_correct (initCols C) (init_fullRank rkC)
  have covered : Representatives C 0 L.out := layers_cover rkC _ (fun _ => enumerate_correct (init_fullRank rkC) correct _)
  have card := SlideOracleV2.representatives_length covered
  have ne : L.out≠[] := List.ne_nil_of_length_pos (by have := Nat.one_le_two_pow (n := r+1); omega)
  obtain ⟨f,src,filterRun,ef,srcLow,srcEnd,ansP,ansN,vals,paid⟩ := Filter.body_correct C L.out e input arenaE _ _ bill
  obtain ⟨c,lay,srcC,dstC,nC,litC,bufC,dimC,bitsC,cashC,bodyC⟩ := Filter.body_count C L.out e input arenaE _ _ bill (Nat.succ_pos r) ne
  have cover : Filter.writeArea a q (2*L.out.length)⊆D := Finset.union_subset_union (by decide : Filter.mutable⊆stepRegs) (by
    intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact Finset.mem_Ico.mpr ⟨sw.trans (wc.trans (ca.trans lo)),up.trans_le room⟩)
  have regs (i : R) (ok : i.val∉Filter.mutable) := ef i.val (by have := i.isLt; simp [Filter.writeArea,ok]; change a≤_ → _; omega)
  let g := evalBlock capture f
  have grab := Physical.blockRun capture f (by simp [capture,mov,Named.Op.lower])
  let K : Finset ℕ := {166,167}
  have fg := evalBlock_frame (ops := capture) (m := f) (d := K) (by simp [K,capture,facets,count,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have fsv : f 241=(sv : ℤ) := (regs saved (by decide)).trans saveE
  have zf : f 44=0 := (regs 44 (by decide)).trans input.lit.1
  have nF : f 199=(F.out.length : ℤ) := ansN
  have data : g facets.val=(sv : ℤ) ∧ g count.val=(F.out.length : ℤ) := by
    simp [g,capture,facets,count,saved,Enum.length,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,fsv,nF,zf]
  have head : a≤ src := srcLow
  have stage := vals.keep fg (by intro j hit; have lo := (Finset.mem_Ico.mp hit).1; simp [K]; omega)
  have len : F.out.length≤2*(2^q) := (Filter.filter_size C L.out).trans (Nat.mul_le_mul_left _ (representatives_size C V))
  have cap : sv+F.out.length*q≤w := by
    have pow : 2^q≤(2 : ℕ)^d := Nat.pow_le_pow_right (by decide) more
    have v : F.out.length*q≤2*2^d*d := Nat.mul_le_mul (len.trans (Nat.mul_le_mul_left _ pow)) more
    dsimp [w,workAt,sv]; omega
  have dimG := (fg _ (by decide)).trans ((regs rank (by decide)).trans input.basis.columns)
  have litG : Literals g := ⟨(fg _ (by decide)).trans zf,(fg _ (by decide)).trans ((regs 45 (by decide)).trans input.lit.2.1),
    (fg _ (by decide)).trans ((regs 46 (by decide)).trans input.lit.2.2)⟩
  obtain ⟨b,copy,_,_⟩ := copy_path (src := src) (dst := sv) (d := q) F.out g (by omega) sh (cap.trans (wc.trans (ca.trans head))) stage
    ((fg _ (by decide)).trans ansP) data.1 dimG data.2 litG
  have sorts := SlideOracleV2.rank_sort_copy_paid C rkC _ lay c g srcC dstC nC litC bufC dimC cashC
    (by simp [Filter.keyedList]; rfl) bitsC (by omega) sh (cap.trans (wc.trans (ca.trans head))) stage
    ((fg _ (by decide)).trans ansP) data.1 dimG data.2 litG
  let u := b.update 243 (b 243-b 45)
  have tick : Physical (op (dec remaining)) b u := Physical.instruction _ _ (by simp [dec,Named.Op.lower])
  have rest := filterRun.seq (grab.seq (copy.seq (tick.seq (Physical.skip _))))
  have capC : Executed.count (block capture) f ≤ 2 := Executed.straight_bound grab (by rfl)
  change Executed.count (seqs ((beginParts++[block filterSetup])++[Filter.body,block capture,copyBody,op (dec remaining)])) v+3+_ ≤ _
  have restC : Executed.count (seqs [Filter.body,block capture,copyBody,op (dec remaining)]) e=
      Executed.count Filter.body e+(Executed.count (block capture) f+(Executed.count copyBody g+(1+0))) := by
    change Executed.count (.seq Filter.body (.seq (block capture) (.seq copyBody (.seq (op (dec remaining)) .skip)))) e=_
    rw [Executed.seq filterRun (grab.seq (copy.seq (tick.seq (Physical.skip _)))),Executed.seq grab (copy.seq (tick.seq (Physical.skip _))),
      Executed.seq copy (tick.seq (Physical.skip _)),Executed.seq tick (Physical.skip _),Executed.skip,
      Executed.atom _ b (by simp [dec,Named.Op.lower])]
  rw [Executed.append_count (xs := beginParts++[block filterSetup]) (ys := [Filter.body,block capture,copyBody,op (dec remaining)]) layer rest,
    restC]
  change _ ≤ L.work+SlideOracleV2.initialScans (r+1)+6 at stageC
  change _+Filter.sortingFee (Filter.keyedList C L.out).length (Filter.maxBits (Filter.keyedList C L.out)) (r+1) ≤
    F.work+20+_ at bodyC
  change 2*(SlideOracleV2.initialScans (r+1)+_+Executed.count copyBody g+(40+5*(r+1))) ≤
    Filter.sortingFee (Filter.keyedList C L.out).length (Filter.maxBits (Filter.keyedList C L.out)) (r+1) at sorts
  change _ ≤ L.work+F.work+(if r+1=d then allowance else 0)
  by_cases last : r+1=d
  · rw [if_pos last,if_pos last]; omega
  · rw [if_neg last,if_neg last]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV

/-- `BasicResources` reduced to the tail envelope and the representatives
stage of each rank of the prepared basis. -/
theorem basicResources_of_stages
    (tails : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p → TailEnvelope p B)
    (stages : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p →
      Rank.StageFees (applyChange B (lll B).out) (Mapped.preparedBase (Mapped.frame p m d) d)) : BasicResources := by
  apply basicResources_of_tails tails
  intro m d p B ad hp
  have full : FasterSVP.GDD26.FullColRank (applyChange B (lll B).out) :=
    FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent _ (lll_unit B)
  exact Rank.visit_of_stages _ _ _ full (stages p B ad hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
