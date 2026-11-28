import LinftySVP.Layered.Impl.ReduceBasis.SlideSelectedQueryV2
import LinftySVP.Layered.Impl.ReduceBasis.SlidePrimalRun

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimalV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlidePrimal

def text (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.primal s) t
def writeArea {m d old} {o : Oracle} (s : SlideOracleV2.Interface o) (l : Layout m d old) (B : Mat m d) :=
  SlideNested.startArea l.fp ∪ SlideAskV2.area s l.ask B 18 ∪ (prepArea l.cp ∪ SlidePlacedInstall.area l.child ∪ resumeArea l.fp)

macro "primal_v2_bounds" l:ident : tactic => `(tactic|
  (try simp only [writeArea,SlideNested.startArea,SlideAskV2.area,SlideAsk.prepArea,SlideAskV2.oracleArea,SlideAsk.returnArea,
   Layout.ask,SlidePlacedInstall.area,SlidePlacedInstall.workArea,Layout.child,SlidePlacedInstall.Layout.base,
   SlidePlacedInstall.Layout.work,prepArea,resumeArea,SlideDescriptors.bank,SlideDurable.words,Finset.mem_union,
   Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   primal_layout $l))
macro "primal_v2_safe" l:ident : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
   all_goals primal_v2_bounds $l))

private theorem askKernel {m d old} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (l : Layout m d old) (ad : SlideOracleV2.Admissible B) :
    let q := C5.query o B
    Paid (seqs [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18]) (writeArea s l B) (entry l B)
      (fun v => SlideMemory.Known (afterAsk o B l) v ∧ SlideDurable.Packed v (old++[SlideHistory.record o B]) l.desc l.data)
      (26+(q.work+SlideOracleV2.extra B+SlideAsk.overhead B (o B).out)+0) := by
  intro q
  let body := SlideAsk.inputs l.ask B SlideShort.low 0 1 2 0 0 old.length
  let saved := field l.fp 17 0 :: SlidePrimal.fixed l B
  let mid (u : Memory) := SlideMemory.Known (body++saved) u ∧ SlideDurable.Packed u old l.desc l.data
  have init : Paid SlideCalls.enterNested (writeArea s l B) (entry l B) mid 26 := by
    apply SlideInstall.keepPaid (SlideNested.enter l.fp (by primal_layout l))
      (Finset.subset_union_left.trans Finset.subset_union_left) (fun _ h => ⟨h.1.1,trivial⟩)
    intro u v h fr out
    let src := [reg 3 l.fp,field l.fp 14 l.rp,field l.fp 15 l.zp,field l.fp 16 old.length]++SlidePrimal.fixed l B
    have words := Journal.record (j := Journal.entry src) (fun _ hit => known_of_mem h.1 hit) fr out
    refine ⟨Journal.read words ?_,SlideDurable.keep fr (by intro j hi; primal_v2_bounds l) h.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals primal_v2_bounds l
  have arr := SlideAskV2.paidAppend o s l.ask B ad SlideShort.low 0 1 2 18 0 0 l.desc l.data old l.prior
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have go : Paid (SlideAskV2.ask s 0 1 2 18) (writeArea s l B) mid
      (fun v => SlideMemory.Known (afterAsk o B l) v ∧ SlideDurable.Packed v (old++[SlideHistory.record o B]) l.desc l.data)
      (q.work+SlideOracleV2.extra B+SlideAsk.overhead B (o B).out) := by
    apply SlideInstall.keepPaid arr (Finset.subset_union_right.trans Finset.subset_union_left)
      (fun u h => ⟨((known_append _ _ u).mp h.1).1,h.2⟩)
    intro u v h fr out
    refine ⟨(known_append _ _ _).mpr ⟨out.1,transport ?_ fr ((known_append _ _ _).mp h.1).2⟩,out.2.2.2.2.1⟩
    simp only [saved,SlidePrimal.fixed,safe_cons,safe_nil,and_true]
    primal_v2_safe l
  exact init.seq (go.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl)) |>.widen (fun _ h => h) (fun _ h => h) (by omega)


private theorem install {m d old} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (l : Layout m d old) :
    Paid (SlideCalls.invoke SlideProgram.install request) (writeArea s l B)
      (fun u => SlideMemory.Known (afterAsk o B l) u ∧ SlideDurable.Packed u (old++[SlideHistory.record o B]) l.desc l.data)
      (SlidePrimal.result o B l) (79+installationFee o B l+63) := by
  let z := (o B).out
  let a := childArgs o B
  let r := C5.install B z
  let q := C5.query o B
  let hist := old++[SlideHistory.record o B]
  let rp := l.rp+5
  let dp := l.zp+d+2*(m*d)
  let cnt := old.length+1
  let y : Report := ⟨r.localOps,r.peak,rp,dp,cnt,0⟩
  let D := SlidePlacedInstall.area l.child
  let P (u : Memory) := SlideMemory.Known [basis l.bp B,coeff l.zp z,field l.fp 17 0] u ∧ SlideDurable.Packed u hist l.desc l.data
  let Q (u : Memory) := SlideMemory.Known [change l.dst r.out,field l.fp 17 0] u ∧ SlideDurable.Packed u hist l.desc l.data
  have dw : SlidePort.wordsUsed hist=SlidePort.wordsUsed old+d+2*(m*d) := by
    rw [SlideDurable.used_append]; simp [SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc,Nat.add_assoc]
  have len : hist.length=old.length+1 := by simp [hist]
  have hold {u v : Memory} (fr : SameOutside (prepArea l.cp) u v) (h : P u) : P v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; primal_v2_safe l
    · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,dw] at hi; primal_v2_bounds l
  have safe : Safe D (savedCaller l.fp l.cp q.localOps q.peak SlideShort.low) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    dsimp only [D]; primal_v2_safe l
  have keepQ {u v : Memory} (fr : SameOutside (resumeArea l.fp) u v) (h : Q u) : Q v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; primal_v2_safe l
    · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,dw] at hi; primal_v2_bounds l
  let src := [reg 3 l.cp,field l.cp 11 (l.cp+96),field l.cp 0 m,field l.cp 1 d,field l.cp 2 l.bp,
    field l.cp 4 l.zp,field l.cp 10 l.dst,field l.cp 14 rp,field l.cp 15 dp,field l.cp 16 cnt]
  have callee : Paid SlideProgram.install D (fun u => SlideMemory.Known (passed l.cp (wires l)) u ∧ P u)
      (fun v => SlideMemory.Known (childExit l.cp y) v ∧ Q v) (installationFee o B l) := by
    have kernel := SlidePlacedInstall.run l.child a rp dp cnt
    apply SlideInstall.keepPaid ((SlideBudget.paid_iff kernel _).mpr le_rfl) (fun _ h => h)
    · intro u h
      have hs : SlideMemory.Known (src++[basis l.bp B,coeff l.zp z,field l.fp 17 0]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1⟩
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem hs hit)
      change Journal.Reads _ [reg 3 l.cp,field l.cp 0 m,field l.cp 1 d,field l.cp 2 l.bp,field l.cp 4 l.zp,
        field l.cp 10 l.dst,field l.cp 11 (l.cp+96),field l.cp 14 rp,field l.cp 15 dp,field l.cp 16 cnt,basis l.bp B,coeff l.zp z]
      slide_read_sources
    · intro u v h fr out
      let J := Journal.entry [basis l.bp B,coeff l.zp z,field l.fp 17 0]
      have written := Journal.record (j := J) (fun _ hit => known_of_mem h.2.1 hit) fr out
      refine ⟨Journal.read written (by slide_read_sources),Journal.read written ?_,SlideDurable.keep fr ?_ h.2.2⟩
      · slide_read_sources; all_goals apply (park_scalar ..).mpr <;> primal_v2_bounds l
      · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,dw] at hi; primal_v2_bounds l
  have go := transaction _ request (wires l) false l.fp l.cp q.localOps q.peak SlideShort.low y D _ P Q
    (by primal_layout l) le_rfl rfl (by
      intro u hu; simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by change ([0,1,2,4,10,14,15,16] : List ℕ).Nodup; decide) hold safe keepQ callee
  apply SlideInstall.keepPaid go Finset.subset_union_right
  · intro u h
    have initial : SlideMemory.Known ([reg 3 l.fp,field l.fp 11 l.cp]++SlideShort.low.regs++
        [field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 18 l.zp,field l.fp 10 l.dst,
          field l.fp 14 rp,field l.fp 15 dp,field l.fp 16 cnt,field l.fp 12 q.localOps,field l.fp 13 q.peak]) u := by
      have src := h.1
      simp only [afterAsk,SlideAsk.returned,Nat.zero_add,Nat.zero_max] at src
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem src hit)
      slide_read_sources
    refine ⟨initial,?_,h.2⟩
    apply Journal.read (j := Journal.entry (afterAsk o B l)) (fun _ hit => known_of_mem h.1 hit)
    slide_read_sources
  · intro u v h fr out
    have data := (known_append _ _ v).mpr ⟨out.1,out.2.1⟩
    have words : SlideMemory.Known [reg 3 l.fp,field l.fp 12 (q.localOps+r.localOps),field l.fp 13 (max q.peak r.peak),
        field l.fp 14 rp,field l.fp 15 dp,field l.fp 16 cnt,field l.fp 17 0,change l.dst r.out] v := by
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem data hit)
      slide_read_sources
    have model : C5.primal o B=⟨r.out,q.localOps+r.localOps,[SlideHistory.record o B],max q.peak r.peak⟩ := by
      simp only [C5.primal,Bind.bind,C5.query,SlideHistory.install_calls,r,q,z,List.append_nil,SlideHistory.record]
    unfold SlidePrimal.result
    rw [model]
    exact ⟨words,out.2.2⟩

/-- Primal on its actual nested frame, from a possibly nonempty published log.
The queried answer is read in place by the nested install. -/
theorem run {m d old} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (l : Layout m d old) (ad : SlideOracleV2.Admissible B) :
    Paid (text s.code) (writeArea s l B) (entry l B) (SlidePrimal.result o B l) (fee o B l+SlideOracleV2.extra B) := by
  have tail := (install o s B l).seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl)
  have whole := SlideLink.paid [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18] _ (askKernel o s B l ad) tail
  exact whole.widen (fun _ h => h) (fun _ h => h) (by
    change (26+((C5.query o B).work+SlideOracleV2.extra B+SlideAsk.overhead B (o B).out)+0)+((79+installationFee o B l+63)+0) ≤
      26+((C5.query o B).work+SlideAsk.overhead B (o B).out)+(79+installationFee o B l+63)+SlideOracleV2.extra B
    omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePrimalV2
