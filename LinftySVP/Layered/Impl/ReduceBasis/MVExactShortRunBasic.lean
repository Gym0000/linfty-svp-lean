import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBounds
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSpecKernel
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAsk

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideAsk ShortPage
open ArrayAudit (facts)
open private SlideAskV2.payOracle SlideAskV2.queryArea_sub from LinftySVP.Layered.Impl.ReduceBasis.SlideAskV2
open private SlideQueryV2.afterProvider from LinftySVP.Layered.Impl.ReduceBasis.SlideQueryV2

def BasicIn (w : Window) {m d} (p : ℕ) (B : Mat m d) : Prop :=
  ∀ u, Represents (facts (Rank.seed p B)) u → ∃ v j, Steps w Mapped.basicCode u v j

/-- The two pieces on either side of the prepared kernel are required only
for safety in the assigned window. Their functional joins already exist. -/
structure BasicShell (w : Window) {m d} (p : ℕ) (B : Mat m d) : Prop where
  front : ∀ u, Represents (facts (Rank.seed p B)) u → ∃ v j, Steps w Mapped.basicFront u v j
  finish : let fp := Mapped.frame p m d
    let up := LLL.uBase (BasicPreparation.scratch p m d) m d
    ∀ u, UniformMappedTail.Input B (lll B) fp up 0 0 (preparedPointerLimit fp (applyChange B (lll B).out)) u →
      ∃ v j, Steps w UniformMappedTail.code u v j

/-- Fit at the mapped frame inside the inner basic query. The bound on
R.words concerns its LLL-transformed matrix, not its incoming query. -/
theorem basicIn_of_endpoint {R : UniformPreparedResources} (rb : UniformPreparedSpec.Endpoint R)
    {m d rows rank} (D : Mat m d) (B : Mat rows rank) (child p : ℕ) (hp : 257<p)
    (w : Window) (fit : (shortBudget child D).fits w)
    (space : p+64*2^rank*(rows+rank+2)^2 ≤ (shortBudget child D).top)
    (words : R.words (applyChange B (lll B).out) ≤ shortWords m d (width D))
    (shell : BasicShell w p B) : BasicIn w p B := by
  let fp := Mapped.frame p rows rank
  have sep := Mapped.basicRoom p rows rank hp
  have prep := rb B (lll B) fp (LLL.uBase (BasicPreparation.scratch p rows rank) rows rank) 0 0 sep.uHigh sep.changeEnd
  have top : preparedTop fp rows rank ≤ (shortBudget child D).top :=
    (SlideOracleV2.basic_heap_bound p rows rank).trans space
  have wide := Nat.add_le_add_right (Nat.add_le_add words (Nat.size_le_size top)) 2
  have fits : (R.atFrame B (lll B) fp).fits w :=
    ⟨prep.top_le.trans (top.trans fit.1),prep.width_le.trans (wide.trans fit.2)⟩
  intro u hu
  obtain ⟨v,i,front⟩ := shell.front u hu
  obtain ⟨b,semantic⟩ := Mapped.basic_front_paid B p hp
  obtain ⟨v',_,old,_,_,pre⟩ := semantic b.window b.fits_window u hu
  obtain rfl : v=v' := uniqueMemory front old
  obtain ⟨z,j,core,_,_,result⟩ := prep.run w fits v pre
  obtain ⟨y,k,back⟩ := shell.finish z result
  exact ⟨y,i+(j+k),Grid.Link.steps SlideOracleV2.basic_regroup (front.seq (core.seq back))⟩

theorem basicQueryIn (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (rp dst p : ℕ) (room : SlideQuery.Room rp dst p d)
    (w : Window) (call : BasicIn w p B) (endAt : (Mapped.basicArea p m d).hi ≤ w.hi)
    (top : p+2*(m*d)<w.hi) (mb : m<w.hi) (db : d<w.hi) (qw : (query (@basicMV) B).work.size ≤ (w.env 0).width)
    (words : ∀ i j, Rational.Width (B i j) (w.env 0).width)
    (vec : ∀ i, bits ((basicMV B).out i) ≤ (w.env 0).width) :
    let s := SlideOracleV2.basicProvider basic
    Top.PRule w (SlideQueryV2.code s) (SlideQueryV2.area s rp dst p B)
      (callRegs rp dst p m d++(rankRegs p m d++[SlideMemory.basis p B])) (rawResult (@basicMV) B rp dst p)
      ((query (@basicMV) B).work+SlideOracleV2.extra B+SlideQuery.overhead B (basicMV B).out) := by
  intro s
  apply recoverPaid (SlideAskV2.payOracle (@basicMV) s B ad rp dst p room)
  intro u hu
  obtain ⟨params,base⟩ := (known_append _ _ _).mp hu
  simp only [callRegs,known_cons,known_nil,and_true,reg,scalar_holds] at params
  have par : SlideQuery.Params u rp dst p m d := ⟨params.1,params.2.1,params.2.2.1,params.2.2.2.1,params.2.2.2.2⟩
  have seed := ranked B p base
  have hp : 257<p := by have := room.above; have := room.desc; have := room.output; omega
  obtain ⟨v,i,st⟩ := call u seed
  obtain ⟨v₀,ref,_,borrow,_⟩ := Mapped.basic_return p hp B u seed
  rw [←ref.memory st] at borrow
  obtain ⟨b,ref'⟩ := SlideQueryV2.afterProvider (@basicMV) s B ad rp dst p room
  obtain ⟨v',_,other,_,_,⟨src,returned⟩⟩ := ref' b.window b.fits_window u ⟨par,seed⟩
  obtain rfl : v=v' := uniqueMemory st other
  have stop : src.val.val=0 ∨ src.val.val+d ≤ w.hi := by
    have ptr := returned.2.2.1
    rcases borrow with h|⟨q,h,_,_,endq⟩
    · left; change v 146=0 at h; change v 146=(src.val.val : ℤ) at ptr; omega
    · right; change v 146=(q:ℤ) at h; change v 146=(src.val.val:ℤ) at ptr
      omega
  let z := (basicMV B).out
  let n := width B+zwidth z
  let fee := arithmeticFee n
  have eq : (query (@basicMV) B).work=fee+(basicMV B).work := by simp [query,Run.work,fee,n,z]
  have small : n≤fee := Top.FillPeak.arithmeticGood n ()
  have sizes {x : ℕ} (h : x≤(query (@basicMV) B).work) := (Nat.size_le_size h).trans qw
  have wo := sizes (show (basicMV B).work ≤ _ by omega)
  obtain ⟨z',j,last,_,_,_⟩ := Top.fillQueryWrapperP w B z rp dst p src.val.val (basicMV B).work (basicMV B).peak
    room top.le (by omega) mb db src.property stop
    (sizes (by dsimp [n] at small; omega)) (sizes (by dsimp [n] at small; omega))
    (sizes (show n≤_ by omega)) (sizes (show fee≤_ by omega)) wo ((Nat.size_le_size (Top.FillPeak.basicGood B)).trans wo)
    (fun i j => ⟨(words i j).num,(words i j).den⟩) vec v returned
  exact ⟨z',i+j,st.seq last⟩

theorem basicAskIn (basic : SlideOracleV2.BasicResources) {m d} (w : Window)
    (l : SlideAsk.Layout m d) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (call : BasicIn w l.work B) (endAt : (Mapped.basicArea l.work m d).hi ≤ w.hi) (x : Low)
    (ms ds bs os old pk cnt : ℕ) (hm : ms<12) (hd : ds<12) (hb : bs<40) (ol : 17≤os) (oh : os<40)
    (mb : m<w.hi) (db : 2*d<w.hi) (top : l.work+2*(m*d)<w.hi) (cm : cnt+1<w.hi)
    (low : LowFits w x) (qw : (query (@basicMV) B).work.size ≤ (w.env 0).width)
    (bill : (old+(query (@basicMV) B).localOps).size ≤ (w.env 0).width)
    (peak : (max pk (query (@basicMV) B).peak).size ≤ (w.env 0).width)
    (bw : width B ≤ (w.env 0).width) (zw : zwidth (basicMV B).out ≤ (w.env 0).width) :
    let s := SlideOracleV2.basicProvider basic
    ∃ fee, Top.PRule w (SlideAskV2.ask s ms ds bs os) (SlideAskV2.area s l B os)
      (inputs l B x ms ds bs old pk cnt)
      (returned B (basicMV B).out x l.fp l.rp l.dst (basicMV B).work old pk
        (query (@basicMV) B).localOps (query (@basicMV) B).peak cnt os) fee := by
  intro s
  have hf := l.high
  have fe := l.frameEnd
  have rh := l.header.high
  have rs : l.rp+5 ≤ l.fp ∨ l.fp+96 ≤ l.rp := l.header.separated
  have zs : l.dst+(d+2*(m*d)) ≤ l.fp ∨ l.fp+96 ≤ l.dst := l.payload.separated
  have endData := l.payload.ending
  have order := l.order
  have room : SlideQuery.Room l.rp l.dst l.work d := ⟨rh,order,by omega⟩
  obtain ⟨_,first⟩ := prepareAskP w l B x ms ds bs old pk cnt hm hd hb mb db top low (C5.Widths.plane_of_width B bw)
  have middle := basicQueryIn basic B ad l.rp l.dst l.work room w call endAt top mb (by omega) qw
    (C5.Widths.entry_of_width B bw) (fun i => (C5.Widths.coeff_word _ i).trans zw)
  have queryPart := middle.weaken (fun _ h => h) (fun _ _ _ _ h => h) (SlideAskV2.queryArea_sub s l B) le_rfl
  obtain ⟨_,last⟩ := commitAskP w B (basicMV B).out x l.fp l.rp l.dst l.work (basicMV B).work old pk
    (query (@basicMV) B).localOps (query (@basicMV) B).peak cnt ms ds os l.header.toApart l.payload.toApart
    hf order hm hd ol oh (by omega) (by omega) cm mb (by omega) low bill peak
  eapply Exists.intro
  apply Top.beginP
  apply Top.advanceListP (ts := prepareTexts ms ds bs) first
  · slide_read_sources
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply Top.advanceP queryPart
  · slide_read_sources
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply last.weaken _ (fun _ _ _ _ h => h) Finset.subset_union_right le_rfl
  intro v state
  apply Journal.read state
  slide_read_sources
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
  all_goals (simp only [SlideAskV2.oracleArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_Ico] at *; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
