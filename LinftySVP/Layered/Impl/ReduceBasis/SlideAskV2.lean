import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideAskPaid
import LinftySVP.Layered.Impl.ReduceBasis.MVChildText

/-! The original ask macro, specialized on the provider text. Its caller-owned
history is below the work area selected for this particular query basis. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAskV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideAsk
set_option maxRecDepth 6000

def ask {o : Oracle} (s : SlideOracleV2.Interface o) (ms ds bs os : ℕ) : Text :=
  MV.ChildText.ask s.code ms ds bs os

def oracleArea {m d} {o : Oracle} (s : SlideOracleV2.Interface o) (a : Layout m d) (B : Mat m d) :=
  SlideDescriptors.bank ∪ Finset.Ico a.rp (a.rp+5) ∪ Finset.Ico a.dst (a.dst+d) ∪
    Finset.Ico a.work (max (a.work+2*(m*d)) (s.area a.work B).hi)

def area {m d} {o : Oracle} (s : SlideOracleV2.Interface o) (a : Layout m d) (B : Mat m d) (os : ℕ) :=
  prepArea a ∪ oracleArea s a B ∪ returnArea a.fp a.rp os

private theorem queryArea_sub {m d} {o : Oracle} (s : SlideOracleV2.Interface o)
    (a : Layout m d) (B : Mat m d) :
    SlideQueryV2.area s a.rp a.dst a.work B ⊆ oracleArea s a B := by
  have high := a.high
  have last := a.frameEnd
  have heap := s.heap B (show 257 < a.work by omega)
  have regs : SlideQuery.chargeCells ⊆ SlideDescriptors.bank := by decide
  have low := a.header.high
  intro i hi
  simp only [SlideQueryV2.area,Finset.mem_union] at hi
  rcases hi with ((provider|copy)|charge)|record
  · simp only [MVTrace.Area.cells,Finset.mem_union,Finset.mem_Ico] at provider
    simp only [oracleArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_Ico]; omega
  · simp only [SlideQuery.bankCells,MV.words,Finset.mem_Ico] at copy
    simp only [oracleArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_Ico]; omega
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (regs charge)))
  · simp [SlideQuery.recordCells] at record
    simp [oracleArea,SlideDescriptors.bank]; omega

private theorem payOracle {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (rp dst p : ℕ) (r : SlideQuery.Room rp dst p d) :
    PaidRule (SlideQueryV2.code s) (SlideQueryV2.area s rp dst p B)
      (callRegs rp dst p m d++(rankRegs p m d++[SlideMemory.basis p B])) (rawResult o B rp dst p)
      (((C5.query o B).work + SlideOracleV2.extra B) + SlideQuery.overhead B (o B).out) := by
  apply (SlideQueryV2.paid o s B ad rp dst p r).widen _ _ le_rfl
  · intro u pre
    obtain ⟨h,k⟩ := (known_append _ _ _).mp pre
    simp only [callRegs,known_cons,known_nil,and_true,reg,scalar_holds] at h
    exact ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,ranked B p k⟩
  · intro v out
    obtain ⟨_,_,_,⟨row,rank,bp,zp,ops⟩,_,_,bill,data,_⟩ := out
    simp only [rawResult,known_cons,known_nil,and_true,reg,scalar_holds]
    exact ⟨bill.1,bill.2,row,rank,bp,zp,ops,data⟩

theorem paid {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (a : Layout m d) (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (x : Low) (ms ds bs os old pk cnt : ℕ)
    (hm : ms<12) (hd : ds<12) (hb : bs<40) (ol : 17 ≤ os) (oh : os<40) :
    let child := o B
    let q := C5.query o B
    PaidRule (ask s ms ds bs os) (area s a B os) (inputs a B x ms ds bs old pk cnt)
      (returned B child.out x a.fp a.rp a.dst child.work old pk q.localOps q.peak cnt os)
      ((q.work + SlideOracleV2.extra B) + SlideAsk.overhead B child.out) := by
  intro child q
  have hf := a.high
  have fe := a.frameEnd
  have rh := a.header.high
  have dh := a.payload.high
  have rs := a.header.separated
  have ds₀ := a.payload.separated
  have endData := a.payload.ending
  have order := a.order
  change a.rp+5 ≤ a.fp ∨ a.fp+96 ≤ a.rp at rs
  change a.dst+(d+2*(m*d)) ≤ a.fp ∨ a.fp+96 ≤ a.dst at ds₀
  have room : SlideQuery.Room a.rp a.dst a.work d := ⟨rh,order,by omega⟩
  let first := SlideInstall.keepPaid (paidPrepare a B x ms ds bs old pk cnt hm hd hb)
    (show prepArea a ⊆ area s a B os from Finset.subset_union_left.trans Finset.subset_union_left)
    (fun _ h => h) (fun _ _ _ _ h => h)
  let call := SlideInstall.keepPaid (payOracle o s B ad a.rp a.dst a.work room)
    (queryArea_sub s a B) (fun _ h => h) (fun _ _ _ _ h => h)
  rw [show q.work + SlideOracleV2.extra B + SlideAsk.overhead B child.out =
    prepareFee m d + ((q.work + SlideOracleV2.extra B + SlideQuery.overhead B child.out) + 87)
      by unfold SlideAsk.overhead; omega]
  apply SlideLink.paid (prepareTexts ms ds bs) _ first
  apply startPaid
  apply advancePaid call
  · slide_read_sources
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  let back := commit B child.out x a.fp a.rp a.dst a.work child.work old pk q.localOps q.peak cnt ms ds os
    a.header.toApart a.payload.toApart hf order hm hd ol oh
  apply SlideInstall.keepPaid (SlideStraightCost.paid back (commit_price ms ds os))
    Finset.subset_union_right _ (fun _ _ _ _ h => h)
  intro v state
  apply Journal.read state
  slide_read_sources
  all_goals first
    | apply (park_scalar ..).mpr
    | (apply park_plane; intro _ _ _)
  all_goals (simp only [oracleArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_Ico] at *; omega)

theorem priorOutside {m d} {o : Oracle} (s : SlideOracleV2.Interface o) (a : Layout m d) (B : Mat m d)
    (os rp zp : ℕ) (qs : List Query) (prior : Prior a qs rp zp) (osBound : os<40) :
    ∀ i ∈ SlideDurable.words rp zp qs, i ∉ area s a B os := by
  obtain ⟨dc,zc,gap,desc,dat⟩ := prior
  have dh := desc.high
  have zh := dat.high
  have df := desc.separated
  have zf := dat.separated
  have de := desc.ending
  have ze := dat.ending
  change rp+5*qs.length ≤ a.fp ∨ a.fp+96 ≤ rp at df
  change zp+SlidePort.wordsUsed qs ≤ a.fp ∨ a.fp+96 ≤ zp at zf
  intro i hi
  simp only [SlideDurable.words,area,prepArea,oracleArea,returnArea,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢
  omega

/-- Each occurrence appends its original model record. The caller credit
affects only the physical step ceiling, including for duplicate records. -/
theorem paidAppend {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (a : Layout m d) (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (x : Low) (ms ds bs os old pk rp zp : ℕ) (qs : List Query)
    (prior : Prior a qs rp zp) (hm : ms<12) (hd : ds<12) (hb : bs<40) (ol : 17 ≤ os) (oh : os<40) :
    let q := C5.query o B
    let history := qs++[SlideHistory.record o B]
    Paid (ask s ms ds bs os) (area s a B os)
      (fun u => SlideMemory.Known (inputs a B x ms ds bs old pk qs.length) u ∧ SlideDurable.Packed u qs rp zp)
      (fun v => SlideMemory.Known (returned B (o B).out x a.fp a.rp a.dst (o B).work old pk q.localOps q.peak qs.length os) v ∧
        v (a.fp+14)=((rp+5*history.length : ℕ) : ℤ) ∧ v (a.fp+15)=((zp+SlidePort.wordsUsed history : ℕ) : ℤ) ∧
        v (a.fp+16)=(history.length : ℤ) ∧ SlideDurable.Packed v history rp zp ∧
        (List.range history.length).map (fun i => MV.ConditionPort.readQuery v (rp+5*i))=history)
      ((q.work + SlideOracleV2.extra B) + SlideAsk.overhead B (o B).out) := by
  intro q history
  apply SlideInstall.keepPaid (paid o s a B ad x ms ds bs os old pk qs.length hm hd hb ol oh)
    (Finset.Subset.refl _) (fun _ h => h.1)
  intro u v pre frame out
  let entry := SlideHistory.record o B
  have stored := (SlideAsk.record B (o B).out x a.fp a.rp a.dst (o B).work old pk q.localOps q.peak qs.length os out).1
  have atOld : SlideDurable.Stored (rp+5*qs.length) (zp+SlidePort.wordsUsed qs) entry v := by
    rw [prior.descCursor,prior.dataCursor]; exact stored
  have packed := SlideDurable.appendReturned pre.2 frame (priorOutside s a B os rp zp qs prior oh) entry atOld
  have fields := (known_append _ _ _).mp ((known_append _ _ _).mp out).1 |>.1
  have cur := (scalar_holds ..).mp fields.2.2.2.1
  have count := (scalar_holds ..).mp fields.2.2.2.2.2.1
  have bill : SlidePort.wordsUsed [entry]=d+2*m*d := by simp [SlidePort.wordsUsed,entry,SlideHistory.record]
  have n : history.length=qs.length+1 := by simp [history]
  refine ⟨out,?_,?_,n ▸ count,packed,SlideDurable.readAll _ packed⟩
  · rw [n,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,prior.descCursor]; exact cur
  · rw [show SlidePort.wordsUsed history=SlidePort.wordsUsed qs+(d+2*m*d) by rw [SlideDurable.used_append,bill],
      ←Nat.add_assoc,prior.dataCursor]
    convert ((scalar_holds ..).mp fields.2.2.2.2.1) using 1; push_cast; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAskV2
