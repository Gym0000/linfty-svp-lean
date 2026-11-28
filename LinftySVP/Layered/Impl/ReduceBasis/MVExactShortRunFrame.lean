import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBank
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageActions

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel SlideSteps
open SlideFrame (At Action Bin)
open ConditionBank (FixedAccess)
open private SlideFrame.calculated from LinftySVP.Layered.Impl.ReduceBasis.SlideFrameArith

structure FrameRoom (w : Window) (E : Finset ℕ) (fp : ℕ) : Prop where
  high : 257 < fp
  room : fp+96 ≤ w.hi
  bank : Face.bankArea ⊆ E
  fields : Finset.Ico fp (fp+96) ⊆ E

private theorem FrameRoom.space {w E fp} (a : FrameRoom w E fp) : ctl < w.hi := by
  have := a.high; have := a.room; change 256 < _; omega

private theorem bitsNat {w : Window} {n : ℕ} (h : n ≤ w.hi) : bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp only [Window.env,Nat.max_zero]; omega)

private theorem FrameRoom.fieldFacts {w E fp i} (a : FrameRoom w E fp) (field : i<96) :
    257<fp+i ∧ fp+i<w.hi ∧ ((fp:ℤ)+i).toNat=fp+i ∧ ConditionBank.number (fp+i)=fp+i ∧
      bits ((fp:ℤ)+i) ≤ (w.env 0).width ∧ 155∈E := by
  have hi := a.high
  have cap := a.room
  exact ⟨by omega,by omega,by omega,ConditionBank.high (by omega),
    by rw [←Nat.cast_add]; exact bitsNat (by omega),a.bank (by decide)⟩

private theorem get {w E fp i} (a : FrameRoom w E fp) (r : R)
    (lo : 140 ≤ r.val) (field : i < 96) (z : ℤ) (wide : bits z ≤ (w.env 0).width) :
    Phase w E (SlideWorkspace.get i r) (fun u => u 3=(fp:ℤ) ∧ u (fp+i)=z) := by
  apply blockPhase a.space
  intro u hu
  obtain ⟨hi,cap,loc,far,wf,tmp⟩ := a.fieldFacts field
  have dest : r.val ∈ E := a.bank (Finset.mem_Ico.mpr ⟨by omega,by have := r.isLt; omega⟩)
  have same : ConditionBank.number r.val=r.val := ConditionBank.high (by omega)
  simp [SlideWorkspace.getOps,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    memoryAddresses,operands,Finsupp.update_apply,touches,FixedAccess,Op.writeAddress,
    hu.1,hu.2,loc,show fp+i≠155 by omega,show ConditionBank.number 155=155 from rfl,
    same,far,dest,tmp,wf,wide]
  all_goals repeat' apply And.intro
  all_goals first | apply bitsNat <;> omega | omega

private theorem put {w E fp i} (a : FrameRoom w E fp) (field : i < 96) (z : ℤ)
    (wide : bits z ≤ (w.env 0).width) :
    Phase w E (SlideWorkspace.put i 152) (fun u => u 3=(fp:ℤ) ∧ u 152=z) := by
  apply blockPhase a.space
  intro u hu
  obtain ⟨hi,cap,loc,far,wf,tmp⟩ := a.fieldFacts field
  have dest : fp+i ∈ E := a.fields (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  simp [SlideWorkspace.putOps,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    memoryAddresses,operands,Finsupp.update_apply,touches,FixedAccess,Op.writeAddress,
    hu.1,hu.2,loc,show ConditionBank.number 155=155 from rfl,far,dest,tmp,wf,wide]
  all_goals repeat' apply And.intro
  all_goals first | apply bitsNat <;> omega | omega

private theorem literal {w E fp} (a : FrameRoom w E fp) (P) (n : ℕ) (within : n ≤ w.hi) :
    Phase w E (op (.const 152 (n:ℤ))) P := by
  apply atomPhase a.space _ (by simp [Named.Op.lower])
  intro u _
  have hi := a.high
  have cap := a.room
  exact ⟨by simpa [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands] using
    And.intro (show 152<w.hi by omega) (bitsNat within),trivial,a.bank (show 152 ∈ Face.bankArea by decide)⟩

private theorem calculate {w E fp} (a : FrameRoom w E fp) (k : Bin) (ns : k ≠ .sub)
    (x y : ℕ) (hx : x ≤ w.hi) (hy : y ≤ w.hi) (hz : k.natValue x y ≤ w.hi) (h : Store) :
    Phase w E k.code (fun u => At fp h u ∧ u 152=(x:ℤ) ∧ u 153=(y:ℤ)) := by
  have hi := a.high
  have cap := a.room
  have dst : 152 ∈ E := a.bank (by decide)
  have wx : addressBits x ≤ (w.env 0).width := bitsNat hx
  have wy : addressBits y ≤ (w.env 0).width := bitsNat hy
  cases k with
  | sub => contradiction
  | twiceMul =>
    change 2*(x*y) ≤ w.hi at hz
    have wp : bits ((x:ℤ)*y) ≤ (w.env 0).width := by rw [←Nat.cast_mul]; exact bitsNat (by omega)
    apply blockPhase a.space
    rintro u ⟨_,ux,uy⟩
    simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,touches,FixedAccess,Op.writeAddress,ux,uy,wx,wy,wp,
      show ConditionBank.number 152=152 from rfl,dst] <;> omega
  | add | mul =>
    apply atomPhase a.space _ (by simp [Named.Op.lower])
    rintro u ⟨_,ux,uy⟩
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,FixedAccess,
      Op.writeAddress,ux,uy,wx,wy,show ConditionBank.number 152=152 from rfl,dst] <;> omega

private theorem set {w E fp h} (a : FrameRoom w E fp) (i n : ℕ) (field : i<96) (val : n≤w.hi) :
    Phase w E (SlideWorkspace.set i n) (At fp h) := by
  have old := SlideSwitch.literal ({152} : Finset ℕ) 152 (n:ℤ) (by decide) (At fp h)
  have sub : ({152} : Finset ℕ) ⊆ SlideFrame.regs := by decide
  have keep : Fragment (op (.const 152 (n:ℤ))) SlideFrame.regs (At fp h)
      (fun u => At fp h u ∧ u 152=(n:ℤ)) :=
    SlideCount.retain old sub (fun _ _ hu fr v => ⟨hu.keep (fr.mono sub),v⟩)
  exact (literal a _ n val).seq keep ((put a field _ (bitsNat val)).weaken (fun _ h => ⟨h.1.pointer,h.2⟩))

private theorem copy {w E fp h} (a : FrameRoom w E fp) (i j n : ℕ) (di : i<96) (si : j<96)
    (rd : h j=some (n:ℤ)) (val : n≤w.hi) : Phase w E (SlideWorkspace.move i j) (At fp h) := by
  have g := (get a 152 (by decide) si _ (bitsNat val)).weaken
    (P' := At fp h) (fun _ hu => ⟨hu.pointer,hu.values _ _ rd⟩)
  exact g.seq (SlideFrame.get (h := h) 152 (by decide) (by decide) a.high rd)
    ((put a di _ (bitsNat val)).weaken (fun _ hu => ⟨hu.1.pointer,hu.2⟩))

private theorem binary {w E fp h} (a : FrameRoom w E fp) (k : Bin) (ns : k ≠ .sub)
    (dst i j x y : ℕ) (di : dst<96) (ai : i<96) (bi : j<96)
    (ra : h i=some (x:ℤ)) (rb : h j=some (y:ℤ))
    (hx : x≤w.hi) (hy : y≤w.hi) (hz : k.natValue x y≤w.hi) :
    Phase w E (Action.binary k dst i j).text (At fp h) := by
  have g := (get a 152 (by decide) ai _ (bitsNat hx)).weaken
    (P' := At fp h) (fun _ hu => ⟨hu.pointer,hu.values _ _ ra⟩)
  have g' := (get a 153 (by decide) bi _ (bitsNat hy)).weaken
    (P' := fun u => At fp h u ∧ u 152=(x:ℤ)) (fun _ hu => ⟨hu.1.pointer,hu.1.values _ _ rb⟩)
  have old' := SlideFrame.loadKeep (h := h) 153 (by decide) (by decide) a.high rb
    (fun u => u 152=(x:ℤ)) (fun fr rd => (fr 152 (by decide)).trans rd)
  have mid := calculate a k ns x y hx hy hz h
  have calcPost := SlideFrame.calculated (fp := fp) (h := h) k (x:ℤ) (y:ℤ)
  have tail := ((put a di _ (bitsNat hz)).weaken (P' := fun u => At fp h u ∧ u 152=(k.natValue x y:ℕ))
    (fun _ hu => ⟨hu.1.pointer,hu.2⟩)).seq
    (SlideFrame.put (h := h) (i := dst) (z := (k.natValue x y:ℕ)) 152 (by decide) di) (Phase.skip w E _)
  cases k with
  | sub => contradiction
  | add | mul | twiceMul =>
    apply g.seq (SlideFrame.get (h := h) 152 (by decide) (by decide) a.high ra)
    apply g'.seq old'
    apply mid.seq calcPost
    simpa [Bin.value,Bin.natValue,Nat.cast_add,Nat.cast_mul,two_mul] using tail

/-- The straight-line add, multiply and allocation actions used by the short opener. -/
def linear : Action → Prop
  | .binary k _ _ _ => k ≠ .sub
  | .seq a b => linear a ∧ linear b
  | _ => True

theorem frame {w E fp} (a : FrameRoom w E fp) (c : Action) (h : Store)
    (ok : c.ready h) (bounds : ShortPage.ActionBound w.hi c h) (lin : linear c) :
    Phase w E c.text (At fp h) := by
  induction c generalizing h with
  | skip => exact Phase.skip w E (At fp h)
  | literal i n => exact set a i n bounds.1 bounds.2
  | copy i j => exact copy a i j _ bounds.1 bounds.2.1 ok.2 bounds.2.2
  | binary k i j n =>
    exact binary a k lin i j n _ _ bounds.1 bounds.2.1 bounds.2.2.1 ok.2.1 ok.2.2
      bounds.2.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2
  | seq c d ih next =>
    exact (ih h ok.1 bounds.1 lin.1).seq (c.run fp a.high h ok.1) (next _ ok.2 bounds.2 lin.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
