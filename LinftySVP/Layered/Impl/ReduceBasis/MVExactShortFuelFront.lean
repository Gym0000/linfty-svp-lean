import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueSave
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBasic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory Mapped
open ArrayAudit (facts)
open private Mapped.basic_init from LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn

/-- Execution required of the LLL rule at the copied plane of a basic query. -/
def ShortLLLIn (w : Window) {m d} (p : ℕ) (B : Mat m d) : Prop :=
  InstallWindow.Safety w LLL.arrayCode (Known [reg 160 m, reg 161 d, reg 164 p, SlideMemory.basis p B])

private theorem basicOpsIn (w : Window) (u : Memory) (d cache ops : ℕ) (hc : 257 < w.hi)
    (room : cache+8*d<w.hi) (width : addressBits ops ≤ (w.env 0).width)
    (rank : u 161=(d:ℤ)) (ptr : u 183=(cache:ℤ)) (count : u 216=(ops:ℤ)) :
    Steps w (block basicOps) u (evalBlock basicOps u) basicOps.length := by
  apply Steps.block
  simp [basicOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
    Op.eval,Finsupp.update_apply,rank,ptr,count]
  window_close

theorem shortBasicFront {m d} (B : Mat m d) (p : ℕ) (high : 257<p) (w : Window)
    (packet : preparedBase (frame p m d) d+2*(m*d)<w.hi)
    (dims : m+2*d<w.hi) (wb : width B ≤ (w.env 0).width)
    (wc : width (applyChange B (lll B).out) ≤ (w.env 0).width)
    (work : (lll B).work.size ≤ (w.env 0).width)
    (kernel : ShortLLLIn w (BasicPreparation.scratch p m d) B) :
    WindowRun w basicFront (Represents (facts (Rank.seed p B)))
      (PreparedInput B (lll B) (frame p m d) (LLL.uBase (BasicPreparation.scratch p m d) m d) 0 0) := by
  let q := BasicPreparation.scratch p m d
  let fp := frame p m d
  have room := basicRoom p m d high
  have hq : 257<q := room.cHigh
  have below : q+2*(m*d)≤fp := room.basisEnd
  have pq : p≤q := Nat.le_add_right ..
  change fp+2+3*d+2*(m*d)<w.hi at packet
  have cache : LLL.cacheBase q m d+8*d=fp := rfl
  have pass (M : Mat m d) (widths : width M≤(w.env 0).width) :
      ∀ i, bits (SlideWire.word M i) ≤ (w.env 0).width := by
    apply Kern.wordBits'
    intro i j
    exact ⟨(C5.Widths.entry_of_width M widths i j).num,(C5.Widths.entry_of_width M widths i j).den⟩
  have op := (Nat.size_le_size (show (lll B).localOps ≤ (lll B).work from Nat.le_add_right ..)).trans work
  have pk := (Nat.size_le_size (Top.FillPeak.lllGood B)).trans work
  intro u seed
  obtain ⟨v,i,copy,mat⟩ := glueBasisCopy B p q high hq (Or.inr le_rfl) w (by omega)
    (by omega) dims (pass B wb) u (BasicPreparation.seed p high B seed)
  obtain ⟨z,j,lllPath,result⟩ := gluePost (BasicPreparation.raw q hq B)
    (fun a h => kernel a ⟨(scalar_holds ..).mpr h.rows,(scalar_holds ..).mpr h.rank,
      (scalar_holds ..).mpr h.src,(basis_holds ..).mpr h.words,trivial⟩) v mat
  have init := basicOpsIn w z d (LLL.cacheBase q m d) (lll B).localOps (by omega)
    (by omega) op result.dim result.cache result.cash.1
  obtain ⟨y,t,rest,out⟩ := glueSaveAt B (lll B) room packet dims
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans wb) op pk work (pass _ wc) _ (Mapped.basic_init p high B result).2.2
  exact ⟨y,_,(copy.seq lllPath).seq (init.seq rest),out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
