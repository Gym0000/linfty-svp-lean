import LinftySVP.Layered.Enumeration.Impl.Collect.Normalize
import LinftySVP.Layered.Enumeration.Impl.Collect.Kernel

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open scoped Classical
open private
  Candidate.IntegerPreimage.entryEnd Candidate.IntegerPreimage.workspace_capacity
  Candidate.IntegerPreimage.scratchLayout Candidate.IntegerPreimage.KernelRegs
  Candidate.IntegerPreimage.KernelRegs.mk
  Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.normalAddr
  Candidate.IntegerPreimage.adjAddr Candidate.IntegerPreimage.productAddr
  from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

theorem coordinatePayload_length (a : Input) (x : Vec a.n) :
    (coordinatePayload a x).length = 1+2*(a.n*a.n)+2*a.n := by
  simp [coordinatePayload,basisLength,vectorLength]

theorem coordinateInput_path {p : Prices} {a : Input} {w : Window} {v : Vec a.n} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (data : PacketData w (coordinatePayload a v) m) :
    Path (p.window a) (Finset.range 258) (block coordinateInput) m 9
      (fun u => PacketData w (coordinatePayload a v) u ∧ CoordinateRegs a w u) := by
  have room := data.room; rw [coordinatePayload_length] at room
  have above := w.above; have high : w.hi ≤ (p.window a).hi := globalHi p a hi
  have base := data.base
  have dim : m (w.ptr+1) = a.n := by simpa [coordinatePayload,wordsB] using data.word 0 (by simp [coordinatePayload_length])
  have npos := a.valid.1
  have safe : safeBlock (p.window a) coordinateInput m := by
    collect_eval [coordinateInput,base,dim,(by omega),(by omega),(by omega),(by omega),(by omega)]
  have wr : writesIn (Finset.range 258) coordinateInput m := by collect_eval [coordinateInput]
  let u := evalBlock coordinateInput m; have frame := evalBlock_frame wr
  have bankKeep (i : ℕ) (ok : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 257) : u i = m i := by
    rcases ok with rfl | rfl | rfl | rfl <;> collect_eval [coordinateInput,u]
  refine ⟨u,9,Steps.block _ safe,le_rfl,frame,
    ⟨(bankKeep 0 (by decide)).trans base,(bankKeep 1 (by decide)).trans data.brkReg,
      (bankKeep 2 (by decide)).trans data.top,(bankKeep 257 (by decide)).trans data.brk,data.room,
      (frame _ (by simp; omega)).trans data.head,fun i h => (frame _ (by simp; omega)).trans (data.word i h)⟩,?_⟩
  constructor <;> collect_eval [coordinateInput,u,base,dim,(by omega),(by omega),(by omega),(by omega),(by omega)]

structure CoordinateWorkspace (a : Input) (w : Window) (b : ℕ) (m : Memory) : Prop where
  kernel : Candidate.IntegerPreimage.KernelRegs a.n b m
  den : m 49 = 1
  raw : m 51 = (w.ptr+2 : ℕ)

theorem coordinateLayout_path {p : Prices} {a : Input} {w : Window} {v : Vec a.n} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (data : PacketData w (coordinatePayload a v) m)
    (regs : CoordinateRegs a w m) (fit : sized w a 2 (coordinatePayload a v)) :
    let b := Candidate.IntegerPreimage.entryEnd w (coordinatePayload a v)
    Path (p.window a) ({42,43,44,45,46,47,48,49,50,51}:Finset ℕ)
      (block coordinateLayout) m 13 (CoordinateWorkspace a w b) := by
  let b := Candidate.IntegerPreimage.entryEnd w (coordinatePayload a v); let n := a.n
  have cap : b+4*(n*n)+2*n ≤ w.hi := Candidate.IntegerPreimage.workspace_capacity a fit
  have len := data.head; have base := data.base; have above := w.above; have room := data.room
  have high : w.hi ≤ (p.window a).hi := globalHi p a hi
  have bend : b = w.ptr+(coordinatePayload a v).length+1 := rfl
  have packetLen : (coordinatePayload a v).length = 1+2*(n*n)+2*n := coordinatePayload_length a v
  have dim : m 7 = n := regs.dim; have hn : 0 < n := a.valid.1
  have one := regs.one; have zero := regs.zero; have two := regs.two
  have lenWord : addressBits (coordinatePayload a v).length ≤ ((p.window a).env 0).width :=
    addressWord (p.window a) (show (coordinatePayload a v).length ≤ (p.window a).hi by omega)
  apply Path.block (paid := by decide)
  · collect_eval [coordinateLayout,Candidate.IntegerPreimage.scratchLayout,base,len,dim,one,two,lenWord]
  · collect_eval [coordinateLayout,Candidate.IntegerPreimage.scratchLayout]
  · refine ⟨Candidate.IntegerPreimage.KernelRegs.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
    all_goals
      collect_eval [coordinateLayout,Candidate.IntegerPreimage.scratchLayout,base,len,dim,one,zero,two,
        Candidate.IntegerPreimage.gramAddr,Candidate.IntegerPreimage.normalAddr,
        Candidate.IntegerPreimage.adjAddr,Candidate.IntegerPreimage.productAddr,bend]
    all_goals simp only [Candidate.IntegerPreimage.entryEnd,n] <;> push_cast <;> ring

end LinftySVP.Layered.Enumeration.Impl.Collect
