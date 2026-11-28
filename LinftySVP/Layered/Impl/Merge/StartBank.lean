import LinftySVP.Layered.Impl.Merge.Spill
import LinftySVP.Layered.Impl.Merge.Sequence
import LinftySVP.Layered.Impl.Merge.InputSize
import LinftySVP.Layered.Impl.Merge.Empty

/-! Initialize dirty bank registers before any C8 scalar loops. The entire
represented packet, the original break and all caller heap cells survive. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.StartBank
open Algorithm Structured Kit Model
open Machine (Reg)
open private Spill.regRange from LinftySVP.Layered.Impl.Merge.Spill

def writes : Finset ℕ := Finset.Icc 4 256

theorem packet {w xs m u} (s : PacketData w xs m) (keep : SameOutside writes m u) : PacketData w xs u := by
  have high := w.above
  exact ⟨(keep 0 (by decide)).trans s.base,(keep 1 (by decide)).trans s.brkReg,(keep 2 (by decide)).trans s.top,
    (keep 257 (by decide)).trans s.brk,s.room,(keep w.ptr (by simp [writes]; omega)).trans s.head,
    fun i hi => (keep _ (by simp [writes]; omega)).trans (s.word i hi)⟩

def reset (rs : List Reg) : Ops := rs.map (fun r => .const r 0)
private theorem reset_block {w : Window} (rs : List Reg) (m : Memory) (room : 256 < w.hi) :
    let d := (rs.map Fin.val).toFinset
    safeBlock w (reset rs) m ∧ writesIn d (reset rs) m ∧
      ∀ r ∈ rs, evalBlock (reset rs) m r.val = 0 := by
  induction rs generalizing m with
  | nil => exact ⟨trivial,trivial,by simp⟩
  | cons i rs ih =>
    let u := m.update i.val 0
    obtain ⟨safe,wr,answer⟩ := ih u
    have lift {d e : Finset ℕ} {m ops} (h : writesIn d ops m) (incl : d ⊆ e) : writesIn e ops m := by
      induction ops generalizing m with | nil => trivial | cons o os ih => exact ⟨incl h.1,ih h.2⟩
    have roomI := i.isLt.trans room
    simp only [reset,List.map_cons,safeBlock,writesIn,evalBlock] at *
    refine ⟨⟨by simp [Named.Op.lower],?_,?_⟩,⟨?_,?_⟩,?_⟩
    · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,roomI,show bits (0:ℤ)=0 from rfl]
    · simpa [Named.Op.lower,bank,Op.eval,u] using safe
    · simp [Named.Op.lower,bank,Op.writeAddress]
    · simpa [Named.Op.lower,bank,Op.eval,u] using lift wr (by simp)
    · intro r hr
      change evalBlock (reset rs) _ r.val = 0
      have eval : ((Named.Op.const i 0).lower bank 0).eval m false = u := by simp [u,Named.Op.lower,bank,Op.eval]
      rw [eval]
      by_cases old : r ∈ rs
      · exact answer r old
      · obtain rfl := (List.mem_cons.mp hr).resolve_right old
        have outside : r.val ∉ (rs.map Fin.val).toFinset := by
          simp only [List.mem_toFinset,List.mem_map,not_exists]; intro k h
          obtain ⟨hk,eq⟩ := h; exact old (Fin.ext eq ▸ hk)
        exact (evalBlock_frame wr _ outside).trans (by simp [u])

abbrev prefixOps : Ops := Machine.constants ++ reset Machine.savedRegs ++ [.add 81 0 13,.load 40 81]

structure Initialized (a : Input) (w : Window) (m : Memory) : Prop where
  dim : m 40 = a.n
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2
  three : m 15 = 3
  saved : ∀ r ∈ Machine.savedRegs, r.val ≠ 40 → m r.val = 0

theorem setup {w a d j xs ys} (m : Memory) (data : PacketData w (Request.merge (a := a) d j xs ys).payload m) :
    let z := evalBlock prefixOps m
    Steps w (block prefixOps) m z 37 ∧ SameOutside writes m z ∧ Initialized a w z := by
  let u := evalBlock Machine.constants m
  let v := evalBlock (reset Machine.savedRegs) u
  have above := w.above
  have layout := Empty.packet_layout data
  have fit := layout.room
  have limit : w.ptr+1 < w.hi := by unfold Empty.rightAddr Empty.leftAddr Empty.leftIndex at fit; omega
  have reg : 256 < w.hi := by omega
  have wc {i : ℕ} (lt : i ≤ 3) : bits (i:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega)
  have sc : safeBlock w Machine.constants m := by
    simp [Machine.constants,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      show bits (0:ℤ)=0 from rfl,show bits (1:ℤ) ≤ _ from wc (by decide : 1 ≤ 3),
      show bits (2:ℤ) ≤ _ from wc (by decide : 2 ≤ 3),show bits (3:ℤ) ≤ _ from wc (by decide : 3 ≤ 3)] <;> omega
  have fc : SameOutside ({12,13,14,15}:Finset ℕ) m u := evalBlock_frame (ops := Machine.constants)
    (by simp [Machine.constants,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have const : u 12 = 0 ∧ u 13 = 1 ∧ u 14 = 2 ∧ u 15 = 3 := by
    simp [u,Machine.constants,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  obtain ⟨sr,wr,clear⟩ := reset_block Machine.savedRegs u reg
  have fr := evalBlock_frame wr
  have base := (fr 0 (by decide)).trans ((fc 0 (by decide)).trans data.base)
  have one := (fr 13 (by decide)).trans const.2.1
  have f : SameOutside writes m v := (fc.mono (by decide)).trans (fr.mono (by decide))
  have val := (f (w.ptr+1) (by simp [writes]; omega)).trans layout.dimension
  let tail : Ops := [.add 81 0 13,.load 40 81]
  let tr : List Words.Instruction := [.add 81 0 13 w.ptr 1,.load 40 81 (w.ptr+1) a.n]
  have nr : a.n ≤ w.hi := by unfold Empty.rightAddr Empty.leftAddr Empty.leftIndex at fit; omega
  have st : Words.valid w {81,40} tr v := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,
      Finsupp.update_apply,base,one,val] <;> (repeat' apply And.intro) <;> first | omega | ((repeat' split) <;> omega)
  obtain ⟨safe,wrote,e⟩ := Words.trace reg st
  change evalBlock tail v = _ at e
  have ft : SameOutside ({81,40}:Finset ℕ) v (evalBlock tail v) := evalBlock_frame wrote
  have dim : evalBlock tail v 40 = a.n := by rw [e]; simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.value,Words.Instruction.dest]
  have path := Sequence.blocks (Machine.constants++reset Machine.savedRegs) tail
    (Sequence.blocks Machine.constants (reset Machine.savedRegs) (Steps.block _ sc) (Steps.block _ sr)) (Steps.block _ safe)
  change Steps w _ (id m) (evalBlock ((Machine.constants++reset Machine.savedRegs)++tail) m) 37 ∧ _
  simp only [prefixOps,Signed.eval_append]
  refine ⟨path,f.trans (ft.mono (by decide)),dim,(ft 12 (by decide)).trans ((fr 12 (by decide)).trans const.1),
    (ft 13 (by decide)).trans one,(ft 14 (by decide)).trans ((fr 14 (by decide)).trans const.2.2.1),
    (ft 15 (by decide)).trans ((fr 15 (by decide)).trans const.2.2.2),?_⟩
  intro r hr ne
  have range := Spill.regRange r hr
  exact (ft r.val (by simp; omega)).trans (clear r hr)

end LinftySVP.Layered.Main.Impl.Merge.StartBank
