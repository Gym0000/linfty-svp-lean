import LinftySVP.Layered.Impl.Terminal.FirstQuery
import LinftySVP.Layered.Impl.Terminal.Report

/-! Fill the C2 payload prefix in fresh parent spill space by actual copies
from the original matrix and incumbent. All other heap cells remain available
for the directory, the child's backlink and the caller frame. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Template
open Algorithm Structured Model Kit

def setup : Ops := Machine.loadSlot 120 Machine.Slot.template ++ Machine.loadSlot 121 Machine.Slot.best ++
  Machine.loadSlot 122 Machine.Slot.matrixWords ++ Machine.loadSlot 123 Machine.Slot.stride ++
  [.store 120 Machine.one,.add 16 0 Machine.one,.add 17 120 Machine.one,Machine.mov 18 122]
def reload : Ops := [.sub 16 Machine.spill 123,Machine.mov 17 121,Machine.mov 18 123]
def registers : Finset ℕ := {16,17,18,19,20,120,121,122,123,245,ctl}
def changes (tmp endAddr : ℕ) := registers ∪ Finset.Ico tmp endAddr
def startRegs : Finset ℕ := {16,17,18,120,121,122,123,245}

structure Slots (m : Memory) (s tmp mat vec : ℕ) : Prop where
  template : m (s+7) = tmp
  incumbent : m (s+1) = ((tmp+1+mat : ℕ) : ℤ)
  matrix : m (s+38) = mat
  stride : m (s+2) = vec

private def read (r : Fin 256) (s idx val : ℕ) : List Merge.Words.Instruction :=
  [.lit 245 idx,.add 245 244 245 s idx,.load r 245 (s+idx) val]

local macro "template_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega) [read,Merge.Words.valid,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,
    Merge.Words.replay,Finsupp.update_apply,startRegs, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | skip))

private theorem header {w : Window} {m : Memory} {s tmp mat vec : ℕ} (slots : Slots m s tmp mat vec)
    (base : m 0=w.ptr) (st : Bootstrap.Restored s m) (before : w.ptr < s)
    (gap : s+44 ≤ tmp) (room : tmp+1+mat+vec ≤ w.hi) :
    let u := evalBlock setup m
    Steps w (block setup) m u 16 ∧ SameOutside (insert tmp startRegs) m u ∧
      Leaf.Copy.Cursor u (w.ptr+1) (tmp+1) mat ∧ u tmp=1 ∧
      u 121=((tmp+1+mat : ℕ) : ℤ) ∧ u 123=(vec : ℤ) := by
  have high := w.above
  obtain ⟨vt,vb,vm,vs⟩ := slots
  obtain ⟨zero,one,_,_,spill⟩ := st
  let tr : List Merge.Words.Instruction := read 120 s 7 tmp ++ read 121 s 1 (tmp+1+mat) ++
    read 122 s 38 mat ++ read 123 s 2 vec ++ [.store 120 241 tmp 1,.add 16 0 241 w.ptr 1,
      .add 17 120 241 tmp 1,.add 18 122 240 mat 0]
  have good : Merge.Words.valid w (insert tmp startRegs) tr m := by unfold tr; template_trace
  obtain ⟨ok,wr,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) good
  change safeBlock w setup m at ok
  change writesIn (insert tmp startRegs) setup m at wr
  change evalBlock setup m = _ at eqn
  refine ⟨Steps.block _ ok,evalBlock_frame wr,?_,?_,?_,?_⟩ <;> rw [eqn]
  · constructor <;> unfold tr <;> template_trace
  all_goals unfold tr; template_trace

private theorem second {w : Window} {m : Memory} {s src dst count : ℕ} (sp : m 244=s) (zero : m 240=0)
    (dest : m 121=dst) (len : m 123=count) (eqn : src+count=s)
    (top : s ≤ w.hi) (cap : dst ≤ w.hi) (reg : ctl < w.hi) :
    let u := evalBlock reload m
    Steps w (block reload) m u 3 ∧ SameOutside ({16,17,18}:Finset ℕ) m u ∧ Leaf.Copy.Cursor u src dst count := by
  let tr : List Merge.Words.Instruction := [.sub 16 244 123 s count,.add 17 121 240 dst 0,.add 18 123 240 count 0]
  have gd : Merge.Words.valid w {16,17,18} tr m := by unfold tr; template_trace
  obtain ⟨ok,wr,actual⟩ := Merge.Words.trace reg gd
  change safeBlock w reload m at ok
  change writesIn {16,17,18} reload m at wr
  change evalBlock reload m = _ at actual
  refine ⟨Steps.block _ ok,evalBlock_frame wr,?_⟩
  rw [actual]; constructor <;> unfold tr <;> template_trace

private theorem append_stored {m p} {xs ys : List ℤ} (h : Packet.Stored m p xs)
    (g : Packet.Stored m (p+xs.length) ys) : Packet.Stored m p (xs++ys) := by
  intro i hi
  by_cases l : i<xs.length
  · simpa only [List.getElem_append_left l] using h i l
  · have bound : i-xs.length < ys.length := by simp at hi; omega
    have e : p+xs.length+(i-xs.length)=p+i := by omega
    simpa only [e,List.getElem_append_right (by omega : xs.length ≤ i)] using g _ bound

theorem init_path {a : Input} {w m d z xs ys best} {tmp : ℕ}
    (p : PacketData w (Request.terminal (a := a) d z xs ys best).payload m)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys best).payload)
    (wide : (Request.terminal (a := a) d z xs ys best).widthOK) :
    let s := w.ptr+(Request.terminal (a := a) d z xs ys best).payload.length+1
    let mat := wordsB a.B
    let vec := wordsV best.val
    Bootstrap.Restored s m → Slots m s tmp mat.length vec.length → s+44 ≤ tmp →
      tmp+1+mat.length+vec.length ≤ w.hi →
      ∃ u, Steps w Machine.initTemplate m u (16+(8*mat.length+4)+(3+(8*vec.length+4))) ∧
        SameOutside (changes tmp (tmp+1+mat.length+vec.length)) m u ∧ Packet.Stored u tmp (Report.prefixWords a best) := by
  intro s mat vec st slots gap room
  let last := Packet.bestPtr w a.n xs.length ys.length
  have high := w.above
  have orig := Packet.read p
  have lastEq : last+vec.length=s := by
    have eqn := orig.brk.symm.trans p.brk
    change ((last+2*a.n : ℕ) : ℤ) = (s : ℤ) at eqn
    rw [show vec.length=2*a.n from vector_length best.val]
    exact_mod_cast eqn
  have matrixData : Packet.Stored m (w.ptr+1) mat := Packet.left (Packet.left (Packet.left (Packet.left (Packet.left p.word))))
  have matRoom : w.ptr+1+mat.length ≤ s := by dsimp [s,mat]; simp only [Request.payload,List.length_append]; omega
  have machineWidth := (payload_fits_word a).trans (sz.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  have firstW (q : ℤ) (hq : q ∈ mat) := (wide q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hq)))))).trans machineWidth
  have lastW (q : ℤ) (hq : q ∈ vec) := (wide q (List.mem_append_right _ hq)).trans machineWidth
  obtain ⟨begun,fb,cursor,tag,bptr,vsize⟩ := header slots p.base st (by (dsimp [s]; omega)) gap room
  let v := evalBlock setup m
  have old (i : ℕ) (h : 256 < i) (lt : i < tmp) := fb i (by simp [startRegs]; omega)
  obtain ⟨t,copy,fc,placed⟩ := Leaf.Copy.path (src := w.ptr+1) (dst := tmp+1) (xs := mat)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) cursor
    (fun i hi => (old _ (by omega) (by omega)).trans (matrixData i hi)) firstW
  let dest := tmp+1+mat.length
  have kept (i : ℕ) (small : i ≤ 256) (bank : i ∉ Leaf.Copy.bankWrites) := fc i (Leaf.Copy.reg_outside bank (by omega))
  have reg : ctl < w.hi := by change 256 < _; omega
  obtain ⟨start,fd,cur⟩ := second ((kept 244 (by decide) (by decide)).trans ((fb 244 (by simp [startRegs]; omega)).trans st.spill))
    ((kept 240 (by decide) (by decide)).trans ((fb 240 (by simp [startRegs]; omega)).trans st.zero))
    ((kept 121 (by decide) (by decide)).trans bptr) ((kept 123 (by decide) (by decide)).trans vsize)
    lastEq (by omega) (by omega) reg
  have save := (fb.union_trans fc).union_trans fd
  have low (i : ℕ) (lo : 256 < i) (lt : i < tmp) := save i (by simp [startRegs,Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)
  have lastHigh := Packet.source_room w a.n xs.length ys.length
  change w.ptr+2 ≤ last at lastHigh
  obtain ⟨out,cp,ff,vector⟩ := Leaf.Copy.path (src := last) (dst := dest) (xs := vec) (by omega) (by dsimp [dest]; omega)
    (by omega) room (Or.inr (by dsimp [dest]; omega)) cur
    (fun i hi => (low _ (by omega) (by omega)).trans (orig.words i hi)) lastW
  have preserve (i : ℕ) (lo : 256 < i) (lt : i < dest) := ff i (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)
  have mem : Packet.Stored out (tmp+1) mat := fun i hi => (preserve _ (by omega) (by dsimp [dest]; omega)).trans
    ((fd _ (by simp; omega)).trans (placed i hi))
  have head : out tmp=1 := (preserve _ (by omega) (by dsimp [dest]; omega)).trans
    ((fd _ (by simp; omega)).trans ((fc _ (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)).trans tag))
  have all : Packet.Stored out tmp ([1]++mat++vec) := by
    apply append_stored
    · apply append_stored (xs := [1]) _ mem
      intro i h
      have z : i=0 := by simpa using h
      subst i
      simpa using head
    · simpa [dest,Leaf.Copy.Stored,Packet.Stored,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using vector
  have actual := begun.seq (copy.seq (start.seq (cp.seq (Steps.skip w out))))
  change Steps w Machine.initTemplate m out _ at actual
  refine ⟨out,by simpa only [Nat.add_zero,Nat.add_assoc] using actual,(save.union_trans ff).mono ?_,all⟩
  intro j hj
  dsimp [dest] at *
  simp [changes,registers,startRegs,Leaf.Copy.writes,Leaf.Copy.bankWrites,show ctl=256 by rfl] at hj ⊢
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Template
