import LinftySVP.Layered.Impl.Merge.Frame
import LinftySVP.Layered.Impl.Merge.Sequence
import LinftySVP.Layered.Impl.Merge.Rank
import LinftySVP.Layered.Impl.Adapters
import LinftySVP.Layered.Impl.Guard

/-! One placed enter/guard/leave path. The tested site's width comes from
the output actually written by this guard. The untested site never loads the
tag in leave. Outside the child's bank and arena every parked word survives. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.GuardCallPath
open Algorithm Structured Kit Model
open private Guard.words Guard.reply Guard.run from LinftySVP.Layered.Impl.Guard
open private Adapters.scratch Adapters.flagOps Adapters.flag Adapters.flag_path Adapters.load_parent Adapters.packet_keep
  from LinftySVP.Layered.Impl.Adapters

def site (mode : Bool) : Site := if mode then .mergeLimit else .mergeBudget
def text (s : Image) (mode : Bool) := s.call (site mode) (s.part .guard)
def request (mode : Bool) (x y : ℕ) : List ℤ := [if mode then 1 else 0,x,y]
def reply (mode : Bool) (x y : ℕ) : List ℤ :=
  if mode then (if x<y then [0] else [-4]) else if y≤x then [0,(x-y:ℕ)] else [-5]

/-- Entry immediately before the adapter. The backlink lies strictly below
the child and the entire parked interval is recovered from the frame. -/
structure Ready (w c : Window) (mode : Bool) (x y : ℕ) (m : Memory) : Prop where
  stagedBase : m 0 = w.ptr
  toChild : m 7 = c.ptr
  zero : m 8 = 0
  link : m (c.ptr-1) = w.ptr
  child : PacketData c (request mode x y) (m.update 0 c.ptr)

structure Returned (w c : Window) (mode : Bool) (x y : ℕ) (m : Memory) : Prop where
  parent : m 0 = w.ptr
  child : PacketData c (reply mode x y) (m.update 0 c.ptr)
  link : m (c.ptr-1) = w.ptr
  signal : m 3 = (if (site mode).testsTag then ((reply mode x y)[0]?.getD 0)+1 else 1)

private theorem tag_small {mode : Bool} (x y : ℕ) :
    (reply mode x y) ≠ [] ∧ bits ((reply mode x y)[0]?.getD 0) ≤ 3 := by
  cases mode <;> simp only [reply,Bool.false_eq_true,ite_true,ite_false] <;> split <;> simp <;> decide

private theorem swap_child (c : Window) (w : Window) {m : Memory} (base : m 0 = c.ptr) :
    (m.update 0 w.ptr).update 0 c.ptr = m := by
  ext i; by_cases zero : i=0 <;> simp [Finsupp.update_apply,zero,base]

theorem steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code)
    (w c : Window) (mode : Bool) (x y : ℕ) (m : Memory) (h : Ready w c mode x y m)
    (earlier : w.ptr < c.ptr-1) (same : c.hi = w.hi) (width : c.width = w.width)
    (wx : bits (x:ℤ) ≤ (w.env 0).width) (wy : bits (y:ℤ) ≤ (w.env 0).width) (ten : 10 ≤ (w.env 0).width) :
    ∃ z k, Steps w (text s mode) m z k ∧ k ≤ enterOps+24+leaveOps ∧
      SameOutside (footprint c) m z ∧ Returned w c mode x y z := by
  have high := c.above
  have fit := h.child.room
  change c.ptr+3+1 ≤ c.hi at fit
  have low := w.above
  have limit : c.ptr < w.hi := by omega
  have eqW : (c.env 0).width = (w.env 0).width := by simp only [Window.env,same,width]
  have ptrW : addressBits c.ptr ≤ _ := Rank.address_word w limit.le
  have child := h.toChild
  have zero := h.zero
  have safe : safeOp w m ((Named.Op.add (0:Machine.Reg) 7 8).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,child,zero,ptrW,show bits (0:ℤ)=0 from rfl]; omega
  have enter := Steps.atom (w := w) (m := m) (.add (0:Machine.Reg) 7 8) (by simp [Named.Op.lower]) safe
  have head : Steps w (Adapters.enter (site mode)) m (m.update 0 c.ptr) 1 := by
    simpa [Adapters.enter,Named.Op.lower,bank,Op.eval,child,zero] using enter
  let a := m.update 0 (c.ptr:ℤ)
  have af : SameOutside (footprint c) m a := (SameOutside.refl _ _).update (by simp [footprint]) _
  have req : PacketData c (Guard.words mode x y) a := h.child
  obtain ⟨u,j,run,jc,frame,out⟩ := Guard.run c mode x y a req (eqW.symm ▸ wx) (eqW.symm ▸ wy) (eqW.symm ▸ ten)
  have ret : PacketData c (reply mode x y) u := out
  let answer := reply mode x y
  have nz : 0 < answer.length := List.length_pos_iff.mpr (tag_small (mode := mode) x y).1
  have atTag : u (c.ptr+1) = answer[0]?.getD 0 := by
    simpa only [Nat.add_zero,List.getElem?_eq_getElem nz,Option.getD_some] using ret.word 0 nz
  have tagged : (site mode).testsTag = true → c.ptr+1 < w.hi ∧ bits (u (c.ptr+1)) ≤ (w.env 0).width := by
    intro _
    exact ⟨by omega,atTag ▸ ((tag_small (mode := mode) x y).2.trans (by omega))⟩
  obtain ⟨flagged,ff,addr,flag⟩ := Adapters.flag_path (site mode).testsTag w c u ret.base limit tagged
  let v := evalBlock (Adapters.flagOps (site mode).testsTag) u
  have zc : ¬ c.ptr-1 ∈ footprint c := by simp [footprint]; omega
  have outside : c.ptr-1 ∉ Adapters.scratch := by simp [Adapters.scratch]; omega
  have link := (ff _ outside).trans ((frame _ zc).trans ((af _ zc).trans h.link))
  have leave := Adapters.load_parent (u := v) (w := w) (c := c) (by omega) limit addr link
  have persisted := Adapters.packet_keep ret ff
  have kept : Adapters.scratch ⊆ footprint c := by
    intro i hi; apply Finset.mem_union_left; apply Finset.mem_range.mpr
    simp only [Adapters.scratch,Finset.mem_insert,Finset.mem_singleton] at hi; omega
  have path := head.seq ((Sequence.child same width run).seq (flagged.seq leave))
  rw [text,Image.call,ad.enter_eq,ad.leave_eq,guard]
  refine ⟨_,_,path,?_,((af.trans frame).trans (ff.mono kept)).update (a := 0) (by simp [footprint]) _,?_⟩
  · change 1+(j+((Adapters.flagOps (site mode).testsTag).length+1)) ≤ 1+24+12
    cases (site mode).testsTag <;> simp [Adapters.flagOps] <;> omega
  · refine ⟨by simp,?_,?_,?_⟩
    · rw [swap_child c w persisted.base]
      exact persisted
    · simpa [Finsupp.update_apply,show c.ptr-1 ≠ 0 by omega] using link
    · simp only [Finsupp.update_apply,show (3:ℕ) ≠ 0 by decide,ite_false]
      rw [flag,Adapters.flag,atTag]

end LinftySVP.Layered.Main.Impl.Merge.GuardCallPath
