import LinftySVP.Layered.Impl.Leaf.LimitCall
import LinftySVP.Layered.Impl.Leaf.Next

/-! Write the six-word live prefix shared by the list guard and the next
proposal. Following scratch and retained occurrence words are left in place. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.Descriptor

open Algorithm Structured Model Kit

def spillBase (w : Window) (payload : ℕ) := w.ptr+payload+1

def words (child remaining len src dst count : ℕ) : List ℤ :=
  [child,remaining,len,src,dst,count]

private def seek : Ops :=
  [.const 130 1,.load 131 0,.add 131 131 130,.add 131 0 131]
private def savedRegs : List (Fin 256) := [7,4,9,126,127,128]

private def storeAndAdvance (r : Fin 256) : Ops := [.store 131 r,.add 131 131 130]

private def save : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (block (storeAndAdvance r)) (save rs)

def code : Text := .seq (block seek) (save savedRegs)
def writes (p : ℕ) := ({130,131} : Finset ℕ) ∪ Finset.Ico p (p+6)

structure Arguments (m : Memory) (child remaining len src dst count : ℕ) : Prop where
  child : m 7 = child
  left : m 4 = remaining
  length : m 9 = len
  src : m 126 = src
  dst : m 127 = dst
  size : m 128 = count

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "spill_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    seek,storeAndAdvance,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_Ico,
    ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem seek_path {w : Window} {m : Memory} {payload : ℕ}
    (base : m 0 = w.ptr) (len : m w.ptr = payload)
    (room : spillBase w payload ≤ w.hi) :
    let v := evalBlock seek m
    Steps w (block seek) m v 4 ∧ SameOutside {130,131} m v ∧
      v 131 = spillBase w payload ∧ v 130 = 1 := by
  have high := w.above
  have lo : w.ptr+payload+1 ≤ w.hi := room
  have wp := address_word (w := w) (addr := w.ptr) (by omega)
  have wl := address_word (w := w) (addr := payload) (by omega)
  have wp1 := address_word (w := w) (addr := payload+1) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have e1 : (payload : ℤ)+1 = (payload+1 : ℕ) := by omega
  have e2 : (w.ptr : ℤ)+(payload+1 : ℕ) = spillBase w payload := by unfold spillBase; omega
  have ne : w.ptr ≠ 130 := by omega
  refine ⟨Steps.block _ (by spill_eval),evalBlock_frame (by spill_eval),?_,?_⟩ <;> spill_eval

private def storeWrites (p n : ℕ) := insert 131 (Finset.Ico p (p+n))

private theorem single {w : Window} {m : Memory} {p : ℕ}
    (r : Fin 256) (hr : r.val < 130) (ptr : m 131 = p) (one : m 130 = 1)
    (above : 257 < p) (room : p < w.hi) (word : bits (m r.val) ≤ (w.env 0).width) :
    let u := evalBlock (storeAndAdvance r) m
    Steps w (block (storeAndAdvance r)) m u 2 ∧ SameOutside (storeWrites p 1) m u ∧
      u 131 = (p+1 : ℕ) ∧ u p = m r.val := by
  have pcast : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have width := address_word room.le
  have lit : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have n0 : 131 ≠ p := by omega
  have n1 : 130 ≠ p := by omega
  have written : writesIn (storeWrites p 1) (storeAndAdvance r) m := by unfold storeWrites; spill_eval; simp
  refine ⟨Steps.block _ (by spill_eval),evalBlock_frame written,?_,?_⟩ <;> spill_eval

private theorem save_path {w : Window} (rs : List (Fin 256)) (p : ℕ) (m : Memory)
    (regs : ∀ r ∈ rs, r.val < 130) (ptr : m 131 = p) (one : m 130 = 1)
    (above : 257 < p) (room : p+rs.length ≤ w.hi)
    (width : ∀ r ∈ rs, bits (m r.val) ≤ (w.env 0).width) :
    ∃ u, Steps w (save rs) m u (2*rs.length) ∧ SameOutside (storeWrites p rs.length) m u ∧
      Copy.Stored u p (rs.map (fun r => m r.val)) := by
  induction rs generalizing p m with
  | nil => exact ⟨m,Steps.skip w m,SameOutside.refl _ _,by intro i h; simp at h⟩
  | cons r rs ih =>
    have fit : p < w.hi := by simp only [List.length_cons] at room; omega
    obtain ⟨f,frame,pos,head⟩ := single r (regs r (by simp)) ptr one above fit (width r (by simp))
    let t := evalBlock (storeAndAdvance r) m
    have stable (i : ℕ) (hi : i ≤ 130) : t i = m i := frame i (by simp [storeWrites]; omega)
    have inRegs (a : Fin 256) (ha : a ∈ rs) : a.val < 130 := regs a (by simp [ha])
    obtain ⟨u,g,keep,tail⟩ := ih (p+1) t inRegs pos ((stable 130 (by decide)).trans one)
      (by omega) (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using room)
      (fun a ha => (stable a.val (inRegs a ha).le).symm ▸ width a (by simp [ha]))
    have cut : storeWrites p 1 ⊆ storeWrites p (r::rs).length := by
      intro i; simp [storeWrites]; omega
    have cut' : storeWrites (p+1) rs.length ⊆ storeWrites p (r::rs).length := by
      intro i; simp [storeWrites]; omega
    refine ⟨u,?_,(frame.mono cut).trans (keep.mono cut'),?_⟩
    · simp only [save,List.length_cons,Nat.mul_succ,Nat.add_comm (2*rs.length) 2]
      exact f.seq g
    · intro i hi
      cases i with
      | zero =>
        have unchanged := keep p (by simp [storeWrites]; omega)
        simpa using unchanged.trans head
      | succ i =>
        have small : i < rs.length := by simpa using hi
        have out := tail i (by simpa using small)
        simpa only [List.map_cons,List.getElem_cons_succ,List.getElem_map,Nat.succ_eq_add_one,
          Nat.add_assoc,Nat.add_comm 1 i,stable _ (inRegs _ (List.getElem_mem small)).le] using out

theorem path {w : Window} {m : Memory} {payload child left len src dst count : ℕ}
    (base : m 0 = w.ptr) (length : m w.ptr = payload)
    (args : Arguments m child left len src dst count)
    (room : spillBase w payload+6 ≤ w.hi)
    (width : ∀ z ∈ words child left len src dst count, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w code m u 16 ∧ SameOutside (writes (spillBase w payload)) m u ∧
      Copy.Stored u (spillBase w payload) (words child left len src dst count) := by
  have high := w.above
  obtain ⟨head,keep,pos,one⟩ := seek_path base length (by omega)
  have args' : Arguments (evalBlock seek m) child left len src dst count := by
    exact ⟨(keep 7 (by decide)).trans args.child,(keep 4 (by decide)).trans args.left,
      (keep 9 (by decide)).trans args.length,(keep 126 (by decide)).trans args.src,
      (keep 127 (by decide)).trans args.dst,(keep 128 (by decide)).trans args.size⟩
  let t := evalBlock seek m
  have actual : Arguments t child left len src dst count := args'
  have eq : savedRegs.map (fun r => t r.val) = words child left len src dst count := by
    simp [savedRegs,words,actual.child,actual.left,actual.length,actual.src,actual.dst,actual.size]
  have safe (r : Fin 256) (hr : r ∈ savedRegs) : bits (t r.val) ≤ (w.env 0).width := by
    apply width
    rw [← eq]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  obtain ⟨u,tail,keep',written⟩ := save_path savedRegs (spillBase w payload) t
    (by simp [savedRegs]) pos one (by unfold spillBase; omega) room safe
  have sub : storeWrites (spillBase w payload) savedRegs.length ⊆ writes (spillBase w payload) := by
    simp [storeWrites,writes,savedRegs]
  exact ⟨u,head.seq tail,(keep.mono Finset.subset_union_left).trans (keep'.mono sub),eq ▸ written⟩

theorem owned {w : Window} {p : ℕ} (low : w.ptr ≤ p) (high : p+6 ≤ w.hi) :
    writes p ⊆ footprint w := by
  intro i h
  simp [writes,Finset.mem_Ico] at h
  simp [footprint,Finset.mem_range,Finset.mem_Ico]
  omega

end LinftySVP.Layered.Main.Impl.Leaf.Descriptor
