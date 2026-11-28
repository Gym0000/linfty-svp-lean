import LinftySVP.Layered.Impl.Terminal.PortGeometry
import LinftySVP.Layered.Impl.Terminal.CoordinateBounds
import LinftySVP.Layered.Impl.Terminal.Rows

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Moments Termination
open private fromList vectorAt_of_words from LinftySVP.Layered.Impl.Terminal.Rows

def value (x : ScanPacket) (i : Fin x.total) : Vec x.a.n :=
  if h : i.val < x.left.length then x.left[i.val] else
    x.right[i.val-x.left.length]'(by have hi := i.isLt; change i.val < x.left.length+x.right.length at hi; omega)

def pointer (x : ScanPacket) (i : ℕ) := if i < x.left.length then x.leftBase+i*(2*x.a.n)
  else x.rightBase+(i-x.left.length)*(2*x.a.n)
def parked (x : ScanPacket) (i : ℕ) := if i ≤ x.left.length then x.leftBase+i*(2*x.a.n)
  else x.rightBase+(i-x.left.length)*(2*x.a.n)

theorem boundary (x : ScanPacket) (i : ℕ) :
    (if i=x.left.length then x.rightBase else parked x i)=pointer x i ∧ parked x (i+1)=pointer x i+2*x.a.n := by
  by_cases h : i < x.left.length
  · simp [pointer,parked,h,h.le,Nat.succ_le_of_lt h,Nat.ne_of_lt h,Nat.succ_mul,Nat.add_assoc]
  · by_cases eq : i=x.left.length
    · subst i; simp [pointer,parked]
    · have lt : x.left.length < i := by omega
      have off : i+1-x.left.length=(i-x.left.length)+1 := by omega
      simp [pointer,parked,h,eq,show ¬i ≤ x.left.length by omega,show ¬i+1 ≤ x.left.length by omega,off,Nat.succ_mul,Nat.add_assoc]

theorem packet_end (x : ScanPacket) : Packet.bestPtr x.w x.a.n x.left.length x.right.length+2*x.a.n=x.s := by
  unfold ScanPacket.s Frame.spill ScanPacket.req; rw [payload_length]; unfold Packet.bestPtr Packet.rightPtr Packet.leftPtr fixedWords dataWords; ring

theorem pointer_room (x : ScanPacket) (i : Fin x.total) : 257 < pointer x i.val ∧ pointer x i.val+2*x.a.n ≤ x.s := by
  have high := x.w.above
  have lo : 257 < x.leftBase := by unfold ScanPacket.leftBase Packet.leftPtr; omega
  have l : x.leftBase+x.left.length*(2*x.a.n)=Packet.rightPtr x.w x.a.n x.left.length := by unfold ScanPacket.leftBase Packet.rightPtr; ring
  have r : x.rightBase+x.right.length*(2*x.a.n)=Packet.bestPtr x.w x.a.n x.left.length x.right.length := by unfold ScanPacket.rightBase Packet.bestPtr; ring
  have move : x.rightBase=Packet.rightPtr x.w x.a.n x.left.length+1 := rfl
  have stop := packet_end x
  unfold pointer; split
  · rename_i idx; have size := Nat.mul_le_mul_right (2*x.a.n) (Nat.succ_le_of_lt idx)
    rw [Nat.succ_mul] at size; omega
  · rename_i idx; have in_ := i.isLt; change i.val < x.left.length+x.right.length at in_
    have size := Nat.mul_le_mul_right (2*x.a.n) (show (i.val-x.left.length)+1 ≤ x.right.length by omega)
    rw [Nat.add_mul,Nat.one_mul] at size; omega

structure PacketRows (x : ScanPacket) (m : Memory) : Prop where
  scale : ReduceBasis.Rational.Pair m (Layout.ell x.w x.a.n) x.grid.ell
  center : Difference.VectorAt m (Layout.center x.w x.a.n) x.center
  vectors : ∀ i : Fin x.total, Difference.VectorAt m (pointer x i.val) (value x i)

theorem packet_rows (x : ScanPacket) {m : Memory} (packet : Packet.Stored m x.w.ptr ((x.req.payload.length : ℤ)::x.req.payload)) :
    PacketRows x m := by
  let bb := wordsB x.a.B
  let gg := gridWords x.grid
  let zz := wordsV x.center
  let pref := front (a := x.a) x.grid x.center
  let ls := listWords x.left
  let rs := listWords x.right
  have lists := Packet.left (Packet.right (xs := [(x.req.payload.length : ℤ)]) packet)
  have lx := Packet.right (xs := pref) (Packet.left lists)
  have rx := Packet.right (xs := pref++ls) lists
  have paddr : x.w.ptr+1+pref.length=Packet.leftPtr x.w x.a.n := by dsimp only [pref]; rw [front_length]; rfl
  have raddr : x.w.ptr+1+(pref++ls).length=Packet.rightPtr x.w x.a.n x.left.length := by
    simp only [List.length_append,ls,listWords_length,Packet.rightPtr,← paddr]; omega
  have xs' : Packet.Stored m (Packet.leftPtr x.w x.a.n) ls := paddr ▸ lx
  have ys' : Packet.Stored m (Packet.rightPtr x.w x.a.n x.left.length) rs := raddr ▸ rx
  have head : Packet.Stored m (x.w.ptr+1) ((bb++gg)++zz) := Packet.left (Packet.left lists)
  have grid := Packet.right (xs := bb) (Packet.left head)
  have scale := Packet.right (xs := gammaWords x.grid.gamma) (Packet.left (ys := wordsQ x.grid.delta) grid)
  have ep : x.w.ptr+1+bb.length+(gammaWords x.grid.gamma).length=Layout.ell x.w x.a.n := by
    simp only [bb,gammaWords,List.length_cons,List.length_append,List.length_ofFn,basis_length,Layout.ell,Layout.digits,Layout.prime,Layout.mat]; ring
  have zp : x.w.ptr+1+(bb++gg).length=Layout.center x.w x.a.n := by
    simp only [gg,gridWords,List.length_append,show (wordsQ x.grid.ell).length=2 by rfl,show (wordsQ x.grid.delta).length=2 by rfl,Layout.center,← ep]; omega
  have sc : Packet.Stored m (Layout.ell x.w x.a.n) (wordsQ x.grid.ell) := ep ▸ scale
  refine ⟨⟨by simpa [wordsQ] using sc 0 (by simp [wordsQ]),by simpa [wordsQ] using sc 1 (by simp [wordsQ])⟩,
    vectorAt_of_words _ (zp ▸ (Packet.right (xs := bb++gg) head)),?_⟩
  intro i
  by_cases side : i.val < x.left.length
  · simpa only [value,dif_pos side,pointer,if_pos side,ScanPacket.leftBase,rowAddr,OccurrenceList.ofList,List.get_eq_getElem] using fromList x.left xs' ⟨i.val,side⟩
  · have hi := i.isLt; change i.val < x.left.length+x.right.length at hi
    let j : Fin x.right.length := ⟨i.val-x.left.length,by omega⟩
    simpa only [value,dif_neg side,pointer,if_neg side,ScanPacket.rightBase,rowAddr,j,OccurrenceList.ofList,List.get_eq_getElem] using fromList x.right ys' j

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
