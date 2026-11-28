import LinftySVP.Layered.Impl.Terminal.OccurrenceBody
import LinftySVP.Layered.Impl.Terminal.GroupLayout

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Search.Terminal Moments

def expected (x : ScanPacket) := List.ofFn (fun i : Fin x.total => (⟨key x i,i.val,0⟩ : Radix.Record))

theorem expected_size (x : ScanPacket) : (expected x).length=x.total := List.length_ofFn

theorem left_value (x : ScanPacket) (i : Fin x.left.length) :
    value x ⟨i.val,i.isLt.trans_le (Nat.le_add_right ..)⟩=x.left[i.val] := by simp [value,i.isLt]

theorem right_value (x : ScanPacket) (j : Fin x.right.length) :
    value x ⟨x.left.length+j.val,Nat.add_lt_add_left j.isLt _⟩=x.right[j.val] := by
  simp [value]

theorem original_order (x : ScanPacket) : expected x =
    (taggedIds (OccurrenceList.ofList x.left) (OccurrenceList.ofList x.right)).map
      (compactRecord (OccurrenceList.ofList x.left) (OccurrenceList.ofList x.right) (Model.label x.a.B x.grid.gamma x.center)) := by
  let L := OccurrenceList.ofList x.left
  let R := OccurrenceList.ofList x.right
  let f := compactRecord L R (Model.label x.a.B x.grid.gamma x.center)
  let read := fun i : Fin (x.left.length+x.right.length) => (⟨key x i,i.val,0⟩ : Radix.Record)
  have lhs (i : Fin x.left.length) : read (i.castLE (Nat.le_add_right x.left.length x.right.length))=f (.inl i) := by
    change (⟨Model.label x.a.B x.grid.gamma x.center (value x ⟨i.val,_⟩),i.val,0⟩ : Radix.Record)=_
    rw [left_value]; rfl
  have rhs (j : Fin x.right.length) : read (j.natAdd x.left.length)=f (.inr j) := by
    change (⟨Model.label x.a.B x.grid.gamma x.center (value x ⟨x.left.length+j.val,_⟩),x.left.length+j.val,0⟩ : Radix.Record)=_
    rw [right_value]; rfl
  change List.ofFn read=(taggedIds L R).map f
  rw [List.ofFn_add]
  simp only [lhs,rhs,taggedIds,List.map_append,List.map_map,List.ofFn_eq_map,Function.comp_def]
  rfl

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
