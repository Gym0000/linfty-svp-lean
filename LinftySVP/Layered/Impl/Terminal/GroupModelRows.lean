import LinftySVP.Layered.Impl.Terminal.ModelGroups
import LinftySVP.Layered.Impl.Terminal.RemainingPairs
import LinftySVP.Layered.Impl.Terminal.PortState

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
open Algorithm Structured Model Kit Termination Search Search.Terminal Seek

structure Represents (x : ScanPacket) (d : ScanPacket.View x) (g : Gr x) : Prop where
  lefts : d.lefts=leftIds g
  rights : d.rights=rightIds g
  light : d.light=decide (g.members.length ≤ threshold x.a.n)
  leftMask : ∀ i : (L x).ID, (d.leftMask i).val=Masks.encode (category (Model.inside x.grid.ell) ((L x).value i))
  rightMask : ∀ i : (R x).ID, (d.rightMask i).val=Masks.encode (category (Model.inside x.grid.ell) ((R x).value i))

private theorem hits_comm (n a b : ℕ) : Masks.hits n a b=Masks.hits n b a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Masks.hits,Masks.hits,ih (a/2) (b/2),Nat.mul_comm (a%2) (b%2)]

theorem Represents.compatible {x : ScanPacket} {d : ScanPacket.View x} {g : Gr x} (h : Represents x d g)
    (light : d.light=true) (l : Fin x.left.length) (r : Fin x.right.length) :
    d.accepts l r=decide (Compatible (inside x.grid.ell) ((L x).value l) ((R x).value r)) := by
  unfold GroupView.accepts
  rw [light,if_pos rfl,hits_comm,h.leftMask l,h.rightMask r]
  have e := Masks.light_compatible (inside x.grid.ell) ((L x).value l) ((R x).value r)
  by_cases yes : Compatible (inside x.grid.ell) ((L x).value l) ((R x).value r)
  · simp [yes,e.mpr yes]
  · simp [yes]
    exact fun h => yes (e.mp h)

theorem Represents.classes {x : ScanPacket} {d : ScanPacket.View x} {g : Gr x} (h : Represents x d g) :
    Heavy.Builder.records d.rightMask d.rights=rightRecords (R x) (inside x.grid.ell) (rightIds g) := by
  rw [Heavy.Builder.records,h.rights,rightRecords]
  apply List.map_congr_left
  intro r _
  congr 1
  apply ClassVector.code_injective
  apply Fin.ext
  rw [Heavy.Builder.read_code]
  exact h.rightMask r

theorem Represents.upper {x : ScanPacket} {d : ScanPacket.View x} {g : Gr x} (h : Represents x d g) (l : Fin x.left.length) :
    upperClass (d.leftMask l)=queryBounds (inside x.grid.ell) ((L x).value l) := by
  apply ClassVector.code_injective
  apply Fin.ext
  rw [upper_code,Masks.query_code,h.leftMask l]

theorem Represents.enumerates {x : ScanPacket} {d : ScanPacket.View x} {g : Gr x} (h : Represents x d g) :
    d.pairsFrom 0 0=groupReports (L x) (R x) (inside x.grid.ell) (threshold x.a.n) g := by
  rw [GroupView.all_pairs,List.drop_zero,h.lefts]
  by_cases active : g.members.length ≤ threshold x.a.n
  · have light : d.light=true := by simpa [active] using h.light
    simp only [groupReports,if_pos active,smallReports]
    apply List.flatMap_congr
    intro i _
    have accept : d.accepts i = fun j => decide (Compatible (inside x.grid.ell) ((L x).value i) ((R x).value j)) := funext (h.compatible light i)
    simp [GroupView.rowPairs,GroupView.candidates,light,h.rights,accept] <;> rfl
  · have heavy : d.light=false := by simpa [active] using h.light
    simp only [groupReports,if_neg active,largeReports]
    apply List.flatMap_congr
    intro i _
    have accept : d.accepts i = fun _ => true := funext (fun _ => by simp [GroupView.accepts,heavy])
    simp [GroupView.rowPairs,GroupView.candidates,heavy,h.classes,h.upper i,accept] <;> rfl

theorem model_charge (x : ScanPacket) {g : Gr x} (hg : g ∈ groupsOf x) :
    GroupCount.charge x.a.n (items x g).length (GroupCount.leftCount x.left.length (items x g))*x.fee =
      Terminal.setup x.a.n x.fee (threshold x.a.n) (leftIds g).length (rightIds g).length := by
  rw [count_left x hg]
  have len : (items x g).length=(leftIds g).length+(rightIds g).length := by
    change (g.members.map _).length=_
    rw [List.length_map,Directory.sides (L x) (R x) (labelOf x) g hg,List.length_append,List.length_map,List.length_map]
  rw [len]
  simp only [GroupCount.charge,Terminal.setup,Nat.add_sub_cancel_left,Nat.add_assoc]

end LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
