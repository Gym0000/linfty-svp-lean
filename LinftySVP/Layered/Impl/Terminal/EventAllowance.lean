import LinftySVP.Layered.Impl.Terminal.ScanCursor
import LinftySVP.Layered.Impl.Terminal.ExactGroupBuild

namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Seek Search.Terminal

noncomputable def groupFee (x : ScanPacket) (gr : Gr x) := Terminal.setup x.a.n x.fee (threshold x.a.n) (leftIds gr).length (rightIds gr).length

theorem group_reservation {x : ScanPacket} {r : Reduction} (dom : x.req.domain r) {d : Catalog x}
    {gr : Gr x} {gs : List (Gr x)} (sub : (gr::gs).Sublist (groupsOf x)) {first : ℕ} (loc : d.stream.drop first=flatten x (gr::gs)) :
    0 < groupFee x gr ∧ groupFee x gr ≤ Wcap x.a.n x.a.S := by
  have caps := x.req.listsFit_of_domain r dom
  change x.left.length ≤ Lcap x.a.n ∧ x.right.length ≤ Lcap x.a.n at caps
  have hg := sub.subset List.mem_cons_self
  have l := congrArg List.length loc
  simp only [flatten,List.flatMap_cons,List.length_append,List.length_drop,d.size] at l
  have bound : (items x gr).length ≤ x.total := by omega
  have pos := not_empty x hg
  have amt := first_group_fits x.a.n x.a.S x.left.length x.right.length (items x gr).length (GroupCount.leftCount x.left.length (items x gr))
    caps.1 caps.2 pos bound
  have eq : GroupCount.charge x.a.n (items x gr).length (GroupCount.leftCount x.left.length (items x gr))*x.fee=groupFee x gr := model_charge x hg
  rw [← eq]
  exact ⟨Nat.mul_pos (by unfold GroupCount.charge; split <;> positivity) (Implementation.ClosureThreshold.price_pos _ _),(Nat.le_add_left ..).trans amt⟩

private theorem group_counts (n S l r : ℕ) :
    27+guardCost+(if l+r ≤ threshold n then 25 else Heavy.Builder.stageSteps n r+27)+
      (if l+r ≤ threshold n then l*r+l else l)*GroupView.rowCost n+61+GroupView.rowCost n+91+3 ≤
      Terminal.setup n (overhead n S) (threshold n) l r+(1+(l+r))*scanReserve n := by
  have slack : 100 ≤ scanReserve n := by unfold scanReserve; omega
  have reserve := Nat.mul_le_mul_right (scanReserve n) (by omega : l+1 ≤ 1+(l+r))
  rw [Nat.add_mul,Nat.one_mul] at reserve
  by_cases small : l+r ≤ threshold n
  · have paid := setup_light_price n S l r
    simp only [Terminal.setup,ite_eq_left small,GroupView.rowCost]; omega
  · have paid := setup_heavy_price n S l r
    simp only [Terminal.setup,ite_eq_right small,GroupView.rowCost]; omega

theorem group_execution_price {x : ScanPacket} {g : View x} {gr : Gr x} (rep : Represents x g gr) (hg : gr ∈ groupsOf x) :
    27+guardCost+buildCost g+g.potential 0 0*GroupView.rowCost x.a.n+61+GroupView.rowCost x.a.n+91+3 ≤
      groupFee x gr+(1+(items x gr).length)*scanReserve x.a.n := by
  have len := member_count x hg
  have count : gr.members.length=(leftIds gr).length+(rightIds gr).length := by simpa only [items,List.length_map] using len
  have l := congrArg List.length rep.lefts
  have r := congrArg List.length rep.rights
  simp only [buildCost,GroupView.potential_start,rep.light,count,decide_eq_true_eq,l,r,len,groupFee]
  exact group_counts x.a.n x.a.S (leftIds gr).length (rightIds gr).length

theorem report_budget {r : Reduction} (spec : ReductionSpec r) {x : ScanPacket} (reached : TerminalAt r x.a x.grid x.center x.left x.right)
    (b : Candidate x.a.B) (diff : Vec x.a.n) :
    27+guardCost+((84+60*rowBits x.a x.grid)*x.a.n+45+updateCost x.a b diff)+61+GroupView.rowCost x.a.n+91+3 ≤ 2*x.fee := by
  have h := report_price spec reached
  have guard : guardCost=85 := by decide
  unfold updateCost
  rw [update_payload_length,guard]
  unfold ScanPacket.fee GroupView.rowCost enterOps leaveOps
  ring_nf at h ⊢
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Execution
