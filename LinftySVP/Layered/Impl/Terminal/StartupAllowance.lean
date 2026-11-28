import LinftySVP.Layered.Impl.Terminal.ScanCursor
import LinftySVP.Layered.Impl.Terminal.ModelScanOpening

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Search.Terminal

theorem reservation_formula (x : ScanPacket) (gs : List (Gr x)) :
    reservation x gs=((flatten x gs).length+gs.length)*(scanReserve x.a.n+21) := by
  induction gs with
  | nil => simp [reservation,flatten]
  | cons gr gs ih =>
    change (1+(items x gr).length)*(scanReserve x.a.n+21)+reservation x gs=_
    rw [ih]; simp only [flatten,List.flatMap_cons,List.length_append,List.length_cons]; ring

theorem groups_fit (x : ScanPacket) (gs : List (Gr x)) (plan : gs.Sublist (groupsOf x)) :
    gs.length ≤ (flatten x gs).length := by
  induction gs with
  | nil => exact le_rfl
  | cons gr gs ih =>
    have pos := not_empty x (plan.subset List.mem_cons_self)
    have smaller := ih ((List.sublist_cons_self ..).trans plan)
    simp only [flatten,List.flatMap_cons,List.length_append,List.length_cons]
    change gs.length ≤ (gs.flatMap (items x)).length at smaller
    omega

theorem startup_price (x : ScanPacket) (eq : (flatten x (groupsOf x)).length=x.total) :
    16+1+Bootstrap.queryBound x.a x.original+guardCost+(directoryFuel x.a x.total+23)+102+2+3+
      (16*x.a.n+12)+reservation x (groupsOf x) ≤ (1+x.total)*x.fee := by
  let pot := (1+x.total)*scanReserve x.a.n
  let budget := (1+x.total)*x.fee
  have first := Bootstrap.first_query_price x.a x.original
  change 8*(16+1+Bootstrap.queryBound x.a x.original+guardCost+3) ≤ x.fee at first
  have dir := Occurrences.directory_price x.a x.total
  change 4*directoryFuel x.a x.total ≤ budget at dir
  have small := reserve_small x.a.n x.a.S
  change 16*scanReserve x.a.n ≤ x.fee at small
  have high : 16*pot ≤ budget := by simpa only [pot,budget,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left (1+x.total) small
  have base : scanReserve x.a.n ≤ pot := Nat.le_mul_of_pos_left _ (by omega)
  have cost : x.fee ≤ budget := Nat.le_mul_of_pos_left _ (by omega)
  have rows := (groups_fit x (groupsOf x) (List.Sublist.refl _)).trans eq.le
  have rate : 21 ≤ scanReserve x.a.n := by unfold scanReserve; omega
  have count : (flatten x (groupsOf x)).length+(groupsOf x).length ≤ 2*(1+x.total) := by omega
  have bound := Nat.mul_le_mul count (by omega : scanReserve x.a.n+21 ≤ 2*scanReserve x.a.n)
  have reserve : reservation x (groupsOf x) ≤ 4*pot := by
    rw [reservation_formula]; exact bound.trans_eq (by dsimp only [pot]; ring)
  have copy : 23+102+2+3+(16*x.a.n+12) ≤ scanReserve x.a.n := by unfold scanReserve; omega
  change _ ≤ budget
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Execution
