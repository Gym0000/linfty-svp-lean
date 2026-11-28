import LinftySVP.Layered.Impl.Merge.WireRun
import LinftySVP.Layered.Impl.Merge.SetupLoop

/-! Start, all reports, and the physical return packet share one Returning.
Only the conditional resource proof needs the sharp width bound supplied by reduction correctness. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Original
open Algorithm Structured Kit Model LoopExit WireRun

def source (A : Instance) := Model.merge A.a.S A.d A.level A.xs A.ys
def model (A : Instance) := mapC (encode A) (source A)
def fuel (A : Instance) := SetupLoop.charge A+(SetupLoop.fuel A+copyCap A)

private theorem map_pay {α β : Type} (f : α → β) (k : ℕ) (x : Comp α) :
    mapC f (Comp.pay k x)=Comp.pay k (mapC f x) := by unfold mapC Comp.pay; rw [Comp.bind_assoc]

private theorem reserve_ok {α : Type} (budget setup : ℕ) (body : ℕ → Comp (Answer α)) (ok : setup ≤ budget) :
    reserved budget setup body=Comp.pay setup (body (budget-setup)) := by rw [reserved,guardWork_def,ite_eq_left ok]

theorem model_eq (A : Instance) {red} (call : A.callable red) :
    model A = Comp.pay (Costs.setupFee A) (mapC (encode A) (SetupLoop.model A)) := by
  have fit := A.req.listsFit_of_domain red call.1
  have allowed := @setupFee_le A.n A.a.S A.xs.length A.ys.length fit.1 fit.2
  unfold model source
  rw [Schedule.model A (WireFacts.scale call.1).1.le,reserve_ok _ _ _ allowed,map_pay]
  rfl

private theorem reserve_support {α : Type} (M : Comp α) (fee : ℕ) {x k} (h : (x,k) ∈ M.dist.support) :
    (x,fee+k) ∈ (Comp.pay fee M).dist.support :=
  VisitLaw.lift_cost (Comp.tick fee) (fun _ => M) (x:=()) (by simp [Comp.tick]) h

private theorem attach (A : Instance) {a b : Text} {m v : Memory} (k K fee credit : ℕ) (M : Comp (List ℤ))
    (steps : Steps A.w a m v k) (f : SameOutside (footprint A.w) m v) (budget : k+credit ≤ fee)
    (tail : Path A b v K M credit) : Nonempty (Path A (.seq a b) m (k+K) (Comp.pay fee M) 0) := by
  let mid (z : Memory) := z=v
  let first := Prime.Execution.deterministic steps (fun _ => ()) mid rfl () rfl
  let atMem (z : Memory) (h : mid z) : Path A b z K M credit := (show z=v from h) ▸ tail
  let next (z : Memory) (h : mid z) := (atMem z h).path.weaken le_rfl (post:=final A m)
    (fun _ hz => ⟨(show SameOutside (footprint A.w) m z from (show z=v from h) ▸ f).trans hz.1,hz.2⟩)
  let p := first.seq (g:=fun _ => M.value) next
  let exec : Prime.Execution A.w (.seq a b) m (k+K) (Comp.pay fee M).value (readPacket A.w) (final A m) :=
    {p with distribution := fun st hs => (p.distribution st hs).trans ((PMF.pure_bind ..).trans (Comp.value_pay fee M).symm)}
  refine ⟨⟨exec,?_⟩⟩
  intro rate L st hs on limit z hz
  obtain ⟨x,hx,h,y,hy,rfl⟩ := members (g:=fun _ => M.value) first next (s:=st) (z:=z) hs hz
  have pc := first.exec.return_pc st hs x hx
  have go := first.exec.running st hs on x hx
  change st.pc+((lowered a).size+(lowered b).size) ≤ L at limit
  have prep := first.time L st hs on (by omega) x hx
  obtain ⟨j,cj,cost⟩ := (atMem _ h).paid rate L x.2 rfl go (by omega) y hy
  refine ⟨fee+j,reserve_support M fee (x:=readPacket A.w y.2.mem) (k:=j) cj,?_⟩
  have bank := Nat.mul_le_mul_left (A.w.unit L) budget
  simp only [Nat.zero_add,Nat.mul_add] at bank cost ⊢
  omega

theorem run (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance) {red}
    (call : A.callable red) (sz : A.size) {m : Memory} (packet : PacketData A.w A.req.payload m)
    (left : A.xs ≠ []) (right : A.ys ≠ []) : Nonempty (Path A (code s) m (fuel A) (model A) 0) := by
  have fit := A.req.listsFit_of_domain red call.1
  obtain ⟨v,k,run,start,f,init⟩ := Begin.steps m packet sz call.1 call.2 left right
  obtain ⟨loop⟩ := SetupLoop.run s ad guard A call sz init
  obtain ⟨tail⟩ := WireRun.tail s A sz fit.2 loop
  have price := Costs.setup_price A call
  change SetupLoop.charge A+Costs.setupBound A+Costs.row A*(A.xs.length+1)+40 ≤ Costs.setupFee A at price
  change k ≤ SetupLoop.charge A at start
  have room : k+(Costs.setupFee A-SetupLoop.charge A) ≤ Costs.setupFee A :=
    by omega
  let M := mapC (encode A) (SetupLoop.model A)
  obtain ⟨p⟩ := attach A k (SetupLoop.fuel A+copyCap A) (Costs.setupFee A) (Costs.setupFee A-SetupLoop.charge A) M run f room tail
  rw [model_eq A call]
  refine ⟨⟨p.path.weaken (Nat.add_le_add_right start _) (fun _ z => z),p.paid⟩⟩

end LinftySVP.Layered.Main.Impl.Merge.Original
