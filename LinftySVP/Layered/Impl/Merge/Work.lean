import LinftySVP.Layered.Impl.Merge.Bank
import LinftySVP.Layered.Impl.Merge.ListGuard

/-! Both setup and ordinary reports pass through the real work guard.
The returned bank is sufficient for the next query, including a denial. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Work
open Algorithm Structured Kit Model
open Machine (Reg)

theorem restored_pins {A m z} (old : Bank.Pins A m)
    (kept : ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 63 → r.val ≠ 66 → z r.val = m r.val)
    (r0 : z 12 = 0) (r1 : z 13 = 1) (r2 : z 14 = 2) (r3 : z 15 = 3) : Bank.Pins A z := by
  intro i hi
  have set : Bank.slots ⊆ ({12,13,14,15} : Finset ℕ) ∪ (Machine.savedRegs.map Fin.val).toFinset := by decide
  rcases Finset.mem_union.mp (set hi) with low|bank
  · simp only [Finset.mem_insert,Finset.mem_singleton] at low
    rcases low with rfl|rfl|rfl|rfl <;> first | exact r0 | exact r1 | exact r2 | exact r3
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp bank)
    subst i
    have ne (v : ℕ) (not : v ∉ Bank.slots) : r.val ≠ v := fun eq => not (eq ▸ hi)
    exact (kept r hr (ne 44 (by decide)) (ne 63 (by decide)) (ne 66 (by decide))).trans (old _ hi)

def requested (A : Instance) (setup : Bool) := if setup then setupFee A.n A.a.S A.xs.length A.ys.length else overhead A.n A.a.S
def flag (setup : Bool) : ℤ := if setup then 1 else 0
def status (x fee : ℕ) : ℤ := if fee ≤ x then 0 else -5
def writes (A : Instance) := ({25,ctl} : Finset ℕ) ∪ (GuardRound.writes A.child A.b ∪ GuardBranches.workWrites)

private theorem query {w : Window} (setup : Bool) (m : Memory) (fee : ℕ) (raw : m 65 = flag setup)
    (f : m (if setup then 46 else 45) = fee) (zero : m 12 = 0) (reg : 256 < w.hi) (width : fee.size ≤ (w.env 0).width) :
    ∃ z k, Steps w Machine.query m z k ∧ k ≤ 4 ∧ SameOutside ({25,ctl}:Finset ℕ) m z ∧ z 25 = fee := by
  let src : Reg := if setup then 46 else 45
  have feeW : addressBits fee ≤ _ := width
  have srcR : m src.val = fee := by cases setup <;> exact f
  have sl := src.isLt.trans reg
  have safe : safeOp w m ((Machine.mov 25 src).lower bank 0) := by
    simp [Machine.mov,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero,srcR,feeW,show bits (0:ℤ)=0 from rfl]; omega
  have op : Steps w (.atom (Machine.mov 25 src)) m (m.update 25 fee) 1 := by
    simpa [Machine.mov,Named.Op.lower,bank,Op.eval,srcR,zero] using
      Steps.atom (w := w) (m := m) (Machine.mov 25 src) (by simp [Machine.mov,Named.Op.lower]) safe
  have keep : SameOutside ({25,ctl}:Finset ℕ) m (m.update 25 fee) := (SameOutside.refl _ m).update (by decide) _
  cases setup with
  | false =>
    have off : m 65 = 0 := raw
    exact ⟨_,4,Steps.ifFalse (r := (65:Reg)) (m := m) (by change ¬ 0 < m 65; omega) reg (off ▸ Nat.zero_le _) op,
      le_rfl,keep.update (by decide) 1,by simp [show ctl=256 from rfl,Finsupp.update_apply]⟩
  | true =>
    have on : m 65 = 1 := raw
    exact ⟨_,2,Steps.ifTrue (r := (65:Reg)) (m := m) (by change 0 < m 65; omega) reg
      (on ▸ Rank.address_word w (by omega : 1 ≤ w.hi)) op,by decide,keep,by simp⟩

abbrev budgetText (s : Image) :=
  Named.Stmt.seq prepareMergeBudget (.seq (s.call .mergeBudget (s.part .guard)) receiveMergeBudget)

theorem ten (A : Instance) (sz : A.size) : 10 ≤ (A.w.env 0).width := by
  have unit : Scalar.base A.a ≤ (A.w.env 0).width := by simpa only [pow_zero,Nat.one_mul] using Scalar.room A.a sz (n:=0) (by decide)
  apply le_trans _ unit
  unfold Scalar.base; omega

private theorem reg_width {w : Window} {m : Memory} (r : Reg) (v : ℕ) (member : r ∈ Machine.savedRegs)
    (get : m r.val = (v:ℤ)) (ok : Bank.Widths w m) : v.size ≤ (w.env 0).width := by
  have h := ok r member
  rw [get] at h
  exact h

private theorem chooseFee (mode : Bool) (m : Memory) (w : Window) (ordinary initial : ℕ)
    (a : m 45 = ordinary) (b : m 46 = initial) (h : Bank.Widths w m) :
    m (if mode then 46 else 45) = (↑(if mode then initial else ordinary):ℤ) ∧
      (if mode then initial else ordinary).size ≤ (w.env 0).width := by
  cases mode with
  | false => exact ⟨a,reg_width 45 ordinary (by decide) a h⟩
  | true => exact ⟨b,reg_width 46 initial (by decide) b h⟩

private theorem priced (A : Instance) (setup : Bool) (m : Memory) (live : Bank.Live A m) :
    m (if setup then 46 else 45) = (requested A setup : ℤ) ∧
      (requested A setup).size ≤ (A.w.env 0).width := by
  have get45 := live.pins 45 (by decide)
  have get46 := live.pins 46 (by decide)
  simp only [Bank.value] at get45 get46
  unfold requested
  exact chooseFee setup m A.w _ _ get45 get46 live.widths

private theorem widths_after {w : Window} {m z : Memory} (x fee : ℕ) (h : Bank.Widths w m)
    (old : m 44 = (x:ℤ)) (bal : z 44 = (GuardBranches.balance x fee:ℕ)) (tag : z 66 = status x fee)
    (ten : 10 ≤ (w.env 0).width)
    (same : ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 66 → z r.val = m r.val) : Bank.Widths w z := by
  intro r hr
  by_cases n44 : r.val = 44
  · rw [n44,bal]; have le : GuardBranches.balance x fee ≤ x := by unfold GuardBranches.balance; split <;> omega
    exact (Nat.size_le_size le).trans (reg_width 44 x (by decide) old h)
  by_cases n66 : r.val = 66
  · rw [n66,tag]; unfold status; split <;> exact (by decide : _ ≤ 10).trans ten
  rw [same r hr n44 n66]; exact h r hr

private theorem invoke (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code)
    (A : Instance) {red} (call : A.callable red) (sz : A.size) (m : Memory) (live : Bank.Live A m)
    (x fee : ℕ) (balance : m 44 = x) (amount : m 25 = fee) (fw : fee.size ≤ (A.w.env 0).width) :
    ∃ z k, Steps A.w (budgetText s) m z k ∧ k ≤ 195 ∧
    SameOutside (GuardRound.writes A.child A.b ∪ GuardBranches.workWrites) m z ∧ Bank.Live A z ∧
    z 3 = GuardBranches.live x fee ∧ z 44 = (GuardBranches.balance x fee : ℕ) ∧ z 66 = status x fee ∧
    ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 66 → z r.val = m r.val := by
  have cf := A.child_fit sz
  have room := A.split sz (A.req.listsFit_of_domain red call.1).2
  have wt := ten A sz
  obtain ⟨z,k,run,kc,f,pkt,go,bal,t,keep,z0,z1,z2,z3⟩ := GuardBranches.work_call s ad guard
    (a := A.a) (c := A.child) x fee m live.packet cf.1 cf.2.1 (cf.1.symm ▸ cf.2.2) room.2.2.2.2.1
    (live.pins 64 (by decide)) (live.pins 12 (by decide)) (live.pins 13 (by decide)) (live.pins 15 (by decide))
    balance amount (reg_width 44 x (by decide) balance live.widths) fw wt live.widths
  have tag : z 66 = status x fee := by by_cases en : fee ≤ x <;> simpa [GuardCallPath.reply,status,en] using t
  have same (r : Reg) (mem : r ∈ Machine.savedRegs) (n44 : r.val ≠ 44) (n66 : r.val ≠ 66) := keep r mem n66 n44
  exact ⟨_,_,run,kc,f,⟨pkt,restored_pins live.pins (fun r hr n44 _ n66 => same r hr n44 n66) z0 z1 z2 z3,
    widths_after x fee live.widths balance bal tag wt same⟩,go,bal,tag,same⟩

theorem steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) (setup : Bool) (m : Memory) (h : Bank.Live A m)
    (phase : m 65 = flag setup) (x : ℕ) (budget : m 44 = x) :
    let fee := requested A setup
    ∃ z k, Steps A.w (.seq Machine.query (budgetText s)) m z k ∧ k ≤ 199 ∧ SameOutside (writes A) m z ∧
      Bank.Live A z ∧ z 3 = GuardBranches.live x fee ∧ z 44 = (GuardBranches.balance x fee : ℕ) ∧
      z 66 = status x fee ∧ ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 66 → z r.val = m r.val := by
  let fee := requested A setup
  obtain ⟨pay,fw⟩ := priced A setup m h
  have reg : 256 < A.w.hi := by have := h.packet.room; have := A.w.above; omega
  obtain ⟨u,i,head,ic,f,word⟩ := query (w := A.w) setup m fee phase pay (h.pins 12 (by decide)) reg fw
  have same (r : Reg) (hr : r ∈ Machine.savedRegs) : u r.val = m r.val :=
    f _ (Finset.disjoint_left.mp (by decide) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)))
  have live : Bank.Live A u := ⟨StartBank.packet h.packet (f.mono (by decide)),Bank.pins_keep h.pins f (by decide),
    fun r hr => (same r hr).symm ▸ h.widths r hr⟩
  obtain ⟨z,j,run,jc,fr,done,flag,bal,reason,kept⟩ := invoke s ad guard A call sz u live x fee
    ((f 44 (by decide)).trans budget) word fw
  exact ⟨_,_,head.seq run,Nat.add_le_add ic jc,(f.mono Finset.subset_union_left).trans (fr.mono Finset.subset_union_right),
    done,flag,bal,reason,fun r hr n44 n66 => (kept r hr n44 n66).trans (same r hr)⟩

end LinftySVP.Layered.Main.Impl.Merge.Work
