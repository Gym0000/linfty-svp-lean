import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.UpdateP
import LinftySVP.Layered.Impl.Terminal.CompleteSimulation

/-! # Query and guard search of one iteration, indexed

The legacy `priced_query` with the concrete guard replaced by the frozen
`.reportBudget` call contract (`budget_callP`). The postcondition relates the
returned memory to the entry memory, as the legacy `Budget.ReturnState`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination
open Main.Impl.Terminal.Termination.ScanPacket (budget_room fee_affordable)

/-- The data of the terminal loop that never changes. The packet window `x.w`
is the virtual window; the descriptor stash and the caller's frame are in `R`. -/
structure Ctx (s : Image) (L : ℕ) (x : ScanPacket) : Prop where
  budget : s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget
  update : s.CallAt .reportUpdate
  limit : s.limit ≤ L
  math : ReductionSpec s.base.image.reduction
  reportWords : ReportWordsBound s.base.image.reduction
  available : s.base.image.available s.base.image.reduction x.req x.w
  sized : sized x.w x.a 8 x.req.payload
  fits : x.Fits
  hiG : x.w.hi+6 ≤ (s.prices.window x.a).hi
  wdG : x.w.width ≤ (s.prices.window x.a).width
  rootHi : x.w.hi ≤ (rootWindow x.a).hi
  rootW : x.w.width ≤ (rootWindow x.a).width

theorem Ctx.baseLimit {s : Image} {L x} (c : Ctx s L x) : s.base.image.limit ≤ L :=
  (le_max_right _ _).trans c.limit

/-- Entry facts of a query: the wallet, the live flag and the selected price cell. -/
structure QueryIn (x : ScanPacket) (R : HProp) (report : Bool) (left fee : ℕ) (m : Memory) : Prop where
  own : Owns x.w R m
  wallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) left m
  cap : left ≤ Wcap x.a.n x.a.S
  live : m 4 = 1
  mode : m (x.s+4) = (if report then 2 else 1)
  feeCell : report = true → m (x.s+8) = fee
  setupCell : report = false → m (x.s+27) = fee

theorem priced_queryP {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x)
    (R : HProp) (report : Bool) (left fee : ℕ) (fw : fee ≤ Wcap x.a.n x.a.S) (lw : left ≤ Wcap x.a.n x.a.S)
    {ι : Type} (Pre : ι → Memory → Prop) (hpre : ∀ i m, Pre i m → QueryIn x R report left fee m) :
    PSim (s.prices.window x.a) L (.seq (lowered terminalQuery) (lowered (budgetSearch s))) Pre
      (fun _ => 27+guardCost) (fun _ => 0)
      (fun _ m u => Owns x.w R u ∧
        Budget.ReturnState x.req x.w x.c x.areas.incumbent (2*x.a.n) left fee m u) := by
  have room := x.budget_room c.sized; have low := c.fits.low; have sp := c.fits.spill_limit
  have split := c.fits.split; have top := c.fits.parent
  have base := x.w.above
  let G := s.prices.window x.a
  -- the query, deterministic
  let mid : ι → Memory → Memory → Prop := fun _ m t =>
    SameOutside Query.writes m t ∧ BudgetPre x.w R x.req x.areas.incumbent (2*x.a.n) left fee t
  have s1 : PSim G L (lowered terminalQuery) Pre (fun _ => 27) (fun _ => 0) mid := by
    refine PSim.ofPath 27 fun i m hm => ?_
    obtain ⟨own,h,_,live,mode,feeCell,setupCell⟩ := hpre i m hm
    obtain ⟨t,j,query,b,f,child,count,price⟩ := Query.pending_path (w := x.w)
      (len := x.req.payload.length) (c := x.c.ptr) (left := left) (fee := fee) (setup := fee) report
      h.base (Packet.head h.packet) live h.child h.balance mode feeCell setupCell
      (by change x.s+27 < x.c.ptr; omega) top (lw.trans room.2.2)
      (by simpa only [ite_self] using fw.trans room.2.2)
    have reg (i : ℕ) (hi : i ≤ 2) := f i (by interval_cases i <;> decide)
    have heap (i : ℕ) (hi : 257 < i) := f i (by simp [Query.writes,show ctl=256 by rfl]; omega)
    have frame : Query.writes ⊆ footprint x.w :=
      (by decide : Query.writes ⊆ Finset.range 258).trans Finset.subset_union_left
    refine ⟨t,j,enlarge (by have := c.hiG; omega) c.wdG query,b,by simpa using b,f,
      own.step (f.mono frame),⟨(reg 0 (by decide)).trans h.base,(reg 1 (by decide)).trans h.breakReg,
        (reg 2 (by decide)).trans h.top,fun i hi => (heap _ (by omega)).trans (h.packet i hi),
        (heap x.s low).trans h.child,(heap (x.s+1) (by omega)).trans h.incumbent,
        (heap (x.s+2) (by omega)).trans h.sizeReg,(heap (x.s+3) (by omega)).trans h.balance⟩,
      child,count,by simpa using price⟩
  -- the guard search
  have s2 := budget_callP s c.budget (p := x.req) rfl c.available c.sized
    (by have := c.hiG; omega) c.wdG c.baseLimit R left fee x.areas.incumbent (2*x.a.n) lw fw
    room.2.1 room.1 (by omega) (by omega) (ι := ι × Memory)
    (fun im t => Pre im.1 im.2 ∧ mid im.1 im.2 t) (fun _ _ h => h.2.2)
  refine PSim.seq s1 s2 fun i m t hm ht => ⟨(i,m),⟨hm,ht⟩,by simp [guardCost_eq],?_⟩
  rintro u ⟨own,ret⟩
  obtain ⟨f,_⟩ := ht
  have heap (i : ℕ) (hi : 257 < i) := f i (by simp [Query.writes,show ctl=256 by rfl]; omega)
  refine ⟨own,⟨ret.input,?_,ret.balance,ret.incumbent,ret.count,ret.statusReg,
    ret.flagReg,ret.parent,ret.breakReg,ret.top⟩⟩
  intro i lo hi ne
  exact (ret.saved i lo hi ne).trans (heap _ (by change x.s ≤ i at lo; omega))

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
