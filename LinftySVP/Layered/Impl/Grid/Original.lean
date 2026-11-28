import LinftySVP.Layered.Impl.Grid.Gate
import LinftySVP.Layered.Impl.Grid.Frontend

/-! A single stopping witness for the original packet and fixed code, also
for a reduction selector with no geometric specification. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Original
open Algorithm Structured Model Kit Constructors Resources ResourceRulesReturning
open scoped Classical
open private Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.areaEnd from LinftySVP.Layered.Impl.Candidate

variable {r : Reduction} {a : Input}
def ceiling (j : Call r a) := Frontend.fuel a+MatrixCore.fuel a.n+Gate.fuel j

private theorem same_text : Link.Equiv (.seq (.seq Frontend.code MatrixCore.code) Gate.guard) Grid.code := by
  intro pc
  simp only [Grid.code,Machine.sequence,List.foldr_cons,List.foldr_nil,Frontend.code,Initial.code,MatrixCore.code,
    Gate.guard,MeshChoice.code,Link.fragment_seq,Link.size_seq,Link.fragment_skip,Link.size_skip,
    Nat.add_zero,List.append_nil,List.append_assoc,Nat.add_assoc]
  rfl

private theorem core_owned (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload) :
    MatrixCore.writes (j.base w) a.n ⊆ footprint w := by
  have size := Layout.room (show 1 ≤ j.levels by unfold Call.levels; cases j.mode <;> decide) fit
  let b := j.base w
  change b+4*(a.n*a.n)+5*a.n ≤ w.hi at size
  have above : w.ptr≤b := by unfold b Call.base Layout.scratch; omega
  intro i hi
  simp [MatrixCore.writes,Workspace.writes,Clear.writes,GramRun.writes,Coefficients.factorWrites,
    GramRun.gramAddr,GramRun.top,Candidate.IntegerPreimage.gramAddr,Candidate.IntegerPreimage.areaEnd,footprint] at hi ⊢
  have gm : GramRun.gramAddr (j.base w) a.n=j.base w+a.n*a.n+a.n := rfl
  have endp : GramRun.top (j.base w) a.n=j.base w+4*(a.n*a.n)+2*a.n := rfl
  have eq : j.base w=b := rfl
  omega

theorem exists_original (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload)
    (m : Memory) (packet : PacketData w j.payload m) :
    Nonempty (Prime.Execution w Grid.code m (ceiling j) (Gate.law j) (readPacket w) (Tail.End w m)) := by
  obtain ⟨u,i,front,ci,ff,state⟩ := Frontend.run j w fit.2 m packet
  obtain ⟨v,k,mat,ck,fm,next⟩ := MatrixCore.run j w fit u state
  obtain ⟨last⟩ := Gate.exists_execution j w fit v next
  have head := (front.toSteps (MatrixCore.price fit.2 le_rfl)).seq mat
  have frame := (ff.mono (Frontend.owned w)).trans (fm.mono (core_owned j w fit))
  let all := RunLink.text same_text (Prime.Execution.before head last)
  exact ⟨all.weaken (by unfold ceiling; omega) (fun u good => good.prepend frame)⟩

def fromMemory (j : Call r a) (w : Window) (m : Memory) (pre : (j.port w).entry m) :
    Prime.Execution w Grid.code m (ceiling j) (Gate.law j) (readPacket w) (Tail.End w m) :=
  Classical.choice (exists_original j w (Call.input pre).1 m (Call.input pre).2)

def certificate (j : Call r a) (w : Window) : Certificate Grid.code (j.port w) where
  exec := Prime.Execution.select (t := Grid.code) (fun m h => (fromMemory j w m h).exec)
  ceiling := ceiling j
  bounded s h := (Prime.Execution.select_bound (t := Grid.code) _ s h).le.trans ((fromMemory j w s.mem h).bounded s rfl)

theorem law_at (j : Call r a) (w : Window) {s : State} (h : (j.port w).entry s.mem) :
    ((certificate j w).exec.law s) = ((fromMemory j w s.mem h).exec.law s) :=
  Prime.Execution.select_law (t := Grid.code) (fun m hm => (fromMemory j w m hm).exec) s h

theorem distribution (j : Call r a) (w : Window) (spec : ReductionSpec r) (s : State)
    (h : (j.port w).entry s.mem) :
    ((certificate j w).exec.law s).map (fun z => readPacket w z.2.mem) = ((j.port w).model ()).value := by
  rw [law_at j w h,(fromMemory j w s.mem h).distribution s rfl,Gate.law]
  exact ite_eq_right ((j.reduced.valid spec).2 : j.data.gamma.basis.det≠0)

theorem returned (j : Call r a) (w : Window) {s : State} (h : (j.port w).entry s.mem)
    {z : ℕ × State} (hz : z ∈ ((certificate j w).exec.law s).support) : Tail.End w s.mem z.2.mem := by
  rw [law_at j w h] at hz
  exact (fromMemory j w s.mem h).after s rfl z hz

theorem represented (j : Call r a) (w : Window) (s : State) (F : HProp)
    (pre : holds ((j.port w).pre () ∗ F) s.mem) {z : ℕ × State} (hz : z ∈ ((certificate j w).exec.law s).support) :
    holds ((j.port w).post (readPacket w z.2.mem) ∗ F) z.2.mem := by
  have ret := returned j w ⟨(),holds_left pre⟩ hz
  exact replaceSlice pre (fun _ hp => packet_domain hp.2) ret.frame ret.packet.packet

theorem prefixes (j : Call r a) (w : Window) (L : ℕ) :
    FragmentPrefix (certificate j w).exec ((j.port w).pre ()) L (w.env L) := by
  intro prog s F pre live placed place cells width hc hw
  have entry : (j.port w).entry s.mem := ⟨(),holds_left pre⟩
  rw [law_at j w entry]
  exact (fromMemory j w s.mem entry).prefix L prog s rfl live placed place cells width hc hw

theorem time_ceiling (j : Call r a) (w : Window) (L : ℕ) {s : State} (entry : (j.port w).entry s.mem)
    (live : s.halted=false) (place : s.pc+(lowered Grid.code).size ≤ L) {z : ℕ × State}
    (hz : z ∈ ((certificate j w).exec.law s).support) : z.2.time ≤ s.time+w.unit L*ceiling j := by
  rw [law_at j w entry] at hz
  exact (fromMemory j w s.mem entry).time L s rfl live place z hz

end LinftySVP.Layered.Main.Impl.Grid.Original
