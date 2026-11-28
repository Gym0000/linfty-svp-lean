import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellFlowStep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
open Algorithm Structured Kit ArrayKernel RegisterBounds

abbrev Chart := ℕ → Bool → Option Info

def edgeOK (chart : Chart) (pc : ℕ) (s : Info) (o : Instr) (e : Edge) :=
  (chart e.pc e.lane).any e.info.supplies && stageOK (Stage.atPC pc) (Stage.atPC e.pc) s o

def cellOK (chart : Chart) (mask pc : ℕ) (o : Instr) (lane : Bool) :=
  (chart pc lane).all fun s => allowed pc s mask o && (edges pc lane s o).all (edgeOK chart pc s o)

def rowOK (chart : Chart) (mask pc : ℕ) (o : Instr) :=
  cellOK chart mask pc o false && cellOK chart mask pc o true

def checkFrom (chart : Chart) (mask : ℕ) : ℕ → Program → Bool
  | _, [] => true
  | pc, x::xs => rowOK chart mask pc x && checkFrom chart mask (pc+1) xs

private theorem checked_get {c mask pc} (P : Program) (ok : checkFrom c mask pc P=true)
    {k o} (hit : P[k]?=some o) : rowOK c mask (pc+k) o=true := by
  induction P generalizing k pc with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero => obtain rfl : x=o := Option.some.inj hit; simpa using head
    | succ k => simpa only [Nat.add_assoc,Nat.add_comm 1,Nat.succ_eq_add_one] using
                  ih tail (k := k) (by simpa using hit)

def At (c : Chart) (pc : ℕ) (u : Memory) :=
  (Stage.atPC pc).Holds u ∧ ∃ k s, c pc k=some s ∧ Info.Holds s u

private theorem cell {c : Chart} {pc o mask lane s} (row : rowOK c mask pc o=true)
    (entry : c pc lane=some s) : allowed pc s mask o=true ∧
    (edges pc lane s o).all (edgeOK c pc s o)=true := by
  have h : cellOK c mask pc o lane=true := by
    cases lane
    · exact (Bool.and_eq_true_iff.mp row).1
    · exact (Bool.and_eq_true_iff.mp row).2
  simpa only [cellOK,entry,Option.all_some,Bool.and_eq_true] using h

private theorem effect {c pc o mask u i} (row : rowOK c mask pc o=true) (h : At c pc u)
    (live : o≠.halt) (lo : i≤256) (hi : mask.testBit i=true) :
    At c (o.exec pc u).1 (o.exec pc u).2 ∧ (o.exec pc u).2 i=u i := by
  obtain ⟨aux,lane,s,entry,holds⟩ := h
  obtain ⟨valid,ok⟩ := cell row entry
  refine ⟨?_,frame_step valid holds aux lo hi⟩
  obtain ⟨e,hit,loc,post⟩ := successor valid holds aux live (lane := lane)
  obtain ⟨cover,okAux⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok e hit)
  rw [←loc]
  refine ⟨(stage_sound (pc := pc) okAux aux holds (store_high valid holds aux)),e.lane,?_⟩
  cases next : c e.pc e.lane with
  | none => rw [next] at cover; contradiction
  | some f => exact ⟨f,rfl,Info.weaken post (by simpa [next] using cover)⟩

private theorem step_frame {c mask P} (ok : checkFrom c mask 0 P=true) {a z : State}
    (hit : z∈(step P a).support) (h : At c a.pc a.mem) {i : ℕ} (lo : i≤256) (hi : mask.testBit i=true) :
    At c z.pc z.mem ∧ z.mem i=a.mem i := by
  unfold step FasterSVP.RAM.step at hit
  split at hit
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact ⟨h,rfl⟩
  · split at hit
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact ⟨h,rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact ⟨h,rfl⟩
    · rename_i d fetch
      obtain ⟨_,_,_,entry,_⟩ := h
      have bad := (cell (by simpa using checked_get P ok fetch) entry).1
      contradiction
    · rename_i o _ _ fetch
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit
      exact effect (by simpa using checked_get P ok fetch) h (by assumption) lo hi

theorem run_frame {c mask P} (ok : checkFrom c mask 0 P=true) (fuel : ℕ) {a z : State}
    (hit : z∈(run P fuel a).support) (h : At c a.pc a.mem) {i : ℕ} (lo : i≤256) (hi : mask.testBit i=true) :
    z.mem i=a.mem i := by
  induction fuel generalizing a with
  | zero => obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; rfl
  | succ k ih =>
    obtain ⟨mid,first,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hit
    obtain ⟨inv,eq⟩ := step_frame ok first h lo hi
    exact (ih rest inv).trans eq

theorem protects {t P c} (ok : checkFrom c holesMask 0 (numericInstructions t)=true)
    (entry : ∀ u, P u → At c 0 u) : KeepsControls t P := by
  intro w u v k h st i keep
  let p := fragment ctl (lowered t) 0
  let a : State := ⟨0,u,false,0,0⟩
  obtain ⟨z,mem,_,_,go⟩ := st a rfl
  have ret := (go p rfl (Algorithm.Structured.At.self p) (lowered t).size (by simp [a])).run
  exact mem ▸ run_frame (P := p) ok k (a := a) (z := z) (by rw [ret]; simp) (entry u h)
    (hole_bit keep).1 (hole_bit keep).2

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
