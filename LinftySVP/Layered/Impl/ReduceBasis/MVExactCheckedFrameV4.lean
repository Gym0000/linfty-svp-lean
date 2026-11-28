import LinftySVP.Layered.Impl.ReduceBasis.MVExactRegisterBoundsV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
open Algorithm Structured Kit ArrayKernel

abbrev Table := Array Facts
def atPC (table : Table) (pc : ℕ) := table[pc]?.getD {}
def Facts.read (s : Facts) (r : ℕ) : Value := if r≤256 then s.get r else blank
theorem Facts.read_valid {s u} (h : Facts.Holds s u) (r : ℕ) : Valid (s.read r) (u r) := by
  by_cases lo : r≤256
  · simpa [Facts.read,lo] using h r lo
  · simpa [Facts.read,lo] using blank_valid (u r)

def target (s : Facts) : Instr → Option (ℕ × Value)
  | .const d v => some (d,literal v)
  | .add d a b => some (d,plus (s.read a) (s.read b))
  | .sub d a b => some (d,minus (s.read a) (s.read b))
  | .mul d a b => some (d,times (s.read a) (s.read b))
  | .ediv d _ _ | .emod d _ _ | .load d _ => some (d,blank)
  | _ => none

def writeOK (here next : Facts) (mask d : ℕ) (v : Value) :=
  !mask.testBit d && (here.set d v).supplies next

def acceptInstr (table : Table) (mask pc : ℕ) (o : Instr) : Bool :=
  let here := atPC table pc
  let next := atPC table (pc+1)
  match o with
  | .jmpPos r dst => decide (r≤256) && (here.onPositive r).supplies (atPC table dst) &&
      (here.read r .positive || here.supplies next)
  | .store r _ => here.read r .address && here.supplies next
  | .halt => true
  | _ => (target here o).any fun (d,v) => writeOK here next mask d v

def checkFrom (table : Table) (mask pc : ℕ) : Program → Bool
  | [] => true
  | o::os => acceptInstr table mask pc o && checkFrom table mask (pc+1) os

private theorem checked_get {table mask start} (P : Program) (h : checkFrom table mask start P=true)
    {k o} (hit : P[k]?=some o) : acceptInstr table mask (start+k) o=true := by
  induction P generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨now,tail⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero => obtain rfl : x=o := Option.some.inj hit; simpa using now
    | succ k => simpa only [Nat.add_assoc,Nat.add_comm 1,Nat.succ_eq_add_one] using
                  ih tail (k := k) (by simpa using hit)

private theorem write_sound {here next : Facts} {mask d : ℕ} {v : Value} {u : Memory}
    (h : here.Holds u) (ok : writeOK here next mask d v=true) {z} (value : Valid v z)
    {i : ℕ} (protectedWord : mask.testBit i=true) :
    next.Holds (u.update d z) ∧ (u.update d z) i=u i := by
  obtain ⟨free,post⟩ := Bool.and_eq_true_iff.mp ok
  have ne : i≠d := by rintro rfl; simp [protectedWord] at free
  exact ⟨Facts.weaken (Facts.write h d value) post,by simp [Finsupp.update_apply,ne]⟩

private theorem effect {table mask pc o u i} (ok : acceptInstr table mask pc o=true)
    (entry : (atPC table pc).Holds u) (hi : i≤256) (protectedWord : Nat.testBit mask i=true) :
    (atPC table (o.exec pc u).1).Holds (o.exec pc u).2 ∧ (o.exec pc u).2 i=u i := by
  have rd := Facts.read_valid entry
  cases o with
  | const d z => exact write_sound entry ok (literal_valid z) protectedWord
  | add d a b => exact write_sound entry ok (plus_valid (rd a) (rd b)) protectedWord
  | sub d a b => exact write_sound entry ok (minus_valid (rd a) (rd b)) protectedWord
  | mul d a b => exact write_sound entry ok (times_valid (rd a) (rd b)) protectedWord
  | ediv d a b => exact write_sound entry ok (blank_valid _) protectedWord
  | emod d a b => exact write_sound entry ok (blank_valid _) protectedWord
  | load d a => exact write_sound entry ok (blank_valid _) protectedWord
  | randBit d => contradiction
  | halt => exact ⟨entry,rfl⟩
  | jmpPos r dst =>
    obtain ⟨⟨reg,yes⟩,no⟩ := (by simpa only [acceptInstr,Bool.and_eq_true,decide_eq_true_eq,
      Bool.or_eq_true] using ok : (r≤256 ∧ _) ∧ (_ ∨ _))
    change (atPC table (if 0<u r then dst else pc+1)).Holds u ∧ u i=u i
    split
    · exact ⟨Facts.weaken (Facts.positive_holds entry reg (by assumption)) yes,rfl⟩
    · rcases no with key | leave
      · have pos : 1≤u r := rd r _ key
        omega
      · exact ⟨Facts.weaken entry leave,rfl⟩
  | store r a =>
    obtain ⟨ptr,next⟩ := Bool.and_eq_true_iff.mp ok
    have above : 258≤u r := rd r _ ptr
    have clean (j : ℕ) (lo : j≤256) : (u.update (u r).toNat (u a)) j=u j := by
      simp [Finsupp.update_apply,show j≠(u r).toNat by omega]
    refine ⟨Facts.weaken (u := u.update (u r).toNat (u a)) (a := atPC table pc) ?_ next,clean i hi⟩
    intro j lo
    rw [clean j lo]
    exact entry j lo

private theorem one {table mask P} (check : checkFrom table mask 0 P=true) {s z : State}
    (hit : z∈(step P s).support) {i : ℕ} (hi : i≤256) (protectedWord : Nat.testBit mask i=true)
    (entry : (atPC table s.pc).Holds s.mem) :
    (atPC table z.pc).Holds z.mem ∧ z.mem i=s.mem i := by
  unfold step FasterSVP.RAM.step at hit
  split at hit
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact ⟨entry,rfl⟩
  · split at hit
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact ⟨entry,rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact ⟨entry,rfl⟩
    · rename_i d fetch
      have bad := checked_get P check fetch
      contradiction
    · rename_i o _ _ fetch
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit
      exact effect (by simpa using checked_get P check fetch) entry hi protectedWord

theorem run_frame {table mask P} (check : checkFrom table mask 0 P=true) (fuel : ℕ) {s z : State}
    (hit : z∈(run P fuel s).support) {i : ℕ} (hi : i≤256) (keep : Nat.testBit mask i=true)
    (entry : (atPC table s.pc).Holds s.mem) : z.mem i=s.mem i := by
  induction fuel generalizing s with
  | zero => obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; rfl
  | succ k ih =>
    obtain ⟨mid,first,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hit
    obtain ⟨next,same⟩ := one check first hi keep entry
    exact (ih rest next).trans same

/-- A verified instruction invariant sharpens the write frame of the very
same bounded numerical return, including the stores reached inside loops. -/
theorem steps_frame {t w u v k table mask} (st : Steps w t u v k)
    (check : checkFrom table mask 0 (fragment ctl (lowered t) 0)=true)
    (entry : (atPC table 0).Holds u) {i : ℕ} (hi : i≤256) (keep : Nat.testBit mask i=true) :
    v i=u i := by
  let P := fragment ctl (lowered t) 0
  let s : State := ⟨0,u,false,0,0⟩
  obtain ⟨z,mem,_,_,go⟩ := st s rfl
  have ret := (go P rfl (At.self P) (lowered t).size (by simp [s])).run
  exact mem ▸ run_frame check k (s := s) (z := z) (by rw [ret]; simp) hi keep entry

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
