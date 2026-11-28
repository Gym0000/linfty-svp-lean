import LinftySVP.Layered.Impl.Leaf.Limit

/-! Deterministic scans and memory preservation for the leaf workspace. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Control

open Algorithm Structured Kit Constructors Resources ResourceRulesReturning

def RegisterOp (ctl : ℕ) : Op → Prop
  | .store _ _ => False
  | op => op.writeAddress 0 ≤ ctl

def RegisterText (ctl : ℕ) : Stmt → Prop
  | .skip => True
  | .atom op => RegisterOp ctl op
  | .seq a b | .ifPos _ a b => RegisterText ctl a ∧ RegisterText ctl b
  | .whilePos _ a => RegisterText ctl a

instance (ctl : ℕ) (op : Op) : Decidable (RegisterOp ctl op) := by
  cases op <;> simp only [RegisterOp, Op.writeAddress] <;> infer_instance

private def decideRegisterText (ctl : ℕ) (t : Stmt) : Decidable (RegisterText ctl t) :=
  match t with
  | .skip => isTrue trivial
  | .atom op => inferInstanceAs (Decidable (RegisterOp ctl op))
  | .seq a b | .ifPos _ a b => @instDecidableAnd _ _ (decideRegisterText ctl a) (decideRegisterText ctl b)
  | .whilePos _ a => decideRegisterText ctl a

instance (ctl : ℕ) (t : Stmt) : Decidable (RegisterText ctl t) := decideRegisterText ctl t

private theorem write_high {t : Stmt} {ctrl limit base : ℕ}
    (regs : RegisterText limit t) {e : Structured.Event} (he : e ∈ locations ctrl t base)
    (m : Memory) {i : ℕ} (hi : limit < i) (apart : ctrl ≠ i) : e.writeAddress m ≠ some i := by
  induction t generalizing base with
  | skip => simp [locations] at he
  | atom op =>
    have eq : e = .op op := by simpa [locations] using he
    subst e
    cases op <;> simp_all [RegisterText, RegisterOp, Op.writeAddress, Event.writeAddress] <;> omega
  | seq a b ha hb =>
    rcases List.mem_append.mp he with h | h
    · exact ha regs.1 h
    · exact hb regs.2 h
  | ifPos r a b ha hb =>
    simp only [locations, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, false_or, or_assoc] at he
    rcases he with h | h | h | h | h
    · simp [h, Event.writeAddress]
    · exact hb regs.2 h
    · simpa [h, Event.writeAddress, Op.writeAddress] using apart
    · simp [h, Event.writeAddress]
    · exact ha regs.1 h
  | whilePos r body ih =>
    simp only [locations, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h
    · simp [h, Event.writeAddress]
    · simpa [h, Event.writeAddress, Op.writeAddress] using apart
    · simp [h, Event.writeAddress]
    · exact ih regs h
    · simpa [h, Event.writeAddress, Op.writeAddress] using apart
    · simp [h, Event.writeAddress]

theorem registers_keep {w : Window} {t : Text} {m u : Memory} {k limit i : ℕ}
    (regs : RegisterText limit (lowered t)) (path : Steps w t m u k)
    (high : limit < i) (apart : ctl ≠ i) : u i = m i := by
  let s : State := {mem := m, pc := 0, halted := false, time := 0, peak := 0}
  obtain ⟨z, hz, _, _, traced⟩ := path s rfl
  have place : At (compileWith ctl (lowered t)) s.pc (fragment ctl (lowered t) s.pc) := by
    rw [compileWith_eq_fragment]
    exact (At.self _).left
  have hm : z ∈ (run (compileWith ctl (lowered t)) k s).support := by
    rw [(traced _ rfl place _ le_rfl).run]
    simp
  rw [← hz]
  apply compile_frame ctl (lowered t) k s z i _ hm
  intro j hj st hst e he
  rcases List.mem_append.mp (List.mem_of_getElem? he) with h | h
  · exact write_high regs h st.mem high apart
  · have eq : e = .stop := by simpa using h
    simp [eq, Event.writeAddress]

theorem scan {w : Window} {body : Text} {r : Fin 256} {d : Finset ℕ}
    {I : ℕ → Memory → Prop} {B : ℕ}
    (bankRoom : ctl < w.hi) (control : ctl ∈ d)
    (counter : ∀ (i j : ℕ) m, I i m → m r.val = (j : ℤ) → bits (j : ℤ) ≤ (w.env 0).width)
    (transfer : ∀ i m, I i m → I i (m.update ctl 1))
    (bodyStep : ∀ i j m, I i m → m r.val = (j+1 : ℕ) →
      ∃ u k, Steps w body m u k ∧ k ≤ B ∧ SameOutside d m u ∧ I (i+1) u ∧ u r.val = j)
    (j i : ℕ) (m : Memory) (start : I i m) (left : m r.val = (j : ℤ)) :
    ∃ u k, Steps w (.whilePos r body) m u k ∧ k ≤ 3+j*(B+3) ∧
      SameOutside d m u ∧ I (i+j) u ∧ u r.val = 0 := by
  have different : r.val ≠ ctl := r.isLt.ne
  induction j generalizing m i with
  | zero =>
    refine ⟨_,3,Steps.whileDone (by (rw [left]; simp)) bankRoom (left ▸ counter i 0 m start left),
      by simp,(SameOutside.refl _ _).update control 1,?_,?_⟩
    · simpa using transfer i m start
    · simpa [Finsupp.update_apply,different] using left
  | succ j ih =>
    obtain ⟨u,k,path,kb,frame,post,left'⟩ := bodyStep i j m start left
    let v := u.update ctl 1
    have read : v r.val = (j : ℤ) := by simpa [v,Finsupp.update_apply,different] using left'
    obtain ⟨z,s,rest,sb,frame',last,zero⟩ := ih (i+1) v (transfer (i+1) u post) read
    have wide := counter i (j+1) m start left
    refine ⟨z,1+k+2+s,Steps.whileMore (by (rw [left]; positivity)) bankRoom (left ▸ wide) path rest,
      ?_,(frame.update control 1).trans frame',?_,zero⟩
    · rw [Nat.succ_mul]; omega
    · simpa only [Nat.add_assoc,Nat.add_comm 1 j,Nat.succ_eq_add_one] using last

def bankABI : Finset ℕ := {0,1,2,257}

theorem keep_packet {w : Window} {xs : List ℤ} {m u : Memory}
    (p : PacketData w xs m) (bank : ∀ r ∈ bankABI, u r = m r)
    (cells : ∀ r, w.ptr ≤ r → r < w.ptr+xs.length+1 → u r = m r) :
    PacketData w xs u :=
  ⟨(bank 0 (by decide)).trans p.base, (bank 1 (by decide)).trans p.brkReg,
    (bank 2 (by decide)).trans p.top, (bank 257 (by decide)).trans p.brk, p.room,
    (cells w.ptr le_rfl (by omega)).trans p.head,
    fun i hi => (cells (w.ptr+1+i) (by omega) (by omega)).trans (p.word i hi)⟩

end LinftySVP.Layered.Main.Impl.Leaf.Control
