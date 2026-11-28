import LinftySVP.Layered.Impl.Terminal.Reservation

/-! Final actual reload before the first reportBudget call. The amount in
register 10 and the balance in register 9 are the original model arguments. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit

def argWrites : Finset ℕ := {7,9,10,45,245}
private def loadTrace (s no val : ℕ) (dst : Fin 256) : List Merge.Words.Instruction :=
  [.lit 245 no,.add 245 244 245 s no,.load dst 245 (s+no) val]

theorem first_arguments {w : Window} {m : Memory} (s c work fee total : ℕ)
    (ptr : m 244=s) (one : m 241=1) (child : m s=c) (balance : m (s+3)=work)
    (storedFee : m (s+8)=fee) (count : m (s+30)=total)
    (low : 257 < s) (slots : s+30 < c) (room : c ≤ w.hi) (cw : total+1 ≤ w.hi)
    (ww : work ≤ w.hi) (fw : fee ≤ w.hi) :
    let u := evalBlock finalQueryOps m
    Steps w (block finalQueryOps) m u 14 ∧ SameOutside argWrites m u ∧
      u 7=(c : ℤ) ∧ u 9=(work : ℤ) ∧ u 10=(((total+1)*fee : ℕ) : ℤ) := by
  let tr : List Merge.Words.Instruction := loadTrace s 0 c 7 ++ loadTrace s 3 work 9 ++
    loadTrace s 30 total 10 ++ loadTrace s 8 fee 45 ++ [.add 10 10 241 total 1,.mul 10 10 45 (total+1) fee]
  have ok : Merge.Words.valid w argWrites tr m := by
    simp (disch := omega) [tr,loadTrace,argWrites,Merge.Words.valid,Merge.Words.Instruction.legal,
      Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply, *] <;> (repeat' apply And.intro) <;>
      first | omega | ((repeat' split) <;> omega)
  obtain ⟨safe,frame,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w finalQueryOps m at safe
  change writesIn argWrites finalQueryOps m at frame
  change evalBlock finalQueryOps m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [eqn]
  simp [tr,loadTrace,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply]

theorem original_arguments {a : Input} {red : Reduction} {d : GridData a.n} {z xs ys b w m}
    (dom : (Request.terminal (a := a) d z xs ys b).domain red)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) :
    let p := Request.terminal (a := a) d z xs ys b
    let s := w.ptr+p.payload.length+1
    let c := childWindow p w (Site.spill p)
    let fee := overhead a.n a.S
    PriceCells a s m → m 244=s → m 241=1 → m (s+30)=((xs.length+ys.length : ℕ) : ℤ) →
    let u := evalBlock finalQueryOps m
    Steps w (block finalQueryOps) m u 14 ∧ SameOutside argWrites m u ∧
      u 7=(c.ptr : ℤ) ∧ u 9=(Wcap a.n a.S : ℤ) ∧ u 10=(((1+xs.length+ys.length)*fee : ℕ) : ℤ) ∧
      guardWork (Wcap a.n a.S) ((1+xs.length+ys.length)*fee) = .ok (Wcap a.n a.S-(1+xs.length+ys.length)*fee) := by
  intro p s c fee cells ptr one count u
  have cap := p.listsFit_of_domain red dom
  have above := w.above
  have sh : 257 < s := by dsimp [s]; omega
  have cr : c.ptr=s+page a.n a.S := by simp [c,s,childWindow,Window.atOffset,Site.spill,p]
  have room : s+page a.n a.S ≤ w.hi := by have := sz.1; dsimp [s,p]; omega
  have wk := (Query.budget_le_page a.n a.S).trans (by omega : page a.n a.S ≤ w.hi)
  have amount := first_reservation a.n a.S xs.length ys.length cap.1 cap.2
  have fp : 0 < fee := Implementation.ClosureThreshold.price_pos ..
  have fsmall : fee ≤ w.hi :=
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 1+xs.length+ys.length)).trans amount).trans wk
  have bounded := ((Nat.le_mul_of_pos_right (1+xs.length+ys.length) fp).trans amount).trans wk
  have gap := Machine.workspace_room a cap.1 cap.2
  simp only [Machine.used,Machine.fixedSlots] at gap
  obtain ⟨run,frame,child,balance,price⟩ := first_arguments (w := w) s c.ptr (Wcap a.n a.S) fee _
    ptr one (cr.symm ▸ cells.child) cells.balance cells.fee count sh (by omega) (by omega)
    (by omega) wk fsmall
  exact ⟨run,frame,child,balance,by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using price,first_guard dom⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
