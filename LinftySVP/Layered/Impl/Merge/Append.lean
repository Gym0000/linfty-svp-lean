import LinftySVP.Layered.Impl.Merge.Difference
import LinftySVP.Layered.Impl.Merge.Geometry

/-! After a successful list guard, append one complete canonical difference
at the old output length and increment the length once. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Difference
open Algorithm Structured Kit Model Coordinates
open Machine (Reg)

private theorem high_clear {p n j : ℕ} (hi : 256 < j) (apart : j < p ∨ p+2*n ≤ j) : j ∉ writes p n := by
  simp only [writes,scratch,cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    cellRange,Finset.mem_Ico,not_or,show ctl = 256 from rfl]
  omega

private theorem decrement {w : Window} {u : Memory} (n : ℕ) (reg : u 122 = (n+1 : ℕ))
    (one : u 13 = 1) (room : 256 < w.hi) (bound : n+1 ≤ w.hi) :
    Steps w (.atom (.sub 122 122 13)) u (u.update 122 n) 1 := by
  have ww : bits ((n:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w bound
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have run := Steps.atom (w := w) (m := u) (.sub (122 : Reg) 122 13) (by simp [Named.Op.lower]) (by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,reg,one,ww,wo]; omega)
  simpa [Named.Op.lower,bank,Op.eval,reg,one] using run

private theorem loop {w : Window} (B : ℕ) {n} (x y : Vec n) (m : Memory) (p q dest : ℕ)
    (cx : Key.Row m p x) (cy : Key.Row m q y) (xp : m 120 = p) (yp : m 121 = q) (op : m 123 = dest)
    (remain : m 122 = n) (zero : m 12 = 0) (one : m 13 = 1) (hp : 256 < p) (hq : 256 < q)
    (pr : p+2*n ≤ dest) (qr : q+2*n ≤ dest) (room : dest+2*n ≤ w.hi)
    (bx : ∀ j, Width (x j) B) (by' : ∀ j, Width (y j) B) (wide : 2*B+1 ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.countdown 122 body) m z k ∧ k ≤ (33+24*B)*n+3 ∧
      SameOutside (writes dest n) m z ∧ Key.Row z dest (x-y) := by
  have bankOK : ctl < w.hi := by change 256 < _; omega
  induction n generalizing m p q dest with
  | zero =>
    have trace := Steps.whileDone (r := (122 : Reg)) (m := m) (body := .seq body (.atom (.sub 122 122 13)))
      (by change ¬0 < m 122; omega) bankOK (by change bits (m 122) ≤ _; rw [remain]; exact Nat.zero_le _)
    exact ⟨_,3,trace,by simp,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide)) 1,
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,j,it,jc,f,up,uq,ud,coord⟩ := step (x 0) (y 0) B p q dest (by simpa using cx 0)
      (by simpa using cy 0) xp yp op zero one hp hq (by omega) (by omega) (by omega) (bx 0) (by' 0) wide
    let first := cells ∪ insert 106 GCD.scratch ∪ ({103,105,123,dest,dest+1} : Finset ℕ)
    have outside (a : ℕ) (low : a ∉ scratch) (ne : a ≠ dest ∧ a ≠ dest+1) : a ∉ first := by
      simp only [first,scratch,cells,GCD.scratch,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_union,not_or,show ctl = 256 from rfl] at *; omega
    have rc := (f 122 (by
      simp [cells,GCD.scratch,show ctl = 256 from rfl]; omega)).trans remain
    have unit := (f 13 (outside 13 (by decide) (by omega))).trans one
    have dec := decrement (w := w) n rc unit bankOK (by omega)
    let t := (u.update 122 (n : ℤ)).update ctl 1
    have keep (a : ℕ) (ac : a ≠ 122 ∧ a ≠ 256) : t a = u a := by
      simp [t,Finsupp.update_apply,show ctl = 256 from rfl,ac.1,ac.2]
    have outHead : Key.Cell t dest (x 0-y 0) :=
      ⟨(keep _ (by omega)).trans coord.num,(keep _ (by omega)).trans coord.den⟩
    have keepData (a : ℕ) (lower : 256 < a) (upper : a < dest) : t a = m a :=
      (keep _ (by omega)).trans (f a (outside a (by
        simp only [scratch,cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
          not_or,show ctl = 256 from rfl]; omega) (by omega)))
    have tailRow {v : Vec (n+1)} {a : ℕ} (row : Key.Row m a v) (low : 256 < a) (endAt : a+2*(n+1) ≤ dest) :
        Key.Row t (a+2) (Fin.tail v) := by
      intro i
      have b := row i.succ
      have ix := i.isLt
      change Key.Cell t (a+2+2*i.val) (v i.succ)
      rw [show a+2+2*i.val = a+2*i.succ.val by simp; omega]
      exact ⟨(keepData _ (by omega) (by simp; omega)).trans b.num,
        (keepData _ (by omega) (by simp; omega)).trans b.den⟩
    obtain ⟨z,k,rest,kc,g,out⟩ := ih (Fin.tail x) (Fin.tail y) t (p+2) (q+2) (dest+2)
      (tailRow cx hp pr) (tailRow cy hq qr) ((keep 120 (by decide)).trans up) ((keep 121 (by decide)).trans uq)
      ((keep 123 (by decide)).trans ud) (by simp [t,Finsupp.update_apply,show ctl = 256 from rfl])
      ((keep 12 (by decide)).trans ((f 12 (outside _ (by decide) (by omega))).trans zero))
      ((keep 13 (by decide)).trans unit) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i => bx i.succ) (fun i => by' i.succ)
    have trace := Steps.whileMore (r := (122 : Reg)) (m := m) (by change 0 < m 122; omega) bankOK
      (by change bits (m 122) ≤ _; rw [remain]; exact Rank.address_word w (by omega)) (it.seq dec) rest
    have inc : first ⊆ writes dest (n+1) := by
      intro a ha
      simp only [first,writes,scratch,cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        cellRange,Finset.mem_Ico,show ctl = 256 from rfl] at *; omega
    have node : SameOutside (writes dest (n+1)) m t :=
      ((f.mono inc).update (Finset.mem_union_left _ (by decide)) _).update (Finset.mem_union_left _ (by decide)) 1
    have inc' : writes (dest+2) n ⊆ writes dest (n+1) := by
      intro i hi
      rcases Finset.mem_union.mp hi with bank|cell
      · exact Finset.mem_union_left _ bank
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp cell
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    refine ⟨_,_,trace,by rw [Nat.mul_succ]; omega,node.trans (g.mono inc'),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,Pi.sub_apply]
      exact ⟨(g _ (high_clear (by omega) (.inl (by omega)))).trans outHead.num,
        (g _ (high_clear (by omega) (.inl (by omega)))).trans outHead.den⟩
    · simpa [Fin.tail,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out j

/-- The post-guard entry uses the saved output base and old retained count.
The frame contains all prior retained words and both complete input rows. -/
theorem steps {w : Window} {m : Memory} {n} (x y : Vec n) (B p q out len : ℕ)
    (cx : Key.Row m p x) (cy : Key.Row m q y) (xp : m 55 = p) (yp : m 70 = q) (op : m 62 = out)
    (dim : m 40 = n) (stride : m 41 = (2*n : ℕ)) (length : m 63 = len) (zero : m 12 = 0) (one : m 13 = 1)
    (hp : 256 < p) (hq : 256 < q) (pr : p+2*n ≤ out) (qr : q+2*n ≤ out)
    (room : out+len*(2*n)+2*n ≤ w.hi) (lenFit : len ≤ w.hi)
    (bx : ∀ j, Width (x j) B) (by' : ∀ j, Width (y j) B) (wide : 2*B+1 ≤ (w.env 0).width) :
    let dest := out+len*(2*n)
    ∃ z k, Steps w Machine.appendDifference m z k ∧ k ≤ (33+24*B)*n+9 ∧
      SameOutside (insert 63 (writes dest n)) m z ∧ z 63 = (len+1 : ℕ) ∧ Key.Row z dest (x-y) := by
  let dest := out+len*(2*n)
  let seed : Ops := [Machine.mov 120 55,Machine.mov 121 70,Machine.mov 122 40,
    .mul 123 63 41,.add 123 62 123]
  let tr : List Words.Instruction := [.add 120 55 12 p 0,.add 121 70 12 q 0,.add 122 40 12 n 0,
    .mul 123 63 41 len (2*n),.add 123 62 123 out (len*(2*n))]
  let d : Finset ℕ := {120,121,122,123}
  have ok : Words.valid w d tr m := by
    simp [tr,d,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,
      Words.Instruction.value,Finsupp.update_apply,xp,yp,op,dim,stride,length,zero] <;> omega
  obtain ⟨safe,wr,eqn⟩ := Words.trace (by change 256 < _; omega) ok
  let u := evalBlock seed m
  change u = _ at eqn
  have before : SameOutside d m u := evalBlock_frame wr
  have st : u 120 = p ∧ u 121 = q ∧ u 122 = n ∧ u 123 = dest := by
    rw [eqn]; simp [tr,dest,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply]
  have high {i : ℕ} (bound : 256 < i) := before i (by simp [d]; omega)
  obtain ⟨z,k,run,cost,fr,result⟩ := loop B x y u p q dest
    (fun i => ⟨(high (by omega)).trans (cx i).num,(high (by omega)).trans (cx i).den⟩)
    (fun i => ⟨(high (by omega)).trans (cy i).num,(high (by omega)).trans (cy i).den⟩)
    st.1 st.2.1 st.2.2.2 st.2.2.1 ((before 12 (by decide)).trans zero) ((before 13 (by decide)).trans one)
    hp hq (by dsimp [dest]; omega) (by dsimp [dest]; omega) room bx by' wide
  have old (a : ℕ) (low : a < 256) (ne : a ∉ scratch) : z a = m a :=
    (fr a (by simp [writes,cellRange,ne]; omega)).trans (before a (by
      simp only [scratch,cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at ne
      simp only [d,Finset.mem_insert,Finset.mem_singleton,not_or]; omega))
  have l := (old 63 (by decide) (by decide)).trans length
  have oneZ := (old 13 (by decide) (by decide)).trans one
  have wl : addressBits len ≤ _ := Rank.address_word w lenFit
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have add := Steps.atom (w := w) (m := z) (.add (63 : Reg) 63 13) (by simp [Named.Op.lower]) (by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,l,oneZ,wl,wo]; omega)
  have path := (Steps.block seed safe).seq (run.seq (add.seq (Steps.skip w _)))
  have sub : d ⊆ writes dest n := (show d ⊆ scratch by decide).trans Finset.subset_union_left
  refine ⟨_,_,path,by change 5+(k+(1+0)) ≤ _; omega,
    (((before.mono sub).trans fr).mono (show writes dest n ⊆ insert 63 (writes dest n) from Finset.subset_insert ..)).update
      (a := 63) (by simp) _,by simp [Named.Op.lower,bank,Op.eval,l,oneZ],?_⟩
  change Key.Row (z.update 63 (z 63+z 13)) dest (x-y)
  intro i
  refine ⟨?_,?_⟩
  · rw [Finsupp.update_apply,if_neg (show dest+2*i.val ≠ 63 by omega)]
    exact (result i).num
  · rw [Finsupp.update_apply,if_neg (show dest+2*i.val+1 ≠ 63 by omega)]
    exact (result i).den

end LinftySVP.Layered.Main.Impl.Merge.Difference
