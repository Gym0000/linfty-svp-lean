import LinftySVP.Layered.Impl.Merge.HalfOpen

/-! Row-wise execution of the full geometric test. Both coordinates of the
condition are evaluated for every dimension, also after the first rejection. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Geometry
open Algorithm Structured Kit Model Coordinates
open Machine (Reg)
open scoped Classical

def writes := cells ∪ HalfOpen.scratch ∪ {122}

structure Radii (m : Memory) (r s : Key.Radius) : Prop where
  zero : m 12 = 0
  one : m 13 = 1
  num : m 51 = r.num
  den : m 52 = r.den
  bigNum : m 53 = s.num
  bigDen : m 54 = s.den

theorem Radii.keep {m z r s} (h : Radii m r s) (same : SameOutside writes m z) : Radii z r s :=
  ⟨(same 12 (by decide)).trans h.zero,(same 13 (by decide)).trans h.one,
    (same 51 (by decide)).trans h.num,(same 52 (by decide)).trans h.den,
    (same 53 (by decide)).trans h.bigNum,(same 54 (by decide)).trans h.bigDen⟩

structure RadiusWidths (r s : Key.Radius) (B : ℕ) : Prop where
  num : r.num.size ≤ B
  den : r.den.size ≤ B
  bigNum : s.num.size ≤ B
  bigDen : s.den.size ≤ B

def passes (r s : Key.Radius) (x y : ℚ) := Inside r (minus x y) (common x y) ∧ Inside s (plus x y) (common x y)
abbrev body := Machine.chain [block Machine.coordinate,Machine.testBound 103 51 52,Machine.testBound 104 53 54]

theorem step {w : Window} {m : Memory} (r s : Key.Radius) (x y : ℚ) (B p q : ℕ) (radius : Radii m r s)
    (left : Key.Cell m p x) (right : Key.Cell m q y) (lp : m 120 = p) (rp : m 121 = q)
    (lx : 256 < p) (ly : 256 < q) (px : p+2 ≤ w.hi) (py : q+2 ≤ w.hi)
    (bx : Width x B) (by' : Width y B) (bs : RadiusWidths r s B) (wide : 4*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w body m z k ∧ k ≤ 37 ∧ SameOutside (cells ∪ HalfOpen.scratch) m z ∧
      z 120 = (p+2 : ℕ) ∧ z 121 = (q+2 : ℕ) ∧ z 3 = if passes r s x y then m 3 else 0 := by
  obtain ⟨cross,fr,up,uq,sub,add,den⟩ := Coordinates.run x y p q B left right lp rp radius.one lx ly px py bx by' (by omega)
  obtain ⟨wm,wp,wd⟩ := bounds x y bx by'
  have room : 256 < w.hi := by omega
  have both : 2*(2*B+1)+3 ≤ (w.env 0).width := by omega
  have r0 := radius.keep (fr.mono (show cells ⊆ writes from Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨v,j,small,jc,f,start⟩ := HalfOpen.steps (w := w) 103 51 52 r (minus x y) (common x y) (2*B+1)
    sub r0.num r0.den den (by decide) r0.zero r0.one room wm (wd.trans (by omega))
    (bs.num.trans (by omega)) (bs.den.trans (by omega)) both
  have r1 := r0.keep (f.mono (show HalfOpen.scratch ⊆ writes from Finset.subset_union_right.trans Finset.subset_union_left))
  obtain ⟨z,k,big,kc,g,out⟩ := HalfOpen.steps (w := w) 104 53 54 s (plus x y) (common x y) (2*B+1)
    ((f 104 (by decide)).trans add) r1.bigNum r1.bigDen ((f 105 (by decide)).trans den) (by decide)
    r1.zero r1.one room wp (wd.trans (by omega)) (bs.bigNum.trans (by omega)) (bs.bigDen.trans (by omega)) both
  have later := f.trans g
  have full := cross.seq (small.seq (big.seq (Steps.skip w _)))
  refine ⟨_,_,full,by omega,(fr.mono Finset.subset_union_left).trans (later.mono Finset.subset_union_right),
    (later 120 (by decide)).trans up,(later 121 (by decide)).trans uq,?_⟩
  rw [out,start,fr 3 (by decide)]
  by_cases a : Inside r (minus x y) (common x y) <;>
    by_cases b : Inside s (plus x y) (common x y) <;> simp [passes,a,b]

theorem row_tail {m z : Memory} {p n} {x : Vec (n+1)} (row : Key.Row m p x) (high : 256 < p)
    (same : ∀ i, p ≤ i → z i = m i) : Key.Row z (p+2) (Fin.tail x) := by
  intro i
  have old := row i.succ
  change Key.Cell z (p+2+2*i.val) (x i.succ)
  rw [show p+2+2*i.val = p+2*i.succ.val by simp; omega]
  exact ⟨(same _ (by omega)).trans old.num,(same _ (by omega)).trans old.den⟩

private theorem dec {w : Window} {u : Memory} (n : ℕ) (read : u 122 = (n+1 : ℕ))
    (one : u 13 = 1) (room : 256 < w.hi) (bound : n+1 ≤ w.hi) :
    Steps w (.atom (.sub 122 122 13)) u (u.update 122 n) 1 := by
  have ww : bits ((n:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w bound
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have run := Steps.atom (w := w) (m := u) (.sub (122 : Reg) 122 13) (by simp [Named.Op.lower])
    (by simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,read,one,ww,wo]; omega)
  simpa [Named.Op.lower,bank,Op.eval,read,one] using run

private theorem loop {w : Window} (r s : Key.Radius) (B : ℕ) {n} (x y : Vec n)
    (m : Memory) (p q : ℕ) (radius : Radii m r s) (left : Key.Row m p x) (right : Key.Row m q y)
    (lp : m 120 = p) (rp : m 121 = q) (count : m 122 = n)
    (lx : 256 < p) (ly : 256 < q) (px : p+2*n ≤ w.hi) (py : q+2*n ≤ w.hi)
    (bx : ∀ i, Width (x i) B) (by' : ∀ i, Width (y i) B)
    (bs : RadiusWidths r s B) (wide : 4*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.countdown 122 body) m z k ∧ k ≤ 41*n+3 ∧ SameOutside writes m z ∧
      z 3 = if ∀ i, passes r s (x i) (y i) then m 3 else 0 := by
  have room : ctl < w.hi := by change 256 < _; omega
  induction n generalizing m p q with
  | zero =>
    have exit := Steps.whileDone (r := (122 : Reg)) (body := .seq body (.atom (.sub 122 122 13))) (m := m)
      (by change ¬0 < m 122; omega) room (by change bits (m 122) ≤ _; rw [count]; exact Nat.zero_le _)
    exact ⟨_,3,exit,by decide,(SameOutside.refl writes m).update (by decide) 1,
      by simp [show ctl = 256 from rfl,Finsupp.update_apply]⟩
  | succ n ih =>
    obtain ⟨u,j,it,jc,f,up,uq,flag⟩ := step r s (x 0) (y 0) B p q radius (by simpa using left 0)
      (by simpa using right 0) lp rp lx ly (by omega) (by omega) (bx 0) (by' 0) bs wide
    have decRun := dec (w := w) n ((f 122 (by decide)).trans count) ((f 13 (by decide)).trans radius.one) room (by omega)
    let t := (u.update 122 (n : ℤ)).update ctl 1
    have before : SameOutside writes m t := ((f.mono Finset.subset_union_left).update (by decide) _).update (by decide) 1
    have high {i : ℕ} (hi : 256 < i) := before i (by
      simp only [writes,cells,HalfOpen.scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        not_or,show ctl = 256 from rfl]; omega)
    have small {i : ℕ} (hi : i < 122) : t i = u i := by simp [t,Finsupp.update_apply,show ctl = 256 from rfl]; omega
    obtain ⟨z,k,rest,kc,g,out⟩ := ih (Fin.tail x) (Fin.tail y) t (p+2) (q+2) (radius.keep before)
      (row_tail left lx fun i hi => high (by omega)) (row_tail right ly fun i hi => high (by omega))
      ((small (by decide : 120 < 122)).trans up) ((small (by decide : 121 < 122)).trans uq)
      (by simp [t,show ctl = 256 from rfl,Finsupp.update_apply]) (by omega) (by omega) (by omega) (by omega)
      (fun i => bx i.succ) (fun i => by' i.succ)
    have trace := Steps.whileMore (r := (122 : Reg)) (m := m) (by change 0 < m 122; omega) room
      (by change bits (m 122) ≤ _; rw [count]; exact Rank.address_word w (by omega)) (it.seq decRun) rest
    refine ⟨_,_,trace,by omega,before.trans g,?_⟩
    rw [out,small (by decide : 3 < 122),flag]
    simp only [Fin.forall_fin_succ]
    by_cases head : passes r s (x 0) (y 0) <;> by_cases tail : ∀ i : Fin n, passes r s (x i.succ) (y i.succ) <;>
      simp [Fin.tail,head,tail]

/-- Exact model decision for both half-open boxes, including ties. -/
theorem steps {w : Window} {m : Memory} {n} (r s : Key.Radius) (x y : Vec n) (B p q : ℕ)
    (radius : Radii m r s) (left : Key.Row m p x) (right : Key.Row m q y)
    (lp : m 55 = p) (rp : m 70 = q) (dim : m 40 = n)
    (lx : 256 < p) (ly : 256 < q) (px : p+2*n ≤ w.hi) (py : q+2*n ≤ w.hi)
    (bx : ∀ i, Width (x i) B) (by' : ∀ i, Width (y i) B)
    (bs : RadiusWidths r s B) (wide : 4*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w Machine.geometry m z k ∧ k ≤ 41*n+7 ∧ SameOutside writes m z ∧
      z 3 = if eligible s.value r.value x y then 1 else 0 := by
  let ops : Ops := [Machine.mov 120 55,Machine.mov 121 70,Machine.mov 122 40,.const 3 1]
  let u := evalBlock ops m
  have zero := radius.zero
  have wp : addressBits p ≤ _ := Rank.address_word w (show p ≤ w.hi by omega)
  have wq : addressBits q ≤ _ := Rank.address_word w (show q ≤ w.hi by omega)
  have wn : addressBits n ≤ _ := Rank.address_word w (show n ≤ w.hi by omega)
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w ops m := by
    simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,lp,rp,dim,zero,wp,wq,wn,wo,show bits (0:ℤ)=0 from rfl]; omega
  have f : SameOutside writes m u := evalBlock_frame (ops := ops)
    (by simp [ops,Machine.mov,writesIn,writes,cells,HalfOpen.scratch,Named.Op.lower,bank,Op.writeAddress])
  have st : u 120 = p ∧ u 121 = q ∧ u 122 = n ∧ u 3 = 1 := by
    simp [u,ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lp,rp,dim,zero]
  have high {i : ℕ} (hi : 256 < i) := f i (by
    simp only [writes,cells,HalfOpen.scratch,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      not_or,show ctl = 256 from rfl]; omega)
  obtain ⟨z,k,run,cost,g,out⟩ := loop r s B x y u p q (radius.keep f)
    (fun i => ⟨(high (by omega)).trans (left i).num,(high (by omega)).trans (left i).den⟩)
    (fun i => ⟨(high (by omega)).trans (right i).num,(high (by omega)).trans (right i).den⟩)
    st.1 st.2.1 st.2.2.1 lx ly px py bx by' bs wide
  refine ⟨_,_,(Steps.block _ safe).seq (run.seq (Steps.skip w _)),by change 4+(k+0) ≤ _; omega,f.trans g,?_⟩
  simpa only [eligible_iff,passes,st.2.2.2] using out

end LinftySVP.Layered.Main.Impl.Merge.Geometry
