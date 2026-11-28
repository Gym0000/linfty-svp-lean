import LinftySVP.Layered.Impl.ReduceBasis.MVPopSelect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def writes : Finset ℕ := locals 152 ∪ {154,216,217}
def visitWrites : Finset ℕ := (writes.erase 148).erase 149
theorem visit_sub : visitWrites⊆writes := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
def whenPending {m d} (B : Mat m d) (t : Point m) (r : Run (Best d)) (i : ℕ) (z : Coeff d) :=
  r >>= fun x => C5.arithmetic (width B+pwidth t+zwidth z) (select x i (C5.score B t z) z)
def update {m d} (B : Mat m d) (t : Point m) (r : Run (Best d)) (i : ℕ) : Option (Coeff d × Bool) → Run (Best d)
  | some (z,true) => whenPending B t r i z
  | _ => r >>= fun x => paid 2 x

theorem pendingPrefix {m d B t p s tp a} (input : @Prices m d B t p s tp a) (z : Coeff d) (slot : ℕ)
    (cell : a 150=(slot : ℤ)) (vec : CoeffAt a (slot+1) z) :
    let n := C5.width B+pwidth t+zwidth z
    ∃ g, Physical (seqs [op (.add 151 150 one),scoreCode target 151,coeffWidth 151 139,
      block [.add widthArg wb wt,.add widthArg widthArg 139],charge]) a g ∧
      SameOutside ((locals 110 ∪ {139,151,154}) ∪ billWrites) a g ∧ g 151=((slot+1 : ℕ) : ℤ) ∧
      Rational.Pair g 108 (C5.score B t z) ∧ ∀ {ops pk}, Ledger a ops pk → Ledger g (ops+arithmeticFee n) (max pk n) := by
  intro n
  let set : I := .add 151 150 one
  let b := (set.lower bank 0).eval a false
  obtain ⟨start, ab⟩ := Physical.atomFrame set a 151
  have ptr : b 151=((slot+1 : ℕ) : ℤ) := by simp [b,set,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cell,input.literals.2.1]
  have bsrc := input.keep ab (by decide) (by decide)
  have mat : MetricInput B t z target 151 p s tp (slot+1) b :=
    ⟨bsrc.matrix,bsrc.point,vec.keep (by decide : 256≤257) (ab.mono (by decide)),bsrc.ptr,ptr,bsrc.literals⟩
  obtain ⟨c,score,bc,val⟩ := score_path B t z target 151 mat (by decide) (by decide)
  have ctx := bsrc.keep bc (by decide) (by decide)
  have vC := (mat.vector.keep (by decide : 110≤257) bc)
  have cp := (bc _ (by decide)).trans ptr
  obtain ⟨g,fees,cg,paid⟩ := Face.metricFee 151 z vC cp ctx.matrix.columns ctx.literals ctx.basisWidth ctx.pointWidth
  have ac : SameOutside (locals 110 ∪ {151}) a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  exact ⟨g,start.seq (score.seq fees),(ac.mono (by decide)).trans (cg.mono (by decide)),(cg _ (by decide)).trans cp,
    keepPair cg (by decide) (by decide) val,fun cash => paid (cash.keep ac (by decide) (by decide))⟩

theorem pending_path {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (i slot : ℕ) {p s tp a}
    (input : Prices B t p s tp a) (high : 257<slot) (cell : a 150=(slot : ℤ))
    (ix : a 148=(i : ℤ)) (vec : CoeffAt a (slot+1) z) (r : Run (Best d))
    (old : Selected a r.out) (meter : Ledger a r.localOps r.peak) :
    ∃ b, Physical pending a b ∧ SameOutside visitWrites a b ∧ Selected b (whenPending B t r i z).out ∧
      Ledger b (whenPending B t r i z).localOps (whenPending B t r i z).peak := by
  obtain ⟨g,run,ag,zp,val,paid⟩ := pendingPrefix input z slot cell vec
  have current := selected_keep old ag (by decide) (by decide) (by decide) (by decide) (by decide)
  have ctx := input.keep ag (by decide) (by decide)
  obtain ⟨u,select,gu,ans⟩ := select_path g r.out current (by omega : 257<slot+1) ((ag _ (by decide)).trans ix)
    zp val (vec.keep (by decide : 256≤257) (ag.mono (by decide))) ctx.literals
  exact ⟨u,Physical.append (ys := [selectCode]) run (select.seq (Physical.skip _)),
    (ag.mono (by decide)).trans (gu.mono (by decide)),ans,(paid meter).keep gu (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
