import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterPrice
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerDone
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Done
open Algorithm Structured Kit C5 ArrayKernel MV
open UniformPreparedLayerDone (DoneIn)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private def vectorReg : R := 151
private def widthReg : R := 139
theorem pricedStored {d p T X : ℕ} (z : Coeff d) (W ops pk : ℕ) (room : p+d≤T) (cap : 257≤T)
    (aw : T.size≤X) (words : priceWords z W ops pk≤X) :
    FragmentIn (seqs (pricedCoefficient vectorReg widthReg)) (priceRegs widthReg)
      (fun v => CoeffAt v p z ∧ v vectorReg.val=(p:ℤ) ∧ v rank.val=(d:ℤ) ∧ v wb.val=(W:ℤ) ∧ Literals v ∧ Ledger v ops pk)
      (fun u => Ledger u (ops+arithmeticFee (W+zwidth z)) (max pk (W+zwidth z))) ⟨priceSteps z W ops pk,T,X⟩ :=
  pricedAt vectorReg widthReg z W ops pk (by decide) (by decide) (by decide) (by decide) room cap aw words

def compareText := qle metric Layer.lower .skip (op (.const Layer.finished 0))
private def compareFields (q lo : ℚ) : List (ℕ × ℤ) := [(108,q.num),(109,q.den),(218,lo.num),(219,lo.den)]
noncomputable def compareBudget (q lo : ℚ) := (scalarTrace compareText (registerImage (compareFields q lo))).2

theorem compareRun {w : Window} {v : Memory} (q lo : ℚ) (value : Rational.Pair v 108 q) (bound : Rational.Pair v 218 lo)
    (cap : 257≤w.hi) (wide : (compareBudget q lo).width≤(w.env 0).width) :
    ∃ u k, Steps w compareText v u k ∧ k≤(compareBudget q lo).steps := by
  let fs := compareFields q lo
  have chk : (UniformVEnum.Scalar.check compareText (registerKeys fs)).isSome=true := by
    rw [show registerKeys fs={108,109,218,219} from rfl]; decide
  obtain ⟨U,ok⟩ := Option.isSome_iff_exists.mp chk
  have pins : ∀ p∈fs,v p.1=p.2 := by
    simp only [fs,compareFields,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨value.num, value.den, bound.num, bound.den⟩
  obtain ⟨u,k,st,fee,_⟩ := scalarIn compareText (registerImage fs) ok w ⟨(scalar_top _ _ ok).trans cap,wide⟩ v (agreeImage fs pins)
  exact ⟨u,k,st,fee⟩

noncomputable def hitWords {m d} (B : Mat m d) (z : Coeff d) (lo : ℚ) (ops pk : ℕ) :=
  max (priceWords z (width B) ops pk) (max (originWords m d (width B+zwidth z)) (compareBudget (C5.score B 0 z) lo).width)
noncomputable def hitSteps {m d} (B : Mat m d) (z : Coeff d) (lo : ℚ) (ops pk : ℕ) :=
  1+(priceSteps z (width B) ops pk+(scoreTime m d (width B+zwidth z)+(compareBudget (C5.score B 0 z) lo).steps))

def hitParts := [op (.add 151 150 one)]++pricedCoefficient 151 139++[scoreCode zero 151,compareText]

theorem occupiedRun {m d p s tb atKey T X : ℕ} (B : Mat m d) (z : Coeff d) (lo : ℚ) (A : Table d) (ops pk : ℕ)
    (geo : ScoreRoom m d p s (atKey+1) T) (endAt : atKey+1+d≤T) (aw : T.size≤X) (allow : hitWords B z lo ops pk≤X)
    (w : Window) (fit : (⟨0,T,X⟩:Budget).fits w) (v : Memory) (h : DoneIn B lo A tb p s v)
    (ptr : v 150=(atKey:ℤ)) (vec : CoeffAt v (atKey+1) z) (cash : Ledger v ops pk) :
    ∃ u k, Steps w (seqs hitParts) v u k ∧ k≤hitSteps B z lo ops pk := by
  let add : I := .add 151 150 one
  let a := (add.lower bank 0).eval v false
  have cap := geo.bank.trans fit.1
  have va : SameOutside {151} v a := (SameOutside.refl _ _).update (by decide : 151∈({151}:Finset ℕ)) _
  have hA := h.keep va (by decide) (by decide)
  have lit := h.2.2.1
  have ok : safeOp w v (add.lower bank 0) := by
    have oneW : bits (1:ℤ)≤(w.env 0).width := (Nat.size_le_size (by omega : 1≤T)).trans (aw.trans fit.2)
    simp [add,one,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ptr,lit.2.1,oneW,
      show addressBits atKey≤_ from (Nat.size_le_size (by omega : atKey≤T)).trans (aw.trans fit.2)] <;> omega
  have src : a 151=((atKey+1:ℕ):ℤ) := by simp [a,add,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,lit.2.1]
  have words : max (priceWords z (width B) ops pk) (max (originWords m d (width B+zwidth z)) (compareBudget (C5.score B 0 z) lo).width)≤X := allow
  obtain ⟨b,j,price,jf,ab,_⟩ := pricedStored z (width B) ops pk endAt geo.bank aw (le_max_left _ _ |>.trans words) w fit a
    ⟨vec.bank va (by decide),src,hA.1.columns,hA.2.1,hA.2.2.1,cash.keep va (by decide) (by decide)⟩
  have hb := hA.keep ab (by decide) (by decide)
  have vb : SameOutside (locals 256) v b := (va.mono (by decide)).trans (ab.mono (by decide))
  obtain ⟨c,k,score,kf,bc,val⟩ := originIn B z p s (atKey+1) T X (width B+zwidth z) 151 (by decide) geo aw
    (Nat.le_add_right ..) (Nat.le_add_left ..) (by omega) w fit b
    ⟨hb.1,vec.keep (by decide) vb,(ab _ (by decide)).trans src,hb.2.2.1⟩
  obtain ⟨u,l,test,lf⟩ := compareRun _ lo val (keepPair bc (by decide) (by decide) hb.2.2.2.2.2)
    cap ((by omega : (compareBudget (C5.score B 0 z) lo).width≤X).trans fit.2)
  have tail := appendSteps (xs:=pricedCoefficient 151 139) (ys:=[scoreCode zero 151,compareText]) price
    (score.seq (test.seq (Steps.skip _ _)))
  have first := Steps.atom add (by simp [add,Named.Op.lower]) ok
  refine ⟨_,_,first.seq tail,?_⟩
  change j≤priceSteps z (width B) ops pk at jf
  change k ≤ scoreTime m d (width B+zwidth z) at kf
  change 1+(j+(k+(l+0)))≤1+(priceSteps z (width B) ops pk+(scoreTime m d (width B+zwidth z)+(compareBudget (C5.score B 0 z) lo).steps))
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Done
