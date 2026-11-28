import LinftySVP.Layered.Impl.ReduceBasis.MVWalkIterationCostV2

/-! One walk iteration is paid by its own model fee: the face scan by the
face work (plus eight instructions when the facet list is empty, as in the
rank-zero recursion), and everything else, together with sixteen further
control instructions, by the single arithmetic debit of the step width. The
target's words are bounded through `t = x - Bz`, so a long target that
nearly cancels does not escape the charge. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel

theorem width_neg {x : ℚ} {W : ℕ} (h : Rational.Width x W) : Rational.Width (-x) W :=
  ⟨by simpa [Rat.neg_num,FasterSVP.RAM.bits] using h.num,by simpa [Rat.neg_den] using h.den⟩

theorem overhead_le (m d W P z₁ z₂ s : ℕ) (hm : m≤W) (hd : d≤W) (hP : P≤W) (h₁ : z₁≤W) (h₂ : z₂≤W)
    (hs : s≤W) (floor : 3≤W) :
    residualTime m d (residualWidth d W)+1+pointTime m P+
      (SlideMemory.vectorFee d z₁+SlideMemory.vectorFee d z₂+(26+5*s))+(14+17*d)+(64+16*s+32*d) ≤ arithmeticFee W := by
  have mono : residualTime m d (residualWidth d W)+1+pointTime m P+
      (SlideMemory.vectorFee d z₁+SlideMemory.vectorFee d z₂+(26+5*s))+(14+17*d)+(64+16*s+32*d) ≤
      residualTime W W (residualWidth W W)+1+pointTime W W+
        (SlideMemory.vectorFee W W+SlideMemory.vectorFee W W+(26+5*W))+(14+17*W)+(64+16*W+32*W) := by
    unfold residualTime rowTime rowOperandLimit residualWidth rowWidth pointTime SlideMemory.vectorFee SlideMeasure.cost
    gcongr
  apply mono.trans
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le floor
  unfold residualTime rowTime rowOperandLimit residualWidth rowWidth pointTime SlideMemory.vectorFee SlideMeasure.cost
    arithmeticFee
  ring_nf
  omega

theorem iteration_paid {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (vec : CoeffAt a zp z) (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ))
    (cash : Ledger a ops pk) :
    Executed.count iteration a+(64+16*n.size+32*d) ≤ fee B t V n z+(if V=[] then 8 else 0) := by
  let x := t+position B z
  let r := choice B t V z
  let W := arg B x n z r.out.2
  have wbW : C5.width B≤W := by dsimp [W,arg]; omega
  have wzW : zwidth z≤W := by dsimp [W,arg]; omega
  have wxW : pwidth x≤W := by dsimp [W,arg]; omega
  have vW : zwidth r.out.2≤W := by dsimp [W,arg]; omega
  have nW : n.size≤W := by dsimp [W,arg]; omega
  have mW : m≤W := by have := wbW; unfold C5.width at this; omega
  have dW : d≤W := by have := wbW; unfold C5.width at this; omega
  have floor : 3≤W := by
    have one : 1≤zwidth z := by unfold zwidth; omega
    have two : 1≤zwidth r.out.2 := by unfold zwidth; omega
    have three : 1≤C5.width B := by unfold C5.width; omega
    dsimp [W,arg]; omega
  have tW (i : Fin m) : Rational.Width (t i) (residualWidth d W) := by
    have sum := width_plus (point_word x i wxW) (width_neg (position_width B z i wbW wzW))
    have eq : x i+-(position B z i)=t i := by simp [x]
    rw [eq] at sum
    exact sum
  have cnt := iteration_count h z vec k ops pk left cash (residualWidth d W)
    (by unfold residualWidth; omega) (by unfold residualWidth; omega) tW
  have room := overhead_le m d W (pwidth x) (zwidth z) (zwidth r.out.2) n.size mW dW wxW wzW vW nW floor
  have wk : r.work=r.localOps := by simp [Run.work,r,choice,Face.no_calls]
  change Executed.count iteration a ≤ residualTime m d (residualWidth d W)+1+pointTime m (pwidth x)+
    (r.work+(if V=[] then 8 else 0))+
    (SlideMemory.vectorFee d (zwidth z)+SlideMemory.vectorFee d (zwidth r.out.2)+(26+5*n.size))+(14+17*d) at cnt
  change _ ≤ r.localOps+arithmeticFee W+_
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
