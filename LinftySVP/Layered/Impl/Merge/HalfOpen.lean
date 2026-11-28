import LinftySVP.Layered.Impl.Merge.Coordinates

/-! The two tests on register 108 implement the open upper and closed lower
ends by exact signed comparisons. The rejection bit is sticky across calls. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.HalfOpen
open Algorithm Structured Kit Coordinates
open Machine (Reg)

def scratch : Finset ℕ := {3,106,107,108,ctl}

private theorem reject {w : Window} (m : Memory) (test : ℤ) (value : m 108 = test)
    (width : bits test ≤ (w.env 0).width) (room : 256 < w.hi) :
    ∃ t j, Steps w (.ifPos 108 (Machine.set 3 0) .skip) m t j ∧ j ≤ 3 ∧
      SameOutside ({3,ctl} : Finset ℕ) m t ∧ t 3 = if 0 < test then 0 else m 3 := by
  by_cases h : 0 < test
  · have atom := Steps.atom (w := w) (m := m) (.const (3 : Reg) 0) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,show bits (0:ℤ)=0 from rfl]
      omega)
    have run := Steps.ifTrue (r := (108 : Reg)) (b := .skip) (m := m) (by change 0 < m 108; omega)
      room (value ▸ width) atom
    exact ⟨_,2,run,by decide,(SameOutside.refl _ m).update (a := 3) (by decide) _,
      by simp [h,Named.Op.lower,bank,Op.eval]⟩
  · exact ⟨_,3,Steps.ifFalse (r := (108 : Reg)) (m := m) (by change ¬0 < m 108; omega)
      room (value ▸ width) (Steps.skip w m),le_rfl,(SameOutside.refl _ m).update (by decide) 1,
      by simp [h,Finsupp.update_apply,show ctl = 256 from rfl]⟩

private def upper (x num den : Reg) : Ops :=
  [.mul 106 x den,.mul 107 num 105,.sub 108 106 107,.add 108 108 13]
private def lower : Ops := [.sub 108 12 107,.sub 108 108 106]

private theorem upper_run {w : Window} {m : Memory} (x num den : Reg) (r : Key.Radius) (v : ℤ) (D B : ℕ)
    (read : m x.val = v) (rn : m num.val = r.num) (rd : m den.val = r.den) (common : m 105 = D)
    (distinct : num.val ≠ 106) (one : m 13 = 1) (bankRoom : 256 < w.hi)
    (bx : bits v ≤ B) (bd : D.size ≤ B) (bn : r.num.size ≤ B) (br : r.den.size ≤ B)
    (wide : 2*B+3 ≤ (w.env 0).width) :
    let t := evalBlock (upper x num den) m
    let A := v*r.den
    let H : ℤ := (r.num : ℤ)*D
    Steps w (block (upper x num den)) m t 4 ∧ SameOutside ({106,107,108} : Finset ℕ) m t ∧
      t 106 = A ∧ t 107 = H ∧ t 108 = A-H+1 ∧
      bits A ≤ (w.env 0).width ∧ bits H ≤ (w.env 0).width ∧
      bits (A-H+1) ≤ (w.env 0).width ∧ bits (-H-A) ≤ (w.env 0).width := by
  let A := v*r.den
  let H := (r.num : ℤ)*D
  have wd : bits (D:ℤ) ≤ B := bd
  have wn : bits (r.num:ℤ) ≤ B := bn
  have wr : bits (r.den:ℤ) ≤ B := br
  have wa : bits A ≤ 2*B := (Random.bits_mul_le ..).trans (by omega)
  have wh : bits H ≤ 2*B := (Random.bits_mul_le ..).trans (by omega)
  have dif := Random.bits_sub_le A H wa wh
  have w1 : bits (1:ℤ) = 1 := rfl
  have inc := Random.bits_add_le (A-H) 1 dif (by rw [w1]; omega)
  have neg : bits (-H) ≤ 2*B := by simpa only [bits,FasterSVP.RAM.bits,Int.natAbs_neg] using wh
  have negDiff := Random.bits_sub_le (-H) A neg wa
  let tr : List Signed.Line := [.mul 106 x den v r.den,.mul 107 num 105 r.num D,
    .sub 108 106 107 A H,.add 108 108 13 (A-H) 1]
  have bd' : addressBits D ≤ B := bd
  have bn' : addressBits r.num ≤ B := bn
  have br' : addressBits r.den ≤ B := br
  dsimp only [A,H] at wa wh dif
  have ok : Signed.valid w {106,107,108} tr m := by
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.value,Signed.Line.dest,
      Refines.Arithmetic.eval,Finsupp.update_apply,A,H,distinct,read,rn,rd,common,one] <;>
      (repeat' apply And.intro) <;> first | rfl | assumption | omega
  obtain ⟨safe,touch,eqn⟩ := Signed.trace bankRoom ok
  change evalBlock (upper x num den) m = _ at eqn
  have vals : (Signed.replay tr m) 106 = A ∧ (Signed.replay tr m) 107 = H ∧
      (Signed.replay tr m) 108 = A-H+1 := by
    simp [tr,Signed.replay,Signed.Line.value,Signed.Line.put,Signed.Line.dest,Finsupp.update_apply,Refines.Arithmetic.eval,A,H]
  exact ⟨Steps.block _ safe,evalBlock_frame touch,eqn ▸ vals.1,eqn ▸ vals.2.1,eqn ▸ vals.2.2,
    wa.trans (by omega),wh.trans (by omega),inc.trans (by omega),negDiff.trans (by omega)⟩

theorem steps {w : Window} {m : Memory} (x num den : Reg) (r : Key.Radius) (v : ℤ) (D B : ℕ)
    (read : m x.val = v) (rn : m num.val = r.num) (rd : m den.val = r.den) (common : m 105 = D)
    (distinct : num.val ≠ 106) (zero : m 12 = 0) (one : m 13 = 1) (bankRoom : 256 < w.hi)
    (bx : bits v ≤ B) (bd : D.size ≤ B) (bn : r.num.size ≤ B) (br : r.den.size ≤ B)
    (wide : 2*B+3 ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.testBound x num den) m z k ∧ k ≤ 12 ∧ SameOutside scratch m z ∧
      z 3 = if Coordinates.Inside r v D then m 3 else 0 := by
  let A := v*r.den
  let H := (r.num:ℤ)*D
  let t := evalBlock (upper x num den) m
  obtain ⟨prep,fr,ta,th,test,aw,hw,tw,nw⟩ := upper_run x num den r v D B read rn rd common distinct one bankRoom bx bd bn br wide
  obtain ⟨u,j,first,jc,ff,fval⟩ := reject t (A-H+1) test tw bankRoom
  have za := (ff 106 (by decide)).trans ta
  have zh := (ff 107 (by decide)).trans th
  have zz := (ff 12 (by decide)).trans ((fr 12 (by decide)).trans zero)
  have widthH : bits (-H) ≤ (w.env 0).width := by simpa only [bits,FasterSVP.RAM.bits,Int.natAbs_neg] using hw
  let s := evalBlock lower u
  have safe : safeBlock w lower u := by
    simp [lower,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,za,zh,zz,show bits (0:ℤ)=0 from rfl,aw,hw,widthH] <;>
      (repeat' apply And.intro) <;> first | assumption | omega
  have lf : SameOutside ({108}:Finset ℕ) u s := evalBlock_frame (ops := lower)
    (by simp [lower,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have minus : s 108 = -H-A := by simp [s,lower,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,za,zh,zz,H,A]
  obtain ⟨z,k,last,kc,ft,result⟩ := reject s (-H-A) minus nw bankRoom
  have path := prep.seq (first.seq ((Steps.block _ safe).seq (last.seq (Steps.skip w _))))
  have sub : ({3,ctl} : Finset ℕ) ⊆ scratch := by decide
  refine ⟨_,_,path,by change 4+(j+(2+(k+0))) ≤ 12; omega,
    (fr.mono (by decide : {106,107,108} ⊆ scratch)).trans
      ((ff.mono sub).trans ((lf.mono (by decide : {108} ⊆ scratch)).trans (ft.mono sub))),?_⟩
  rw [result,lf 3 (by decide),fval,fr 3 (by decide)]
  change (if 0 < -H-A then 0 else if 0 < A-H+1 then 0 else m 3) =
    if -(r.num:ℤ)*D ≤ A ∧ A < H then m 3 else 0
  rw [neg_mul]; change _ = if -H ≤ A ∧ A < H then m 3 else 0
  split_ifs <;> omega

end LinftySVP.Layered.Main.Impl.Merge.HalfOpen
