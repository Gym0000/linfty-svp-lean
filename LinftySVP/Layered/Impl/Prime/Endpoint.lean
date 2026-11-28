import LinftySVP.Layered.Impl.Prime.PowerCall
import LinftySVP.Layered.Impl.Prime.Parameters

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

/-- Positive integer presentation of the target from the original scales. -/
structure Factors where
  n : ℕ
  h : ℕ
  den : ℕ
  num : ℕ
  D : ℕ
  determinant : ℕ

namespace Factors
def lhs (s : Factors) := (9*s.den)^s.n
def rhs (s : Factors) := 8*s.num*s.D
def factor (s : Factors) := 2^(4*s.h)
def top (s : Factors) := s.lhs*s.determinant*s.factor
def bot (s : Factors) := s.rhs^s.n
def result (s : Factors) := max 2 ((s.top+s.bot-1)/s.bot)

/-- Allowance for each word actually read by this scalar block. -/
def words (s : Factors) : List ℕ :=
  [0,1,2,4,8,9,s.n,s.h,s.den,s.num,s.D,s.determinant,9*s.den,s.lhs,s.lhs*s.determinant,
    4*s.h,s.factor,s.top,8*s.num,s.rhs,s.bot,s.top+s.bot]

structure Registers (s : Factors) (m : Memory) : Prop where
  zero : m 5 = 0
  one : m 3 = 1
  two : m 4 = 2
  dim : m 6 = s.n
  height : m 8 = s.h
  determinant : m 63 = s.determinant
  D : m 66 = s.D
  num : m 67 = s.num
  den : m 68 = s.den
end Factors

def endpointCells : Finset ℕ := powerCells ∪ {10,81,82}

private theorem Factors.Registers.keep {s x u} (h : s.Registers x) (fr : SameOutside endpointCells x u) :
    Factors.Registers s u :=
  ⟨(fr _ (by decide)).trans h.zero,(fr _ (by decide)).trans h.one,(fr _ (by decide)).trans h.two,
    (fr _ (by decide)).trans h.dim,(fr _ (by decide)).trans h.height,(fr _ (by decide)).trans h.determinant,
    (fr _ (by decide)).trans h.D,(fr _ (by decide)).trans h.num,(fr _ (by decide)).trans h.den⟩

private def leftBase : Ops := [.const 81 9,.mul 81 81 68]
private def exponent : Ops := [.mul 81 81 63,.const 82 4,.mul 82 82 8]
private def rightBase : Ops := [.mul 81 81 82,.const 82 8,.mul 82 82 67,.mul 82 82 66]
private def finishRatio : Ops := [.add 81 81 82,.sub 81 81 3,.ediv 10 81 82,.sub 81 4 10]

local macro "scalar_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [leftBase,exponent,rightBase,finishRatio,evalBlock,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  (repeat' apply And.intro) <;> first | assumption | trivial | omega | skip)

private theorem left_setup {w s} (m : Memory) (h : Factors.Registers s m) (room : 256 < w.hi)
    (safe : ∀ v ∈ s.words, bits (v : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock leftBase m
    Steps w (block leftBase) m u 2 ∧ SameOutside ({81}:Finset ℕ) m u ∧ u 81 = ((9*s.den : ℕ) : ℤ) := by
  have den := h.den
  have w9 : bits (9 : ℤ) ≤ _ := safe 9 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wd : addressBits s.den ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  exact ⟨Steps.block _ (by scalar_eval),evalBlock_frame (ops := leftBase) (by
    simp [writesIn,leftBase,Named.Op.lower,bank,Op.writeAddress]),by scalar_eval⟩

private theorem exponent_setup {w s} (m : Memory) (h : Factors.Registers s m) (room : 256 < w.hi)
    (left : m 81 = s.lhs) (safe : ∀ v ∈ s.words, bits (v : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock exponent m
    Steps w (block exponent) m u 3 ∧ SameOutside ({81,82}:Finset ℕ) m u ∧
      u 81 = ((s.lhs*s.determinant : ℕ) : ℤ) ∧ u 82 = ((4*s.h : ℕ) : ℤ) := by
  have det := h.determinant; have height := h.height
  have wl : addressBits s.lhs ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wd : addressBits s.determinant ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wh : addressBits s.h ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have w4 : bits (4 : ℤ) ≤ _ := safe 4 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  exact ⟨Steps.block _ (by scalar_eval),evalBlock_frame (ops := exponent) (by
    simp [writesIn,exponent,Named.Op.lower,bank,Op.writeAddress]),by scalar_eval,by scalar_eval⟩

private theorem right_setup {w s} (m : Memory) (h : Factors.Registers s m) (room : 256 < w.hi)
    (left : m 81 = ((s.lhs*s.determinant : ℕ) : ℤ)) (twoPow : m 82 = s.factor)
    (safe : ∀ v ∈ s.words, bits (v : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock rightBase m
    Steps w (block rightBase) m u 4 ∧ SameOutside ({81,82}:Finset ℕ) m u ∧ u 81 = (s.top : ℕ) ∧ u 82 = (s.rhs : ℕ) := by
  have D := h.D; have num := h.num
  have wl : bits ((s.lhs : ℤ)*s.determinant) ≤ _ := safe (s.lhs*s.determinant) (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wp : addressBits s.factor ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wn : addressBits s.num ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wd : addressBits s.D ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have we : bits (8 : ℤ) ≤ _ := safe 8 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wb : bits (8*(s.num : ℤ)) ≤ _ := safe (8*s.num) (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  exact ⟨Steps.block _ (by scalar_eval),evalBlock_frame (ops := rightBase) (by
    simp [writesIn,rightBase,Named.Op.lower,bank,Op.writeAddress]),by unfold Factors.top; scalar_eval,
    by unfold Factors.rhs; scalar_eval⟩

private theorem quotient {w s} (m : Memory) (h : Factors.Registers s m) (room : 256 < w.hi)
    (left : m 81 = s.top) (right : m 82 = s.bot) (positive : 0 < s.bot)
    (safe : ∀ v ∈ s.words, bits (v : ℤ) ≤ (w.env 0).width) :
    let q := (s.top+s.bot-1)/s.bot
    let u := evalBlock finishRatio m
    Steps w (block finishRatio) m u 4 ∧ SameOutside ({10,81}:Finset ℕ) m u ∧ u 10 = (q : ℕ) ∧ u 81 = 2-(q : ℤ) := by
  have wt : addressBits s.top ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have wb : addressBits s.bot ≤ _ := safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have ws : bits ((s.top : ℤ)+s.bot) ≤ _ := safe (s.top+s.bot) (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have one := h.one; have two := h.two
  have w1 : bits (1 : ℤ) ≤ _ := safe 1 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have w2 : bits (2 : ℤ) ≤ _ := safe 2 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have eqn : ((s.top+s.bot-1 : ℕ) : ℤ) = (s.top : ℤ)+s.bot-1 := by omega
  have small := (cast_bits_le (Nat.sub_le (s.top+s.bot) 1)).trans (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
  have smaller := (cast_bits_le (Nat.div_le_self (s.top+s.bot-1) s.bot)).trans small
  have divide : ((s.top : ℤ)+s.bot-1)/(s.bot : ℤ) = (↑((s.top+s.bot-1)/s.bot : ℕ) : ℤ) := by rw [← eqn]; rfl
  have result : bits (((s.top : ℤ)+s.bot-1)/(s.bot : ℤ)) ≤ (w.env 0).width := by rw [divide]; exact smaller
  have safeBlock' : safeBlock w finishRatio m := by
    simp [finishRatio,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,one,two,left,right,wt,wb,ws,(eqn ▸ small),result,w1,w2]; omega
  have value : evalBlock finishRatio m 10 = ((s.top : ℤ)+s.bot-1)/(s.bot : ℤ) := by
    simp [finishRatio,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,one,two,left,right]
  have testWord : evalBlock finishRatio m 81 = 2-(((s.top : ℤ)+s.bot-1)/(s.bot : ℤ)) := by
    simp [finishRatio,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,one,two,left,right]
  exact ⟨Steps.block _ safeBlock',evalBlock_frame (ops := finishRatio) (by
    simp [writesIn,finishRatio,Named.Op.lower,bank,Op.writeAddress]),value.trans divide,
    testWord.trans (congrArg (fun z : ℤ => 2-z) divide)⟩

private theorem gap_norm (q : ℕ) : (2-(q : ℤ)).natAbs ≤ max 2 q := by
  rcases le_total 2 q with h|h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem endpoint_path {w : Window} (s : Factors) (m : Memory) (registers : s.Registers m) (room : 256 < w.hi)
    (dn : 0 < s.den) (num : 0 < s.num) (D : 0 < s.D)
    (safe : ∀ v ∈ s.words, bits (v : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w endpoint m u k ∧ k ≤ 18*s.n.size+9*(4*s.h).size+45 ∧
      SameOutside endpointCells m u ∧ u 10 = (s.result : ℕ) := by
  obtain ⟨left,ka,ba⟩ := left_setup m registers room safe
  let a := evalBlock leftBase m
  have ca := registers.keep (ka.mono (by decide))
  obtain ⟨b,i,pow₁,bi,kb,bb⟩ := powerCall_path (.reg 81) (.reg 6) 81 (9*s.den) s.n a room (by change (6:Reg) ≠ 40; decide)
    (Nat.mul_pos (by decide) dn) ca.zero ca.two ba ca.dim (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])) (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
    (safe s.lhs (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
  have fb : SameOutside endpointCells m b := (ka.mono (by decide)).trans (kb.mono (by decide))
  obtain ⟨ex,kc,bc,ec⟩ := exponent_setup b (registers.keep fb) room bb safe
  let c := evalBlock exponent b
  have fc : SameOutside endpointCells m c := fb.trans (kc.mono (by decide))
  have cc := registers.keep fc
  obtain ⟨d,j,pow₂,bj,kd,ed⟩ := powerCall_path (.lit 2) (.reg 82) 82 2 (4*s.h) c room (by change (82:Reg) ≠ 40; decide) (by decide)
    cc.zero cc.two rfl ec (safe 2 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])) (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
    (safe s.factor (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
  have fd : SameOutside endpointCells m d := fc.trans (kd.mono (by decide))
  obtain ⟨right,ke,be,de⟩ := right_setup d (registers.keep fd) room ((kd 81 (by decide)).trans bc) ed safe
  let e := evalBlock rightBase d
  have fe : SameOutside endpointCells m e := fd.trans (ke.mono (by decide))
  have ce := registers.keep fe
  obtain ⟨f,l,pow₃,bl,kf,bf⟩ := powerCall_path (.reg 82) (.reg 6) 82 s.rhs s.n e room (by change (6:Reg) ≠ 40; decide)
    (Nat.mul_pos (Nat.mul_pos (by decide) num) D) ce.zero ce.two de ce.dim (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
    (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])) (safe s.bot (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
  have ff : SameOutside endpointCells m f := fe.trans (kf.mono (by decide))
  have positive : 0 < s.bot := by dsimp [Factors.bot,Factors.rhs]; positivity
  obtain ⟨qr,kg,qq,tst⟩ := quotient f (registers.keep ff) room ((kf 81 (by decide)).trans be) bf positive safe
  let g := evalBlock finishRatio f
  let q := (s.top+s.bot-1)/s.bot
  change g 10 = (q : ℤ) at qq
  have fg : SameOutside endpointCells m g := ff.trans (kg.mono (by decide))
  have cg := registers.keep fg
  have mx : q ≤ s.top+s.bot := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have qw := (cast_bits_le mx).trans (safe _ (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]))
  have w2 := safe 2 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor])
  have norm := gap_norm q
  have gw : bits (g 81) ≤ (w.env 0).width := by
    rw [tst]
    rcases le_total 2 q with pos|neg
    · exact (cast_bits_le (norm.trans_eq (max_eq_right pos))).trans qw
    · exact (cast_bits_le (norm.trans_eq (max_eq_left neg))).trans w2
  have arm : ∃ u k, Steps w (.ifPos 81 (move 10 4) .skip) g u k ∧ k ≤ 3 ∧
      SameOutside endpointCells g u ∧ u 10 = (s.result : ℕ) := by
    by_cases lt : q < 2
    · have moveRun := Steps.atom (w := w) (m := g) (.add 10 4 5) (by intro j; simp [Named.Op.lower])
        (by have w0 := safe 0 (by simp [Factors.words,Factors.top,Factors.bot,Factors.lhs,Factors.rhs,Factors.factor]); simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
            operands,cg.zero,cg.two]; (repeat' apply And.intro) <;> first | exact w2 | exact w0 | omega)
      have pos : 0 < g 81 := by change g 81 = 2-(q:ℤ) at tst; omega
      refine ⟨_,2,Steps.ifTrue (r := (81:Reg)) (m := g) pos room gw moveRun,by decide,
        (SameOutside.refl endpointCells g).update (a := 10) (by decide) _,?_⟩
      change _ = (↑(max 2 q) : ℤ)
      simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cg.zero,cg.two,max_eq_left lt.le]
    · have off : ¬0 < g 81 := by change g 81 = 2-(q:ℤ) at tst; omega
      exact ⟨_,3,Steps.ifFalse (r := (81:Reg)) (m := g) off room gw (Steps.skip w g),le_rfl,
        (SameOutside.refl _ _).update (a := ctl) (by decide) 1,by
          change (g.update ctl 1) 10 = (↑(max 2 q) : ℤ)
          simpa [show ctl = 256 from rfl,Finsupp.update_apply,max_eq_right (by omega : 2 ≤ q)] using qq⟩
  obtain ⟨u,k,branch,endBound,frame,out⟩ := arm
  exact ⟨u,_,left.seq (pow₁.seq (ex.seq (pow₂.seq (right.seq (pow₃.seq (qr.seq (branch.seq (Steps.skip w u)))))))),
    by omega,fg.trans frame,out⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
