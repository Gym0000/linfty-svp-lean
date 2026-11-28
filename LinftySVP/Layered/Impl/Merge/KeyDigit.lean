import LinftySVP.Layered.Impl.Merge.Words

/-! One coordinate of the ternary key. The radius words may be unreduced.
The two strict machine tests put equality in the preceding bucket. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Key
open Algorithm Structured Model Kit Search
open Machine (Reg)

structure Radius where
  num : ℕ
  den : ℕ
  positive : 0 < den

def Radius.value (r : Radius) : ℚ := (r.num : ℚ) / r.den

def category (r : Radius) (x : ℚ) : Fin 3 :=
  if x.num.natAbs*3*r.den ≤ x.den*r.num then 0
  else if x.num.natAbs*3*r.den ≤ 2*(x.den*r.num) then 1 else 2

theorem category_eq (r : Radius) {n} (x : Vec n) (i : Fin n) :
    category r (x i) = ternary r.value x i := by
  have coord : |x i| = ((x i).num.natAbs : ℚ) / (x i).den := by
    conv_lhs => rw [← Rat.num_div_den (x i)]
    rw [abs_div,abs_of_nonneg (by positivity : (0 : ℚ) ≤ (x i).den),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hd : (0 : ℚ) < r.den := by exact_mod_cast r.positive
  have xd : (0 : ℚ) < (x i).den := by exact_mod_cast (x i).den_pos
  have first : |x i| ≤ r.value/3 ↔ (x i).num.natAbs*3*r.den ≤ (x i).den*r.num := by
    rw [coord,Radius.value,div_div,div_le_div_iff₀ xd (by positivity)]
    norm_cast
    constructor <;> intro h <;> nlinarith only [h]
  have second : |x i| ≤ 2*r.value/3 ↔ (x i).num.natAbs*3*r.den ≤ 2*((x i).den*r.num) := by
    rw [coord,Radius.value,← mul_div_assoc,div_div,div_le_div_iff₀ xd (by positivity)]
    norm_cast
    constructor <;> intro h <;> nlinarith only [h]
  simp only [category,ternary,first,second]

def digit (c : Bool) (r : Radius) (x : ℚ) : Fin 3 :=
  if c then InternalWork.complement (category r x) else category r x

def writes : Finset ℕ := {100,101,103,104,105,106,ctl}

structure Constants (m : Memory) (r : Radius) : Prop where
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2
  three : m 15 = 3
  num : m 53 = r.num
  den : m 54 = r.den

theorem Constants.preserve {s m r} {d : Finset ℕ} (h : Constants m r) (f : SameOutside d m s)
    (disj : ∀ i ∈ ({12,13,14,15,53,54} : Finset ℕ), i ∉ d) : Constants s r :=
  ⟨(f 12 (disj 12 (by decide))).trans h.zero,(f 13 (disj 13 (by decide))).trans h.one,
   (f 14 (disj 14 (by decide))).trans h.two,(f 15 (disj 15 (by decide))).trans h.three,
   (f 53 (disj 53 (by decide))).trans h.num,(f 54 (disj 54 (by decide))).trans h.den⟩

structure Cell (m : Memory) (p : ℕ) (x : ℚ) : Prop where
  num : m p = x.num
  den : m (p+1) = x.den

structure Size (r : Radius) (x : ℚ) (B : ℕ) : Prop where
  num : bits x.num ≤ B
  den : x.den.size ≤ B
  radiusNum : r.num.size ≤ B
  radiusDen : r.den.size ≤ B

def fetch : Ops := [.load 103 101,.add 101 101 13,.load 104 101,.add 101 101 13,.sub 105 12 103]
def absolute : Text := .ifPos 105 (.atom (Machine.mov 103 105)) .skip
def products : Ops := [.mul 103 103 15,.mul 103 103 54,.mul 104 104 53,
  .sub 105 103 104,.const 106 0]
def classify : Text := .ifPos 105 (Machine.chain [block [.const 106 1,.sub 105 105 104],
  .ifPos 105 (Machine.set 106 2) .skip]) .skip
def accumulate (c : Bool) : Ops := (if c then [.sub 106 14 106] else []) ++
  [.mul 100 100 15,.add 100 100 106]
def entry (c : Bool) := Machine.chain [block fetch,absolute,block products,classify,block (accumulate c)]

local macro "keval" : tactic => `(tactic|
  simp (config := { failIfUnchanged := false }) (disch := omega) [fetch,absolute,products,
    accumulate,Machine.mov,Machine.set,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,
    bank,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    writes,show ctl = 256 from rfl,show bits (0:ℤ) = 0 from rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption) | skip)

private theorem fetch_run {w : Window} {m : Memory} {p : ℕ} {x : ℚ}
    (ptr : m 101 = p) (zero : m 12 = 0) (one : m 13 = 1)
    (cell : Cell m p x) (high : 256 < p) (room : p+2 ≤ w.hi)
    (numWidth : bits x.num ≤ (w.env 0).width) (denWidth : x.den.size ≤ (w.env 0).width) :
    let u := evalBlock fetch m
    Steps w (block fetch) m u 5 ∧ SameOutside writes m u ∧ u 101 = (p+2 : ℕ) ∧
      u 103 = x.num ∧ u 104 = (x.den : ℤ) ∧ u 105 = -x.num := by
  obtain ⟨num,den⟩ := cell
  have wp := Rank.address_word w (show p ≤ w.hi by omega)
  have wp1 := Rank.address_word w (show p+1 ≤ w.hi by omega)
  have wo := Rank.address_word w (show 1 ≤ w.hi by omega)
  have safe : safeBlock w fetch m := by keval
  have wr : writesIn writes fetch m := by keval
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  keval

private theorem abs_run {w : Window} {m : Memory} (x : ℤ)
    (reg : m 103 = x) (neg : m 105 = -x) (zero : m 12 = 0)
    (room : ctl < w.hi) (wx : bits x ≤ (w.env 0).width) :
    ∃ u k, Steps w absolute m u k ∧ k ≤ 3 ∧ SameOutside ({103,ctl} : Finset ℕ) m u ∧
      u 103 = (x.natAbs : ℤ) := by
  have wn : bits (-x) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using wx
  have hw : bits (m 105) ≤ _ := neg ▸ wn
  by_cases h : x < 0
  · have low : 256 < w.hi := room
    have step := Steps.atom (w := w) (m := m) (Machine.mov 103 105)
      (by simp [Machine.mov,Named.Op.lower]) (by keval)
    refine ⟨_,2,Steps.ifTrue (r := (105 : Reg)) (by change 0 < m 105; omega) room hw step,
      by decide,(SameOutside.refl _ m).update (a := 103) (by simp) _,?_⟩
    simp [Machine.mov,Named.Op.lower,bank,Op.eval,neg,zero,Int.ofNat_natAbs_of_nonpos h.le]
  · have step := Steps.ifFalse (r := (105 : Reg)) (a := .atom (Machine.mov 103 105))
      (m := m) (by change ¬0 < m 105; omega) room hw (Steps.skip w m)
    refine ⟨_,3,step,le_rfl,(SameOutside.refl _ m).update (by simp) 1,?_⟩
    simpa [show ctl = 256 from rfl,Finsupp.update_apply,Int.natAbs_of_nonneg (le_of_not_gt h)] using reg

private theorem product_run {w : Window} {m : Memory} {r : Radius} {x : ℚ} {B : ℕ}
    (c : Constants m r) (mag : m 103 = (x.num.natAbs : ℤ)) (den : m 104 = (x.den : ℤ))
    (size : Size r x B) (wide : 2*B+5 ≤ (w.env 0).width) (room : ctl < w.hi) :
    let u := evalBlock products m
    let A : ℤ := (x.num.natAbs : ℤ)*3*r.den
    let D : ℤ := (x.den : ℤ)*r.num
    Steps w (block products) m u 5 ∧ SameOutside ({103,104,105,106} : Finset ℕ) m u ∧
      u 104 = D ∧ u 105 = A-D ∧ u 106 = 0 ∧ bits (A-D) ≤ (w.env 0).width ∧
      bits (A-D-D) ≤ (w.env 0).width ∧ bits D ≤ (w.env 0).width := by
  obtain ⟨zero,one,two,three,rn,rd⟩ := c
  obtain ⟨xw,dw,nw,rw'⟩ := size
  have aw : bits (x.num.natAbs : ℤ) ≤ B := xw
  have xden : bits (x.den : ℤ) ≤ B := dw
  have nr : bits (r.num : ℤ) ≤ B := nw
  have dr : bits (r.den : ℤ) ≤ B := rw'
  have w3 : bits (3 : ℤ) = 2 := by decide
  have w0 : bits (0 : ℤ) = 0 := rfl
  have p := Random.bits_mul_le (x.num.natAbs : ℤ) 3
  have q := Random.bits_mul_le ((x.num.natAbs : ℤ)*3) (r.den : ℤ)
  have d := Random.bits_mul_le (x.den : ℤ) (r.num : ℤ)
  have s := Random.bits_sub_le _ _ (q.trans (by omega : _ ≤ 2*B+2)) (d.trans (by omega))
  have ss := Random.bits_sub_le _ _ s (d.trans (by omega))
  have low : 256 < w.hi := room
  simp only [Int.natCast_natAbs] at aw p q s ss
  have dwb : addressBits x.den ≤ B := dw
  have dwc : addressBits r.den ≤ B := rw'
  have dwd : addressBits r.num ≤ B := nw
  have wr : writesIn ({103,104,105,106} : Finset ℕ) products m := by keval
  refine ⟨Steps.block _ (by keval),evalBlock_frame wr,?_⟩
  keval

private theorem classify_run {w : Window} {m : Memory} (A D : ℤ)
    (initial : m 106 = 0) (v : m 105 = A-D) (threshold : m 104 = D) (room : ctl < w.hi)
    (w₁ : bits (A-D) ≤ (w.env 0).width) (w₂ : bits (A-D-D) ≤ (w.env 0).width)
    (wd : bits D ≤ (w.env 0).width) :
    ∃ u k, Steps w classify m u k ∧ k ≤ 6 ∧ SameOutside ({105,106,ctl} : Finset ℕ) m u ∧
      u 106 = (if A ≤ D then 0 else if A ≤ 2*D then 1 else 2) := by
  let d : Finset ℕ := {105,106,ctl}
  have low : 256 < w.hi := room
  have tiny := Rank.address_word w (show 2 ≤ w.hi by omega)
  have one := Rank.address_word w (show 1 ≤ w.hi by omega)
  by_cases h : A ≤ D
  · have done := Steps.ifFalse (r := (105 : Reg)) (m := m) (by change ¬0 < m 105; omega)
      room (v ▸ w₁) (Steps.skip w m) (a := Machine.chain [block [.const 106 1,.sub 105 105 104],.ifPos 105 (Machine.set 106 2) .skip])
    refine ⟨_,3,done,by decide,(SameOutside.refl d m).update (by simp [d]) 1,?_⟩
    simpa [show ctl = 256 from rfl,Finsupp.update_apply,h] using initial
  let ops : Ops := [.const 106 1,.sub 105 105 104]
  let t := evalBlock ops m
  have safe : safeBlock w ops m := by dsimp [ops]; keval
  have frame : SameOutside d m t := evalBlock_frame (ops := ops) (by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress,d])
  have val : t 105 = A-D-D := by dsimp [t,ops]; keval
  have pos : 0 < m 105 := by omega
  by_cases h₂ : A ≤ 2*D
  · have arm := Steps.ifFalse (r := (105 : Reg)) (a := Machine.set 106 2) (m := t)
      (by change ¬0 < t 105; omega) room (val ▸ w₂) (Steps.skip w t)
    have whole := Steps.ifTrue (r := (105 : Reg)) (b := .skip) pos room (v ▸ w₁)
      ((Steps.block _ safe).seq (arm.seq (Steps.skip w _)))
    refine ⟨_,6,whole,le_rfl,frame.update (by simp [d]) 1,?_⟩
    simpa [h,h₂,show ctl = 256 from rfl,Finsupp.update_apply] using by (dsimp [t,ops]; keval)
  · have set := Steps.atom (w := w) (m := t) (.const (106 : Reg) 2)
      (by simp [Named.Op.lower]) (by keval)
    have arm := Steps.ifTrue (r := (105 : Reg)) (b := .skip) (by change 0 < t 105; omega) room (val ▸ w₂) set
    have whole := Steps.ifTrue (r := (105 : Reg)) (b := .skip) pos room (v ▸ w₁)
      ((Steps.block _ safe).seq (arm.seq (Steps.skip w _)))
    exact ⟨_,5,whole,by decide,frame.update (a := 106) (by simp [d]) _,by simp [h,h₂,Named.Op.lower,bank,Op.eval]⟩

private theorem append_digit {w : Window} {s : Memory} (c : Bool) (v : ℕ) (d : Fin 3)
    (acc : s 100 = v) (digitReg : s 106 = (d.val : ℤ)) (two : s 14 = 2) (three : s 15 = 3)
    (room : 256 < w.hi) (cap : v*3+2 ≤ w.hi) :
    let z := evalBlock (accumulate c) s
    Steps w (block (accumulate c)) s z (accumulate c).length ∧ SameOutside writes s z ∧
      z 101 = s 101 ∧ z 100 = (v*3+(if c then 2-d.val else d.val) : ℕ) := by
  have dv := d.isLt
  have vw := Rank.address_word w (show v ≤ w.hi by omega)
  have pw := Rank.address_word w (show v*3 ≤ w.hi by omega)
  have tw := Rank.address_word w (show 2 ≤ w.hi by omega)
  have th := Rank.address_word w (show 3 ≤ w.hi by omega)
  have sm := Rank.address_word w (show d.val ≤ w.hi by omega)
  have cm := Rank.address_word w (show 2-d.val ≤ w.hi by omega)
  have eqn : (2 : ℤ)-(d.val : ℤ) = (↑(2-d.val) : ℤ) := by omega
  have ww : bits ((v : ℤ)*3) ≤ (w.env 0).width := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using pw
  have safe : safeBlock w (accumulate c) s := by
    cases c <;> simp [accumulate,safeBlock,safeOp,Named.Op.lower,bank,
      Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,acc,digitReg,
      two,three,eqn] <;> (repeat' apply And.intro) <;> first | assumption | omega
  have wr : writesIn writes (accumulate c) s := by
    cases c <;> simp [accumulate,writesIn,writes,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  cases c <;> simp [accumulate,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,acc,digitReg,two,three,eqn]

/-- The path reads both physical words, advances the cursor by two and appends
one ternary digit to the accumulator. The left case takes the complement. -/
theorem entry_steps {w : Window} {m : Memory} (c : Bool) (r : Radius) (x : ℚ) (p v B : ℕ)
    (reg : Constants m r) (cell : Cell m p x) (ptr : m 101 = p) (acc : m 100 = v)
    (high : 256 < p) (room : p+2 ≤ w.hi) (cap : v*3+2 ≤ w.hi)
    (size : Size r x B) (wide : 2*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w (entry c) m z k ∧ k ≤ 22 ∧ SameOutside writes m z ∧
      z 101 = (p+2 : ℕ) ∧ z 100 = (v*3+(digit c r x).val : ℕ) := by
  let u := evalBlock fetch m
  have ctlRoom : ctl < w.hi := by change 256 < _; omega
  obtain ⟨f,ff,up,un,ud,ut⟩ := fetch_run ptr reg.zero reg.one cell high room
    (size.num.trans (by omega)) (size.den.trans (by omega))
  have constAfter {s : Memory} (keep : SameOutside writes m s) := reg.preserve keep (by decide)
  obtain ⟨a,i,g,ic,gf,mag⟩ := abs_run x.num un ut (constAfter ff).zero ctlRoom (size.num.trans (by omega))
  have sub₁ : ({103,ctl} : Finset ℕ) ⊆ writes := by decide
  let t := evalBlock products a
  obtain ⟨b,bf,bd,bt,base,short,long,wd⟩ := product_run (constAfter (ff.trans (gf.mono sub₁))) mag
    ((gf 104 (by decide)).trans ud) size wide ctlRoom
  let A : ℤ := (x.num.natAbs : ℤ)*3*r.den
  let D : ℤ := (x.den : ℤ)*r.num
  obtain ⟨s,j,h,jc,hf,result⟩ := classify_run A D base bt bd ctlRoom short long wd
  have v₁ : u 100 = v := by dsimp [u]; keval
  have v₂ := (hf 100 (by decide)).trans ((bf 100 (by decide)).trans ((gf 100 (by decide)).trans v₁))
  have sp := (hf 101 (by decide)).trans ((bf 101 (by decide)).trans ((gf 101 (by decide)).trans up))
  have before := ff.trans ((gf.mono sub₁).trans ((bf.mono (by decide)).trans (hf.mono (by decide))))
  have two := (constAfter before).two
  have three := (constAfter before).three
  have val : s 106 = ((category r x).val : ℤ) := by
    rw [result]
    simp only [A,D,category]
    have c1 : (↑x.num.natAbs : ℤ)*3*r.den ≤ ↑x.den*r.num ↔ x.num.natAbs*3*r.den ≤ x.den*r.num := by norm_cast
    have c2 : (↑x.num.natAbs : ℤ)*3*r.den ≤ 2*(↑x.den*r.num) ↔ x.num.natAbs*3*r.den ≤ 2*(x.den*r.num) := by norm_cast
    simp only [c1,c2]
    split <;> (repeat' split) <;> rfl
  clear result
  obtain ⟨last,keep,pointer,output⟩ := append_digit c v (category r x) v₂ val two three ctlRoom cap
  have whole := f.seq (g.seq (b.seq (h.seq (last.seq (Steps.skip w _)))))
  refine ⟨_,_,whole,?_,before.trans keep,pointer.trans sp,?_⟩
  · cases c <;> simp [accumulate] <;> omega
  · cases c <;> simpa [digit,InternalWork.complement] using output

end LinftySVP.Layered.Main.Impl.Merge.Key
