import LinftySVP.Layered.Impl.ReduceBasis.SlideStraight
import LinftySVP.Layered.Impl.ReduceBasis.GramContract

/-! Slide's strict improvement test on two physically populated GS norm
planes. Rank zero and out-of-range q return false without a norm load. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def scratch : Finset ℕ := {9,140,141,142,143,144,145,146,ctl}

def compareOps : Ops := [.add 140 172 172,.add 141 170 140,.add 142 171 140,
  .load 143 141,.load 144 142,.const 145 1,.add 141 141 145,.add 142 142 145,
  .load 141 141,.load 142 142,.mul 143 143 142,.const 145 4,.mul 143 143 145,
  .mul 144 144 141,.sub 146 144 143]
def writeTag (tag : Bool) : Text := block [.const 9 (if tag then 1 else 0)]
def compare : Text := .seq (block compareOps) (.ifPos 146 (writeTag true) (writeTag false))
def decision : Text := .seq (block [.sub 146 161 172]) (.ifPos 146 compare (writeTag false))

structure Norms {m d} (X Y : Mat m d) (a b q : ℕ) (u : Memory) : Prop where
  left : u 170=(a : ℤ)
  right : u 171=(b : ℤ)
  index : u 172=(q : ℤ)
  rank : u 161=(d : ℤ)
  leftPair : ∀ i : Fin d, Rational.Pair u (a+2*i.val) (gsSq X i)
  rightPair : ∀ i : Fin d, Rational.Pair u (b+2*i.val) (gsSq Y i)
  aboveLeft : 257<a
  aboveRight : 257<b

theorem Norms.keep {m d X Y a b q u v} (h : @Norms m d X Y a b q u)
    (fr : SameOutside scratch u v) : Norms X Y a b q v := by
  have ha := h.aboveLeft
  have hb := h.aboveRight
  refine ⟨(fr 170 (by decide)).trans h.left,(fr 171 (by decide)).trans h.right,
    (fr 172 (by decide)).trans h.index,(fr 161 (by decide)).trans h.rank,?_,?_,h.aboveLeft,h.aboveRight⟩
  all_goals intro i; constructor
  all_goals first
    | exact (fr _ (by simp [scratch,show ctl=256 from rfl]; omega)).trans (h.leftPair i).num
    | exact (fr _ (by simp [scratch,show ctl=256 from rfl]; omega)).trans (h.leftPair i).den
    | exact (fr _ (by simp [scratch,show ctl=256 from rfl]; omega)).trans (h.rightPair i).num
    | exact (fr _ (by simp [scratch,show ctl=256 from rfl]; omega)).trans (h.rightPair i).den

private theorem bitPath (tag : Bool) (P : Memory → Prop) :
    SlideSteps.Fragment (writeTag tag) scratch P (fun u => u 9=(if tag then 1 else 0)) := by
  let os : Ops := [.const 9 (if tag then 1 else 0)]
  apply Fragment.straight os (fun _ => none)
    (by simp [os,Ready,access,Access.ready,Named.Op.lower,bank]) (by simp [os,Named.Op.lower])
  · intros; intro i z hz; contradiction
  · intros; constructor
    · apply evalBlock_frame; simp [os,writesIn,scratch,Named.Op.lower,bank,Op.writeAddress]
    · simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private def difference (x y : ℚ) : ℤ := y.num*x.den-4*x.num*y.den
private theorem positive_iff (x y : ℚ) : 0 < difference x y ↔ 4*x < y := by
  change 0 < y.num*x.den-4*x.num*y.den ↔ _
  conv_rhs => rw [← Rat.num_div_den x,← Rat.num_div_den y,← mul_div_assoc]
  rw [div_lt_div_iff₀ (by exact_mod_cast x.den_pos) (by exact_mod_cast y.den_pos)]
  constructor <;> intro h
  · exact_mod_cast (show 4*x.num*(y.den : ℤ)<y.num*x.den by omega)
  · have h' : 4*x.num*(y.den : ℤ)<y.num*x.den := by exact_mod_cast h
    omega

private theorem loaded {m d} (X Y : Mat m d) (a b q : ℕ) (hq : q<d) :
    let x := gsSq X ⟨q,hq⟩
    let y := gsSq Y ⟨q,hq⟩
    SlideSteps.Fragment (block compareOps) scratch (Norms X Y a b q) (fun u => u 146=difference x y) := by
  intro x y
  have ap : ((a : ℤ) + ((q : ℤ)+q)).toNat = a+2*q := by omega
  have bp : ((b : ℤ) + ((q : ℤ)+q)).toNat = b+2*q := by omega
  have ad : ((a : ℤ) + ((q : ℤ)+q)+1).toNat = a+2*q+1 := by omega
  have bd : ((b : ℤ) + ((q : ℤ)+q)+1).toNat = b+2*q+1 := by omega
  have words (u : Memory) (h : Norms X Y a b q u) :
      u (a+2*q)=x.num ∧ u (a+2*q+1)=(x.den : ℤ) ∧
      u (b+2*q)=y.num ∧ u (b+2*q+1)=(y.den : ℤ) :=
    ⟨(h.leftPair ⟨q,hq⟩).num,(h.leftPair ⟨q,hq⟩).den,(h.rightPair ⟨q,hq⟩).num,(h.rightPair ⟨q,hq⟩).den⟩
  apply Fragment.uniformBlock (det := by simp [compareOps,Named.Op.lower])
  · intro m₁ m₂ h₁ h₂
    obtain ⟨n₁,d₁,p₁,e₁⟩ := words m₁ h₁
    obtain ⟨n₂,d₂,p₂,e₂⟩ := words m₂ h₂
    simp [compareOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,h₁.index,h₂.index,h₁.left,h₂.left,h₁.right,h₂.right,
      ap,bp,ad,bd,n₁,d₁,p₁,e₁,n₂,d₂,p₂,e₂]
  · intro u h
    obtain ⟨n,v,p,e⟩ := words u h
    have ha := h.aboveLeft
    have hb := h.aboveRight
    have xa (i : ℕ) (hi : i≤146) : a+2*q≠i := by omega
    have xd (i : ℕ) (hi : i≤146) : a+2*q+1≠i := by omega
    have ya (i : ℕ) (hi : i≤146) : b+2*q≠i := by omega
    have yd (i : ℕ) (hi : i≤146) : b+2*q+1≠i := by omega
    constructor
    · apply evalBlock_frame
      simp [compareOps,writesIn,scratch,Named.Op.lower,bank,Op.writeAddress]
    · simp (disch := decide) [compareOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.index,h.left,h.right,
        ap,bp,ad,bd,xa,xd,ya,yd,n,v,p,e,difference]; ring

def Tag (flag : Bool) (u : Memory) := u 9=(if flag then 1 else 0)

theorem run {m d} (X Y : Mat m d) (a b q : ℕ) :
    SlideSteps.Fragment decision scratch (Norms X Y a b q) (Tag (decide (4*gsAt X q < gsAt Y q))) := by
  let P := Norms X Y a b q
  let guard : Ops := [.sub 146 161 172]
  let mid (u : Memory) := P u ∧ u 146=(d : ℤ)-q
  have init : SlideSteps.Fragment (block guard) scratch P mid := by
    apply Fragment.uniformBlock (det := by simp [guard,Named.Op.lower])
    · intro u v hu hv
      simp [guard,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,
        hu.index,hv.index,hu.rank,hv.rank]
    · intro u h
      have fr : SameOutside scratch u (evalBlock guard u) := by
        apply evalBlock_frame; simp [guard,scratch,writesIn,Named.Op.lower,bank,Op.writeAddress]
      exact ⟨fr,h.keep fr,by simp [guard,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.rank,h.index]⟩
  refine init.seq ?_
  by_cases good : q<d
  · apply Fragment.yes (x := (d : ℤ)-q) (by omega) (fun _ h => h.2)
    let x := gsSq X ⟨q,good⟩
    let y := gsSq Y ⟨q,good⟩
    have load := (loaded X Y a b q good).weaken (P' := mid) (fun _ h => h.1) (fun _ h => h)
    apply load.seq
    by_cases lt : 4*x<y
    · have pos := (positive_iff x y).mpr lt
      have flag : decide (4*gsAt X q<gsAt Y q)=true := by simpa [gsAt,good] using lt
      rw [flag]
      exact Fragment.yes pos (fun _ h => h) (bitPath true _)
    · have off : ¬0<difference x y := fun e => lt ((positive_iff x y).mp e)
      have flag : decide (4*gsAt X q<gsAt Y q)=false := by simpa [gsAt,good] using lt
      rw [flag]
      exact Fragment.no off (fun _ h => h) (by simp [scratch]) (by intro u h; simpa [Tag,Finsupp.update_apply,show ctl=256 from rfl] using h) (bitPath false _)
  · have flag : decide (4*gsAt X q<gsAt Y q)=false := by simp [gsAt,good]
    rw [flag]
    exact Fragment.no (x := (d : ℤ)-q) (by omega) (fun _ h => h.2) (by simp [scratch])
      (by intro u h; simpa [Tag,Finsupp.update_apply,show ctl=256 from rfl] using h) (bitPath false _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
