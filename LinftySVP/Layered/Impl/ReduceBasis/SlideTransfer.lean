import LinftySVP.Layered.Impl.ReduceBasis.SlidePlane

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTransfer
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open private Gram.index_lt Gram.index_inj from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

def linear {m d} (i : Fin m) (j : Fin d) := i.val*d+j.val

def rowMap (p m d : ℕ) (hp : 257<p) : SlidePlane.Map m d p where
  word i j := p+2*linear i j
  above := hp
  lo _ _ := Nat.le_add_right ..
  hi i j := by have := Gram.index_lt i j; dsimp [linear]; omega
  apart i j r c ne := by
    have diff : linear i j≠linear r c := fun e => by
      obtain ⟨rfl,rfl⟩ := Gram.index_inj e; rcases ne with h|h <;> contradiction
    omega

def colMap (p m d : ℕ) (hp : 257<p) : SlidePlane.Map m d p where
  word i j := p+2*linear j i
  above := hp
  lo _ _ := Nat.le_add_right ..
  hi i j := by have := Gram.index_lt j i; rw [Nat.mul_comm m d]; dsimp [linear]; omega
  apart i j r c ne := by
    have diff : linear j i≠linear c r := fun e => by
      obtain ⟨rfl,rfl⟩ := Gram.index_inj e; rcases ne with h|h <;> contradiction
    omega

def pitch (compact : Bool) : ℕ := if compact then 1 else 2

structure Input {m d} (A : Mat m d) (compact : Bool) (src dst : ℕ) (u : Memory) : Prop where
  rows : u 160=(m : ℤ)
  rank : u 161=(d : ℤ)
  source : u 164=(src : ℤ)
  dest : u 166=(dst : ℤ)
  srcHigh : 257<src
  destHigh : 257<dst
  apart : src+pitch compact*(m*d) ≤ dst ∨ dst+2*(m*d) ≤ src
  num : ∀ i j, u (src+pitch compact*linear i j)=(A i j).num
  den : ∀ i j, (if compact then 1 else u (src+pitch compact*linear i j+1))=((A i j).den : ℤ)

theorem Input.keep {m d A compact src dst u v} (h : @Input m d A compact src dst u)
    (fr : SameOutside (SlidePlane.region dst m d) u v) : Input A compact src dst v := by
  have hs := h.srcHigh; have hd := h.destHigh; have sep := h.apart
  have reg (r : ℕ) (lo : 160≤r) (hi : r≤166) : r∉SlidePlane.region dst m d := by
    simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
      Port.reg,show ctl=256 from rfl]; omega
  have heap (r : ℕ) (high : 257<r) (out : r<dst ∨ dst+2*(m*d)≤r) : r∉SlidePlane.region dst m d := by
    simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
      Port.reg,show ctl=256 from rfl]; omega
  refine ⟨(fr _ (reg _ (by decide) (by decide))).trans h.rows,(fr _ (reg _ (by decide) (by decide))).trans h.rank,
    (fr _ (reg _ (by decide) (by decide))).trans h.source,(fr _ (reg _ (by decide) (by decide))).trans h.dest,
    hs,hd,sep,?_,?_⟩
  · intro i j; have eq := h.num i j; have ix : linear i j < m*d := Gram.index_lt i j
    cases compact <;> simp [pitch] at sep eq ⊢ <;> exact (fr _ (heap _ (by omega) (by omega))).trans eq
  · intro i j; have eq := h.den i j; have ix : linear i j < m*d := Gram.index_lt i j
    cases compact <;> simp [pitch] at sep eq ⊢
    · exact (fr _ (heap _ (by omega) (by omega))).trans eq
    · exact eq

private theorem cell {m d} (A : Mat m d) (compact : Bool) (src dst : ℕ) (i : Fin m) (j : Fin d) :
    SlideSteps.Fragment (SlideMatrices.transferCell compact) (SlidePlane.writes (dst+2*linear j i))
      (fun u => Input A compact src dst u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ))
      (fun v => Rational.Pair v (dst+2*linear j i) (A i j)) := by
  let w := dst+2*linear j i
  have ad : ((dst : ℤ)+(((j.val : ℤ)*m+i.val)+((j.val : ℤ)*m+i.val))).toNat=w := by dsimp [w,linear]; push_cast; omega
  have one : ((src : ℤ)+((i.val : ℤ)*d+j.val)).toNat=src+linear i j := by dsimp [linear]; omega
  have two : ((src : ℤ)+(((i.val : ℤ)*d+j.val)+((i.val : ℤ)*d+j.val))).toNat=src+2*linear i j := by dsimp [linear]; omega
  have next : ((src : ℤ)+(((i.val : ℤ)*d+j.val)+((i.val : ℤ)*d+j.val))+1).toNat=src+2*linear i j+1 := by dsimp [linear]; omega
  have last : ((dst : ℤ)+(((j.val : ℤ)*m+i.val)+((j.val : ℤ)*m+i.val))+1).toNat=w+1 := by dsimp [w,linear]; omega
  cases compact <;> apply Fragment.uniformBlock (det := by simp [SlideMatrices.transferCell,Named.Op.lower])
  all_goals first
    | intro a b h g
      have hs := h.1.srcHigh
      have hd := h.1.destHigh
      have hw : 257<w := by dsimp [w]; omega
      have n₁ (b : ℕ) (lo : b≤149) : src+linear i j≠b := by omega
      have n₂ (b : ℕ) (lo : b≤149) : src+2*linear i j≠b := by omega
      have n₃ (b : ℕ) (lo : b≤149) : src+2*linear i j+1≠b := by omega
      have dw (b : ℕ) (lo : b≤149) : b≠w := by omega
      have hn := h.1.num i j; have hd₁ := h.1.den i j
      have gn := g.1.num i j; have gd := g.1.den i j
      simp [pitch] at hn hd₁ gn gd
      simp (disch := decide) [SlideMatrices.transferCell,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,h.1.source,g.1.source,h.1.dest,g.1.dest,h.1.rows,g.1.rows,
        h.1.rank,g.1.rank,h.2.1,g.2.1,h.2.2,g.2.2,ad,last,one,two,next,n₁,n₂,n₃,dw,hn,hd₁,gn,gd]
    | intro u h
      have hs := h.1.srcHigh
      have hd := h.1.destHigh
      have hw : 257<w := by dsimp [w]; omega
      have n₁ (b : ℕ) (lo : b≤149) : src+linear i j≠b := by omega
      have n₂ (b : ℕ) (lo : b≤149) : src+2*linear i j≠b := by omega
      have n₃ (b : ℕ) (lo : b≤149) : src+2*linear i j+1≠b := by omega
      have dw (b : ℕ) (lo : b≤149) : b≠w := by omega
      have wn (b : ℕ) (lo : b≤149) : w≠b := by omega
      have hn := h.1.num i j; have de := h.1.den i j
      simp [pitch] at hn de
      constructor
      · apply evalBlock_frame; change writesIn (SlidePlane.writes w) _ u
        simp (disch := decide) [SlideMatrices.transferCell,SlidePlane.writes,SlidePlane.locals,writesIn,Named.Op.lower,
          bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1.dest,h.1.rows,h.2.1,h.2.2,ad,last,dw]
      · change Rational.Pair _ w _
        constructor <;> simp (disch := decide) [SlideMatrices.transferCell,evalBlock,Named.Op.lower,bank,Op.eval,
          Finsupp.update_apply,h.1.source,h.1.dest,h.1.rows,h.1.rank,h.2.1,h.2.2,ad,last,one,two,next,n₁,n₂,n₃,dw,wn,hn,de] <;> simp [←de,last]

theorem run {m d} (A : Mat m d) (compact : Bool) (src dst : ℕ) (above : 257<dst) :
    SlideSteps.Fragment (SlideMatrices.transferCode compact) (SlidePlane.region dst m d) (Input A compact src dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear j i) (A i j)) :=
  (SlidePlane.paint (colMap dst m d above) A _ _ (fun fr h => h.keep fr) (fun _ h => ⟨h.rows,h.rank⟩)
    (cell A compact src dst)).weaken (fun _ => id) (fun _ h => h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTransfer
