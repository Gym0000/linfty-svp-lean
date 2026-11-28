import LinftySVP.Layered.Impl.ReduceBasis.SlideSwitch
import LinftySVP.Layered.Impl.ReduceBasis.SlideTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

def scratch : Finset ℕ := insert ctl SlidePlane.locals
def Val (x : ℤ) (v : Memory) := v 142=x
theorem reset (x : ℤ) (v : Memory) (h : Val x v) : Val x (v.update ctl 1) := by
  simpa [Val,Finsupp.update_apply,show ctl=256 from rfl] using h

theorem diagonal {d} (i j : Fin d) (P : Memory → Prop)
    (row : ∀ u, P u → u 180=(i.val : ℤ)) (col : ∀ u, P u → u 178=(j.val : ℤ))
    (stable : ∀ u a, P u → P (u.update 144 a)) :
    SlideSteps.Fragment SlideMatrices.outside scratch P (Val (if i=j then 1 else 0)) := by
  apply SlideSwitch.branch 180 178 _ _ row col (by decide) (by simp [scratch]) stable (reset _) (endSkip := true)
  · intro gt
    rw [if_neg (by (rintro rfl; omega))]; exact SlideSwitch.literal _ 142 0 (by decide) _
  · intro le
    apply SlideSwitch.branch 178 180 _ _ col row (by decide) (by simp [scratch]) stable (reset _)
    · intro gt
      rw [if_neg (by (rintro rfl; omega))]; exact SlideSwitch.literal _ 142 0 (by decide) _
    · intro ge
      rw [if_pos (Fin.ext (by omega))]; exact SlideSwitch.literal _ 142 1 (by decide) _

structure Input {n} (d start : ℕ) (V : Change n) (p dst : ℕ) (u : Memory) : Prop where
  rows : u 160=(d : ℤ)
  rank : u 161=(d : ℤ)
  src : u 164=(p : ℤ)
  output : u 166=(dst : ℤ)
  origin : u 167=(start : ℤ)
  length : u 168=(n : ℤ)
  above : 257<p
  destHigh : 257<dst
  apart : p+2*(n*n) ≤ dst ∨ dst+2*(d*d) ≤ p
  coeff : ∀ i j, u (p+2*(j.val*n+i.val))=V i j

theorem Input.keep {n d start V p dst a b} (h : @Input n d start V p dst a)
    (fr : SameOutside (SlidePlane.region dst d d) a b) : Input d start V p dst b := by
  have hp := h.above; have hd := h.destHigh; have sep := h.apart
  have reg (i : ℕ) (lo : 160 ≤ i) (hi : i ≤ 168) := fr i (by
    simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
      Port.reg,show ctl=256 from rfl]; omega)
  refine ⟨(reg 160 (by decide) (by decide)).trans h.rows,(reg 161 (by decide) (by decide)).trans h.rank,
    (reg 164 (by decide) (by decide)).trans h.src,(reg 166 (by decide) (by decide)).trans h.output,
    (reg 167 (by decide) (by decide)).trans h.origin,(reg 168 (by decide) (by decide)).trans h.length,hp,hd,sep,?_⟩
  intro i j
  have ix := Gram.index_lt j i
  exact (fr _ (by simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
    Port.reg,show ctl=256 from rfl]; omega)).trans (h.coeff i j)

def state {n d} (start : ℕ) (V : Change n) (p dst : ℕ) (i j : Fin d) (u : Memory) :=
  Input d start V p dst u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ)
def shifted {n d} (start : ℕ) (V : Change n) (p dst : ℕ) (i j : Fin d) (u : Memory) :=
  state start V p dst i j u ∧ u 146=(i.val : ℤ)-start ∧ u 147=(j.val : ℤ)-start

theorem scratch_in (dst d : ℕ) : scratch ⊆ SlidePlane.region dst d d := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [SlideCount.scratch])))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)

private theorem loadPath {n d} (start : ℕ) (V : Change n) (p dst : ℕ) (i j : Fin d)
    (iv : start ≤ i.val ∧ i.val-start < n) (jv : start ≤ j.val ∧ j.val-start < n) :
    SlideSteps.Fragment SlideMatrices.inside scratch (shifted start V p dst i j)
      (Val (V ⟨_,iv.2⟩ ⟨_,jv.2⟩)) := by
  let a := i.val-start
  let b := j.val-start
  let addr := p+2*(b*n+a)
  have ia : (i.val : ℤ)-start=(a : ℤ) := by dsimp [a]; omega
  have ja : (j.val : ℤ)-start=(b : ℤ) := by dsimp [b]; omega
  have loc : ((p : ℤ)+(((b : ℤ)*n+a)+((b : ℤ)*n+a))).toNat=addr := by dsimp [addr]; omega
  have read (u) (h : shifted start V p dst i j u) : u addr=V ⟨a,iv.2⟩ ⟨b,jv.2⟩ := h.1.1.coeff ⟨a,iv.2⟩ ⟨b,jv.2⟩
  apply Fragment.uniformBlock (det := by simp [SlideMatrices.inside,Named.Op.lower])
  · intro u v h g
    have ne : addr≠140 := by dsimp [addr]; have := h.1.1.above; omega
    simp [SlideMatrices.inside,blockBudget,atomBudget,Op.instruction,operands,memoryAddresses,Named.Op.lower,bank,
      Op.eval,Finsupp.update_apply,h.1.1.length,g.1.1.length,h.1.1.src,g.1.1.src,h.2.1,h.2.2,g.2.1,g.2.2,
      ia,ja,loc,ne,read u h,read v g]
  · intro u h
    have ne : addr≠140 := by dsimp [addr]; have := h.1.1.above; omega
    refine ⟨evalBlock_frame (by simp [SlideMatrices.inside,scratch,SlidePlane.locals,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [Val,SlideMatrices.inside,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1.length,h.1.1.src,
      h.2.1,h.2.2,ia,ja,loc,ne,read u h]
    rfl

theorem selectPath {n d} (start : ℕ) (V : Change n) (p dst : ℕ) (i j : Fin d) :
    SlideSteps.Fragment SlideMatrices.select scratch (state start V p dst i j) (Val (embed start V i j)) := by
  let E := shifted start V p dst i j
  let A := embed start V i j
  let x := (i.val : ℤ)-start
  let y := (j.val : ℤ)-start
  let os : Ops := [.sub 146 180 167,.sub 147 178 167,.sub 144 167 180]
  have init : SlideSteps.Fragment (block os) scratch (state start V p dst i j) (fun u => E u ∧ u 144= -x) := by
    apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
    · intro u v h g
      simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,memoryAddresses,
        operands,h.1.origin,g.1.origin,h.2.1,h.2.2,g.2.1,g.2.2]
    · intro u h
      have f : SameOutside ({144,146,147} : Finset ℕ) u (evalBlock os u) := by
        apply evalBlock_frame; simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]
      have fr := f.mono (show ({144,146,147} : Finset ℕ)⊆scratch by decide)
      refine ⟨fr,⟨⟨h.1.keep (fr.mono (scratch_in ..)),(f 180 (by decide)).trans h.2.1,(f 178 (by decide)).trans h.2.2⟩,?_,?_⟩,?_⟩
      all_goals simp [os,x,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.origin,h.2.1,h.2.2]
  have stable (u : Memory) (z : ℤ) (h : E u) : E (u.update 144 z) :=
    ⟨⟨h.1.1.keep (((SameOutside.refl scratch u).update (by decide) z).mono (scratch_in ..)),
      by simpa [Finsupp.update_apply] using h.1.2.1,by simpa [Finsupp.update_apply] using h.1.2.2⟩,
      by simpa [Finsupp.update_apply] using h.2.1,by simpa [Finsupp.update_apply] using h.2.2⟩
  let valid := start ≤ i.val ∧ i.val-start < n ∧ start ≤ j.val ∧ j.val-start < n
  have reject (bad : ¬valid) : SlideSteps.Fragment SlideMatrices.outside scratch E (Val A) := by
    have eq : A=(if i=j then 1 else 0) := by simp [A,embed,show ¬(start ≤ i.val ∧ i.val-start < n ∧ start ≤ j.val ∧ j.val-start < n) from bad]
    rw [eq]; exact diagonal i j E (fun _ h => h.1.2.1) (fun _ h => h.1.2.2) stable
  have ix : ∀ u, E u → u 146=x := fun _ h => h.2.1
  have jx : ∀ u, E u → u 147=y := fun _ h => h.2.2
  have sz : ∀ u, E u → u 168=(n : ℤ) := fun _ h => h.1.1.length
  have other (left : ¬0< -x) :
      SlideSteps.Fragment (SlideSwitch.select 167 178 SlideMatrices.outside
        (SlideSwitch.select 168 146 (SlideSwitch.select 168 147 SlideMatrices.inside SlideMatrices.outside) SlideMatrices.outside))
        scratch E (Val A) := by
    apply SlideSwitch.branch 167 178 _ _ (fun _ h => h.1.1.origin) (fun _ h => h.1.2.2) (by decide)
      (by simp [scratch]) stable (reset A)
    · intro bad; apply reject; dsimp [valid,x,y] at *; omega
    · intro jl
      apply SlideSwitch.branch 168 146 _ _ sz ix (by decide) (by simp [scratch]) stable (reset A)
      · intro ih
        apply SlideSwitch.branch 168 147 _ _ sz jx (by decide) (by simp [scratch]) stable (reset A)
        · intro jh
          have good : valid := by dsimp [valid,x,y] at *; omega
          have eq : A=V ⟨_,good.2.1⟩ ⟨_,good.2.2.2⟩ := dif_pos good
          rw [eq]; exact loadPath start V p dst i j ⟨good.1,good.2.1⟩ good.2.2
        · intro bad; apply reject; dsimp [valid,x,y] at *; omega
      · intro bad; apply reject; dsimp [valid,x,y] at *; omega
  apply init.seq
  apply Fragment.seq (g := SlideSwitch.skip scratch (Val A))
  by_cases off : 0< -x
  · exact Fragment.yes off (fun _ h => h.2) ((reject (by dsimp [valid,x] at *; omega)).weaken (fun _ h => h.1) (fun _ => id))
  · exact Fragment.no off (fun _ h => h.2) (by simp [scratch]) (reset A) ((other off).weaken (fun _ h => h.1) (fun _ => id))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed
