import LinftySVP.Layered.Impl.ReduceBasis.SlideEmbedValue

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideTransfer (linear)

def address {d} (dst : ℕ) (trans : Bool) (i j : Fin d) :=
  dst+2*(if trans then linear j i else linear i j)

theorem writePath {d} (dst : ℕ) (trans : Bool) (i j : Fin d) (z : ℤ) (hi : 257<dst) :
    SlideSteps.Fragment (SlideMatrices.writeInteger trans) (SlidePlane.writes (address dst trans i j))
      (fun u => u 161=(d : ℤ) ∧ u 166=(dst : ℤ) ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ) ∧ u 142=z)
      (fun v => Rational.Pair v (address dst trans i j) (z : ℚ)) := by
  let w := address dst trans i j
  let x := if trans then j else i
  let y := if trans then i else j
  have a : ((dst : ℤ)+(((x.val : ℤ)*d+y.val)+((x.val : ℤ)*d+y.val))).toNat=w := by
    cases trans <;> dsimp [w,address,linear,x,y] <;> omega
  have b : ((dst : ℤ)+(((x.val : ℤ)*d+y.val)+((x.val : ℤ)*d+y.val))+1).toNat=w+1 := by
    cases trans <;> dsimp [w,address,linear,x,y] <;> omega
  have high : 257<w := by dsimp [w,address]; omega
  have ne (i : ℕ) (low : i≤149) : i≠w := by omega
  have inv (i : ℕ) (low : i≤149) : w≠i := by omega
  cases trans <;> dsimp [x,y] at a b <;> apply Fragment.uniformBlock (det := by simp [SlideMatrices.writeInteger,Named.Op.lower])
  all_goals first
    | intro m v h g
      simp (disch := decide) [SlideMatrices.writeInteger,blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,
        memoryAddresses,operands,Finsupp.update_apply,h.1,g.1,h.2.1,g.2.1,h.2.2.1,g.2.2.1,h.2.2.2.1,g.2.2.2.1,
        h.2.2.2.2,g.2.2.2.2,a,b,ne]
    | intro m h
      refine ⟨evalBlock_frame ?_,?_⟩
      · change writesIn (SlidePlane.writes w) _ m
        simp (disch := decide) [SlideMatrices.writeInteger,SlidePlane.writes,SlidePlane.locals,writesIn,Op.writeAddress,
          Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,a,b,ne]
      · change Rational.Pair _ w _
        constructor <;> simp (disch := decide) [SlideMatrices.writeInteger,evalBlock,Op.eval,Named.Op.lower,bank,
          Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,a,b,ne,inv]

theorem run {n d} (start : ℕ) (V : Change n) (p dst : ℕ) (hd : 257<dst) :
    let A := embed (d := d) start V
    SlideSteps.Fragment SlideMatrices.embedCode (SlidePlane.region dst d d) (Input d start V p dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear i j) (A i j : ℚ)) := by
  intro A
  let l := SlideTransfer.rowMap dst d d hd
  let f : Mat d d := fun i j => (A i j : ℚ)
  have go := SlidePlane.paint l f (Input d start V p dst) (.seq SlideMatrices.select (SlideMatrices.writeInteger false))
    (fun fr h => h.keep fr) (fun _ h => ⟨h.rows,h.rank⟩) (by
      intro i j
      have sub : scratch⊆SlidePlane.writes (l.word i j) := by
        intro n h; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      let P (m : Memory) := m 161=(d : ℤ) ∧ m 166=(dst : ℤ) ∧ m 180=(i.val : ℤ) ∧ m 178=(j.val : ℤ) ∧ m 142=A i j
      have op : SlideSteps.Fragment SlideMatrices.select (SlidePlane.writes (l.word i j))
          (state start V p dst i j) P := by
        apply SlideCount.retain (selectPath start V p dst i j) sub
        intro a b h fr v
        exact ⟨(fr 161 (by decide)).trans h.1.rank,(fr 166 (by decide)).trans h.1.output,
          (fr 180 (by decide)).trans h.2.1,(fr 178 (by decide)).trans h.2.2,v⟩
      exact op.seq (writePath dst false i j _ hd))
  exact go.weaken (fun _ => id) (fun _ h => h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed
