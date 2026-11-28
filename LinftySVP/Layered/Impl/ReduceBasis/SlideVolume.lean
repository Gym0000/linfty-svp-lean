import LinftySVP.Layered.Impl.ReduceBasis.LLLFuel
import LinftySVP.Layered.Impl.ReduceBasis.ArrayReturn

/-! The prefix in slide's fuel uses the denominator of the whole B. Only
the first d-k squared GS lengths enter the volume. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5

def count : Counter := ⟨22,16,17,by decide,by decide,by decide⟩
def stepCode : Text := .seq (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell)
  (LLL.scaleCell Gram.ratioCell Gram.ratioCell 32)
def core : Text := .seq (literal 1 Gram.ratioCell) (count.code stepCode)
def powered {m d} (a : Gram.Data m d) (D k : ℕ) := {a with ratio := some (prefixVolume D a.basis k)}

theorem corePath {p m d h} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (D q : ℕ) (bound : q≤d) (ix : h 22=some (q : ℤ)) (scale : h 32=some ((D : ℤ)*D))
    (free : Gram.Free count h) (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    Gram.DataRow (Gram.layout p m d hp bg) h core a (powered a D q) := by
  let l := Gram.layout p m d hp bg
  let state := powered a D
  let begin := literalPath (l := l) (a := a.grid) s.ratioAt 1
  have init : Row l h (literal 1 Gram.ratioCell) a.grid (state 0).grid := by
    simpa only [Gram.updateRatio,state,powered,LLL.vol_zero,Int.cast_one] using begin
  apply Nonempty.intro
  apply init.seq
  apply Classical.choice
  apply (count.run l h (fun k => (state k).grid) q stepCode ix free.1 free.2)
  intro i
  let j : Fin d := i.castLE bound
  let hh := count.env h q i.val
  let st := s.counter count (by decide) (by decide) q i.val
  have col : hh 16=some (j.val : ℤ) := by simp [hh,j,count,Counter.env]
  have ds : hh 32=some ((D : ℤ)*D) := by simp [hh,count,Counter.env,scale]
  let x := prefixVolume D a.basis j.val
  let y := gsSq a.basis j
  let t := {a with ratio := some (x*y)}
  let mul := binaryPath (l := l) (a := (state j.val).grid) .mul st.ratioAt (st.sqAt col) st.ratioAt
    (show (state j.val).ratio=some x from rfl) (sq j)
  have first : Row l hh (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell) (state j.val).grid t.grid := by
    simpa only [Gram.updateRatio,Rational.Kind.value,hh,t,y,state,powered] using mul
  obtain ⟨scaled⟩ := LLL.scalePath (l := l) (a := t.grid) st.ratioAt st.ratioAt 32 (x*y) _ rfl ds
  have last : Row l hh (LLL.scaleCell Gram.ratioCell Gram.ratioCell 32) t.grid (state (j.val+1)).grid := by
    simpa only [Gram.updateRatio,Int.cast_mul,Int.cast_natCast,state,powered,LLL.vol_step,t,x,y] using scaled
  exact ⟨first.seq last⟩

def fuel {m d} (B : Mat m d) (q : ℕ) := (prefixVolume (denominator B) B q).num.natAbs.size+1
def fuelOps : List Arith := [.lit 47 1,.add 30 46 47]
def code : Text := .seq LLL.denCode (.seq (ArrayKernel.arithmetic [.mul 32 31 31])
  (.seq core (.seq (readField Gram.ratioCell false 45) (.seq (LLLBits.code 45 46) (ArrayKernel.arithmetic fuelOps)))))

def outHeaders {m d} (h : Headers) (B : Mat m d) (q : ℕ) : Headers :=
  let D := (denominator B : ℤ)
  let P := prefixVolume (denominator B) B q
  let h₁ := Function.update (Function.update h 31 (some D)) 32 (some (D*D))
  let h₂ := Function.update (Function.update h₁ 45 (some P.num)) 46 (some (bits P.num : ℤ))
  Function.update (Function.update h₂ 47 (some 1)) 30 (some (fuel B q : ℤ))

theorem path {p m d h} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (q : ℕ) (bound : q≤d) (ix : h 22=some (q : ℤ)) (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h)
    (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    let l := Gram.layout p m d hp bg
    Nonempty (Path code (l.store h a.grid) (l.store (outHeaders h a.basis q) (powered a (denominator a.basis) q).grid)) := by
  intro l
  let D := denominator a.basis
  let P := prefixVolume D a.basis q
  let h₁ := Function.update h (31 : Port) (some (D : ℤ))
  let h₂ := Function.update h₁ (32 : Port) (some ((D : ℤ)*D))
  let h₃ := Function.update h₂ (45 : Port) (some P.num)
  let h₄ := Function.update h₃ (46 : Port) (some (bits P.num : ℤ))
  let g := powered a D q
  obtain ⟨den⟩ := LLL.denominatorPath hp bg s a fr fc
  obtain ⟨mul⟩ := arithPath l a.grid [.mul 32 31 31] h₁ (by simp [defined,Arith.ready,h₁])
  have mul' : Path (ArrayKernel.arithmetic [.mul 32 31 31]) (l.store h₁ a.grid) (l.store h₂ a.grid) := by
    simpa [h₂,h₁,result,Arith.update,Arith.val,Arith.dst] using mul
  let st := LLL.updatedStatic (LLL.updatedStatic s 31 (by decide) (D : ℤ)) 32 (by decide) ((D : ℤ)*D)
  obtain ⟨vol⟩ := corePath hp bg st a D q bound (by simp [h₂,h₁,ix]) (by simp [h₂])
    (by simpa [count,h₂,h₁,Gram.Free,Gram.cols] using fc) sq
  let read := readFieldPath (l := l) (h := h₂) (a := g.grid) st.ratioAt false 45 P rfl
  have raw : Path (readField Gram.ratioCell false 45) (l.store h₂ g.grid) (l.store h₃ g.grid) := read
  obtain ⟨size⟩ := LLLBits.path l h₃ g.grid 45 46 P.num (by simp [h₃])
  obtain ⟨add⟩ := arithPath l g.grid fuelOps h₄ (by
    simp [fuelOps,defined,Arith.ready,Arith.update,Arith.dst,h₄])
  have ret : result fuelOps h₄=outHeaders h a.basis q := by
    simp [fuelOps,result,Arith.update,Arith.dst,Arith.val,outHeaders,fuel,h₄,h₃,h₂,h₁,D,P,bits]
    rfl
  rw [ret] at add
  exact ⟨den.seq (mul'.seq (vol.seq (raw.seq (size.seq add))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
