import LinftySVP.Layered.Impl.ReduceBasis.SlideDualColumn
import LinftySVP.Layered.Impl.ReduceBasis.ArrayRegister
import LinftySVP.Layered.Impl.ReduceBasis.ArraySpill

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def source {n} (rev : Bool) (i : Fin n) : Fin n := if rev then i.rev else i

def indexOps (rev : Bool) (len src dst : Port) : Ops :=
  if rev then [.sub 130 len.reg src.reg,.const 131 1,.sub dst.reg 130 131]
  else copyIndex src dst

theorem indexPath {K n} (l : Layout K) (h : Headers) (a : Grid K) (rev : Bool)
    (len src dst : Port) (i : Fin n) (bound : h len=some (n : ℤ)) (ix : h src=some (i.val : ℤ)) :
    Nonempty (Path (block (indexOps rev len src dst)) (l.store h a)
      (l.store (Function.update h dst (some ((source rev i).val : ℤ))) a)) := by
  cases rev with
  | false => exact copyIndexPath l h a src dst _ ix
  | true =>
    let os := indexOps true len src dst
    let v := (n : ℤ) - i.val
    have cast : ((i.rev.val : ℕ) : ℤ) = v-1 := by
      have := i.isLt
      simp only [Fin.val_rev,v]; omega
    have ok : Ready os (l.store h a) := by
      simp [os,indexOps,Ready,access,access.bin,Access.ready,after,Put,word,Named.Op.lower,bank,bound,ix]
    refine ⟨(blockPath os _ ok).weaken ?_⟩
    rw [l.setPort]
    have first := Included.add v (l.publicStore h a 130 (by decide))
    have both := first.trans (Included.add (i := 131) 1 (by simp [Put,l.publicStore h a 131 (by decide)]))
    simpa [Included,os,indexOps,source,outBlock,after,access,access.bin,word,bound,ix,cast,v,Put,sub_sub] using
      both.put dst.reg.val (v-1)

/-- The integer return stores the numerator of each rational pair with its own
unit denominator. This also applies to nonunimodular and singular inputs. -/
def takeValue (num : Bool) (x : ℚ) : ℚ := if num then (x.num : ℚ) else x

def storeValue (num : Bool) (s d : Entry) : Text :=
  if num then .seq (block (loadPair s 10 11))
    (.seq (block [.const 11 1]) (block (savePair d 10 11)))
  else copy s d

theorem storePath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {s d i j}
    (num : Bool) (src : AtCell l h s i) (dst : AtCell l h d j) (x : ℚ) (hx : a i=some x) :
    Nonempty (Row l h (storeValue num s d) a (Function.update a j (some (takeValue num x)))) := by
  cases num with
  | false => exact ⟨copyPath src dst hx⟩
  | true =>
    let t := l.store h a
    let fix : Ops := [.const 11 1]
    have mid : Path (block fix) (putPair t 10 x) (putPair t 10 (x.num : ℚ)) := by
      apply (blockPath _ _ (by simp [fix,Ready,Access.ready,access,Named.Op.lower,bank])).weaken
      simp [fix,outBlock,after,access,putPair,Put,Function.update_idem,Included.refl]
    exact ⟨(fetch src hx).seq (mid.seq (writeCell dst _))⟩

/-- Updating a temporary descriptor leaves the complete SizePass bank live. -/
theorem keepStatic {p m d cut h} (s : SizePass.Static p m d cut h) (k : Port) (hi : 14 < k.val)
    (v : ℤ) : SizePass.Static p m d cut (Function.update h k (some v)) := by
  have keep (b : Port) (low : b.val ≤ 14) : Function.update h k (some v) b = h b :=
    Function.update_of_ne (by intro eq; subst b; omega) ..
  constructor
  · constructor <;> rw [keep _ (by decide)] <;> first
      | exact s.n | exact s.rank | exact s.stride | exact s.zero | exact s.basis | exact s.star
      | exact s.square | exact s.vec | exact s.q | exact s.t | exact s.two
  all_goals rw [keep _ (by decide)] <;> first | exact s.co | exact s.ch | exact s.out | exact s.threshold

def saveCell (num : Bool) : Text :=
  .seq (block (indexOps num 0 20 22)) (storeValue num (Gram.elem Gram.resCol 22) (SizePass.outputCell 20 24))
def save (num : Bool) := Gram.rows.code (saveCell num)

theorem savePath {p m d cut h} {hp : 257<p} {bg : Store} (s : SizePass.Static p m d cut h)
    (g : Gram.Data m d) (t : SizePass.Tables m d) (v : Point m) (j : Fin d) (num : Bool)
    (cj : h 24=some (j.val : ℤ)) (free : Gram.Free Gram.rows h) (fresh : h 22=none)
    (input : ∀ r, g.residual r=some (v r)) :
    let f := fun r => takeValue num (v (source num r))
    Nonempty (Row (SizePass.layout p m d hp bg) h (save num) (SizePass.image g t)
      (SizePass.image g {t with output := Function.update t.output j (fun r => some (f r))})) := by
  intro f
  let l := SizePass.layout p m d hp bg
  let state (k : ℕ) := {t with output := Function.update t.output j (Gram.partialVec (t.output j) f k)}
  have loop := Gram.rows.run l h (fun k => SizePass.image g (state k)) m (saveCell num) s.n free.1 free.2
  apply (by simpa [state,save] using loop : _ → _)
  intro r
  let hh := Gram.rows.env h m r.val
  let rr := source num r
  let hh' := Function.update hh (22 : Port) (some (rr.val : ℤ))
  have st := s.counter Gram.rows (by decide) (by decide) m r.val
  have sx := keepStatic st 22 (by decide) (rr.val : ℤ)
  have ix : hh 20=some (r.val : ℤ) := Gram.row_index h m r
  obtain ⟨pre⟩ := indexPath l hh (SizePass.image g (state r.val)) num 0 20 22 r st.n ix
  have read : AtCell l hh' (Gram.elem Gram.resCol 22) (.inl (.residual rr)) :=
    (sx.toStatic.resAt (hp := hp) (bg := fun _ => none) (by simp [hh'])).left
      (SizePass.extra p m d hp bg) (SizePass.separated hp bg)
  have out := sx.outputAt (hp := hp) (bg := bg) (a := 20) (b := 24) (i := r) (j := j)
    (by simpa [hh'] using ix) (by simp [hh',hh,Gram.rows,Counter.env,cj])
  obtain ⟨copy⟩ := storePath (a := SizePass.image g (state r.val)) num read out _ (input rr)
  have next := scope l l hh 22 (rr.val : ℤ) (by simp [hh,Gram.rows,Counter.env,fresh]) pre copy
  simpa [saveCell,SizePass.updateOutput,state,Gram.partial_step,Function.update_idem,rr,f] using next

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
