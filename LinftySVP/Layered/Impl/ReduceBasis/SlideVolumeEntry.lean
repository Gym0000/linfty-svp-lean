import LinftySVP.Layered.Impl.ReduceBasis.SlideVolume
import LinftySVP.Layered.Impl.ReduceBasis.SlideArrayEntry
import LinftySVP.Layered.Impl.ReduceBasis.ArrayConditional

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5
open private Gram.inside from LinftySVP.Layered.Impl.ReduceBasis.GramContract

def inputHeads (p m d k : ℕ) : Headers := Function.update (LLL.basicHeaders p m d) 70 (some (k : ℤ))
def heads (p m d q : ℕ) : Headers := Function.update (Gram.headers p m d) 22 (some (q : ℤ))

def ops : List Arith := [.lit 3 0,.lit 10 2,.mul 2 10 1,.mul 28 0 2,.add 5 4 28,.add 6 5 28,
  .add 7 6 2,.mul 28 0 10,.add 8 7 28,.add 9 8 10,.sub 22 1 70]
def prepare : Text := .seq (ArrayKernel.arithmetic ops) (.ifPos (Port.reg 22) .skip (ArrayKernel.arithmetic [.lit 22 0]))
def arrayCode : Text := .seq prepare (.seq Gram.code code)

private theorem descriptor {p m d k} (i : Port) (z : ℤ) (h : heads p m d (d-k) i=some z) (ne : i≠22) :
    result ops (inputHeads p m d k) i=some z := by
  fin_cases i <;> simp [heads,Gram.headers] at h ne <;> subst z
  all_goals simp [ops,result,Arith.update,Arith.val,Arith.dst,inputHeads,LLL.basicHeaders,
    Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] <;> ring

private theorem preparePath {K} (l : Layout K) (a : Grid K) (p m d k : ℕ) :
    Nonempty (Path prepare (l.store (inputHeads p m d k) a) (l.store (heads p m d (d-k)) a)) := by
  let h := inputHeads p m d k
  let built := result ops h
  let out := heads p m d (d-k)
  obtain ⟨first⟩ := arithPath l a ops h (by
    simp [ops,h,inputHeads,LLL.basicHeaders,defined,Arith.ready,Arith.update,Arith.dst,Function.update_apply])
  have test : built 22=some ((d : ℤ)-k) := by
    simp [built,h,ops,result,Arith.update,Arith.val,Arith.dst,inputHeads,LLL.basicHeaders]
  have c := conditional (r := Port.reg 22) (yes := .skip) (no := ArrayKernel.arithmetic [.lit 22 0])
    ((d : ℤ)-k) ((l.port built a _).trans test) (l.publicStore out a ctl (by simp [temps]))
  refine ⟨first.seq (Classical.choice (c ?_ ?_))⟩
  · intro pos
    refine ⟨(Path.skip (l.store built a)).weaken (headers_inc _ _ ?_)⟩
    intro i z hz
    by_cases eq : i=22
    · subst i; simp [out,heads] at hz; rw [test]; congr 1; omega
    · exact descriptor i z hz eq
  · intro off
    obtain ⟨zero⟩ := arithPath l a [.lit 22 0] built (by simp [defined,Arith.ready])
    refine ⟨zero.weaken (headers_inc _ _ ?_)⟩
    intro i z hz
    by_cases eq : i=22
    · subst i; simp [out,heads] at hz; simp [result,Arith.update,Arith.val,Arith.dst]; omega
    · simpa [result,Arith.update,Arith.dst,eq] using descriptor i z hz eq

theorem arrayPath {p m d} (hp : 257<p) (B : Mat m d) (k : ℕ) :
    let q := d-k
    let l := Gram.layout p m d hp
    Invocation l arrayCode (inputHeads p m d k) (outHeaders (heads p m d q) B q)
      (Gram.Data.start B).grid (powered (Gram.stage B d) (denominator B) q).grid := by
  intro q l bg
  let h := heads p m d q
  let g := Gram.stage B d
  have s : Gram.Static p m d h := by constructor <;> rfl
  obtain ⟨prep⟩ := preparePath (l.withBG bg) (Gram.Data.start B).grid p m d k
  have table : Gram.DataRow (l.withBG bg) h Gram.code (Gram.Data.start B) g := by
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    apply Gram.cols.run _ h (fun j => (Gram.stage B j).grid) d Gram.columnStep s.rank rfl rfl
    intro j
    apply Gram.column_run (hp := hp) (bg := bg) (s.counter Gram.cols (by decide) (by decide) d j.val) B j
    · simp [Gram.cols,Counter.env]
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  obtain ⟨vol⟩ := path hp bg s g q (Nat.sub_le ..) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by intro j; simp [g,Gram.stage])
  exact ⟨prep.seq ((Classical.choice table).seq vol)⟩

private theorem cover {p m d} (hp : 257<p) :
    Covers (Gram.owned p m d) (Gram.layout p m d hp) := by
  exact ⟨Gram.inside hp,fun i hi => by simp [Gram.owned,temps,show ctl=256 from rfl] at *; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
