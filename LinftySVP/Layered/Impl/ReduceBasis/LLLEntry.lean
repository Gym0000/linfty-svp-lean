import LinftySVP.Layered.Impl.ReduceBasis.ArrayAudit
import LinftySVP.Layered.Impl.ReduceBasis.LLLContract

/-! Build the descriptor bank from the matrix base, row count and column
count. The array is the writable input plane of the LLL working arena. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5

def basicHeaders (p m d : ℕ) : Headers := fun i => match i.val with
  | 0 => some m | 1 => some d | 4 => some p | _ => none

def descriptorOps : List Arith :=
  [.lit 3 0,.lit 10 2,.mul 2 10 1,.mul 65 0 2,.add 5 4 65,.add 6 5 65,.add 7 6 2,
   .mul 66 0 10,.add 8 7 66,.add 9 8 10,.add 11 9 10,.add 12 11 2,.mul 66 1 2,
   .add 13 12 66,.lit 14 0,.add 34 13 65,.add 35 34 66,.add 23 35 66,.lit 67 1,
   .add 24 23 67,.lit 68 3,.add 25 23 68,.lit 68 5,.add 26 23 68,.lit 27 7,.lit 28 0]

def prepare : Text := .seq (ArrayKernel.arithmetic descriptorOps)
  (.ifPos (Port.reg 1) (ArrayKernel.arithmetic [.sub 28 1 67]) .skip)
def arrayCode : Text := .seq prepare code

private def built (p m d : ℕ) := result descriptorOps (basicHeaders p m d)
private def completed (p m d : ℕ) := Function.update (built p m d) (28 : Port) (some ((d-1 : ℕ) : ℤ))

private theorem complete (p m d : ℕ) (i : Port) (z : ℤ) (hw : headers p m d i=some z) :
    completed p m d i=some z := by
  fin_cases i <;> simp [headers,SizePass.headers,Gram.headers] at hw <;> subst z
  all_goals simp [completed,built,descriptorOps,result,Arith.update,Arith.dst,Arith.val,basicHeaders,
    uBase,vBase,cacheBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
    Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] <;> ring

theorem preparePath {K} (l : Layout K) (a : Grid K) (p m d : ℕ) :
    Nonempty (Path prepare (l.store (basicHeaders p m d) a) (l.store (headers p m d) a)) := by
  let h := built p m d
  let out := completed p m d
  have ok : defined descriptorOps (basicHeaders p m d) := by
    simp [descriptorOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,basicHeaders,Function.update_apply]
  obtain ⟨build⟩ := arithPath l a descriptorOps _ ok
  have rank : h 1=some (d : ℤ) := by rfl
  have one : h 67=some 1 := by rfl
  have rows := conditional (yes := ArrayKernel.arithmetic [.sub 28 1 67]) (no := .skip)
    (Port.reg 1) (d : ℤ) ((l.port h a 1).trans rank) (l.publicStore out a ctl (by simp [temps]))
  have branches : Nonempty (Path (.ifPos (Port.reg 1) (ArrayKernel.arithmetic [.sub 28 1 67]) .skip)
      (l.store h a) (l.store out a)) := by
    apply rows
    · intro pos
      obtain ⟨decr⟩ := arithPath l a [.sub 28 1 67] h (by simp [defined,Arith.ready,rank,one])
      have e : ((d : ℤ)-1)=((d-1 : ℕ) : ℤ) := by omega
      change Nonempty (Path _ (l.store h a) (l.store (Function.update h 28 (some ((d-1 : ℕ) : ℤ))) a))
      simpa only [result,Arith.update,Arith.dst,Arith.val,rank,one,Option.getD_some,e] using Nonempty.intro decr
    · intro neg
      have hd : d=0 := by omega
      have eo : out=h := by funext i; by_cases eq : i=28 <;> simp [out,completed,eq,hd,h,built,descriptorOps,result,Arith.update,Arith.dst,Arith.val]
      rw [eo]; exact ⟨Path.skip _⟩
  exact ⟨(build.seq (Classical.choice branches)).weaken (headers_inc l a (complete p m d))⟩

theorem arrayPath {p m d} (hp : 257 < p) (B : Mat m d) :
    let l := layout p m d hp (fun _ => none)
    let q := lll B
    Invocation l arrayCode (basicHeaders p m d) (active p m d 0 q.localOps q.peak (C5.width B)) (bare B).grid (onlyU q.out) := by
  intro l q bg
  obtain ⟨start⟩ := preparePath (l.withBG bg) (bare B).grid p m d
  obtain ⟨body⟩ := fullPath hp B bg
  exact ⟨start.seq body⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
