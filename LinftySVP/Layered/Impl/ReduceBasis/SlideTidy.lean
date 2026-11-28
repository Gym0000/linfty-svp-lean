import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyPass

/-! Complete physical tidy on a writable copy of B and a transposed integer
change table. Both the new change and the C5 ledger are read from the return. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def costArg {m d} (B : Mat m d) (U : Change d) :=
  let A := applyChange B U
  width B + width A + width (intMatrixRat U) + width (intMatrixRat (LLL.updated A U))

theorem model {m d} (B : Mat m d) (U : Change d) :
    tidy B U = C5.arithmetic (costArg B U) (LLL.updated (applyChange B U) U) := by
  simp only [tidy,costArg,LLL.updated,C5.ArithmeticProof.matRead]

def start : Text := ArrayKernel.arithmetic [.lit 60 0]
def finishOps : List Arith :=
  [.lit 61 2,.add 56 60 61,.mul 56 56 56,.mul 56 56 56,.mul 56 56 56,.lit 61 64,
   .mul 56 61 56,.add 57 60 3]
def finishCode : Text := ArrayKernel.arithmetic finishOps
def outHeaders (p m d w : ℕ) : Headers :=
  Function.update (Function.update (LLL.headers p m d) 56 (some (arithmeticFee w : ℤ))) 57 (some (w : ℤ))

theorem finishPath {p m d} (l : Layout (LLL.Key m d)) (a : Grid _) (w : ℕ) :
    Nonempty (Path finishCode (l.store (sumHeaders p m d w) a) (l.store (outHeaders p m d w) a)) := by
  let h := sumHeaders p m d w
  have width : h 60=some (w : ℤ) := rfl
  have zero : h 3=some 0 := rfl
  have ok : defined finishOps h := by
    simp [finishOps,defined,Arith.ready,Arith.update,Arith.dst,Function.update_apply,width,zero]
  obtain ⟨g⟩ := arithPath l a finishOps h ok
  refine ⟨g.weaken (headers_inc _ _ ?_)⟩
  intro b z hit
  by_cases b56 : b=56
  · subst b
    simp [outHeaders] at hit
    simp [result,finishOps,Arith.update,Arith.dst,Arith.val,width,←hit,arithmeticFee]; ring
  by_cases b57 : b=57
  · subst b
    simpa [result,finishOps,Arith.update,Arith.dst,Arith.val,width,zero,outHeaders] using hit
  by_cases b60 : b=60
  · subst b; contradiction
  by_cases b61 : b=61
  · subst b; contradiction
  simpa [outHeaders,h,sumHeaders,result,finishOps,Arith.update,Arith.dst,b56,b57,b60,b61] using hit

def body : Text := .seq start
  (.seq (measure LLL.basisWidth) (.seq changeBasis (.seq (measure LLL.basisWidth)
    (.seq (measure LLL.changeWidth) (.seq reduceChange (.seq (measure LLL.changeWidth) finishCode))))))
def code : Text := .seq LLL.prepare body

theorem arrayPath {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) :
    let l := LLL.layout p m d hp (fun _ => none)
    Invocation l code (LLL.basicHeaders p m d) (outHeaders p m d (costArg B U))
      (LLL.initialData B U).grid (LLL.onlyU (tidy B U).out) := by
  intro l bg
  let e := l.withBG bg
  let A := applyChange B U
  let V := LLL.updated A U
  let b := width B
  let ba := b+width A
  let bau := ba+width (intMatrixRat U)
  obtain ⟨prepare⟩ := LLL.preparePath e (LLL.initialData B U).grid p m d
  obtain ⟨init⟩ := arithPath e (LLL.initialData B U).grid [.lit 60 0] (LLL.headers p m d) (by simp [defined,Arith.ready])
  obtain ⟨wb⟩ := measureB (hp := hp) (bg := bg) B U 0
  simp only [Nat.zero_add] at wb
  obtain ⟨applyU⟩ := changeBasisPath (hp := hp) (bg := bg) (sumStatic p m d b) B U
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨wa⟩ := measureB (hp := hp) (bg := bg) A U b
  obtain ⟨wu⟩ := measureU (hp := hp) (bg := bg) A U ba
  obtain ⟨reduce⟩ := reduceChangePath (hp := hp) (bg := bg) (sumStatic p m d bau) A U
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨wv⟩ := measureU (hp := hp) (bg := bg) A V bau
  obtain ⟨bill⟩ := finishPath (p := p) e (LLL.initialData A V).grid (costArg B U)
  rw [model]
  let last := bill.weaken (LLL.returnU hp bg (LLL.initialData A V) V (fun _ _ => rfl))
  exact ⟨prepare.seq (init.seq (wb.seq (applyU.seq (wa.seq (wu.seq (reduce.seq (wv.seq last)))))))⟩

theorem readback {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) (v : Memory) :
    let l := LLL.layout p m d hp (fun _ => none)
    let w := costArg B U
    let r := tidy B U
    Represents (l.store (outHeaders p m d w) (LLL.onlyU r.out)) v → LLL.decode p m d v=r := by
  intro l w r post
  let V := (tidy B U).out
  let h := outHeaders p m d w
  have arr : (fun (i j : Fin d) => v (LLL.uBase p m d+2*(j.val*d+i.val)))=V := by
    funext i j
    have k := l.known h (a := LLL.onlyU V) (k := .inr (.current i j)) (x := (V i j : ℚ)) rfl
    exact (post _ _ k.1).trans (Rat.num_intCast _)
  change (⟨_,_,[],_⟩ : Run (Change d))=r
  rw [arr,post _ _ (l.port h (LLL.onlyU V) 56),post _ _ (l.port h (LLL.onlyU V) 57)]
  simp [r,V,w,model,C5.arithmetic]

noncomputable def budget {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) :=
  (Classical.choice (arrayPath hp B U (fun _ => none))).budget

theorem run {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) (w : Window)
    (fit : (budget hp B U).fits w) (u : Memory)
    (pre : Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d)
      (LLL.initialData B U).grid) u) :
    ∃ v k, Steps w code u v k ∧ k ≤ (budget hp B U).steps ∧ SameOutside (LLL.owned p m d) u v ∧
      LLL.decode p m d v = tidy B U := by
  obtain ⟨v,k,st,bd,fr,out⟩ := returnFrame _ (LLL.cover hp _) (arrayPath hp B U) w u fit pre
  exact ⟨v,k,st,bd,fr,readback hp B U v out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
