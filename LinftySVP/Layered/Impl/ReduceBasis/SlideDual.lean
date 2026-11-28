import LinftySVP.Layered.Impl.ReduceBasis.SlideDualStore
import LinftySVP.Layered.Impl.ReduceBasis.LLLEntry

/-! Dense intrinsic duals from the same three input registers as LLL.
The input plane remains readable and the result occupies SizePass.baseR. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def outputCols : Counter := ⟨1,24,25,by decide,by decide,by decide⟩
def emit (rev num : Bool) : Text :=
  .seq (block (indexOps rev 1 24 16)) (.seq column (save num))
def body (rev num : Bool) : Text := .seq Gram.code (outputCols.code (emit rev num))
def code (rev num : Bool) : Text := .seq LLL.prepare (body rev num)

def resultMatrix {m d} (B : Mat m d) (rev num : Bool) : Mat m d :=
  fun r j => takeValue num (dual B (source num r) (source rev j))

def table {m d} (A : Mat m d) (k : ℕ) : SizePass.Tables m d :=
  ⟨fun _ => none, fun _ _ => none, fun j r => if j.val<k then some (A r j) else none⟩

private theorem emitPath {p m d} (hp : 257 < p) (bg : Store) (B : Mat m d) (rev num : Bool)
    (j : Fin d) :
    let h := outputCols.env (SizePass.headers p m d 0) d j.val
    let g := Gram.stage B d
    let A := resultMatrix B rev num
    Nonempty (Row (SizePass.layout p m d hp bg) h (emit rev num)
      (SizePass.image g (table A j.val)) (SizePass.image g (table A (j.val+1)))) := by
  intro h g A
  let l := SizePass.layout p m d hp bg
  let i := source rev j
  let h' := Function.update h (16 : Port) (some (i.val : ℤ))
  let t := table A j.val
  have cj : h 24=some (j.val : ℤ) := by simp [h,outputCols,Counter.env]
  have s := (SizePass.Static.initial p m d 0).counter outputCols (by decide) (by decide) d j.val
  have st := keepStatic s 16 (by decide) (i.val : ℤ)
  obtain ⟨init⟩ := indexPath l h (SizePass.image g t) rev 1 24 16 j s.rank cj
  let compute :=  SizePass.liftGram bg t fun rest => columnPath (hp := hp) (bg := rest) st.toStatic B i
    (by simp) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨write⟩ := savePath (hp := hp) (bg := bg) st (workVec B (col (dual B) i)) t
    (col (dual B) i) j num (by simpa using cj) ⟨rfl,rfl⟩ rfl (fun _ => rfl)
  obtain ⟨v⟩ := scope l l h 16 (i.val : ℤ) rfl init (compute.seq write)
  refine ⟨v.weaken ?_⟩
  apply Gram.grid_le
  intro key x hit
  rcases key with key|key
  · cases key <;> first | exact hit | contradiction
  · cases key with
    | coeff a | change a b => exact hit
    | output r k =>
      by_cases eq : k=j
      · subst k; simpa [SizePass.image,SizePass.Tables.grid,table,A,resultMatrix,col,i] using hit
      · have ne : k.val≠j.val := fun e => eq (Fin.ext e)
        have lt : k.val < j.val+1 ↔ k.val<j.val := by omega
        simpa [SizePass.image,SizePass.Tables.grid,t,table,eq,lt,ne,le_iff_lt_or_eq] using hit

def inputGrid {m d} (B : Mat m d) :=
  SizePass.image (Gram.Data.start B) (⟨fun _ => none,fun _ _ => none,fun _ _ => none⟩ : SizePass.Tables m d)
def outputGrid {m d} (B A : Mat m d) := SizePass.image (Gram.stage B d) (table A d)

theorem arrayPath {p m d} (hp : 257 < p) (B : Mat m d) (rev num : Bool) :
    let l := SizePass.layout p m d hp (fun _ => none)
    Invocation l (code rev num) (LLL.basicHeaders p m d) (SizePass.headers p m d 0)
      (inputGrid B) (outputGrid B (resultMatrix B rev num)) := by
  intro l bg
  let e := l.withBG bg
  let h := SizePass.headers p m d 0
  let A := resultMatrix B rev num
  have s := SizePass.Static.initial p m d 0
  obtain ⟨prep⟩ := LLL.preparePath e (inputGrid B) p m d
  have first : Path LLL.prepare (e.store (LLL.basicHeaders p m d) (inputGrid B)) (e.store h (inputGrid B)) := by
    apply prep.weaken (headers_inc _ _ ?_)
    intro b z hz
    fin_cases b <;> first | exact hz | contradiction
  obtain ⟨gs⟩ := SizePass.gramPath (hp := hp) (bg := bg) s B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (table A 0)
  have go := outputCols.run e h (fun k => SizePass.image (Gram.stage B d) (table A k)) d (emit rev num)
    s.rank rfl rfl (emitPath hp bg B rev num)
  exact ⟨first.seq (gs.seq (Classical.choice go))⟩

theorem pairs {p m d} (hp : 257<p) (B A : Mat m d) (v : Memory)
    (post : Represents ((SizePass.layout p m d hp (fun _ => none)).store (SizePass.headers p m d 0)
      (outputGrid B A)) v) (i : Fin m) (j : Fin d) :
    Rational.Pair v (SizePass.baseR p m d+2*(i.val*d+j.val)) (A i j) := by
  let l := SizePass.layout p m d hp (fun _ => none)
  let key : Gram.Key m d ⊕ SizePass.Key m d := .inr (.output i j)
  have val : outputGrid B A key=some (A i j) := by simp [key,outputGrid,SizePass.image,SizePass.Tables.grid,table,j.isLt]
  obtain ⟨n,den⟩ := l.known (SizePass.headers p m d 0) val
  have addr : l.addr key=SizePass.baseR p m d+2*(i.val*d+j.val) := by
    simp [l,key,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseR,SizePass.baseU]; ring
  rw [← addr]; exact ⟨post _ _ n,post _ _ den⟩

theorem reverse_eq {m d} (B : Mat m d) : resultMatrix B true false = reverseDual B := by
  rw [reverseDual,tabulate_eq]; rfl
theorem return_eq {d} (U : Change d) :
    resultMatrix (intMatrixRat U) true true = intMatrixRat (returnDual U) := by
  rw [returnDual,tabulate_eq]; rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
