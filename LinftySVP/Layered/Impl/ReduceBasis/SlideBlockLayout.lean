import LinftySVP.Layered.Impl.ReduceBasis.SizeContract
import LinftySVP.Layered.Impl.ReduceBasis.ArrayArith

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBlock
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private Gram.index_lt Gram.index_inj from LinftySVP.Layered.Impl.ReduceBasis.GramLayout
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

abbrev Key (m d len : ℕ) := Gram.Key m d ⊕ (Fin m × Fin len)

def target (p m d : ℕ) := Gram.limit p m d
def limit (p m d len : ℕ) := target p m d+2*(m*len)
def extra (p m d len : ℕ) (hp : 257<p) (bg : Store) : Layout (Fin m × Fin len) where
  addr k := target p m d+2*(k.1.val*len+k.2.val)
  background := bg
  above k := by dsimp [target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  apart := by
    rintro ⟨r,i⟩ ⟨s,j⟩ ne
    have h : r.val*len+i.val ≠ s.val*len+j.val := by
      intro eq; obtain ⟨rfl,rfl⟩ := Gram.index_inj eq; exact ne rfl
    dsimp; omega

theorem separated {p m d len} (hp : 257<p) (bg : Store) (k : Gram.Key m d) (j : Fin m × Fin len) :
    (Gram.layout p m d hp).addr k+1 < (extra p m d len hp bg).addr j :=
  (Gram.limitKey hp k).trans_le (Nat.le_add_right ..)

def layout (p m d len : ℕ) (hp : 257<p) (bg : Store) : Layout (Key m d len) :=
  (Gram.layout p m d hp).banks (extra p m d len hp bg) (separated hp bg)

def headers (p m d start len : ℕ) : Headers := fun b =>
  match b.val with
  | 22 => some start | 23 => some len | 24 => some (target p m d) | 25 => some (2*len : ℕ)
  | _ => Gram.headers p m d b

structure Static (p m d start len : ℕ) (h : Headers) extends Gram.Static p m d h : Prop where
  beginAt : h 22=some (start : ℤ)
  count : h 23=some (len : ℤ)
  out : h 24=some (target p m d : ℤ)
  outStride : h 25=some ((2*len : ℕ) : ℤ)

theorem initial (p m d start len : ℕ) : Static p m d start len (headers p m d start len) := by
  constructor
  · constructor <;> rfl
  all_goals rfl

def cols : Counter := ⟨23,26,27,by decide,by decide,by decide⟩
def dest : Entry := ⟨24,25,20,26⟩

theorem Static.counter {p m d start len h} (s : Static p m d start len h) (c : Counter)
    (idx : 10<c.index.val ∧ (c.index.val<22 ∨ 25<c.index.val))
    (rem : 10<c.left.val ∧ (c.left.val<22 ∨ 25<c.left.val))
    (n i : ℕ) : Static p m d start len (c.env h n i) := by
  have keep (b : Port) (lo : 22≤b.val) (hi : b.val≤25) : c.env h n i b=h b := by
    have f : b≠c.index := by rintro rfl; omega
    have g : b≠c.left := by rintro rfl; omega
    simp [Counter.env,f,g]
  exact ⟨s.toStatic.counter c idx.1 rem.1 n i,(keep 22 (by decide) (by decide)).trans s.beginAt,
    (keep 23 (by decide) (by decide)).trans s.count,(keep 24 (by decide) (by decide)).trans s.out,
    (keep 25 (by decide) (by decide)).trans s.outStride⟩

theorem targetAt {p m d start len h} {hp : 257<p} {bg : Store} (s : Static p m d start len h)
    (r : Fin m) (j : Fin len) (row : h 20=some (r.val : ℤ)) (colJ : h 26=some (j.val : ℤ)) :
    AtCell (layout p m d len hp bg) h dest (.inr (r,j)) := by
  refine ⟨by simp [dest,s.out],by simp [dest,s.outStride],by simp [dest,row],by simp [dest,colJ],?_⟩
  simp [dest,s.out,s.outStride,row,colJ,layout,Layout.banks,extra]; ring

def stage {m len} (A : Mat m len) (k : ℕ) : Grid (Fin m × Fin len) :=
  fun i => if i.2.val<k then some (A i.1 i.2) else none

def rowsStage {m len} (t : Grid (Fin m × Fin len)) (j : Fin len) (f : Point m)
    (k : ℕ) : Grid (Fin m × Fin len) := fun x => if x.2=j ∧ x.1.val<k then some (f x.1) else t x

@[simp] theorem rows_zero {m len} (t : Grid (Fin m × Fin len)) (j : Fin len) (f : Point m) :
    rowsStage t j f 0=t := by funext x; simp [rowsStage]

theorem rows_step {m len} (t : Grid (Fin m × Fin len)) (j : Fin len) (f : Point m) (r : Fin m) :
    Function.update (rowsStage t j f r.val) (r,j) (some (f r)) = rowsStage t j f (r.val+1) := by
  funext x; obtain ⟨i,c⟩ := x
  by_cases same : c=j
  · subst c; by_cases eq : i=r
    · subst i; simp [rowsStage]
    · have ne : i.val≠r.val := fun e => eq (Fin.ext e)
      simp [rowsStage,Function.update_apply,eq,(by omega),le_iff_lt_or_eq,ne]
  · simp [rowsStage,Function.update_apply,same]

theorem rows_full {m len} (A : Mat m len) (j : Fin len) :
    rowsStage (stage A j.val) j (col A j) m = stage A (j.val+1) := by
  funext x; obtain ⟨r,c⟩ := x
  by_cases eq : c=j
  · subst c; simp [rowsStage,stage,col]
  · have ne : c.val≠j.val := fun e => eq (Fin.ext e)
    simp [rowsStage,stage,eq,(by omega),ne,le_iff_lt_or_eq]

theorem patch {K J} [DecidableEq K] [DecidableEq J] (a : Grid K) (b : Grid J) (j : J) (q : ℚ) :
    Function.update (Sum.elim a b) (.inr j) (some q) = Sum.elim a (Function.update b j (some q)) := by
  funext k; rcases k with k|k <;> simp [Function.update_apply]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBlock
