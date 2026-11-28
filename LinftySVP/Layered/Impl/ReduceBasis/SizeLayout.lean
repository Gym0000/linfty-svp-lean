import LinftySVP.Layered.Impl.ReduceBasis.GramContract
import LinftySVP.Layered.Impl.ReduceBasis.ArrayBanks
import LinftySVP.Layered.Impl.ReduceBasis.ArrayIntegers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract
open private Gram.index_lt Gram.index_inj from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

inductive Key (m d : ℕ)
  | coeff (i : Fin d)
  | change (i j : Fin d)
  | output (r : Fin m) (j : Fin d)
  deriving DecidableEq

def offset {m d} : Key m d → ℕ
  | .coeff i => i.val
  | .change i j => d+(i.val*d+j.val)
  | .output r j => d+d*d+(r.val*d+j.val)

theorem offset_injective {m d} : Function.Injective (@offset m d) := by
  intro x y e
  have bound (k : Key m d) : (match k with
    | .change i j => i.val*d+j.val < d*d
    | .output r j => r.val*d+j.val < m*d
    | .coeff _ => True) := by
    cases k <;> first | exact Gram.index_lt _ _ | trivial
  have hx := bound x; have hy := bound y
  cases x <;> cases y <;> simp only [offset,Nat.add_left_cancel_iff] at e <;> dsimp only at hx hy
  all_goals first | obtain ⟨rfl,rfl⟩ := Gram.index_inj e; rfl | exact congrArg _ (Fin.ext e) | omega

def baseC (p m d : ℕ) := Gram.limit p m d
def baseU (p m d : ℕ) := baseC p m d+2*d
def baseR (p m d : ℕ) := baseU p m d+2*(d*d)
def limit (p m d : ℕ) := baseR p m d+2*(m*d)

def extra (p m d : ℕ) (hp : 257 < p) (bg : Store) : Layout (Key m d) where
  addr k := baseC p m d+2*offset k
  above k := by dsimp [baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  apart := by intro a b ne; have neq : offset a≠offset b := fun e => ne (offset_injective e); omega
  background := bg

theorem separated {p m d} (hp : 257 < p) (bg : Store) (k : Gram.Key m d) (j : Key m d) :
    (Gram.layout p m d hp).addr k+1 < (extra p m d hp bg).addr j :=
  (Gram.limitKey hp k).trans_le (Nat.le_add_right ..)

def layout (p m d : ℕ) (hp : 257 < p) (bg : Store) :=
  (Gram.layout p m d hp).banks (extra p m d hp bg) (separated hp bg)

structure Tables (m d : ℕ) where
  coeff : Fin d → Option ℚ
  change : Fin d → Fin d → Option ℚ
  output : Fin d → Fin m → Option ℚ

def Tables.grid {m d} (t : Tables m d) : Grid (Key m d)
  | .coeff i => t.coeff i | .change i j => t.change j i | .output r j => t.output j r
def image {m d} (a : Gram.Data m d) (t : Tables m d) := Sum.elim a.grid t.grid

noncomputable def liftGram {p m d} {hp : 257 < p} (bg : Store) {h t} {a b : Gram.Data m d}
    (tables : Tables m d) (f : ∀ rest, Gram.DataRow (Gram.layout p m d hp rest) h t a b) :
    Row (layout p m d hp bg) h t (image a tables) (image b tables) := by
  unfold Row layout image
  rw [Layout.banks_store,Layout.banks_store]
  exact Classical.choice (f _)

def headers (p m d cut : ℕ) : Headers :=
  fun b => match b.val with
  | 11 => some (baseC p m d) | 12 => some (baseU p m d) | 13 => some (baseR p m d)
  | 14 => some cut | _ => Gram.headers p m d b

structure Static (p m d r : ℕ) (h : Headers) extends Gram.Static p m d h : Prop where
  co : h 11=some (baseC p m d : ℤ)
  ch : h 12=some (baseU p m d : ℤ)
  out : h 13=some (baseR p m d : ℤ)
  threshold : h 14=some (r : ℤ)

theorem Static.initial (p m d r : ℕ) : Static p m d r (headers p m d r) := by
  constructor
  · constructor <;> rfl
  all_goals rfl

def coeffCell (i : Port) : Entry := ⟨11,3,3,i⟩
def changeCell (i j : Port) : Entry := ⟨12,2,i,j⟩
def outputCell (i j : Port) : Entry := ⟨13,2,i,j⟩

variable {p m d r : ℕ} {h : Headers} {hp : 257 < p} {bg : Store}
local notation "L" => layout p m d hp bg

theorem Static.coeffAt (s : Static p m d r h) {i : Fin d} {b : Port} (val : h b=some (i.val : ℤ)) :
    AtCell L h (coeffCell b) (.inr (.coeff i)) := by
  refine ⟨by simp [coeffCell,s.co],by simp [coeffCell,s.zero],by simp [coeffCell,s.zero],by simp [coeffCell,val],?_⟩
  simp [coeffCell,s.co,s.zero,val,layout,Layout.banks,extra,offset]
theorem Static.changeAt (s : Static p m d r h) {i j : Fin d} {a b : Port}
    (ia : h a=some (i.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (changeCell a b) (.inr (.change i j)) := by
  refine ⟨by simp [changeCell,s.ch],by simp [changeCell,s.stride],by simp [changeCell,ia],by simp [changeCell,jb],?_⟩
  simp [changeCell,s.ch,s.stride,ia,jb,layout,Layout.banks,extra,offset,baseU]; ring
theorem Static.outputAt (s : Static p m d r h) {i : Fin m} {j : Fin d} {a b : Port}
    (ia : h a=some (i.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (outputCell a b) (.inr (.output i j)) := by
  refine ⟨by simp [outputCell,s.out],by simp [outputCell,s.stride],by simp [outputCell,ia],by simp [outputCell,jb],?_⟩
  simp [outputCell,s.out,s.stride,ia,jb,layout,Layout.banks,extra,offset,baseR,baseU]; ring

theorem updateCoeff (a : Gram.Data m d) (t : Tables m d) (i : Fin d) (q : ℚ) :
    Function.update (image a t) (.inr (.coeff i)) (some q)=image a {t with coeff := Function.update t.coeff i (some q)} := by
  funext k; rcases k with g|x
  · simp [image,Function.update_apply]
  · cases x <;> simp [image,Tables.grid,Function.update_apply]

theorem updateChange (a : Gram.Data m d) (t : Tables m d) (i j : Fin d) (q : ℚ) :
    Function.update (image a t) (.inr (.change i j)) (some q)=
      image a {t with change := Function.update t.change j (Function.update (t.change j) i (some q))} := by
  funext k; rcases k with g|x
  · simp [image,Function.update_apply]
  · cases x <;> simp [image,Tables.grid,Function.update_apply]
    split_ifs <;> simp_all

theorem updateOutput (a : Gram.Data m d) (t : Tables m d) (i : Fin m) (j : Fin d) (q : ℚ) :
    Function.update (image a t) (.inr (.output i j)) (some q)=
      image a {t with output := Function.update t.output j (Function.update (t.output j) i (some q))} := by
  funext k; rcases k with g|x
  · simp [image,Function.update_apply]
  · cases x <;> simp [image,Tables.grid,Function.update_apply]
    split_ifs <;> simp_all

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
