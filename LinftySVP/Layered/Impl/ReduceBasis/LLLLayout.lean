import LinftySVP.Layered.Impl.ReduceBasis.LLLCacheContract
import LinftySVP.Layered.Impl.ReduceBasis.LLLFuel
import LinftySVP.Layered.Impl.ReduceBasis.ArrayReturn
import LinftySVP.Layered.Impl.ReduceBasis.ArrayTabulate

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private Gram.index_lt Gram.index_inj from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

/-- Two transposed integer transforms and the reserved packed-cache region. -/
inductive Aux (d : ℕ)
  | current (r j : Fin d)
  | next (r j : Fin d)
  | workspace (i : Fin (4*d))
  deriving DecidableEq

def auxIndex {d} : Aux d → ℕ
  | .current r j => j.val*d+r.val
  | .next r j => d*d+(j.val*d+r.val)
  | .workspace i => 2*(d*d)+i.val

theorem auxIndex_inj {d} : Function.Injective (@auxIndex d) := by
  intro x y e
  have limit (k : Aux d) : (match k with | .current r j | .next r j => j.val*d+r.val < d*d | .workspace _ => True) := by
    cases k <;> first | exact Gram.index_lt _ _ | trivial
  have hx := limit x; have hy := limit y
  cases x <;> cases y <;> simp only [auxIndex,Nat.add_left_cancel_iff] at e <;> dsimp only at hx hy
  all_goals first | obtain ⟨rfl,rfl⟩ := Gram.index_inj e; rfl | exact congrArg _ (Fin.ext e) | omega

def uBase (p m d : ℕ) := SizePass.limit p m d
def vBase (p m d : ℕ) := uBase p m d+2*(d*d)
def cacheBase (p m d : ℕ) := vBase p m d+2*(d*d)
def limit (p m d : ℕ) := cacheBase p m d+8*d

def auxLayout (p m d : ℕ) (hp : 257 < p) (bg : Store) : Layout (Aux d) where
  addr k := uBase p m d+2*auxIndex k
  above k := by
    have : p ≤ uBase p m d := by simp [uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
      Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    omega
  apart := by intro a b ne; have ex : auxIndex a≠auxIndex b := fun e => ne (auxIndex_inj e); omega
  background := bg

abbrev Key (m d : ℕ) := (Gram.Key m d ⊕ SizePass.Key m d) ⊕ Aux d
theorem separated {p m d} (hp : 257 < p) (bg : Store) (k : Gram.Key m d ⊕ SizePass.Key m d) (j : Aux d) :
    (SizePass.layout p m d hp (fun _ => none)).addr k+1 < (auxLayout p m d hp bg).addr j :=
  (SizePass.bounds hp _ k).2.trans_le (Nat.le_add_right ..)

def layout (p m d : ℕ) (hp : 257 < p) (bg : Store) : Layout (Key m d) :=
  (SizePass.layout p m d hp (fun _ => none)).banks (auxLayout p m d hp bg) (separated hp bg)

def headers (p m d : ℕ) : Headers := fun b => match b.val with
  | 23 => some (cacheBase p m d) | 24 => some (cacheBase p m d+1 : ℕ) | 25 => some (cacheBase p m d+3 : ℕ)
  | 26 => some (cacheBase p m d+5 : ℕ) | 27 => some 7 | 28 => some ((d-1 : ℕ) : ℤ)
  | 34 => some (uBase p m d) | 35 => some (vBase p m d) | _ => SizePass.headers p m d 0 b

structure Static (p m d : ℕ) (h : Headers) : Prop extends toSize : SizePass.Static p m d 0 h where
  u : h 34=some (uBase p m d : ℤ)
  v : h 35=some (vBase p m d : ℤ)

theorem Static.initial (p m d : ℕ) : Static p m d (headers p m d) := by
  constructor
  · constructor
    · constructor <;> rfl
    all_goals rfl
  all_goals rfl

structure StateData (m d : ℕ) where
  gram : Gram.Data m d
  tables : SizePass.Tables m d
  u : Fin d → Fin d → Option ℚ
  v : Fin d → Fin d → Option ℚ

def StateData.aux {m d} (a : StateData m d) : Grid (Aux d)
  | .current i j => a.u i j | .next i j => a.v i j | .workspace _ => none
def StateData.grid {m d} (a : StateData m d) := Sum.elim (SizePass.image a.gram a.tables) a.aux

theorem Static.counter {p m d h} (s : Static p m d h) (c : Counter) (ib : 14<c.index.val) (lb : 14<c.left.val)
    (iu : c.index.val<34) (lu : c.left.val<34) (n i : ℕ) : Static p m d (c.env h n i) := by
  have stay (j : Port) (hj : 34≤j.val) : c.env h n i j=h j := by
    have a : j≠c.index := by intro e; subst j; omega
    have b : j≠c.left := by intro e; subst j; omega
    simp [Counter.env,a,b]
  exact ⟨s.toSize.counter c ib lb n i,(stay 34 (by decide)).trans s.u,(stay 35 (by decide)).trans s.v⟩

def uCol (i : Port) : Column := ⟨34,2,i⟩
def vCol (i : Port) : Column := ⟨35,2,i⟩
def rCol (i : Port) : Column := ⟨12,2,i⟩

variable {p m d : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg

theorem Static.uView (s : Static p m d h) {i : Fin d} {b : Port} (ib : h b=some (i.val : ℤ)) :
    AtColumn L h (uCol b) ⟨uBase p m d+2*i.val,2*d⟩ (fun k : Fin d => .inr (.current i k)) := by
  refine ⟨by simp [uCol,s.u],s.stride,by simp [uCol,ib],?_,?_,?_⟩
  · simp [uCol,s.u,ib]
  · have high := (auxLayout p m d hp bg).above (.current i i)
    have low : 257<uBase p m d := by
      dsimp [uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,
        Gram.baseV,Gram.baseS,Gram.baseG]; omega
    dsimp; omega
  · intro k; simp [layout,Layout.banks,auxLayout,auxIndex,DotProduct.View.atIndex]; ring

theorem Static.rView (s : Static p m d h) {j : Fin d} {b : Port} (jb : h b=some (j.val : ℤ)) :
    AtColumn L h (rCol b) ⟨SizePass.baseU p m d+2*j.val,2*d⟩ (fun k : Fin d => .inl (.inr (.change k j))) := by
  refine ⟨by simp [rCol,s.ch],s.stride,by simp [rCol,jb],?_,?_,?_⟩
  · simp [rCol,s.ch,jb]
  · dsimp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  · intro k; simp [layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseU,DotProduct.View.atIndex]; ring

theorem Static.vAt (s : Static p m d h) {i j : Fin d} {a b : Port} (ia : h a=some (i.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (Gram.elem (vCol a) b) (.inr (.next i j)) := by
  refine ⟨by simp [Gram.elem,vCol,s.v],by simp [Gram.elem,vCol,s.stride],by simp [Gram.elem,jb],by simp [Gram.elem,vCol,ia],?_⟩
  simp [Gram.elem,vCol,Entry.address,s.v,s.stride,ia,jb,layout,Layout.banks,auxLayout,auxIndex,vBase]; ring

theorem Static.uAt (s : Static p m d h) {i j : Fin d} {a b : Port} (ia : h a=some (i.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (Gram.elem (uCol a) b) (.inr (.current i j)) := by
  refine ⟨by simp [Gram.elem,uCol,s.u],by simp [Gram.elem,uCol,s.stride],by simp [Gram.elem,jb],by simp [Gram.elem,uCol,ia],?_⟩
  simp [Gram.elem,uCol,s.u,s.stride,ia,jb,layout,Layout.banks,auxLayout,auxIndex]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
