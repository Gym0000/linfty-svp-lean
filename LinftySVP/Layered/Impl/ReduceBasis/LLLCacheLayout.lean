import LinftySVP.Layered.Impl.ReduceBasis.GramContract
import LinftySVP.Layered.Impl.ReduceBasis.ArrayRawPairs

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

def first {d : ℕ} (i : Fin (d-1)) : Fin d := ⟨i.val,by have := i.isLt; omega⟩
def second {d : ℕ} (i : Fin (d-1)) : Fin d := ⟨i.val+1,by have := i.isLt; omega⟩
def row {m d} (B : Mat m d) (i : Fin (d-1)) : BadPair.Row d :=
  ⟨first i,second i,gsSq B (first i),gsSq B (second i),col B (second i) ⬝ᵥ rationalGS B (first i)⟩

theorem rows_eq {m d} (B : Mat m d) : BadPair.rows B=List.ofFn (row B) := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [BadPair.rows,List.finRange_succ,List.filterMap_cons,List.filterMap_map,Fin.val_zero,
      Nat.lt_irrefl,dite_false,Fin.val_succ,Nat.zero_lt_succ,dite_true,Nat.succ_sub_one]
    simp [Function.comp_def,List.filterMap_eq_map,List.finRange,row,first,second]
    rfl

def pack {d} (base : ℕ) (r : BadPair.Row d) (bg : Store) : Store :=
  putPair (putPair (putPair (putPair bg base (r.second.val : ℚ)) (base+1) r.previous)
    (base+3) r.current) (base+5) r.cross

def stage {m d} (B : Mat m d) (base : ℕ) (bg : Store) : ℕ → Store
  | 0 => bg
  | n+1 => if h : n<d-1 then pack (base+7*n) (row B ⟨n,h⟩) (stage B base bg n) else stage B base bg n

theorem stage_succ {m d} (B : Mat m d) (base : ℕ) (bg : Store) (i : Fin (d-1)) :
    stage B base bg (i.val+1)=pack (base+7*i.val) (row B i) (stage B base bg i.val) := by
  simp [stage,i.isLt]

def counter : Counter := ⟨28,18,19,by decide,by decide,by decide⟩

structure Static (p m d base : ℕ) (h : Headers) extends Gram.Static p m d h : Prop where
  tag : h 23=some (base : ℤ)
  old : h 24=some ((base+1 : ℕ) : ℤ)
  newSq : h 25=some ((base+3 : ℕ) : ℤ)
  cross : h 26=some ((base+5 : ℕ) : ℤ)
  seven : h 27=some 7
  length : h 28=some ((d-1 : ℕ) : ℤ)

def dest (b : Port) : Entry := ⟨b,27,18,3⟩

theorem outside {p m d} (hp : 257 < p) (x : ℕ) (ge : Gram.limit p m d≤x) :
    Outside (Gram.layout p m d hp) x := by
  have top : 257 < Gram.limit p m d := by
    dsimp [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  refine ⟨by omega,?_⟩
  rintro (v|k|k) eq
  · change v.reg.val=x at eq; have := v.reg.isLt; omega
  all_goals have := Gram.limitKey hp k; simp only [Layout.physical] at eq; omega

noncomputable def write {p m d base} (hp : 257 < p) (bg : Store) {h : Headers} (s : Static p m d base h)
    (sep : Gram.limit p m d≤base) (a : Gram.Data m d) (idx : ℕ) (ix : h 18=some (idx : ℤ))
    (port : Port) (off : ℕ) (atBase : h port=some ((base+off : ℕ) : ℤ)) (x : ℚ) :
    let l := Gram.layout p m d hp
    let pos := base+7*idx+off
    Path (block (savePair (dest port) 10 11)) (putPair ((l.withBG bg).store h a.grid) 10 x)
      ((l.withBG (putPair bg pos x)).store h a.grid) := by
  intro l pos
  apply spill
  · apply outside; dsimp [pos]; omega
  · apply outside; dsimp [pos]; omega
  · simp [dest,Entry.header,atBase,s.seven,s.zero,ix]
  · simp [Entry.address,dest,word,atBase,s.seven,s.zero,ix,pos]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
