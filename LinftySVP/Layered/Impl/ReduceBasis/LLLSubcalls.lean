import LinftySVP.Layered.Impl.ReduceBasis.LLLCopy
import LinftySVP.Layered.Impl.ReduceBasis.ArrayLifting

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private LLLCache.stage_outside from LinftySVP.Layered.Impl.ReduceBasis.LLLCacheContract

noncomputable def shadow {m d} (p : ℕ) (hp : 257 < p) (bg : Store) (a : StateData m d) : Store :=
  let x := (auxLayout p m d hp bg).store (fun _ => none) a.aux
  (SizePass.extra p m d hp x).store (fun _ => none) a.tables.grid

theorem gramStore {p m d} (hp : 257 < p) (bg : Store) (h : Headers) (a : StateData m d) :
    (layout p m d hp bg).store h a.grid=(Gram.layout p m d hp (shadow p hp bg a)).store h a.gram.grid := by
  unfold layout StateData.grid
  rw [Layout.banks_external]
  change (SizePass.layout p m d hp ((auxLayout p m d hp bg).store (fun _ => none) a.aux)).store h
    (SizePass.image a.gram a.tables)=_
  unfold SizePass.layout SizePass.image
  rw [Layout.banks_external]; rfl

theorem cache_bounds {p m d} (hp : 257 < p) :
    Gram.limit p m d ≤ cacheBase p m d ∧ 257 < cacheBase p m d := by
  dsimp [cacheBase,vBase,uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC]
  have : 257 < Gram.limit p m d := by dsimp [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  omega

theorem shadow_free {p m d} (hp : 257 < p) (bg : Store) (a : StateData m d) (i : ℕ)
    (lo : cacheBase p m d ≤ i) (hi : i < cacheBase p m d+7*(d-1)) : shadow p hp bg a i=none := by
  classical
  let start := cacheBase p m d
  let y := auxLayout p m d hp bg
  let s := y.store (fun _ => none) a.aux
  let e := SizePass.extra p m d hp s
  have cap : SizePass.limit p m d ≤ start := by dsimp [start,cacheBase,vBase,uBase]; omega
  have high := (cache_bounds (m := m) (d := d) hp).2
  have no : ¬ ∃ f, e.physical f=i := by
    rintro ⟨(p'|k|k),hit⟩
    · change p'.reg.val=i at hit; have := p'.reg.isLt; omega
    all_goals
      have b := (SizePass.bounds (m := m) (d := d) hp (fun _ => none) (.inr k)).2
      change e.addr k+1 < SizePass.limit p m d at b
      simp only [Layout.physical] at hit; omega
  have nt : i∉temps := by simp [temps,show ctl=256 from rfl]; omega
  let t : Fin (4*d) := ⟨(i-start)/2,by dsimp [start]; omega⟩
  have addr : y.addr (.workspace t)=start+2*t.val := by
    dsimp [y,auxLayout,auxIndex,start,cacheBase,vBase]; ring
  have which : i=y.addr (.workspace t) ∨ i=y.addr (.workspace t)+1 := by
    rw [addr]; dsimp [t,start]; omega
  change e.store (fun _ => none) a.tables.grid i=none
  simp only [Layout.store,dite_eq_right no,finish,if_neg nt]
  change y.store (fun _ => none) a.aux i=none
  rcases which with hn|hd
  · rw [hn]; exact y.get _ _ (.num (.workspace t))
  · rw [hd]; exact y.get _ _ (.den (.workspace t))

theorem choose {p m d h} (hp : 257 < p) (bg : Store) (s : LLLCache.Static p m d (cacheBase p m d) h)
    (C : Mat m d) (a : StateData m d) (g : a.gram=Gram.stage C d)
    (fresh : h 16=none) (free : Gram.Free LLLCache.counter h) :
    let l := layout p m d hp bg
    Nonempty (Path LLLCache.code (l.store h a.grid)
      (l.store (Function.update h 29 (some (LLLCache.tagValue C : ℤ))) a.grid)) := by
  intro l
  rw [gramStore,gramStore,g]
  let sh := shadow p hp bg a
  obtain ⟨hit⟩ := LLLCache.choicePath hp (cache_bounds hp).1 sh s C fresh free
  apply Nonempty.intro; apply hit.weaken
  apply (Gram.layout p m d hp).background_inc
  intro i _ z hz
  by_cases e : i < cacheBase p m d ∨ cacheBase p m d+7*(d-1) ≤ i
  · rw [LLLCache.stage_outside _ _ _ _ _ e]; exact hz
  · have hole := shadow_free hp bg a i (by omega) (by omega)
    change shadow p hp bg a i=some z at hz
    rw [hole] at hz; contradiction

def initialData {m d} (A : Mat m d) (U : Change d) : StateData m d :=
  ⟨Gram.Data.start A,SizePass.stage A 0 0,fun i j => some (U i j : ℚ),fun _ _ => none⟩
def sizedData {m d} (A : Mat m d) (U : Change d) : StateData m d :=
  ⟨Gram.stage A d,SizePass.stage A 0 d,fun i j => some (U i j : ℚ),fun _ _ => none⟩

theorem reduce {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (A : Mat m d) (U : Change d)
    (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) :
    Nonempty (Row (layout p m d hp bg) h SizePass.code (initialData A U).grid (sizedData A U).grid) := by
  let aux := (initialData A U).aux
  change Nonempty (Path _ _ _)
  apply liftLeft (SizePass.layout p m d hp (fun _ => none)) (auxLayout p m d hp bg) (separated hp bg) aux
  intro rest
  obtain ⟨g⟩ := SizePass.gramPath (hp := hp) (bg := rest) s.toSize A fc fp fr (SizePass.stage A 0 0)
  obtain ⟨r⟩ := SizePass.fromCachePath (hp := hp) (bg := rest) s.toSize A fc fp.1 fr
  exact ⟨g.seq r⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
