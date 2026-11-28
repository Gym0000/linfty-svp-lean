import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical
import LinftySVP.Layered.Impl.ReduceBasis.GramContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

/-- Keep every caller port except for the three counted-loop cursor pairs.
Even unbounded caller words are preserved without being charged as reads. -/
def parked (v : Memory) : Headers := fun r => if 16≤r.val ∧ r.val<22 then none else some (v r.reg.val)

private theorem columns {m d p} (B : Mat m d) (hp : 257<p) (v : Memory) (s : Gram.Static p m d (parked v))
    (bg : Store) : Gram.DataRow (Gram.layout p m d hp bg) (parked v) Gram.code (Gram.Data.start B) (Gram.stage B d) := by
  have init : Gram.Data.start B=Gram.stage B 0 := by simp [Gram.Data.start,Gram.stage]
  rw [init]
  apply Gram.cols.run _ (parked v) (fun k => (Gram.stage B k).grid) d Gram.columnStep s.rank rfl rfl
  intro j
  apply Gram.column_run (s.counter Gram.cols (by decide) (by decide) d j.val) B j
  · simp [Gram.cols,Counter.env]
  · constructor <;> rfl
  · constructor <;> rfl

private theorem entry {m d p v} (B : Mat m d) (hp : 257<p)
    (cells : ∀ i j, Rational.Pair v (p+2*(i.val*d+j.val)) (B i j)) :
    Represents ((Gram.layout p m d hp).store (parked v) (Gram.Data.start B).grid) v := by
  classical
  let l := Gram.layout p m d hp
  intro i z h
  by_cases ex : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := ex
    rw [show (Gram.layout p m d hp).store (parked v) (Gram.Data.start B).grid (l.physical f)=_ from l.get (parked v) (Gram.Data.start B).grid f] at h
    cases f with
    | port r =>
      change parked v r=some z at h
      unfold parked at h; split at h
      · contradiction
      · exact Option.some.inj h
    | num k =>
      cases k with
      | basis i j =>
        change some (B i j).num=some z at h
        exact (cells i j).num.trans (Option.some.inj h)
      | _ => contradiction
    | den k =>
      cases k with
      | basis i j =>
        change some ((B i j).den : ℤ)=some z at h
        exact (cells i j).den.trans (Option.some.inj h)
      | _ => contradiction
  · change l.store (parked v) (Gram.Data.start B).grid i=some z at h
    simp only [Layout.store,dite_eq_right ex] at h
    change (if i∈temps then none else none)=some z at h
    simp at h

def gramRegs : Finset ℕ := insert ctl (Finset.Ico 10 160 ∪ Finset.Ico 176 182)
def gramArea (p m d : ℕ) := gramRegs ∪ Finset.Ico p (Gram.limit p m d)

theorem gram_path {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) (v : Memory) (s : Gram.Static p m d (parked v))
    (cells : ∀ i j, Rational.Pair v (p+2*(i.val*d+j.val)) (B i j)) :
    ∃ u, Physical Gram.code v u ∧ SameOutside (gramArea p m d) v u ∧
      ∀ j : Fin d, Rational.Pair u (Gram.baseS p m d+2*j.val) (gsSq B j) := by
  classical
  let family := columns B hp v s
  let b := (Classical.choice (family (fun _ => none))).budget
  apply Physical.exists_result b
  intro w fit
  obtain ⟨u,k,st,bd,fr,out⟩ := Gram.framed family w v fit (entry B hp cells)
  refine ⟨u,k,st,bd,?_,?_⟩
  · intro i outside
    by_cases all : i∈Gram.owned p m d
    · have hi : 160 ≤ i ∧ i<256 ∧ ¬(176 ≤ i ∧ i<182) := by
        simp [Gram.owned,gramArea,gramRegs,show ctl=256 from rfl] at all outside; omega
      let r : Port := ⟨i-160,by omega⟩
      have atI : r.reg.val=i := by dsimp [r,Port.reg]; omega
      have safe : ¬(16≤r.val ∧ r.val<22) := by dsimp [r]; omega
      have h : parked v r=some (v i) := by simp [parked,safe,atI]
      exact (show u r.reg.val=v i from out _ _ (((Gram.layout p m d hp).port _ _ r).trans h)) |> fun eq => atI ▸ eq
    · exact fr _ all
  · intro j
    let l := Gram.layout p m d hp
    have h : (Gram.stage B d).grid (.square j)=some (gsSq B j) := by simp [Gram.stage,Gram.Data.grid]
    have known := l.known (parked v) h
    have offset : l.addr (.square j)=Gram.baseS p m d+2*j.val := by simp [l,Gram.layout,Gram.offset,Gram.baseS,Gram.baseG]; ring
    rw [offset] at known
    exact ⟨out _ _ known.1,out _ _ known.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
