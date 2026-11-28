import LinftySVP.Layered.Impl.ReduceBasis.MVScoredFee
import LinftySVP.Layered.Impl.ReduceBasis.MVRank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit C5 ArrayKernel

abbrev Acc (d : ℕ) := Option (ℚ × Coeff d)
def Chosen {d} (v : Memory) : Acc d → Prop
  | none => v winner.val=0
  | some (q,z) => Rational.Pair v best.val q ∧ ∃ p : ℕ, 257<p ∧ v winner.val=(p : ℤ) ∧ CoeffAt v p z
def prefer {d} (old : Acc d) (q : ℚ) (z : Coeff d) : Acc d := match old with
  | none => some (q,z)
  | some (b,_) => if q<b then some (q,z) else old
def choose := Named.Stmt.ifPos winner (qlt metric best take .skip) take
def chooseWrites : Finset ℕ := {47,48,49,144,145,146,ctl}

theorem Chosen.keep {d m v D} {x : Acc d} (old : Chosen m x) (fr : SameOutside D m v)
    (small : D⊆locals 256) (p : 144∉D) (q : 145∉D) (w : 146∉D) : Chosen v x := by
  cases x with
  | none => exact (fr _ w).trans old
  | some x =>
    obtain ⟨a,z⟩ := x
    obtain ⟨score,ptr,hi,val,buf⟩ := old
    exact ⟨keepPair fr p q score,ptr,hi,(fr _ w).trans val,buf.keep (by decide) (fr.mono small)⟩

theorem take_path {d} {m : Memory} {p : ℕ} {q : ℚ} {z : Coeff d} (hi : 257<p) (here : m candidate.val=(p : ℤ))
    (val : Rational.Pair m 108 q) (vec : CoeffAt m p z) (lit : Literals m) :
    ∃ v, Physical take m v ∧ SameOutside chooseWrites m v ∧ Chosen v (some (q,z)) := by
  let os := qmov best metric ++ [mov winner candidate]
  obtain ⟨path, fr⟩ := Physical.blockFrame os m chooseWrites
  have cand : m 147=(p : ℤ) := here
  have den : m 109=(q.den : ℤ) := val.den
  refine ⟨_,path,fr,⟨?_,?_⟩,p,hi,?_,vec.keep (by decide : 256≤257) (fr.mono (by decide))⟩ <;>
    simp [os,best,metric,winner,candidate,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,lit.1,cand,val.num,den]

theorem choose_path {d} {m : Memory} {p : ℕ} (old : Acc d) (prior : Chosen m old) {q : ℚ} {z : Coeff d}
    (hi : 257<p) (here : m candidate.val=(p : ℤ)) (val : Rational.Pair m 108 q) (vec : CoeffAt m p z) (lit : Literals m) :
    ∃ v, Physical choose m v ∧ SameOutside chooseWrites m v ∧ Chosen v (prefer old q z) := by
  cases old with
  | none =>
    obtain ⟨v,run,fr,data⟩ := take_path hi here val vec lit
    have off : ¬0 < m winner.val := by change m winner.val=0 at prior; omega
    have reset := (SameOutside.refl ({ctl} : Finset ℕ) v).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    exact ⟨_,Physical.no (r := winner) off run,fr.update (by decide) 1,data.keep reset (by decide) (by decide) (by decide) (by decide)⟩
  | some x =>
    obtain ⟨b,z₀⟩ := x
    obtain ⟨old,ptr,high,win,rep⟩ := prior
    have on : 0 < m winner.val := by rw [win]; exact_mod_cast (show 0<ptr by omega)
    obtain ⟨lt,test,fr⟩ := qlt_path (a := metric) (b := best) val old (by decide) (by decide) (by decide) (by decide)
    by_cases better : q<b
    · obtain ⟨v,copy,far,post⟩ := take_path hi ((fr _ (by decide)).trans here) (keepPair fr (by decide) (by decide) val)
        (vec.keep (by decide : 256≤257) (fr.mono (by decide))) (local_literals (fr.mono (by decide : ({47,48,49} : Finset ℕ)⊆locals 50)) lit)
      exact ⟨_,Physical.yes (r := winner) on (test.seq (Physical.yes (r := flag) (lt.mpr better) copy)),
        (fr.mono (by decide)).trans far,by simpa [prefer,better] using post⟩
    · let D : Finset ℕ := {47,48,49,ctl}
      have no := Physical.no (r := flag) (a := take) (fun on => better (lt.mp on)) (Physical.skip _)
      have frame := (fr.mono (show ({47,48,49} : Finset ℕ)⊆D by decide)).update (by decide : ctl∈D) 1
      have prev : Chosen m (some (b,z₀)) := ⟨old,ptr,high,win,rep⟩
      exact ⟨_,Physical.yes (r := winner) on (test.seq no),frame.mono (by decide),by
        simpa [prefer,better] using prev.keep frame (by decide) (by decide) (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
