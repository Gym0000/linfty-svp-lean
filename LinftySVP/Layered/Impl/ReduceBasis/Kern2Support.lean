import LinftySVP.Layered.Impl.ReduceBasis.KernCopy
import LinftySVP.Layered.Impl.ReduceBasis.KernEmbed

/-! Kern2 support. Public-window execution splits into three independent
facts about one deterministic run:
* window safety (addresses below `w.hi`, operands within the width), proved
  by a bounded path (`Kern.BPath`) or directly by `Steps`;
* the instruction count, from an existing `Paid`/count bound valid in every
  window (same-run count uniqueness);
* the result and the frame, from the existing reference contract (same-run
  memory uniqueness).
`TPath` is a bounded path whose step count is left unrestricted; it carries
only the address top and operand width. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Kern

/-- A path with explicit address top `T` and operand width `X`; the step
count is not constrained (it is supplied by a separate count bound). -/
def TPath (T X : ℕ) (t : Text) (s u : Store) : Prop := ∃ S, BPath T X t s u S

namespace TPath
variable {T X : ℕ}

theorem ofB {t : Text} {s u : Store} {S : ℕ} (f : BPath T X t s u S) : TPath T X t s u := ⟨S,f⟩

theorem seq {a b : Text} {s u v : Store} (f : TPath T X a s u) (g : TPath T X b u v) :
    TPath T X (.seq a b) s v := by
  obtain ⟨S,f⟩ := f; obtain ⟨S',g⟩ := g; exact ⟨S+S',f.seq g⟩

theorem weaken {t : Text} {s u v : Store} (f : TPath T X t s u) (post : ∀ i z, v i=some z → u i=some z) :
    TPath T X t s v := by
  obtain ⟨S,f⟩ := f; exact ⟨S,f.weaken post⟩

theorem pre {t : Text} {s s' u : Store} (f : TPath T X t s u) (h : Included s s') : TPath T X t s' u := by
  obtain ⟨S,f⟩ := f; exact ⟨S,f.pre h⟩

theorem skip (s : Store) : TPath T X .skip s s := ⟨0,BPath.skip s⟩

theorem done {r : Fin 256} {body : Text} (s : Store) (pub : PublicStore s) (v : ℤ)
    (guard : s r.val=some v) (off : ¬0<v) (hT : 257 ≤ T) (hv : bits v ≤ X) :
    TPath T X (.whilePos r body) s s := ⟨3,BPath.done s pub v guard off hT hv⟩

theorem more {r : Fin 256} {body : Text} {s u z : Store} (v : ℤ) (guard : s r.val=some v)
    (on : 0<v) (pub : PublicStore u) (f : TPath T X body s u) (g : TPath T X (.whilePos r body) u z)
    (hT : 257 ≤ T) (hv : bits v ≤ X) : TPath T X (.whilePos r body) s z := by
  obtain ⟨S,f⟩ := f; obtain ⟨S',g⟩ := g
  exact ⟨_,BPath.more v guard on pub f g hT hv⟩

theorem cond {s u : Store} (r : Reg) (x : ℤ) (v : s r.val=some x) (hole : u ctl=none)
    {yes no : Text} (hT : 257 ≤ T) (wx : bits x ≤ X)
    (on : 0<x → TPath T X yes s u) (off : ¬0<x → TPath T X no s u) :
    TPath T X (.ifPos r yes no) s u := by
  by_cases h : 0<x
  · obtain ⟨S,f⟩ := on h
    exact ⟨3+S,conditionalB r x v hole hT wx (fun _ => f) (fun h' => absurd h h')⟩
  · obtain ⟨S,f⟩ := off h
    exact ⟨3+S,conditionalB r x v hole hT wx (fun h' => absurd h' h) (fun _ => f)⟩

/-- A bounded path runs in every window above its bounds. -/
theorem safe {t : Text} {s u : Store} (f : TPath T X t s u) (w : Window) (hT : T ≤ w.hi)
    (hX : X ≤ (w.env 0).width) : ∀ m, Represents s m → ∃ v k, Steps w t m v k := by
  intro m hm
  obtain ⟨S,f⟩ := f
  obtain ⟨v,k,st,_,_⟩ := f.run w hT hX m hm
  exact ⟨v,k,st⟩

end TPath

/-- Same-run recovery. A bounded path from a sub-store (for instance with
large arithmetic header words erased) and the reference path from the full
store give a bounded path with the reference output: both runs start from
the same memory, so they return the same memory. -/
theorem recoverB {T X S : ℕ} {t : Text} {s s' u u' : Store} (ref : Nonempty (Path t s u))
    (f : BPath T X t s' u' S) (inc : Included s' s) : BPath T X t s u S := by
  obtain ⟨P⟩ := ref
  obtain ⟨F,bd⟩ := f
  refine ⟨⟨F.budget,P.changes,fun w m fit h => ?_⟩,bd⟩
  obtain ⟨v,k,st,bk,-,-⟩ := F.run w m fit (fun i z hz => h i z (inc i z hz))
  obtain ⟨v',k',st',-,fr',out'⟩ := P.run P.budget.window m P.budget.fits_window h
  have e := uniqueMemory st st'
  subst e
  exact ⟨v,k,st,bk,fr',out'⟩

theorem recoverT {T X : ℕ} {t : Text} {s s' u u' : Store} (ref : Nonempty (Path t s u))
    (f : TPath T X t s' u') (inc : Included s' s) : TPath T X t s u := by
  obtain ⟨S,f⟩ := f; exact ⟨S,recoverB ref f inc⟩

/-- Public-window execution from a reference contract, a count bound valid
in every window, and window safety. -/
theorem fragP {w : Window} {t : Text} {D : Finset ℕ} {P Q : Memory → Prop} {fee : ℕ}
    (F : SlideSteps.Fragment t D P Q)
    (count : ∀ u, P u → ∀ (w' : Window) v n, Steps w' t u v n → n ≤ fee)
    (safe : ∀ u, P u → ∃ v k, Steps w t u v k) : Top.PFrag w t D P Q fee := by
  obtain ⟨b,run⟩ := F
  intro u hu
  obtain ⟨v,k,st⟩ := safe u hu
  obtain ⟨v',k',st',-,fr,out⟩ := run b.window b.fits_window u hu
  have e := uniqueMemory st st'
  subst e
  exact ⟨v,k,st,count u hu w v k st,fr,out⟩

/-- A `Paid` allowance is a count bound valid in every window. -/
theorem paidCount {t : Text} {D : Finset ℕ} {P Q : Memory → Prop} {fee : ℕ} (paid : SlideSteps.Paid t D P Q fee) :
    ∀ u, P u → ∀ (w' : Window) v n, Steps w' t u v n → n ≤ fee := by
  obtain ⟨b,run⟩ := paid
  intro u hu w' v n st
  obtain ⟨v',k',st',bd,-,-⟩ := run b.window b.fits_window u hu
  exact (SlideFuel.count_unique st st').le.trans bd

/-- `Paid` plus window safety is the public-window execution with the same fee. -/
theorem paidP {w : Window} {t : Text} {D : Finset ℕ} {P Q : Memory → Prop} {fee : ℕ}
    (paid : SlideSteps.Paid t D P Q fee) (safe : ∀ u, P u → ∃ v k, Steps w t u v k) :
    Top.PFrag w t D P Q fee := by
  have count := paidCount paid
  obtain ⟨b,run⟩ := paid
  intro u hu
  obtain ⟨v,k,st⟩ := safe u hu
  obtain ⟨v',k',st',-,fr,out⟩ := run b.window b.fits_window u hu
  have e := uniqueMemory st st'
  subst e
  exact ⟨v,k,st,count u hu w v k st,fr,out⟩

/-- The counter loop of `Counter.runHeaders` (headers may change per
iteration, for instance an accumulator), with explicit bounds. -/
theorem counterHB {T X : ℕ} {K} (c : Counter) (l : Layout K) (H : ℕ → Headers) (A : ℕ → Grid K)
    (n : ℕ) (body : Text) (S : ℕ) (len : ∀ i ≤ n, H i c.length=some (n : ℤ))
    (emptyI : H n c.index=none) (emptyL : H n c.left=none) (hT : 257 ≤ T) (nT : n ≤ T) (hX : T.size ≤ X)
    (step : ∀ i : Fin n, BPath T X body (l.store (c.env (H i.val) n i.val) (A i.val))
      (l.store (c.env (H (i.val+1)) n i.val) (A (i.val+1))) S) :
    BPath T X (c.code body) (l.store (H 0) (A 0)) (l.store (H n) (A n)) (loopSteps n S) := by
  let s (i : ℕ) := l.store (c.env (H i) n i) (A i)
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (rem : ℕ) (j : ℕ) (eq : j+rem=n) : BPath T X loop (s j) (s n) (rem*(S+6)+3) := by
    induction rem generalizing j with
    | zero =>
      have ej : j=n := by omega
      subst j
      exact (BPath.done _ (l.publicStore _ _) 0 (by simp [s,Counter.env]) (by decide) hT
        (bits_le (le_refl _) (by omega) hX)).mono (by omega)
    | succ rem ih =>
      have hj : j<n := by omega
      have a := step ⟨j,hj⟩
      have b := counterTickB l c (H (j+1)) (A (j+1)) (len _ (by omega)) hj hT nT hX
      have g := ih (j+1) (by omega)
      exact (BPath.more ((n-j : ℕ) : ℤ) (by simp [s,Counter.env]) (by omega) (l.publicStore _ _) (a.seq b) g hT
        (bits_le (by omega) (by omega) hX)).mono (by rw [Nat.succ_mul]; omega)
  have f := counterInitB l c (H 0) (A 0) n (len _ (Nat.zero_le _)) hT nT hX
  have g := go n 0 (by simp)
  refine ((f.seq g).weaken ?_).mono (le_refl _)
  simp only [s,Counter.env,l.setPort]
  apply (Included.add (s := l.store (H n) (A n)) (i := c.index.reg.val) (n : ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val ≠ c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
