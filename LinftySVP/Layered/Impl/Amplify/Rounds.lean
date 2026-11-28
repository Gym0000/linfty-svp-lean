import LinftySVP.Layered.Impl.Amplify.Loop

/-! The counted loop of C13 and the whole text from a represented entry. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

def loopLaw (r : Reduction) (a : Input) : ℕ → Candidate a.B → Comp (Candidate a.B)
  | 0, b => Comp.pay 3 (Comp.pure b)
  | k+1, b => Comp.pay 3 ((roundLaw r a b).bind (loopLaw r a k))

theorem head_ctl {a : Input} {w : Window} {j : ℕ} {b : Candidate a.B} {m : Memory}
    (h : Head a w j b m) : Head a w j b (m.update ctl 1) := by
  have above := w.above
  have room := Frame.gap_room (a := a) (w := w)
  have keep (x : ℕ) (hx : x ≠ 256) : (m.update ctl 1) x = m x := by
    rw [Finsupp.update_apply,if_neg (by rw [ctl_eq]; exact hx)]
  have g0 : gap a w = w.ptr+len a+1 := rfl
  refine ⟨(keep 0 (by omega)).trans h.base,(keep 1 (by omega)).trans h.brk,(keep 2 (by omega)).trans h.top,
    (keep 4 (by omega)).trans h.guard,stored_keep h.input (fun i _ => keep _ (by omega)),
    ⟨(keep _ (by omega)).trans h.slots.child,(keep _ (by omega)).trans h.slots.target,
      (keep _ (by omega)).trans h.slots.power,stored_keep h.slots.best (fun i _ => keep _ (by omega))⟩⟩

theorem guard_word {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} (hj : j ≤ R a) :
    bits ((target a : ℤ)-((2^j : ℕ) : ℤ)) ≤ (w.env 0).width := by
  apply target_word a fr.fit
  have := power_le a hj
  generalize 2^j = P at this ⊢
  omega

theorem loop_run (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    {a : Input} {w : Window} (fr : Frame a w) {L : ℕ} (hL : s.limit ≤ L)
    (comp : Component (s.call .round s.basicText) (roundPort r sm a w) w L)
    (callU : s.CallAt r sm .roundUpdate) {K : Input → ℕ} (fin : UpdateFin s K) {F : HProp}
    (k : ℕ) : ∀ (j : ℕ) (b : Candidate a.B) (t : State), j+k = R a → Head a w j b t.mem →
      holds (Owned w ∗ F) t.mem → incumbent a b → t.halted = false →
      Run w L (lowered (.whilePos 4 (body s))) t (loopLaw r a k b)
        (fun b' u => Head a w (R a) b' u ∧ holds (Owned w ∗ F) u ∧ incumbent a b')
        (k*(((8*len a+30+(comp.certificate.ceiling+0))+((16*(a.n*a.n)+32*a.n+57+(K a+0))+
          (16*a.n+24)))+3)+3) := by
  have reg : Main.ctl < w.hi := by
    have := fr.child_room; have := (child a w).above; change 256 < w.hi; omega
  induction k with
  | zero =>
    intro j b t hj head own' inc live
    have jR : j = R a := by omega
    subst jR
    have off : ¬0 < t.mem (4 : Fin 256).val := by
      change ¬0 < t.mem 4
      rw [head.guard]
      have := (guard_iff a (R a)).not.mpr (lt_irrefl _)
      omega
    have word : bits (t.mem (4 : Fin 256).val) ≤ (w.env 0).width := by
      change bits (t.mem 4) ≤ _; rw [head.guard]; exact guard_word fr le_rfl
    refine ((Run.whileDone (L := L) (bd := body s) live off reg word b).weaken rfl
      (fun _ k hk => ⟨k,hk,le_rfl⟩) ?_).mono (by simp)
    rintro b' u _ ⟨rfl,rfl⟩
    exact ⟨head_ctl head,owned_keep own' ((SameOutside.refl _ t.mem).update
      (by simp [footprint,ctl_eq]) 1),inc⟩
  | succ k ih =>
    intro j b t hj head own' inc live
    have jR : j < R a := by omega
    have pos : 0 < t.mem (4 : Fin 256).val := by
      change 0 < t.mem 4
      rw [head.guard]
      have := (guard_iff a j).mpr jR
      omega
    have word : bits (t.mem (4 : Fin 256).val) ≤ (w.env 0).width := by
      change bits (t.mem 4) ≤ _; rw [head.guard]; exact guard_word fr jR.le
    have run := Run.whileMore (L := L) (bd := body s) (post := fun b' u => Head a w (R a) b' u ∧
        holds (Owned w ∗ F) u ∧ incumbent a b') (f := loopLaw r a k) live pos reg word
      (fun t' hm hl _ => body_step s own fr hL comp callU fin jR inc t' (hm ▸ head) (hm ▸ own') hl)
      (fun b' t' _ hl _ ⟨v,⟨hv,ov,iv⟩,ht⟩ => ih (j+1) b' t' (by omega) (ht ▸ head_ctl hv)
        (ht ▸ owned_keep ov ((SameOutside.refl _ v).update (by simp [footprint,ctl_eq]) 1)) iv hl)
    exact run.mono (le_of_eq (by ring))

end LinftySVP.Layered.Main.Impl.Amplify
