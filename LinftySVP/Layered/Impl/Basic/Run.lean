import LinftySVP.Layered.Impl.Basic.Scale

/-! The loop over scales and the whole basic text: start, bounded loop and
finish against the frozen counted model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

variable {s : Image} {r : Reduction} {sm : SmallSolution s.cutoff.value} {a : Input} {w : Window}
  {k : Charges} {L : ℕ}

theorem USim.of_false {code : Stmt} {β : Type} {Pre : Memory → Prop} {m : Comp β}
    {post : β → Memory → Prop} (h : ∀ mem, ¬Pre mem) : USim w L code Pre m post :=
  ⟨0,fun st hs _ => (h _ hs).elim⟩

theorem getElem_mid (pre bw log : List ℤ) (i : ℕ) (hi : i < bw.length)
    (hs : pre.length+i < (pre ++ bw ++ log).length) : (pre ++ bw ++ log)[pre.length+i] = bw[i] := by
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by simp)]
  simp

theorem savedWords_best {c : Window} {rem : ℕ} {bw log : List ℤ} (i : ℕ) (hi : i < bw.length)
    (hs : 5+i < (savedWords a w c rem bw log).length) :
    (savedWords a w c rem bw log)[5+i] = bw[i] :=
  getElem_mid [(c.ptr : ℤ),(rem : ℤ),(scalePtr a w rem : ℤ),(log.length : ℤ),0] bw log i hi hs

/-- The incumbent words are read from fixed cells of the spill page. -/
theorem Home.best_unique {c : Window} {rem rem' : ℕ} {bw bw' log log' : List ℤ} {u : Memory}
    (h : Home a w c rem bw log u) (h' : Home a w c rem' bw' log' u) (len : bw.length = bw'.length) :
    bw = bw' := by
  apply List.ext_getElem len
  intro i h₁ h₂
  have at₁ : 5+i < (savedWords a w c rem bw log).length := by
    rw [savedWords_length]; omega
  have at₂ : 5+i < (savedWords a w c rem' bw' log').length := by
    rw [savedWords_length]; omega
  have v₂ := h'.saved (5+i) at₂
  rw [← savedWords_best i h₁ at₁,← savedWords_best i h₂ at₂,← (h.saved (5+i) at₁),← v₂]

theorem scaleWords_length (ls : List ℚ) : (ls.flatMap wordsQ).length = 2*ls.length := by
  induction ls with
  | nil => rfl
  | cons q qs ih => simp [wordsQ,ih]; omega

theorem seeded_length (a : Input) :
    (seeded a).length = 6+2*a.n*a.n+2*(grid a).length+2*a.n := by
  show _ = 6+2*a.n*a.n+2*(scaleGrid a.B a.valid.1).length+2*a.n
  simp only [seeded,ctx,configWords,parameters,List.length_append,List.length_cons,
    List.length_nil,scaleWords_length,wordsV_length,wordsB_length]
  omega

/-- Memory at the loop head while `rem` scales remain. -/
def LoopInv (a : Input) (w : Window) (F : HProp) (rem : ℕ) (b : Candidate a.B) (u : Memory) : Prop :=
  incumbent a b ∧ Owns w F u ∧ Home a w (kid a w) rem (wordsV b.val) [] u ∧ u 4 = (rem : ℤ)

theorem LoopInv.ctl {F : HProp} {rem : ℕ} {b : Candidate a.B} {v : Memory}
    (h : LoopInv a w F rem b v) : LoopInv a w F rem b (v.update Main.ctl 1) := by
  obtain ⟨inc,own,home,guard⟩ := h
  refine ⟨inc,own.ctl,home.ctl,?_⟩
  have ctl : Main.ctl = 256 := rfl
  simpa [Finsupp.update_apply,ctl] using guard

theorem LoopInv.unique {F : HProp} {rem : ℕ} {b b' : Candidate a.B} {u : Memory}
    (h : LoopInv a w F rem b u) (h' : LoopInv a w F rem b' u) : b = b' :=
  Subtype.ext (wordsV_injective (h.2.2.1.best_unique h'.2.2.1
    ((wordsV_length _).trans (wordsV_length _).symm)))

theorem Done.unique {F : HProp} {rem : ℕ} {b b' : Candidate a.B} {u : Memory}
    (h : Done a w F rem b u) (h' : Done a w F rem b' u) : b = b' := by
  obtain ⟨_,_,log,_,home⟩ := h
  obtain ⟨_,_,log',_,home'⟩ := h'
  exact Subtype.ext (wordsV_injective (home.best_unique home'
    ((wordsV_length _).trans (wordsV_length _).symm)))

theorem logCap_zero (a : Input) : ([] : List ℤ).length ≤ logCap a := Nat.zero_le _

/-- One iteration: a trial and the advance to the next scale. -/
theorem body_usim (x : Ctx s r sm a w k L) (F : HProp) {rem : ℕ} (pos : 0 < rem)
    (le : rem ≤ (grid a).length) (best : Candidate a.B) :
    USim w L (lowered (.seq s.scaleText (s.part .scaleNext)))
      (fun m => LoopInv a w F rem best m)
      (Comp.pay k.next (opTrial r a.B k.costs (scaleOf a rem) best))
      (fun b u => LoopInv a w F (rem-1) b u) := by
  by_cases inc : incumbent a best
  · have trial := (trial_usim x F pos le inc (logCap_zero a)).imp
      (Pre' := fun m => LoopInv a w F rem best m) (fun m h => ⟨h.2.1,h.2.2.1⟩) (fun _ _ _ h => h)
    have all := USim.bind (a := lowered s.scaleText) (b := lowered (s.part .scaleNext)) trial
      (fun b b' u h h' => h.unique h')
      (f := fun b => Comp.pay k.next (Comp.pure b))
      (post₂ := fun b u => LoopInv a w F (rem-1) b u) (by
        intro b _
        refine (USim.ofPath (L := L) b (out := fun u => LoopInv a w F (rem-1) b u) ?_).imp
          (fun _ h => h) (fun b' u _ h => h.1 ▸ h.2)
        rintro mem ⟨binc,own,log,cap,home⟩
        obtain ⟨u,j,steps,cost,same,next,guard⟩ := x.paths.next rem _ log mem pos le
          (wordsV_length _) (fits_of_cap w _ rem (wordsV_length _) cap) home
        exact ⟨u,j,steps,cost,binc,own.step same,next,guard⟩)
    rw [bind_pay,Comp.bind_pure] at all
    exact all
  · exact USim.of_false fun mem h => inc h.1

theorem drop_scale {rem : ℕ} (pos : 0 < rem) (le : rem ≤ (grid a).length) :
    (grid a).drop ((grid a).length-rem) =
      scaleOf a rem :: (grid a).drop ((grid a).length-(rem-1)) := by
  have lt : (grid a).length-rem < (grid a).length := by omega
  rw [List.drop_eq_getElem_cons lt]
  unfold scaleOf
  rw [List.getD_eq_getElem _ _ lt,show (grid a).length-rem+1 = (grid a).length-(rem-1) by omega]

/-- The bounded loop from any head memory with `rem` scales left. -/
theorem loop_usim (x : Ctx s r sm a w k L) (F : HProp) :
    ∀ (rem : ℕ), rem ≤ (grid a).length → ∀ best : Candidate a.B,
      USim w L (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
        (fun m => LoopInv a w F rem best m)
        (opLoop r a.B k.costs k.next ((grid a).drop ((grid a).length-rem)) best)
        (fun b u => LoopInv a w F 0 b u)
  | 0, _, best => by
    rw [Nat.sub_zero,List.drop_length]
    refine (USim.whileDone (r := (4 : Fin 256)) (body := .seq s.scaleText (s.part .scaleNext)) best
      (fun mem h => by change ¬0 < mem 4; rw [h.2.2.2]; simp) x.reg
      (fun mem h => by change bits (mem 4) ≤ _; rw [h.2.2.2]; exact Nat.zero_le _)).imp
      (fun _ h => h) ?_
    rintro b u _ ⟨rfl,v,hv,rfl⟩
    exact hv.ctl
  | rem+1, le, best => by
    have high : rem+1 ≤ w.hi := by
      have len := seeded_length a
      have room : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := x.fit.1
      omega
    rw [drop_scale (Nat.succ_pos rem) le]
    refine USim.whileMore (r := (4 : Fin 256)) (body := .seq s.scaleText (s.part .scaleNext))
      (fun mem h => by change 0 < mem 4; rw [h.2.2.2]; exact_mod_cast Nat.succ_pos rem) x.reg
      (fun mem h => by
        change bits (mem 4) ≤ _
        rw [h.2.2.2]
        exact Leaf.address_word high)
      (body_usim x F (Nat.succ_pos rem) le best) (fun b b' u h h' => h.unique h') ?_
    intro b _
    exact (loop_usim x F rem (by omega) b).imp (by
      rintro u ⟨v,hv,rfl⟩
      exact hv.ctl) (fun _ _ _ h => h)

theorem start_usim (x : Ctx s r sm a w k L) (F : HProp) :
    USim w L (lowered (s.part .scalesStart))
      (fun m => holds (localPre w a (treeDepth a.n+20) (seeded a) ∗ F) m)
      (Comp.pay k.start (Comp.pure (initial a.B a.valid)))
      (fun b u => b = initial a.B a.valid ∧
        LoopInv a w F (grid a).length (initial a.B a.valid) u) := by
  refine USim.ofPath (L := L) (initial a.B a.valid) ?_
  intro mem hm
  have packed : holds (packet w (seeded a) ∗ F) mem :=
    holds_mono (sep_mono (fun _ h => h.2) (fun _ h => h)) hm
  obtain ⟨u,j,steps,cost,same,home,guard⟩ := x.paths.start mem (packetData (holds_left packed))
  exact ⟨u,j,steps,cost,le_rfl,(Owns.ofPacket packed).step same,home,guard⟩

theorem finish_usim (x : Ctx s r sm a w k L) (F : HProp) (b : Candidate a.B) :
    USim w L (lowered (s.part .scalesEnd)) (fun m => LoopInv a w F 0 b m)
      (Comp.pay k.finish (Comp.pure b)) (fun b' u => holds (candidateRep w a b' ∗ F) u) := by
  refine (USim.ofPath (L := L) b (out := fun u => holds (candidateRep w a b ∗ F) u) ?_).imp
    (fun _ h => h) (fun b' u _ h => h.1 ▸ h.2)
  rintro mem ⟨inc,own,home,_⟩
  obtain ⟨u,j,steps,cost,same,data⟩ := x.paths.finish _ [] mem (wordsV_length _)
    (fun z hz => (incumbent_bits a b inc z hz).trans x.wide)
    (fits_of_cap w _ 0 (wordsV_length _) (logCap_zero a)) home
  exact ⟨u,j,steps,cost,(own.step same).fill data.packet⟩

/-- Start, loop and finish with the machine's own charges. -/
theorem parts_usim (x : Ctx s r sm a w k L) (F : HProp) :
    USim w L (.seq (lowered (s.part .scalesStart))
      (.seq (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
        (lowered (s.part .scalesEnd))))
      (fun m => holds (localPre w a (treeDepth a.n+20) (seeded a) ∗ F) m)
      ((Comp.pay k.start (Comp.pure (initial a.B a.valid))).bind fun b₀ =>
        (opLoop r a.B k.costs k.next (grid a) b₀).bind fun b => Comp.pay k.finish (Comp.pure b))
      (fun b u => holds (candidateRep w a b ∗ F) u) := by
  refine USim.bind (start_usim x F) (fun y y' u h h' => h.1.trans h'.1.symm) ?_
  intro b₀ _
  refine USim.bind (m := opLoop r a.B k.costs k.next (grid a) b₀)
    (mid := fun b u => LoopInv a w F 0 b u) ?_ (fun b b' u h h' => h.unique h')
    (fun b _ => finish_usim x F b)
  have at₀ := loop_usim x F (grid a).length le_rfl b₀
  rw [Nat.sub_self,List.drop_zero] at at₀
  exact at₀.imp (by rintro u ⟨rfl,h⟩; exact h) (fun _ _ _ h => h)

theorem basicText_lowered (s : Image) : lowered s.basicText =
    .seq (lowered (s.part .scalesStart))
      (.seq (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
        (lowered (s.part .scalesEnd))) := rfl

theorem run_dom (a : Input) (r : Reduction) (k : Charges)
    (budget : k.start+k.finish+k.next+k.costs.total+18 ≤ packetGlue a.n a.S) :
    Dominates ((Comp.pay k.start (Comp.pure (initial a.B a.valid))).bind fun b₀ =>
        (opLoop r a.B k.costs k.next (grid a) b₀).bind fun b => Comp.pay k.finish (Comp.pure b))
      (mapC BasicResult.best (basic r a.B a.valid)) := by
  have dom := basic_dom r a.B a.valid k.costs k.start k.next k.finish budget
  rw [Comp.bind_assoc] at dom
  exact dom

theorem run_parts (x : Ctx s r sm a w k L) (F : HProp)
    (budget : k.start+k.finish+k.next+k.costs.total+18 ≤ packetGlue a.n a.S) :
    USim w L (.seq (lowered (s.part .scalesStart))
      (.seq (lowered (.whilePos 4 (.seq s.scaleText (s.part .scaleNext))))
        (lowered (s.part .scalesEnd))))
      (fun m => holds (localPre w a (treeDepth a.n+20) (seeded a) ∗ F) m)
      (mapC BasicResult.best (basic r a.B a.valid))
      (fun b u => holds (candidateRep w a b ∗ F) u) :=
  USim.weaken (parts_usim x F) (fun _ h => h) (run_dom a r k budget).1 (run_dom a r k budget).2
    (fun _ _ _ h => h)

/-- The whole basic text against the frozen model of the obligation. -/
theorem run_usim (x : Ctx s r sm a w k L) (F : HProp)
    (budget : k.start+k.finish+k.next+k.costs.total+18 ≤ packetGlue a.n a.S) :
    USim w L (lowered s.basicText)
      (fun m => holds (localPre w a (treeDepth a.n+20) (seeded a) ∗ F) m)
      (mapC BasicResult.best (basic r a.B a.valid))
      (fun b u => holds (candidateRep w a b ∗ F) u) := by
  rw [basicText_lowered]
  exact run_parts x F budget

end LinftySVP.Layered.Main.Impl.Basic
