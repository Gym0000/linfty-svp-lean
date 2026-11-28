import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop
import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic2
import LinftySVP.Layered.Impl.ReduceBasis.SlideOraclePortsV2
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicDirect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known Journal reg field)
open private Marshal.seedSetup from LinftySVP.Layered.Impl.ReduceBasis.TopCalls

/-- The frame does not read the old register 151 before overwriting it. -/
def fillChildNeeds (fp cp : ℕ) (v : ℕ → ℕ) : List Slice :=
  [reg 3 fp,field fp 11 cp,field fp 0 (v 0),field fp 18 (v 18),field fp 26 (v 26),
    field fp 27 (v 27),field fp 28 (v 28),field fp 34 (v 34),field fp 40 (v 40),field fp 29 (v 29),
    field fp 32 (v 32),field fp 30 (v 30),field fp 31 (v 31)]

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· iframe_reads); (· iframe_writes)))
theorem fillChildStartP (w : Window) (fp cp : ℕ) (v : ℕ → ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (endC : cp+96 ≤ w.hi) (vals : ∀ f∈frameFields, v f.2<w.hi) :
    PRule w (seqs Marshal.startTexts) (childFrameArea cp)
      (fillChildNeeds fp cp v) (childFrameGives cp v) 96 := by
  have slots : ∀ f∈frameFields, fp+f.2<w.hi := by
    have all : frameFields.all (fun f => decide (f.2<96)) := by decide
    intro f h
    have := of_decide_eq_true (List.all_eq_true.mp all f h)
    omega
  apply beginP
  change PFrag w (seqs Marshal.startTexts) _ _ _ childFrameFee
  unfold Marshal.startTexts seqs
  rw [childFramePasses_eq]
  stp advanceP (loadP w fp 11 cp 151 hf (by omega) (by omega))
  stp advanceP (childFieldsP w fp cp v hf sep (by omega) endC vals slots)
  stp advanceP (loadP w fp 11 cp 3 hf (by omega) (by omega))
  exact finishP (by iframe_reads)

theorem fillChildSeedP (w : Window) {m d} (a : SlidePort.Args m d) (fp cp : ℕ) (v : ℕ → ℕ)
    (hf : 257<fp) (sep : fp+96 ≤ cp) (endC : cp+96 ≤ w.hi)
    (vals : ∀ f∈frameFields, v f.2<w.hi)
    (same : Marshal.Matches cp a .shortVia (fun i => (v i : ℤ))) :
    PFrag w (seqs Marshal.startTexts) (Marshal.headerArea cp)
      (Marshal.Caller fp cp a .shortVia (fun i => (v i : ℤ)))
      (fun u => Represents (ArrayAudit.facts (SlidePort.seed cp a .shortVia)) u ∧ u 1=257 ∧ u 257=(fp : ℤ)) 96 := by
  have pub := (fillChildStartP w fp cp v hf sep endC vals).weaken
    (P' := Marshal.Caller fp cp a .shortVia (fun i => (v i : ℤ))) (by
      intro u h
      simp only [fillChildNeeds,SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
      refine ⟨h.1.1,h.1.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      exacts [h.1.2.2 (0,0) (by decide),h.1.2.2 (1,18) (by decide),h.1.2.2 (2,26) (by decide),
        h.1.2.2 (3,27) (by decide),h.1.2.2 (4,28) (by decide),h.1.2.2 (5,34) (by decide),
        h.1.2.2 (6,40) (by decide),h.1.2.2 (10,29) (by decide),h.1.2.2 (11,32) (by decide),
        h.1.2.2 (14,30) (by decide),h.1.2.2 (15,31) (by decide)])
    (fun _ _ _ _ h => h) (fun _ h => h) le_rfl
  apply fillResultP pub
  exact SlideMemory.PhysicalRule.uniform (SlideMemory.uniformPaid
    (Marshal.seedSetup a .shortVia (Or.inl rfl) fp cp hf sep (fun i => (v i : ℤ)) same))

/-- The exact canonical child, the 96 setup instructions and the real
one-instruction root reload, all in the caller's public window. -/
theorem fillShortChildCallP (w : Window) {m d} (a : SlidePort.Args m d) (fp cp top : ℕ) (b : Budget)
    (v : ℕ → ℕ) (code : Text) (result : Run (Coeff d)) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (endC : cp+96 ≤ w.hi) (vals : ∀ f∈frameFields, v f.2<w.hi)
    (same : Marshal.Matches cp a .shortVia (fun i => (v i : ℤ))) (fits : b.fits w)
    (child : SlideOracleV2.ShortPath code cp a result top b) :
    PFrag w (childCall (MV.ChildText.short code)) (Marshal.callArea cp top)
      (Marshal.Caller fp cp a .shortVia (fun i => (v i : ℤ)))
      (fun u => u 3=(fp : ℤ) ∧ ∀ i : Fin d, u (SlidePort.outputBase cp m d+i.val)=result.out i)
      (96+(result.work+1)) := by
  intro u h
  obtain ⟨s,k,ss,bk,fs,seed,one,root⟩ := fillChildSeedP w a fp cp v hf sep endC vals same u h
  obtain ⟨t,l,st,_,bl,ft,_,ptr,decoded,_,_⟩ := child w fits s seed
  have high : 257<cp := by omega
  have one' : t 1=257 := (ft _ (by simp; omega)).trans one
  have root' : t 257=(fp : ℤ) := (ft _ (by simp; omega)).trans root
  obtain ⟨out,j,sr,bj,fr,got⟩ := reloadP w fp hf (by omega) t
    ⟨(SlideMemory.scalar_holds ..).mpr one',(SlideMemory.scalar_holds ..).mpr root',trivial⟩
  have data (i : Fin d) : t (SlidePort.outputBase cp m d+i.val)=result.out i := by
    have eq := congrFun (congrArg Run.out decoded) i
    change t ((t (cp+10)).toNat+i.val)=_ at eq
    simpa only [ptr,Int.toNat_natCast] using eq
  refine ⟨out,k+(l+(j+0)),SlideLink.steps Marshal.startTexts _ (ss.seq (st.seq (sr.seq (Steps.skip w out)))),
    by omega,?_,(SlideMemory.scalar_holds ..).mp got.1,?_⟩
  · exact ((fs.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans
      (ft.mono (Finset.subset_union_right.trans Finset.subset_union_left))).trans
      (fr.mono Finset.subset_union_right)
  · intro i
    exact (fr _ (by simp [SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,
      SlideCalls.frameWords]; omega)).trans (data i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
