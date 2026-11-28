import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCalled

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

private theorem toChildWordP (w : Window) (cp slot : ℕ) (r : R) (nr : r.val ≠ 155) (n : ℕ)
    (hc : 257<cp) (room : cp+slot<w.hi) (wn : n.size ≤ (w.env 0).width) :
    Top.PRule w (SlideCalls.toChild slot r) {155,cp+slot} [reg 151 cp,reg r.val n] [field cp slot n] 3 := by
  apply Top.fillBlockP _ _ (PhysicalRule.uniform (storeChild cp slot n r nr))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,h,nr,(by omega)]
  (repeat' apply And.intro) <;> first | exact wn | window_close

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· invoke_save_reads); (· intro i hi; invoke_save_bounds)))
private theorem saveParkedP (w : Window) (cp : ℕ) (x : Low) (hc : 257<cp) (room : cp+86<w.hi)
    (low : LowFits w x) : Top.PRule w SlideCalls.saveInChild (savedArea cp)
    (reg 151 cp::x.regs) (x.fields cp 81) 18 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ le_rfl
  adv (toChildWordP w cp 81 4 (by decide) x.r4 hc (by omega) low.r4)
  adv (toChildWordP w cp 82 5 (by decide) x.r5 hc (by omega) low.r5)
  adv (toChildWordP w cp 83 6 (by decide) x.r6 hc (by omega) low.r6)
  adv (toChildWordP w cp 84 7 (by decide) x.r7 hc (by omega) low.r7)
  adv (toChildWordP w cp 85 8 (by decide) x.r8 hc (by omega) low.r8)
  adv (toChildWordP w cp 86 9 (by decide) x.r9 hc (by omega) low.r9)
  exact Top.finishP (by invoke_save_reads)

private theorem linkSavedP (w : Window) (fp cp : ℕ) (x : Low) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (room : cp+96<w.hi) (low : LowFits w x) :
    Top.PRule w (seqs prelude) (preludeArea cp) ([reg 3 fp,field fp 11 cp]++x.regs)
      ([reg 3 fp,reg 151 cp]++savedWords fp cp x) 24 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(18+0))) ?_ le_rfl
  apply Top.advanceP (Top.loadP w fp 11 cp 151 hf (by omega) (by omega))
  · slide_read_sources
  · intro i hi; simp [preludeArea,SlideDescriptors.bank] at *; omega
  apply Top.advanceP (Top.toChildP w cp 80 3 (by decide) fp (by omega) (by omega) (by omega) (by omega))
  · invoke_prep_reads
  · intro i hi; simp [preludeArea,SlideDescriptors.bank] at *; omega
  apply Top.advanceP (saveParkedP w cp x (by omega) (by omega) low)
  · invoke_prep_reads
  · intro i hi; simp [savedArea,preludeArea,SlideDescriptors.bank] at *; omega
  exact Top.finishP (by invoke_prep_reads)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· invoke_prep_reads); (· intro i hi; simp [switchArea] at *; tauto)))
private theorem switchP (w : Window) (cp : ℕ) (hc : 257<cp) (room : cp+96<w.hi) :
    Top.PRule w (seqs switchTexts) (switchArea cp) [reg 151 cp] [reg 3 cp,field cp 11 (cp+96)] 7 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 2+(3+(2+0))) ?_ le_rfl
  apply Top.advanceP (innerPointerP w 152 cp 96 hc room)
  · slide_read_sources
  · intro i hi; simp [switchArea] at *; tauto
  adv₂ (Top.toChildP w cp 11 152 (by decide) (cp+96) (by omega) (by omega) (by omega) room)
  have last := innerPointerP w 3 cp 0 hc (by omega)
  rw [Nat.add_zero] at last
  adv₂ last
  exact Top.finishP (by invoke_prep_reads)

/-- Marshal all phase arguments and history cursors and save the caller's actual six low registers. -/
theorem prepareTourCallP (w : Window) (fp cp : ℕ) (x : Low) (xs : List Wire) (hf : 257<fp)
    (sep : fp+96 ≤ cp) (room : cp+96<w.hi) (low : LowFits w x)
    (legal : ∀ a∈xs, a.src<96 ∧ a.dst<80 ∧ a.dst≠11)
    (unique : (xs.map Wire.dst).Nodup) (vals : ∀ a∈xs, a.value<w.hi) :
    Top.PRule w (seqs (transferTexts xs)) (prepArea cp) (initial fp cp x xs)
      (passed cp xs++savedWords fp cp x) (prepFee xs) := by
  apply recoverPaid (prepare fp cp x xs hf sep legal unique)
  intro u h
  obtain ⟨head,args⟩ := (known_append _ _ _).mp h
  obtain ⟨v,i,first,_,fr,out⟩ := linkSavedP w fp cp x hf sep room low u head
  have kept : Known (xs.map (Wire.input · fp)) v := by
    apply transport _ fr args
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    have valid := (legal y hy).1
    apply (park_scalar ..).mpr
    simp [preludeArea,SlideDescriptors.bank]; omega
  have atWires := (known_append _ _ _).mpr ⟨((known_append _ _ _).mp out).1,kept⟩
  obtain ⟨z,j,middle,_,fr',_⟩ := passWiresP w fp cp xs hf sep room
    (fun y hy => ⟨(legal y hy).1,by have h := (legal y hy).2.1; omega,vals y hy⟩) unique v atWires
  have ptr : z 151=(cp : ℤ) := by
    apply (fr' _ ?_).trans ((scalar_holds ..).mp out.2.1)
    simp [destinations]
    omega
  obtain ⟨v',k,last,_,_,_⟩ := switchP w cp (by omega) room z ⟨(scalar_holds ..).mpr ptr,trivial⟩
  exact ⟨v',i+(j+k),SlideLink.steps prelude _ (first.seq (middle.seq last))⟩

/-- One actual invocation. The child owns its declared region while the saved
caller and the packed history survive both sides of the call. -/
theorem tourTransactionP (w : Window) (t : Text) (args : List (ℕ × ℕ)) (xs : List Wire) (flag : Bool)
    (fp cp old pk : ℕ) (x : Low) (y : Report) (D : Finset ℕ) (fee : ℕ) (P Q : Memory → Prop)
    (hf : 257<fp) (sep : fp+96 ≤ cp) (room : cp+96<w.hi)
    (eq : xs.map Wire.binding=args++historyBindings) (legal : ∀ a∈xs, a.src<96 ∧ a.dst<80 ∧ a.dst≠11)
    (unique : (xs.map Wire.dst).Nodup) (vals : ∀ a∈xs, a.value<w.hi)
    (low : LowFits w x) (wide : ReportFits w old pk y)
    (holdP : ∀ {u v}, SameOutside (prepArea cp) u v → P u → P v)
    (saved : Safe D (savedCaller fp cp old pk x))
    (holdQ : ∀ {u v}, SameOutside (resumeArea fp) u v → Q u → Q v)
    (child : Top.PFrag w t D (fun u => Known (passed cp xs) u ∧ P u)
      (fun v => Known (childExit cp y) v ∧ Q v) fee) :
    Top.PFrag w (SlideCalls.invoke t args flag) (prepArea cp ∪ D ∪ resumeArea fp)
      (fun u => Known (callerWords fp cp old pk x xs) u ∧ P u)
      (fun v => Known (callerExit fp old pk flag x y) v ∧ Q v) (callFee xs flag fee) := by
  intro u h
  obtain ⟨hin,ledger⟩ := (known_append _ _ _).mp h.1
  obtain ⟨v,i,first,bi,fr,out⟩ := prepareTourCallP w fp cp x xs hf sep room low legal unique vals u hin
  obtain ⟨passed',parked⟩ := (known_append _ _ _).mp out
  have hold : Known (savedCaller fp cp old pk x) v := by
    refine (known_append _ _ _).mpr ⟨parked,transport ?_ fr ledger⟩
    simp [prepArea,field,SlideDescriptors.bank]; omega
  obtain ⟨z,j,middle,bj,fr',exit',payload⟩ := child v ⟨passed',holdP fr h.2⟩
  have atReturn := (known_append _ _ _).mpr ⟨exit',transport saved fr' hold⟩
  obtain ⟨v',k,last,bk,fr'',returned⟩ := resumeP w flag fp cp old pk hf sep room x y low wide z
    (Journal.read (j := Journal.entry (childExit cp y++savedCaller fp cp old pk x)) (fun _ hit => known_of_mem atReturn hit)
      (by slide_read_sources))
  rw [←codeAt t args xs flag eq]
  refine ⟨v',i+(j+k),SlideLink.steps (transferTexts xs) _ (first.seq (middle.seq last)),?_,?_,returned,holdQ fr'' payload⟩
  · unfold callFee; omega
  · exact (fr.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans
      ((fr'.mono (Finset.subset_union_right.trans Finset.subset_union_left)).trans (fr''.mono Finset.subset_union_right))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
