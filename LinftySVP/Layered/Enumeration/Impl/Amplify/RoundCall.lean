import LinftySVP.Layered.Enumeration.Impl.Amplify.PrepareRound

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Basic

def afterRound (p : Prices) (a : Input) (w : Window)
    (F : HProp) (left : ℕ) (y : Finset (Vec a.n)) (u : Memory) : Prop :=
  let c := roundChild p a w
  let upper := collectionLimit a left + basicCredit a
  holds (resumed .round w c
    (resultRep p a c upper y ∗ Image.callFrame w c (payload p a) [(left : ℤ)]) ∗ F) u

theorem afterRound_unique {p : Prices} {a : Input} {w : Window} {F : HProp}
    {left : ℕ} {x y : Finset (Vec a.n)} {u : Memory}
    (h : afterRound p a w F left x u) (h' : afterRound p a w F left y u) : x = y := by
  let c := roundChild p a w
  let pk := u.update 0 c.ptr
  have read (y : Finset (Vec a.n)) (h : afterRound p a w F left y u) :
      readCollection p a pk = y := by
    have mv : holds ((resultRep p a c (collectionLimit a left+basicCredit a) y ∗
        Image.callFrame w c (payload p a) [(left : ℤ)]) ∗ F) pk :=
      holds_write h (fun _ hr => ⟨⟨_,hr.1.1⟩,hr.1.2⟩)
    exact result_decode (holds_left (holds_left mv))
  exact (read x h).symm.trans (read y h')

private theorem cap_after {p : Prices} (valid : p.Valid) (a : Input)
    (left : ℕ) (pos : 0 < left) (le : left ≤ a.n + 1) :
    collectionLimit a left + basicCredit a ≤ p.slots a := by
  have eq : (a.n + 1 - left) + 1 ≤ a.n + 1 := by omega
  have h := Nat.mul_le_mul_right (basicCredit a) eq
  rw [Nat.add_mul,one_mul] at h
  have all := roundCapacity valid a
  unfold collectionLimit
  omega

def firstRoundOps (p : Prices) (a : Input) :=
  8*(payload p a).length+20 + (enterOps + (p.basicFee a + leaveOps))

theorem round_sim (s : Image) (installed : amplifyCode.Installed s)
    (valid : s.prices.Valid) (call : s.CallAt .round) (a : Input) (w : Window)
    (ok : available s.prices s.base.image.reduction a w .amplify)
    (L : ℕ) (hl : s.limit ≤ L) (F : HProp)
    {left : ℕ} (pos : 0 < left) (ln : left ≤ a.n + 1) (m : MinSet a.B) :
    USim (s.prices.window a) L (lowered (s.invoke .round (by decide) s.basicText))
      (LoopState s.prices a w F left m)
      (budgeted (firstRoundOps s.prices a)
        ((basicReportsFrom s.base.image.reduction a.B a.valid m).value.map (fun out => out.minima.S)))
      (afterRound s.prices a w F left) := by
  let p := s.prices
  let r := s.base.image.reduction
  let xs := payload p a
  let saved : List ℤ := [(left : ℤ)]
  let c := roundChild p a w
  let upper := collectionLimit a left
  let q := port p r a c (.basic m upper)
  let A := Image.callFrame w c xs saved
  let P := staged w c (q.pre () ∗ A)
  let post := afterRound p a w F left
  let law := (costed enterOps ()).bind fun _ => (q.model ()).bind fun y => costed leaveOps y
  have setup : USim (p.window a) L (lowered prepareRound) (LoopState p a w F left m)
      (costed (8*xs.length+20) ()) (fun _ u => holds (P ∗ F) u) := by
    refine USim.imp (USim.ofPath (t := prepareRound) (w := p.window a) ()
      (c := 8*xs.length+20) (out := fun u => holds (P ∗ F) u) ?_) (fun _ h => h) (fun _ _ _ h => h.2)
    intro u hu
    obtain ⟨z,run,next⟩ := prepare_round_path ok.1 ln hu
    exact ⟨z,_,run,le_rfl,next⟩
  by_cases sizedParent : sized w a (treeDepth a.n+26) xs
  · have room := (round_fits sizedParent).1.trans' (Nat.le_add_right ..)
    have ptr : c.ptr < c.hi := by change c.ptr+xs.length+1 ≤ c.hi at room; omega
    have ready : available p r a c (.basic m upper) :=
      ⟨ok.1,ok.2.1,cap_after valid a left pos ln⟩
    obtain ⟨component⟩ := call a w c (.basic m upper) trivial ready ptr le_rfl
      ok.1 ok.2.1 xs saved le_rfl L hl ()
    have child : USim (p.window a) L (lowered (Image.call .round s.basicText))
        (fun u => holds (P ∗ F) u) law post :=
      USim.ofComponent component () F
    have passthrough (y : Finset (Vec a.n)) :
        USim (p.window a) L (lowered (.skip : Text)) (post y) (Comp.pure y) post := by
      have trace := USim.ofPath (t := (.skip : Text)) (w := p.window a) (L := L) (c := 0)
        y (fun u (hu : post y u) => ⟨u,0,Steps.skip _ _,le_rfl,hu⟩)
      rw [Main.Impl.Compose.pay_zero] at trace
      exact USim.imp trace (fun _ h => h) (fun _ _ _ h => h.1.symm ▸ h.2)
    have run := USim.bind setup (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ =>
      USim.bind child (fun _ _ _ h h' => afterRound_unique h h') (fun y _ => passthrough y))
    unfold Image.invoke
    rw [installed.2.2.2.1,installed.2.2.2.2.1 _]
    refine USim.budget run ?_ ?_
    · change (((costed (8*xs.length+20) ()).bind fun _ => law.bind Comp.pure).value =
        ((basicReportsFrom r a.B a.valid m).value.map (fun out => out.minima.S)))
      rw [show (law.bind Comp.pure) = law from Comp.bind_pure _]
      change (((costed (8*xs.length+20) ()).bind fun _ =>
        (costed enterOps ()).bind fun _ =>
          (q.model ()).bind fun y => costed leaveOps y).value = _)
      simp only [Comp.value_bind,costed_value,PMF.pure_bind,PMF.bind_pure]
      exact budgeted_value _ _
    · have pay : (q.model ()).OpsLe (p.basicFee a) := budgeted_ops _ _
      have hb := Comp.opsLe_bind (Comp.opsLe_pay_pure (8*xs.length+20) ())
        (fun _ _ => Comp.opsLe_bind (Comp.opsLe_pay_pure enterOps ()) (fun _ _ =>
          Comp.opsLe_bind pay (fun y _ => Comp.opsLe_pay_pure leaveOps y)))
      change ((costed (8*xs.length+20) ()).bind fun _ => law.bind Comp.pure).OpsLe
        (firstRoundOps p a)
      simp only [Comp.bind_pure]
      exact hb
  · exact ⟨0,fun st h _ => (sizedParent (holds_left (holds_left h.1)).choose_spec.1).elim⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
