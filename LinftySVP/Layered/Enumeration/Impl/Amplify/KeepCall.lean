import LinftySVP.Layered.Enumeration.Impl.Amplify.UpdateReceive
import LinftySVP.Layered.Enumeration.Impl.Amplify.Reassociate

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic

def keepOps (p : Prices) (a : Input) := 72+(enterOps+(p.callback.atInput a+leaveOps)+8)

private theorem pure_support {α : Type} {k : ℕ} {x y : α} (h : y ∈ (costed k x).value.support) :
    y = x := by simpa only [costed_value,PMF.mem_support_pure_iff] using h

theorem keep_sim (s : Image) (own : amplifyCode.Installed s) (call : s.CallAt .roundUpdate)
    (a : Input) (w : Window) (L : ℕ) (hl : s.limit ≤ L) (F : HProp)
    (ok : available s.prices s.base.image.reduction a w .amplify)
    (sz : sized w a (treeDepth a.n+26) (payload s.prices a))
    (left : ℕ) (ln : left+1 ≤ a.n + 1) (out : MinSet a.B) :
    USim (s.prices.window a) L
      (lowered (.seq (s.invoke .roundUpdate (by decide) s.candidateText) (s.part .roundNext)))
      (afterRound s.prices a w F (left+1) out.S)
      (costed (keepOps s.prices a) out)
      (LoopState s.prices a w F left) := by
  refine update_uniform (s := s) (a := a) (w := w) (F := F) (left := left+1) (y := out.S) ?_
  intro j hj
  let p := s.prices
  let r := s.base.image.reduction
  let c := roundChild p a w
  let saved : List ℤ := [((left+1 : ℕ) : ℤ)]
  let q := port p r a c (.keep j.val)
  let A := Image.callFrame w c (payload p a) saved
  let R := fun y => resumed .round w c (q.post y ∗ A)
  let entry := JournalEntry p a w F (left+1) j.val
  let childFee := enterOps + (p.callback.atInput a + leaveOps)
  let final := LoopState p a w F left
  let mid := fun y m => y = p.handle a ∧ holds (R (p.handle a) ∗ F) m ∧
    j.val.rows.length ≤ collectionLimit a (left+1)+basicCredit a
  let ready := UpdateStage p a w F (left+1) j.val
  have fit : sized c a 2 (updatePayload p a) := updateRoom sz
  have fits := fit.1
  have ptr : c.ptr < c.hi := by change c.ptr+(updatePayload p a).length+1+2*page a.n a.S ≤ c.hi at fits; omega
  obtain ⟨cc⟩ := call a w c (.keep j.val) trivial ⟨ok.1,ok.2.1,trivial⟩ ptr le_rfl
    ok.1 ok.2.1 (payload p a) saved le_rfl L hl ()
  by_cases hb : j.val.rows.length ≤ collectionLimit a (left+1)+basicCredit a
  · have prep : USim (p.window a) L (lowered prepareUpdate) entry (costed 72 ())
        (fun _ => ready) := by
      refine USim.imp (USim.ofPath (t := prepareUpdate) (w := p.window a) (c := 72) ()
        (out := ready) ?_) (fun _ h => h) (fun _ _ _ h => h.2)
      intro m hm
      obtain ⟨u,path,post⟩ := prepare_update ok.1 fit hm
      exact ⟨u,72,path,le_rfl,post⟩
    have child : USim (p.window a) L (lowered (Image.call .roundUpdate s.candidateText))
        ready (costed childFee (p.handle a)) mid := by
      have raw : USim (p.window a) L (lowered (Image.call .roundUpdate s.candidateText)) ready
          ((costed enterOps ()).bind fun _ => (q.model ()).bind fun y => costed leaveOps y)
          (fun y u => holds (R y ∗ F) u) := USim.ofComponent cc () F
      have model : ((costed enterOps ()).bind fun _ => (q.model ()).bind fun y => costed leaveOps y) =
          costed childFee (p.handle a) := by
        change ((costed enterOps ()).bind fun _ =>
          (costed (p.callback.atInput a) (p.handle a)).bind fun y => costed leaveOps y) = _
        simp [childFee,costed,Comp.pay_pay]
      rw [model] at raw
      refine raw.imp (fun _ h => h) ?_
      intro y u hy hu
      let y' : List ℤ := y
      have eq : y = p.handle a := pure_support hy
      exact ⟨eq,eq ▸ hu,hb⟩
    have recv (y : List ℤ) :
        USim (p.window a) L (lowered (.seq updateReturnText amplifyCode.next))
          (mid y) (costed 8 out) final := by
      refine USim.imp (USim.ofPath (t := .seq updateReturnText amplifyCode.next) (w := p.window a)
        (c := 8) out (out := final out) ?_) (fun _ h => h) (fun _ _ _ h => h.1.symm ▸ h.2)
      intro m hm
      have ret := resumed_memory (p := p) (a := a) (i := .round) (w := w)
        (parent := payload p a) (saved := saved) (xs := p.handle a)
        (J := journalRep p a j.val) (F := F) hm.2.1
      obtain ⟨u,path,post⟩ := receive_update ok.1 ln sz hb hj ret
      exact ⟨u,8,path,le_rfl,post⟩
    have run := USim.bind prep (fun _ _ _ _ _ => Subsingleton.elim _ _)
      (fun _ _ => USim.bind child (fun _ _ _ h h' => h.1.trans h'.1.symm) (fun y _ => recv y))
    unfold Image.invoke
    rw [own.2.2.2.2.2.1,own.2.2.2.2.2.2 (by decide),own.2.1]
    have bill : ((costed 72 ()).bind fun _ =>
        (costed childFee (p.handle a)).bind fun _ => costed 8 out) = costed (keepOps p a) out := by
      simp [childFee,keepOps,costed,Comp.pay_pay]
    rw [← bill]
    apply usim_same_fragment run
    intro pc
    simp [Named.Stmt.lower,fragment_seq,Stmt.size,Nat.add_assoc,List.append_assoc]
    rfl
  · exact ⟨0,fun st h _ => (hb h.2).elim⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
