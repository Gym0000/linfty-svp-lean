import LinftySVP.Layered.Impl.Build.Control

/-! Each iteration uses the selected frozen call, then hands its typed return to the caller. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical

private theorem invokeSim {α : Type} {code : Code} {x : Ctx} (M : Spec code x)
    {σ : Node x.a.n} {prep child recv : Text} {L preFee : ℕ} (model : Comp α)
    (enc : α → List ℤ) (after : α → Outcome x.a.n) (words : List ℤ)
    (inject : Function.Injective enc)
    (F : HProp) (t : State) (live : t.halted = false) (owned : holds (Owns (footprint x.w) ∗ F) t.mem)
    (prepare : ∃ u k, Steps x.w prep t.mem u k ∧ k ≤ preFee ∧ SameOutside (footprint x.w) t.mem u ∧
      M.Frame σ u ∧ StagedAt x.w x.child x.payload words u)
    (call : ∀ t₁ : State, t₁.halted = false → holds (Owns (footprint x.w) ∗ F) t₁.mem →
      StagedAt x.w x.child x.payload words t₁.mem →
      Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered child) t₁ (Comp.pay 13 (mapC enc model))
        (fun y u => holds (Owns (footprint x.w) ∗ F) u ∧ ReturnedAt x.w x.child y t₁.mem u))
    (receive : ∀ m res, res ∈ model.value.support → M.Frame σ m → Back x (enc res) m →
      ∃ u k, Steps x.w recv m u k ∧ k ≤ 4*unit x+16*(enc res).length ∧
        SameOutside (footprint x.w) m u ∧ Landed x M.Frame (after res) u) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (.seq prep (.seq child recv))) t
      ((Comp.pay preFee (Comp.pure ())).bind fun _ => (Comp.pay 13 model).bind fun res =>
        Comp.pay (4*unit x+16*(enc res).length) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧ Landed x M.Frame (after res) u) := by
  obtain ⟨u,k,steps,hk,same,fr,st⟩ := prepare
  refine Sim.bind (Sim.ofSteps steps t rfl live hk ()) ?_
  rintro ⟨⟩ t₁ _ live₁ _ ⟨_,hm⟩
  have hc := call t₁ live₁ (hm ▸ owns_step owned same) (hm ▸ st)
  change Sim _ _ _ _ _ _ (Comp.pay 13 (model.bind fun v => Comp.pure (enc v))) _ at hc
  rw [← pay_bind] at hc
  refine Sim.bind (Sim.comap (fun _ _ _ _ eqn => inject eqn) hc) ?_
  intro res t₂ hres live₂ _ ⟨own₂,ret⟩
  rw [hm] at ret
  obtain ⟨fr₂,back⟩ := returned M fr st ret
  obtain ⟨v,j,path,hj,same₂,land⟩ := receive t₂.mem res (by simpa using hres) fr₂ back
  exact (Sim.ofSteps path t₂ rfl live₂ hj res).mono (fun _ _ _ ⟨rfl,rfl⟩ => ⟨owns_step own₂ same₂,land⟩)

private theorem invokeLeaf (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x) (nw : NodeWordsBound x.r)
    (cl : s.CallAt x.r sm .leaf) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .leaf)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (s.invoke .leaf s.leafText)) t
      ((Comp.pay (unit x) (Comp.pure ())).bind fun _ => (Comp.pay 13 (leaf x.a.S x.d σ.c)).bind fun res =>
        Comp.pay (4*unit x+16*(answerWords listWords res).length) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧ Landed x M.Frame (afterList x σ res) u) := by
  have avail := leaf_available x σ good top nw
  unfold Image.invoke
  rw [own.prepLeaf,own.recvLeaf]
  apply invokeSim M (leaf x.a.S x.d σ.c) (answerWords listWords) (afterList x σ) (leafReq x σ).payload
    answer_list_injective F t live owned (M.prepLeaf σ t.mem good top fr)
  · intro t₁ hl ho hs
    exact callSim s x.r sm .leaf cl x.w x.req (leafReq x σ) ⟨x.call,by intro e; cases e⟩
      x.fits trivial avail.1 avail.2 (by intro e; cases e) _ _ (fun _ => rfl) L hL F t₁ hl ho hs
  · intro m res
    exact M.recvLeaf σ m res good top

private theorem invokeOffset (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x)
    (co : s.CallAt x.r sm .offset) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .fresh)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (s.invoke .offset (s.part .grid))) t
      ((Comp.pay (unit x) (Comp.pure ())).bind fun _ => (Comp.pay 13 (shift x.a.S x.d)).bind fun res =>
        Comp.pay (4*unit x+16*(answerWords wordsV res).length) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧ Landed x M.Frame (afterOffset x σ res) u) := by
  have avail := shift_available x σ good
  unfold Image.invoke
  rw [own.prepOffset,own.recvOffset]
  apply invokeSim M (shift x.a.S x.d) (answerWords wordsV) (afterOffset x σ) (shiftReq x).payload
    answer_vec_injective F t live owned (M.prepOffset σ t.mem good top fr)
  · intro t₁ hl ho hs
    exact callSim s x.r sm .offset co x.w x.req (shiftReq x) ⟨x.call,by intro e; cases e⟩
      x.fits trivial avail.1 avail.2 (by intro e; cases e) _ _ (fun _ => rfl) L hL F t₁ hl ho hs
  · intro m res
    exact M.recvOffset σ m res good top

private theorem invokeMerge (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x) (lw : ListWordsBound x.r)
    (cm : s.CallAt x.r sm .merge) (σ : Node x.a.n) (good : σ.Good x)
    (xs ys : List (Vec x.a.n)) (top : σ.top = .merge xs ys)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (s.invoke .merge s.mergeText)) t
      ((Comp.pay (unit x+16*((listWords xs).length+(listWords ys).length)) (Comp.pure ())).bind fun _ => (Comp.pay 13 (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys)).bind fun res =>
        Comp.pay (4*unit x+16*(answerWords listWords res).length) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧ Landed x M.Frame (afterList x σ res) u) := by
  have avail := merge_available x σ good xs ys top lw
  unfold Image.invoke
  rw [own.prepMerge,own.recvMerge]
  apply invokeSim M (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys) (answerWords listWords) (afterList x σ) (mergeReq x σ xs ys).payload
    answer_list_injective F t live owned (M.prepMerge σ t.mem xs ys good top fr)
  · intro t₁ hl ho hs
    exact callSim s x.r sm .merge cm x.w x.req (mergeReq x σ xs ys) ⟨x.call,by intro e; cases e⟩
      x.fits trivial avail.1 avail.2 (by intro e; cases e) _ _ (fun _ => rfl) L hL F t₁ hl ho hs
  · intro m res
    exact M.recvMerge σ m xs ys res good top

theorem iterLeaf (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x) (nw : NodeWordsBound x.r)
    (cl : s.CallAt x.r sm .leaf) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .leaf)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (body s)) t
      ((leaf x.a.S x.d σ.c).bind fun res =>
        Comp.pay (iterCost x (answerWords listWords res).length) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧
        Landed x M.Frame (afterList x σ res) u) := by
  apply Sim.dom (d := dom_iter (leaf x.a.S x.d σ.c) (unit x) 1 (unit x)
    (fun res => 4*unit x+16*(answerWords listWords res).length) _ (by intro y; unfold iterCost; omega))
  change Sim _ _ _ _ (Stmt.seq (lowered (s.part .treeAction)) (.seq _ (lowered (s.part .treeNext)))) t _ _
  apply Sim.bind (actionSim code s own x M σ good L F t live owned fr)
  rintro ⟨⟩ u _ hl _ ⟨hu,fru,e5,e6⟩
  simp only [top,ite_true,ite_false,reduceCtorEq] at e5 e6
  apply Sim.bind (post := fun res v => holds (Owns (footprint x.w) ∗ F) v ∧
    Landed x M.Frame (afterList x σ res) v) (Sim.ifTrue (r := 5) hl (by change 0 < u.mem 5; omega)
    (ctl_lt x) (word01 x.w (Or.inr e5)) (fun v hv hvLive _ =>
      invokeLeaf code s own x sm M nw cl σ good top L hL F v hvLive (hv ▸ hu) (hv ▸ fru)))
  intro res v _ hv _ hout
  exact nextSim code s own x L res _ v hv hout

theorem iterOffset (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x)
    (co : s.CallAt x.r sm .offset) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .fresh)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (body s)) t
      ((shift x.a.S x.d).bind fun res =>
        Comp.pay (iterCost x (answerWords wordsV res).length) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧
        Landed x M.Frame (afterOffset x σ res) u) := by
  apply Sim.dom (d := dom_iter (shift x.a.S x.d) (unit x) 4 (unit x)
    (fun res => 4*unit x+16*(answerWords wordsV res).length) _ (by intro y; unfold iterCost; omega))
  change Sim _ _ _ _ (Stmt.seq (lowered (s.part .treeAction)) (.seq _ (lowered (s.part .treeNext)))) t _ _
  apply Sim.bind (actionSim code s own x M σ good L F t live owned fr)
  rintro ⟨⟩ u _ hl _ ⟨hu,fru,e5,e6⟩
  simp only [top,ite_true,ite_false,reduceCtorEq] at e5 e6
  apply Sim.bind (post := fun res v => holds (Owns (footprint x.w) ∗ F) v ∧
    Landed x M.Frame (afterOffset x σ res) v) (branchOffset (x := x) hl e5 e6
    (fun res v => post_ctl M F _ v) (fun v hv hvLive =>
      invokeOffset code s own x sm M co σ good top L hL F v hvLive (hv ▸ hu) (hv ▸ fru)))
  intro res v _ hv _ hout
  exact nextSim code s own x L res _ v hv hout

theorem iterMerge (code : Code) (s : Image) (own : Code.Installed s code) (x : Ctx)
    (sm : SmallSolution s.cutoff.value) (M : Spec code x) (lw : ListWordsBound x.r)
    (cm : s.CallAt x.r sm .merge) (σ : Node x.a.n) (good : σ.Good x)
    (xs ys : List (Vec x.a.n)) (top : σ.top = .merge xs ys)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (owned : holds (Owns (footprint x.w) ∗ F) t.mem) (fr : M.Frame σ t.mem) :
    Sim Main.ctl (x.w.unit L) L (x.w.env L) (lowered (body s)) t
      ((merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys).bind fun res =>
        Comp.pay (iterCost x ((listWords xs).length+(listWords ys).length+
          (answerWords listWords res).length)) (Comp.pure res))
      (fun res u => holds (Owns (footprint x.w) ∗ F) u ∧
        Landed x M.Frame (afterList x σ res) u) := by
  apply Sim.dom (d := dom_iter (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys) (unit x) 6 (unit x+16*((listWords xs).length+(listWords ys).length))
    (fun res => 4*unit x+16*(answerWords listWords res).length) _ (by intro y; unfold iterCost; omega))
  change Sim _ _ _ _ (Stmt.seq (lowered (s.part .treeAction)) (.seq _ (lowered (s.part .treeNext)))) t _ _
  apply Sim.bind (actionSim code s own x M σ good L F t live owned fr)
  rintro ⟨⟩ u _ hl _ ⟨hu,fru,e5,e6⟩
  simp only [top,ite_true,ite_false,reduceCtorEq] at e5 e6
  apply Sim.bind (post := fun res v => holds (Owns (footprint x.w) ∗ F) v ∧
    Landed x M.Frame (afterList x σ res) v) (branchMerge (x := x) hl e5 e6
    (fun res v => post_ctl M F _ v) (fun v hv hvLive =>
      invokeMerge code s own x sm M lw cm σ good xs ys top L hL F v hvLive (hv ▸ hu) (hv ▸ fru)))
  intro res v _ hv _ hout
  exact nextSim code s own x L res _ v hv hout

end LinftySVP.Layered.Main.Impl.Build
