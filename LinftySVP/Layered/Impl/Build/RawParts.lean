import LinftySVP.Layered.Impl.Build.RawDomain
import LinftySVP.Layered.Impl.Build.KernelTheorem

/-! Raw per-call transitions. The uniform fuel can exceed the semantic fee;
it only depends on the request and the operational child bounds. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Raw
open Algorithm Structured Model Kit Compose
open scoped Classical
open private Controller.push from LinftySVP.Layered.Impl.Build.Controller
open private active_action from LinftySVP.Layered.Impl.Build.Linked

def prepBound (x : Ctx) := 8*x.stride+25
def recvBound (x : Ctx) := RightCore.budget x.a.n (payloadBits x.a)+4*unit x+16*Fuel.limitWords x

theorem site_room (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) : (siteWords x σ).length+1 ≤ x.stride := by
  cases top : σ.top with
  | fresh => simpa only [siteWords,top,Ctx.stride] using (shiftReq x).room trivial
  | leaf => simpa only [siteWords,top,Ctx.stride] using (leafReq x σ).room trivial
  | merge xs ys =>
    have g := good.top
    rw [top] at g
    obtain ⟨k,v,_,_,l,r⟩ := g
    simpa only [siteWords,top,Ctx.stride] using (mergeReq x σ xs ys).room
      (show xs.length ≤ Lcap x.a.n ∧ ys.length ≤ Lcap x.a.n from
        ⟨build_length _ _ _ _ _ l,build_length _ _ _ _ _ r⟩)

theorem prepare {x : Ctx} {σ m} (frame : FrameAt x σ m) :
    ∃ u k, Steps x.w preparePacket m u k ∧ k ≤ prepBound x ∧ FrameAt x σ u ∧
      StagedAt x.w x.child x.payload (siteWords x σ) u := by
  obtain ⟨h,hw⟩ := frame
  have cap := site_room x σ h.valid
  have space := x.child_room
  have dep := h.valid.depth
  obtain ⟨u,path,_,old,st⟩ := prepare_path h.call (by omega) h.request.low h.request.before (by omega) hw.site
  exact ⟨u,_,path,by unfold prepBound; omega,⟨h.keep old (st.base.trans h.call.base.symm)
    (st.brkReg.trans h.call.brkReg.symm) (st.top.trans h.call.top.symm),hw⟩,st⟩

theorem action {x : Ctx} {σ m} (frame : FrameAt x σ m) :
    ∃ u k, Steps x.w treeAction m u k ∧ k ≤ unit x ∧ FrameAt x σ u ∧
      u 5 = (if σ.top = .leaf then 1 else 0) ∧ u 6 = (if σ.top = .fresh then 1 else 0) := by
  obtain ⟨u,k,path,le,_,f,r⟩ := active_action frame.1
  exact ⟨u,k,path,le,⟨f,frame.2⟩,r⟩

theorem lower_ctl {x : Ctx} {σ m} (h : Fuel.Lower (FrameAt x) σ m) : Fuel.Lower (FrameAt x) σ (m.update ctl 1) := by
  have same : SameOutside tempBank m (m.update ctl 1) := (SameOutside.refl _ _).update (by decide) 1
  have eqn : (m.update ctl 1) 4 = m 4 := by simp [Finsupp.update_apply,show ctl=256 from rfl]
  rcases h with off|⟨τ,⟨f,g,one⟩,lt⟩
  · exact Or.inl (eqn.trans off)
  · exact Or.inr ⟨τ,⟨⟨f.1.bank same,f.2⟩,g,eqn.trans one⟩,lt⟩

theorem offset {x : Ctx} {σ m} (top : σ.top = .fresh) (f : FrameAt x σ m) (ans : Answer (Vec x.a.n))
    (valid : OffsetReturn x σ ans) (ret : Back x (answerWords wordsV ans) m) :
    ∃ u j, Steps x.w offsetReceive m u j ∧ j ≤ recvBound x ∧ Fuel.Lower (FrameAt x) σ u := by
  cases ans with
  | error e =>
    obtain ⟨u,j,run,le,_,_,off⟩ := stop_receive e f.1.toFrame ret (.seq (block Controller.reload) Controller.push)
    exact ⟨u,j,run,by unfold recvBound Fuel.limitWords; omega,Or.inl off⟩
  | ok v =>
    obtain ⟨vw,rw⟩ := valid.2 v rfl
    have kernel := RightCore.vector_run x σ v (payloadBits x.a) f.1.valid valid.1 (raw_matrix x)
      (raw_vec vw) (raw_vec f.2.input) le_rfl
    obtain ⟨u,j,path,paid,_,land⟩ := push_bounded v kernel vw top f.1 valid.1 ret
    have lim := answer_vec_length (Except.ok v : Answer (Vec x.a.n))
    have nB : 2*x.a.n ≤ 2*x.a.n*Lcap x.a.n := Nat.le_mul_of_pos_right _ (Implementation.ClosureThreshold.Lmax_pos x.a.n)
    exact ⟨u,j,path,by unfold recvBound Fuel.limitWords; omega,Or.inr ⟨_,⟨⟨land.1,f.2.push vw rw⟩,
      offset_good x σ f.1.valid top v valid.1,land.2⟩,after_offset_lt x σ f.1.valid top (.ok v)⟩⟩

theorem lists {x : Ctx} {σ m} (top : σ.top ≠ .fresh) (f : FrameAt x σ m) (ans : Answer (List (Vec x.a.n)))
    (reach : ∀ ys, ans = .ok ys → Except.ok ys ∈ (build x.a.S x.d σ.level σ.c).value.support)
    (word : ∀ ys, ans = .ok ys → WordBound x.a (listWords ys)) (back : Back x (answerWords listWords ans) m) :
    ∃ u j, Steps x.w leafReceive m u j ∧ j ≤ recvBound x ∧ Fuel.Lower (FrameAt x) σ u := by
  cases ans with
  | error e =>
    obtain ⟨u,j,path,paid,_,_,off⟩ := stop_receive e f.1.toFrame back (.ifPos 142 Controller.finishNested publishPacket)
    exact ⟨u,j,path,by unfold recvBound Fuel.limitWords; omega,Or.inl off⟩
  | ok ys =>
    have sup := reach ys rfl
    have width := word ys rfl
    have len := answer_list_length (.ok ys) (fun zs he => (Except.ok.inj he) ▸ build_length _ _ _ _ _ sup)
    have fit : 4*unit x+16*(answerWords listWords (.ok ys)).length ≤ recvBound x := by
      unfold recvBound Fuel.limitWords; omega
    by_cases root : σ.ctx = []
    · have all : WordBound x.a (0::listWords ys) := by
        intro z hz; rcases List.mem_cons.mp hz with rfl|inside
        · exact Nat.zero_le _
        · exact width z inside
      obtain ⟨u,j,run,le,_,_,off⟩ := root_receive ys root f.1.toFrame back all
      exact ⟨u,j,run,le.trans fit,Or.inl off⟩
    · obtain ⟨u,j,run,le,_,land⟩ := nested_receive_words σ ys root f.1.toFrame sup back width f.2.right
      have good := deliver_good x σ f.1.valid ys sup
      have less := after_list_lt x σ top (.ok ys)
      change Landed x (ActiveFrame x) (deliver x.basis σ.level ys σ.ctx) u at land
      change weight (deliver x.basis σ.level ys σ.ctx) < _ at less
      refine ⟨u,j,run,le.trans fit,?_⟩
      cases e : deliver x.basis σ.level ys σ.ctx with
      | done _ => rw [e] at land; exact Or.inl land.2
      | next τ =>
        rw [e] at land good less
        exact Or.inr ⟨τ,⟨⟨land.1,f.2.deliver ys width τ e⟩,good,land.2⟩,less⟩

end LinftySVP.Layered.Main.Impl.Build.Raw
