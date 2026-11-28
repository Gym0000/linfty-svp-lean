import LinftySVP.Layered.Impl.Build.Delivery
import LinftySVP.Layered.Impl.Build.ReturnFuel
import LinftySVP.Layered.Impl.Build.Denominators

/-! Operational word and packet premises for a build whose selector may lack
a reduction specification. Only reached children need supply these facts. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Raw
open Algorithm Structured Model Kit Compose
open private Candidate.word_vec_rat Candidate.small_ratio from LinftySVP.Layered.Impl.Candidate
open private prefix_width level_width from LinftySVP.Layered.Impl.Build.Logic

structure Saved (x : Ctx) (f : Susp x.a.n) : Prop where
  input : WordBound x.a (wordsV f.c)
  right : WordBound x.a (wordsV (reduceCoset x.basis (f.a-f.c)))
  list : ∀ xs, f.left = some xs → WordBound x.a (listWords xs)

structure Words (x : Ctx) (σ : Node x.a.n) : Prop where
  input : WordBound x.a (wordsV σ.c)
  lists : ∀ xs ys, σ.top = .merge xs ys → WordBound x.a (listWords xs) ∧ WordBound x.a (listWords ys)
  stack : ∀ f ∈ σ.ctx, Saved x f

def FrameAt (x : Ctx) (σ : Node x.a.n) (m : Memory) := ActiveFrame x σ m ∧ Words x σ

private theorem entry_lists {n k} (xs ys : List (Vec n)) : entryTop n k ≠ .merge xs ys := by
  unfold entryTop; split <;> intro h <;> cases h

theorem root_words (x : Ctx) : Words x (root x) :=
  ⟨fun v hv => x.call.2.2 v (List.mem_append_right _ hv),
    fun xs ys eqn => (entry_lists xs ys eqn).elim,by simp [root]⟩

theorem Words.site {x : Ctx} {σ} (h : Words x σ) : WordBound x.a (siteWords x σ) := by
  cases top : σ.top with
  | leaf =>
    simp only [siteWords,top]; intro z hz
    exact (List.mem_append.mp hz).elim (prefix_width x z) (h.input z)
  | fresh =>
    simp only [siteWords,top]; intro z hz
    change z ∈ [1]++wordsB x.a.B++gridWords x.d at hz
    rw [List.append_assoc] at hz
    rcases List.mem_append.mp hz with first|rest
    · obtain rfl := List.mem_singleton.mp first; change 1 ≤ payloadBits _; unfold payloadBits; omega
    · exact prefix_width x z rest
  | merge xs ys =>
    obtain ⟨l,r⟩ := h.lists xs ys top
    intro z hz
    simp only [siteWords,top,mergeReq,Request.payload,List.mem_append,List.mem_singleton] at hz
    rcases hz with ((hz|rfl)|hz)|hz
    · exact prefix_width x z (List.mem_append.mpr hz)
    · exact level_width _ (Nat.sub_le ..)
    · exact l z hz
    · exact r z hz

theorem Words.push {x : Ctx} {σ} (h : Words x σ) {v}
    (left : WordBound x.a (wordsV v)) (right : WordBound x.a (wordsV (reduceCoset x.basis (v-σ.c)))) :
    Words x ⟨σ.level-1,v,entryTop _ (σ.level-1),⟨σ.c,v,none⟩::σ.ctx⟩ := by
  refine ⟨left,fun xs ys eqn => (entry_lists xs ys eqn).elim,?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl|old
  · exact ⟨h.input,right,by simp⟩
  · exact h.stack f old

theorem Words.deliver {x : Ctx} {σ} (h : Words x σ) (ys : List (Vec x.a.n))
    (width : WordBound x.a (listWords ys)) :
    ∀ τ, deliver x.basis σ.level ys σ.ctx = .next τ → Words x τ := by
  obtain ⟨k,c,t,fs⟩ := σ
  cases fs with
  | nil => intro τ e; cases e
  | cons f fs =>
    have p := h.stack f List.mem_cons_self
    have tail := fun g hg => h.stack g (List.mem_cons_of_mem _ hg)
    obtain ⟨c₀,v,left⟩ := f
    cases left with
    | none =>
      intro τ he; cases he
      refine ⟨p.right,fun xs ys eqn => (entry_lists xs ys eqn).elim,?_⟩
      intro g hg; rcases List.mem_cons.mp hg with rfl|old
      · exact ⟨p.input,p.right,fun xs hx => (Option.some.inj hx) ▸ width⟩
      · exact tail g old
    | some xs =>
      intro τ he; cases he
      exact ⟨p.input,fun as bs eqn => by cases eqn; exact ⟨p.list xs rfl,width⟩,tail⟩

theorem Words.right {x : Ctx} {σ} (w : Words x σ) : RightWord x σ :=
  fun f fs eqn => (w.stack f (eqn ▸ List.mem_cons_self)).right

theorem raw_matrix (x : Ctx) (i j : Fin x.a.n) : RightCore.smallPair (x.basis i j) (payloadBits x.a) := by
  have coord : ∀ z ∈ wordsQ (x.basis i j), z ∈ x.payload := by
    intro z hz
    have v : z ∈ wordsV (x.basis i) := List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩
    have a : z ∈ wordsB x.basis := List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,v⟩)
    have g : z ∈ gammaWords x.d.gamma := List.mem_cons_of_mem _ (List.mem_append_right _ a)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ g))))
  apply Candidate.small_ratio
  · exact x.call.2.2 _ (coord _ (by simp [wordsQ]))
  · exact x.call.2.2 _ (coord _ (by simp [wordsQ]))

theorem raw_vec {x : Ctx} {v : Vec x.a.n} (h : WordBound x.a (wordsV v)) (j : Fin x.a.n) :
    RightCore.smallPair (v j) (payloadBits x.a) := Candidate.word_vec_rat v h j

def OffsetReturn (x : Ctx) (σ : Node x.a.n) (y : Answer (Vec x.a.n)) : Prop :=
  y ∈ (shift x.a.S x.d).value.support ∧ ∀ v, y = .ok v →
    WordBound x.a (wordsV v) ∧ WordBound x.a (wordsV (reduceCoset x.basis (v-σ.c)))

def ListsReturn (x : Ctx) (model : Comp (Answer (List (Vec x.a.n)))) (y : Answer (List (Vec x.a.n))) : Prop :=
  y ∈ model.value.support ∧ ∀ ys, y = .ok ys → WordBound x.a (listWords ys)

/-- Only the real three enter/child/leave calls occur here. The offset's
word closure ensures that both next input packets can be staged. -/
structure ChildRuns (s : Image) (x : Ctx) where
  bound : ℕ
  offset : ∀ σ : Node x.a.n, σ.Good x → Words x σ → σ.top = .fresh →
    Fuel.WireRun s x .offset (shiftReq x).payload (answerWords wordsV) (OffsetReturn x σ) bound
  leaf : ∀ σ : Node x.a.n, σ.Good x → Words x σ → σ.top = .leaf →
    Fuel.WireRun s x .leaf (leafReq x σ).payload (answerWords listWords)
      (ListsReturn x (leaf x.a.S x.d σ.c)) bound
  merge : ∀ (σ : Node x.a.n) xs ys, σ.Good x → Words x σ → σ.top = .merge xs ys →
    Fuel.WireRun s x .merge (mergeReq x σ xs ys).payload (answerWords listWords)
      (ListsReturn x (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys)) bound

end LinftySVP.Layered.Main.Impl.Build.Raw
