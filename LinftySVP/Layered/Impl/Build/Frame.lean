import LinftySVP.Layered.Impl.Build.Action
import LinftySVP.Layered.Impl.Build.Return
import LinftySVP.Layered.Impl.Build.Size

/-! The parent footprint describes the current request and each suspended DFS activation. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical

def siteWords (x : Ctx) (σ : Node x.a.n) : List ℤ :=
  match σ.top with
  | .leaf => (leafReq x σ).payload
  | .fresh => (shiftReq x).payload
  | .merge xs ys => (mergeReq x σ xs ys).payload

def siteSource (x : Ctx) (σ : Node x.a.n) :=
  match σ.top with | .fresh => x.marker σ.ctx.length | _ => x.wire σ.ctx.length

structure SavedWords (x : Ctx) (p : ℕ) (xs : List ℤ) (m : Memory) : Prop where
  low : x.w.ptr ≤ p
  before : p+xs.length ≤ x.child.ptr-1
  data : Stored m p xs

theorem SavedWords.keep {x : Ctx} {p xs m u} (h : SavedWords x p xs m)
    (eqn : ∀ i, x.w.ptr ≤ i → i < x.child.ptr → u i = m i) : SavedWords x p xs u :=
  ⟨h.low,h.before,h.data.keep (fun i lo hi => eqn i (h.low.trans lo) (by have := h.before; omega))⟩

/-- Both offsets are explicit in the suspended page, together with its completed left packet. -/
structure Ancestor (x : Ctx) (i k : ℕ) (f : Susp x.a.n) (m : Memory) : Prop where
  level : m (x.slot i+12) = k
  phase : m (x.slot i+13) = (if f.left.isSome then 1 else 0)
  input : SavedWords x (x.current i) (wordsV f.c) m
  common : SavedWords x (x.wire i) x.common m
  sampled : SavedWords x (x.leftOffset i) (wordsV f.a) m
  right : SavedWords x (x.rightOffset i) (wordsV (reduceCoset x.basis (f.a-f.c))) m
  left : ∀ xs, f.left = some xs → SavedWords x (x.lists i) (listWords xs) m

structure Frame (x : Ctx) (σ : Node x.a.n) (m : Memory) : Prop where
  valid : σ.Good x
  status : AtTop x σ m
  call : WirePage x σ.ctx.length (siteSource x σ) (siteWords x σ) m
  request : SavedWords x (siteSource x σ) (siteWords x σ) m
  stride : m (x.base+1) = x.stride
  prefixLength : m (x.base+3) = x.common.length
  depth : m (x.base+4) = treeDepth x.a.n
  dim : m (x.base+5) = x.a.n
  level : m (x.slot σ.ctx.length+12) = σ.level
  input : SavedWords x (x.current σ.ctx.length) (wordsV σ.c) m
  ancestors : ∀ j (hj : j < σ.ctx.length),
    Ancestor x (σ.ctx.length-1-j) (σ.level+1+j) σ.ctx[j] m

theorem Frame.keep {x : Ctx} {σ : Node x.a.n} {m u : Memory} (h : Frame x σ m)
    (eqn : ∀ i, x.w.ptr ≤ i → i < x.child.ptr → u i = m i)
    (reg0 : u 0 = m 0) (reg1 : u 1 = m 1) (reg2 : u 2 = m 2) : Frame x σ u := by
  have dep := h.valid.depth
  have low := x.base_low
  have fp := x.slot_low σ.ctx.length
  have upper := x.scalar_room (i := σ.ctx.length) (by omega)
  have b := x.scalar_room (i := 0) (Nat.zero_le _)
  rw [x.slot_zero] at b
  have scalar {i : ℕ} (a : x.w.ptr ≤ i) (b : i < x.child.ptr) := eqn i a b
  have fixed (j) (hj : j ≤ 5) := scalar (i := x.base+j) (by omega) (by omega)
  have atTop (j) (hj : j ≤ 32) := scalar (i := x.slot σ.ctx.length+j) (by omega) (by omega)
  have header := (scalar (i := x.w.ptr) le_rfl (by omega)).trans h.call.head
  have aa := by simpa using fixed 0 (by decide)
  have data := h.call.payload.keep (by
    intro i lo hi; apply eqn _ (by omega)
    have endP : x.w.ptr+1+x.payload.length = x.base := by unfold Ctx.base; omega
    omega)
  refine ⟨h.valid,⟨reg0.trans h.status.baseReg,header,aa.trans h.status.pointer,
    (atTop 8 (by decide)).trans h.status.leaf,(atTop 9 (by decide)).trans h.status.shift⟩,
    ⟨reg0.trans h.call.base,reg1.trans h.call.brkReg,reg2.trans h.call.top,header,data,
    aa.trans h.call.active,(fixed 2 (by decide)).trans h.call.child,(atTop 10 (by decide)).trans h.call.source,
    (atTop 11 (by decide)).trans h.call.length,(scalar (i := x.child.ptr-1) (by omega) (by omega)).trans h.call.link,
    (h.request.keep eqn).data⟩,h.request.keep eqn,(fixed 1 (by decide)).trans h.stride,
    (fixed 3 (by decide)).trans h.prefixLength,(fixed 4 (by decide)).trans h.depth,
    (fixed 5 (by decide)).trans h.dim,(atTop 12 (by decide)).trans h.level,h.input.keep eqn,?_⟩
  intro j hj
  let i := σ.ctx.length-1-j
  have saved := h.ancestors j hj
  have lo := x.slot_low i
  have cap := x.scalar_room (i := i) (by dsimp [i]; omega)
  exact ⟨(eqn (x.slot i+12) (by omega) (by omega)).trans saved.level,
    (eqn (x.slot i+13) (by omega) (by omega)).trans saved.phase,
    saved.input.keep eqn,saved.common.keep eqn,saved.sampled.keep eqn,saved.right.keep eqn,fun xs hx => (saved.left xs hx).keep eqn⟩

private theorem unit_size (x : Ctx) : 1000*(x.a.n+1)^2 ≤ unit x := by
  let X := x.a.n+x.a.S+1
  have pos : 1 ≤ X := by dsimp [X]; omega
  have n : x.a.n+1 ≤ X := by dsimp [X]; omega
  have big : (x.a.n+1)^2 ≤ X^128 := (Nat.pow_le_pow_left n 2).trans (Nat.pow_le_pow_right pos (by decide))
  apply Nat.le_div_iff_mul_le (by decide : 0 < 64) |>.2
  change 1000*(x.a.n+1)^2*64 ≤ 10^60*X^128
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul (by decide) big

private theorem common_fee (x : Ctx) : 8*(x.common.length+2*x.a.n+1)+25 ≤ unit x := by
  apply le_trans _ (unit_size x)
  rw [Ctx.common_length]; nlinarith

theorem action_frame {x : Ctx} {σ : Node x.a.n} {m : Memory} (h : Frame x σ m) :
    ∃ u k, Steps x.w treeAction m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧ Frame x σ u ∧
      u 5 = (if σ.top = .leaf then 1 else 0) ∧ u 6 = (if σ.top = .fresh then 1 else 0) := by
  obtain ⟨path,same,l,r⟩ := action_path h.valid h.status
  have above := x.w.above
  have keep := h.keep (fun i lo _ => same i (by simp [actionWrites]; omega))
    (same 0 (by decide)) (same 1 (by decide)) (same 2 (by decide))
  have paid := common_fee x
  refine ⟨_,10,path,by omega,same.mono ?_,keep,?_,?_⟩
  · intro i hi; simp only [actionWrites,Finset.mem_insert,Finset.mem_singleton] at hi
    apply Finset.mem_union_left; simp; omega
  all_goals cases ht : σ.top <;> simp_all [leafFlag,shiftFlag]

theorem prepare_frame {x : Ctx} {σ : Node x.a.n} {m : Memory} (h : Frame x σ m)
    (wd : WordBound x.a (siteWords x σ)) (room : x.child.ptr+(siteWords x σ).length+1 ≤ x.w.hi) :
    ∃ u, Steps x.w preparePacket m u (8*(siteWords x σ).length+25) ∧ SameOutside (footprint x.w) m u ∧
      Frame x σ u ∧ StagedAt x.w x.child x.payload (siteWords x σ) u := by
  have depth := h.valid.depth
  obtain ⟨u,path,owned,before,stage⟩ := prepare_path h.call (by omega) h.request.low h.request.before room wd
  exact ⟨u,path,owned,h.keep before (stage.base.trans h.call.base.symm)
    (stage.brkReg.trans h.call.brkReg.symm) (stage.top.trans h.call.top.symm),stage⟩

private theorem qroom {x : Ctx} {i : Id} (q : Request x.a i) (hq : q.listsFit) :
    x.child.ptr+q.payload.length+1 ≤ x.w.hi := by
  have space := x.child_room
  have bound : q.payload.length+1 ≤ x.stride := q.room hq
  omega

theorem prepare_leaf {x : Ctx} {σ : Node x.a.n} {m : Memory} (h : Frame x σ m)
    (top : σ.top = .leaf) (nw : NodeWordsBound x.r) :
    ∃ u k, Steps x.w leafPrepare m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧
      Frame x σ u ∧ StagedAt x.w x.child x.payload (leafReq x σ).payload u := by
  have run := prepare_frame h
  simp only [siteWords,top] at run
  obtain ⟨u,path,ext,fr,st⟩ := run (leaf_available x σ h.valid top nw).2 (qroom _ trivial)
  refine ⟨u,_,path,?_,ext,fr,st⟩
  have lv (v : Vec x.a.n) : (wordsV v).length = 2*x.a.n := by
    simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
  change 8*(x.common++wordsV σ.c).length+25 ≤ _
  simp only [List.length_append,lv]; have := common_fee x; omega

theorem prepare_offset {x : Ctx} {σ : Node x.a.n} {m : Memory} (h : Frame x σ m)
    (top : σ.top = .fresh) :
    ∃ u k, Steps x.w offsetPrepare m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧
      Frame x σ u ∧ StagedAt x.w x.child x.payload (shiftReq x).payload u := by
  have run := prepare_frame h
  simp only [siteWords,top] at run
  obtain ⟨u,path,ext,fr,st⟩ := run (shift_available x σ h.valid).2 (qroom _ trivial)
  refine ⟨u,_,path,?_,ext,fr,st⟩
  change 8*([1] ++ wordsB x.a.B ++ gridWords x.d).length+25 ≤ _
  rw [List.append_assoc]
  change 8*(1::x.common).length+25 ≤ _
  simp only [List.length_cons]; have := common_fee x; omega

theorem prepare_merge {x : Ctx} {σ : Node x.a.n} {m : Memory} (h : Frame x σ m) (xs ys : List (Vec x.a.n))
    (top : σ.top = .merge xs ys) (lw : ListWordsBound x.r) :
    ∃ u k, Steps x.w mergePrepare m u k ∧ k ≤ unit x+16*((listWords xs).length+(listWords ys).length) ∧
      SameOutside (footprint x.w) m u ∧ Frame x σ u ∧ StagedAt x.w x.child x.payload (mergeReq x σ xs ys).payload u := by
  have run := prepare_frame h
  simp only [siteWords,top] at run
  have avail := merge_available x σ h.valid xs ys top lw
  obtain ⟨u,path,ext,fr,st⟩ := run avail.2 (qroom _ ((mergeReq x σ xs ys).listsFit_of_domain _ avail.1))
  refine ⟨u,_,path,?_,ext,fr,st⟩
  change 8*((x.common++[_])++listWords xs++listWords ys).length+25 ≤ _
  simp only [List.length_append,List.length_singleton]; have := common_fee x; omega

end LinftySVP.Layered.Main.Impl.Build
