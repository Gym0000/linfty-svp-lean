import LinftySVP.Layered.Impl.Build.Logic
import LinftySVP.Layered.Impl.Build.Call

/-! The contract between the DFS proof and the fixed instruction texts. Each
field is a deterministic path of one owned text between two call boundaries.
The frame predicate is chosen by the implementation and may only depend on
registers 0, 1, 2 and the caller words below the child window. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical

structure Code where
  start : Text
  action : Text
  prepLeaf : Text
  prepOffset : Text
  prepMerge : Text
  recvLeaf : Text
  recvOffset : Text
  recvMerge : Text

structure Code.Installed (s : Image) (code : Code) : Prop where
  start : s.part .treeStart = code.start
  action : s.part .treeAction = code.action
  next : s.part .treeNext = .skip
  finish : s.part .treeEnd = .skip
  prepLeaf : s.prepare .leaf = code.prepLeaf
  prepOffset : s.prepare .offset = code.prepOffset
  prepMerge : s.prepare .merge = code.prepMerge
  recvLeaf : s.receive .leaf = code.recvLeaf
  recvOffset : s.receive .offset = code.recvOffset
  recvMerge : s.receive .merge = code.recvMerge

/-- Budget unit of one deterministic segment. -/
def unit (x : Ctx) : ℕ := overhead x.a.n x.a.S / 64

/-- The returned child packet, read at the caller's frame. -/
structure Back (x : Ctx) (y : List ℤ) (m : Memory) : Prop where
  base : m 0 = x.w.ptr
  brkReg : m 1 = 257
  top : m 2 = x.w.hi
  brk : m 257 = (x.child.ptr+y.length+1 : ℕ)
  room : x.child.ptr+y.length+1 ≤ x.child.hi
  head : m x.child.ptr = y.length
  word : ∀ i (hi : i < y.length), m (x.child.ptr+1+i) = y[i]

/-- Memory at the end of one iteration. Register 4 is the loop guard. -/
def Landed (x : Ctx) (Frame : Node x.a.n → Memory → Prop) (o : Outcome x.a.n) (u : Memory) : Prop :=
  match o with
  | .next σ => Frame σ u ∧ u 4 = 1
  | .done out => PacketData x.w out u ∧ u 4 = 0

structure Spec (code : Code) (x : Ctx) where
  Frame : Node x.a.n → Memory → Prop
  stable : ∀ σ m u, Frame σ m → (∀ i, x.w.ptr ≤ i → i < x.child.ptr → u i = m i) →
    u 0 = m 0 → u 1 = m 1 → u 2 = m 2 → Frame σ u
  start : ∀ m, PacketData x.w x.payload m → ∃ u k, Steps x.w code.start m u k ∧ k ≤ 8*unit x ∧
    SameOutside (footprint x.w) m u ∧ Frame (root x) u ∧ u 4 = 1
  action : ∀ σ m, σ.Good x → Frame σ m → ∃ u k, Steps x.w code.action m u k ∧ k ≤ unit x ∧
    SameOutside (footprint x.w) m u ∧ Frame σ u ∧
    u 5 = (if σ.top = .leaf then 1 else 0) ∧ u 6 = (if σ.top = .fresh then 1 else 0)
  prepLeaf : ∀ σ m, σ.Good x → σ.top = .leaf → Frame σ m →
    ∃ u k, Steps x.w code.prepLeaf m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧
      Frame σ u ∧ StagedAt x.w x.child x.payload (leafReq x σ).payload u
  prepOffset : ∀ σ m, σ.Good x → σ.top = .fresh → Frame σ m →
    ∃ u k, Steps x.w code.prepOffset m u k ∧ k ≤ unit x ∧ SameOutside (footprint x.w) m u ∧
      Frame σ u ∧ StagedAt x.w x.child x.payload (shiftReq x).payload u
  prepMerge : ∀ σ m xs ys, σ.Good x → σ.top = .merge xs ys → Frame σ m →
    ∃ u k, Steps x.w code.prepMerge m u k ∧
      k ≤ unit x+16*((listWords xs).length+(listWords ys).length) ∧
      SameOutside (footprint x.w) m u ∧ Frame σ u ∧
      StagedAt x.w x.child x.payload (mergeReq x σ xs ys).payload u
  recvLeaf : ∀ σ m res, σ.Good x → σ.top = .leaf →
    res ∈ (leaf x.a.S x.d σ.c).value.support → Frame σ m → Back x (answerWords listWords res) m →
    ∃ u k, Steps x.w code.recvLeaf m u k ∧ k ≤ 4*unit x+16*(answerWords listWords res).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x Frame (afterList x σ res) u
  recvOffset : ∀ σ m res, σ.Good x → σ.top = .fresh →
    res ∈ (shift x.a.S x.d).value.support → Frame σ m → Back x (answerWords wordsV res) m →
    ∃ u k, Steps x.w code.recvOffset m u k ∧ k ≤ 4*unit x+16*(answerWords wordsV res).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x Frame (afterOffset x σ res) u
  recvMerge : ∀ σ m xs ys res, σ.Good x → σ.top = .merge xs ys →
    res ∈ (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys).value.support → Frame σ m →
    Back x (answerWords listWords res) m →
    ∃ u k, Steps x.w code.recvMerge m u k ∧ k ≤ 4*unit x+16*(answerWords listWords res).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x Frame (afterList x σ res) u

/-- The fixed texts realize the frame discipline on every available activation
of a specified reduction. -/
def Correct (code : Code) : Prop := ∀ x : Ctx, ReductionSpec x.r → GridGeometry x.r →
  NodeWordsBound x.r → ListWordsBound x.r → Nonempty (Spec code x)

/-- The loop body of the frozen DFS text. -/
def body (s : Image) : Text := .seq (s.part .treeAction) (.seq (.ifPos 5 (s.invoke .leaf s.leafText)
  (.ifPos 6 (s.invoke .offset (s.part .grid)) (s.invoke .merge s.mergeText))) (s.part .treeNext))

theorem buildText_eq (s : Image) :
    s.buildText = .seq (s.part .treeStart) (.seq (.whilePos 4 (body s)) (s.part .treeEnd)) := rfl

/-- Instructions of one iteration around its child call. -/
def iterCost (x : Ctx) (load : ℕ) : ℕ := 6*unit x+16*load+40

end LinftySVP.Layered.Main.Impl.Build
