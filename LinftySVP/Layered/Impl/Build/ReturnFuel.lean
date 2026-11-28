import LinftySVP.Layered.Impl.Build.CallCeiling
import LinftySVP.Layered.Impl.Basic.Fuel
import LinftySVP.Layered.Impl.Basic.Row

/-! Uniform stopping of a selected, installed wire call. The only bound
shared by different calls here is the one supplied for this build request. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Fuel
open Algorithm Structured Model Constructors Resources ResourceRulesReturning LinkedBounds Kit Compose

theorem widen {t : Stmt} {s : State} {K B : ℕ} {P Q : Memory → Prop}
    (h : Bounded Main.ctl t s K P) (le : K ≤ B) (post : ∀ u, P u → Q u) : Bounded Main.ctl t s B Q := by
  obtain ⟨law,st,ret⟩ := h
  exact ⟨law,st.mono le,fun z hz => post _ (ret z hz)⟩

theorem no {a b : Stmt} {r B : ℕ} {s : State} {P : Memory → Prop}
    (live : s.halted = false) (neg : ¬0 < s.mem r)
    (arm : Bounded Main.ctl b (testState r (s.pc+b.size+3) s) B P)
    (stable : ∀ m, P m → P (m.update Main.ctl 1)) : Bounded Main.ctl (.ifPos r a b) s (3+B) P := by
  obtain ⟨law,st,ret⟩ := arm
  obtain ⟨next,bounded⟩ := Basic.Within.ifFalse (a := a) live neg ⟨law,st⟩
  have same := StopsAt.unique (show StopsAt Main.ctl _ s next from ⟨_,bounded⟩) (StopsAt.ifFalse live neg ⟨_,st⟩)
  refine ⟨next,bounded,?_⟩
  intro z hz
  rw [same] at hz
  obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact stable p.2.mem (ret p hp)

/-- The precondition records the real staging addresses. Every member of the
actual stopping law restores the parent interval and carries a typed wire result. -/
def WireRun (s : Image) (x : Ctx) (site : Site) (ws : List ℤ) {α : Type}
    (enc : α → List ℤ) (allowed : α → Prop) (B : ℕ) : Prop :=
  ∀ t : State, t.halted = false → StagedAt x.w x.child x.payload ws t.mem →
    Bounded Main.ctl (lowered (s.call site (s.text site.child))) t B
      (fun u => ∃ y, allowed y ∧ ReturnedAt x.w x.child (enc y) t.mem u)

structure Calls (s : Image) (x : Ctx) where
  bound : ℕ
  offset : WireRun s x .offset (shiftReq x).payload (answerWords wordsV)
    (fun y => y ∈ (shift x.a.S x.d).value.support) bound
  leaf : ∀ σ : Node x.a.n, σ.Good x → σ.top = .leaf →
    WireRun s x .leaf (leafReq x σ).payload (answerWords listWords)
      (fun y => y ∈ (leaf x.a.S x.d σ.c).value.support) bound
  merge : ∀ (σ : Node x.a.n) xs ys, σ.Good x → σ.top = .merge xs ys →
    WireRun s x .merge (mergeReq x σ xs ys).payload (answerWords listWords)
      (fun y => y ∈ (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys).value.support) bound

def limitWords (x : Ctx) := 2+2*x.a.n*Lcap x.a.n

def Ready {x : Ctx} (F : Node x.a.n → Memory → Prop) (σ : Node x.a.n) (m : Memory) :=
  F σ m ∧ σ.Good x ∧ m 4 = 1
def Lower {x : Ctx} (F : Node x.a.n → Memory → Prop) (σ : Node x.a.n) (m : Memory) :=
  m 4 = 0 ∨ ∃ τ, Ready (x := x) F τ m ∧ rank τ < rank σ

end LinftySVP.Layered.Main.Impl.Build.Fuel
