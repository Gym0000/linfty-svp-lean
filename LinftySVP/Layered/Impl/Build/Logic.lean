import LinftySVP.Layered.Main.Obligations

/-! The explicit-stack DFS as a transition system on logical frames. The
suspended frames record the shared offset and the completed left list, so the
right child and the merge use exactly the values of the recursive model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model
open scoped Classical

/-- One activation of the DFS text on an available request. -/
structure Ctx where
  r : Reduction
  a : Input
  w : Window
  d : GridData a.n
  k : Fin (treeDepth a.n+1)
  c : Vec a.n
  call : callable r (.build d k c : Request a .build) w
  fits : sized w a (Request.levels (.build d k c : Request a .build))
    (Request.payload (.build d k c : Request a .build))

namespace Ctx
variable (x : Ctx)
abbrev req : Request x.a .build := .build x.d x.k x.c
abbrev payload : List ℤ := x.req.payload
abbrev child : Window := childWindow x.req x.w (Site.spill x.req)
abbrev basis : RationalBasis x.a.n := x.d.gamma.basis
end Ctx

/-- What the deepest live frame does next. -/
inductive Top (n : ℕ)
  | leaf
  | fresh
  | merge (xs ys : List (Vec n))

/-- A suspended ancestor: its own offset, the shared child offset, and the
left list once the left subtree has returned. -/
structure Susp (n : ℕ) where
  c : Vec n
  a : Vec n
  left : Option (List (Vec n))

structure Node (n : ℕ) where
  level : ℕ
  c : Vec n
  top : Top n
  ctx : List (Susp n)

inductive Outcome (n : ℕ)
  | next (σ : Node n)
  | done (out : List ℤ)

def entryTop (n level : ℕ) : Top n := if level = 0 then .leaf else .fresh

/-- Offset of the child currently running below a suspended frame. -/
def Susp.offset {n : ℕ} (A : RationalBasis n) (f : Susp n) : Vec n :=
  match f.left with
  | none => f.a
  | some _ => reduceCoset A (f.a - f.c)

def root (x : Ctx) : Node x.a.n := ⟨x.k.val,x.c,entryTop _ x.k.val,[]⟩

/-- A completed node at `level` hands its list to the suspended parent. -/
def deliver {n : ℕ} (A : RationalBasis n) (level : ℕ) (L : List (Vec n)) :
    List (Susp n) → Outcome n
  | [] => .done (answerWords listWords (.ok L))
  | ⟨c,a,none⟩ :: rest =>
      .next ⟨level,reduceCoset A (a-c),entryTop n level,⟨c,a,some L⟩ :: rest⟩
  | ⟨c,_,some xs⟩ :: rest => .next ⟨level+1,c,.merge xs L,rest⟩

def afterList (x : Ctx) (σ : Node x.a.n) : Answer (List (Vec x.a.n)) → Outcome x.a.n
  | .error e => .done (answerWords (listWords (n := x.a.n)) (.error e))
  | .ok L => deliver x.basis σ.level L σ.ctx

def afterOffset (x : Ctx) (σ : Node x.a.n) : Answer (Vec x.a.n) → Outcome x.a.n
  | .error e => .done (answerWords (wordsV (n := x.a.n)) (.error e))
  | .ok v => .next ⟨σ.level-1,v,entryTop _ (σ.level-1),⟨σ.c,v,none⟩ :: σ.ctx⟩

def leafReq (x : Ctx) (σ : Node x.a.n) : Request x.a .leaf := .leaf x.d σ.c
def shiftReq (x : Ctx) : Request x.a .grid := .shift x.d
def mergeReq (x : Ctx) (σ : Node x.a.n) (xs ys : List (Vec x.a.n)) : Request x.a .merge :=
  .merge x.d (treeDepth x.a.n-σ.level) xs ys

def Susp.Good (x : Ctx) (level : ℕ) (f : Susp x.a.n) : Prop :=
  ∃ j, level = j+1 ∧ NodeAt x.r x.a x.d (j+1) f.c ∧
    Except.ok f.a ∈ (shift x.a.S x.d).value.support ∧
    ∀ xs, f.left = some xs → Except.ok xs ∈ (build x.a.S x.d j f.a).value.support

/-- Each suspended frame is the parent of the frame below it. -/
def Chain (x : Ctx) : Vec x.a.n → List (Susp x.a.n) → Prop
  | _, [] => True
  | c, f :: rest => f.offset x.basis = c ∧ Chain x f.c rest

structure Node.Good (x : Ctx) (σ : Node x.a.n) : Prop where
  depth : σ.level+σ.ctx.length = x.k.val
  node : NodeAt x.r x.a x.d σ.level σ.c
  top : match σ.top with
    | .leaf => σ.level = 0
    | .fresh => 0 < σ.level
    | .merge xs ys => ∃ j v, σ.level = j+1 ∧
        Except.ok v ∈ (shift x.a.S x.d).value.support ∧
        Except.ok xs ∈ (build x.a.S x.d j v).value.support ∧
        Except.ok ys ∈ (build x.a.S x.d j (reduceCoset x.basis (v-σ.c))).value.support
  chain : Chain x σ.c σ.ctx
  frames : ∀ i (hi : i < σ.ctx.length), (σ.ctx[i]).Good x (σ.level+1+i)

private theorem vec_length {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

private theorem vector_injective {n : ℕ} : Function.Injective (@wordsV n) := by
  have inj : Function.Injective (List.flatMap wordsQ) := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp_all [wordsQ]
    | cons q xs ih =>
      intro ys h
      cases ys with
      | nil => simp [wordsQ] at h
      | cons t ys =>
        change q.num :: (q.den : ℤ) :: _ = t.num :: (t.den : ℤ) :: _ at h
        simp only [List.cons.injEq,Int.natCast_inj] at h
        exact congrArg₂ List.cons (Rat.ext h.1 h.2.1) (ih h.2.2)
  intro v u eq
  apply List.ofFn_injective
  apply inj
  simpa [wordsV,List.flatMap_def,List.map_ofFn,Function.comp_def] using eq

private theorem list_injective {n : ℕ} : Function.Injective (@listWords n) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [listWords] <;> omega
  | cons v xs ih =>
    intro ys h
    cases ys with
    | nil => simp [listWords] at h; omega
    | cons u ys =>
      simp only [listWords,List.length_cons,Int.natCast_inj,List.cons.injEq,
        List.flatMap_cons] at h
      have len : (wordsV v).length = (wordsV u).length := (vec_length _).trans (vec_length _).symm
      have eqv := vector_injective (List.append_inj_left h.2 len)
      subst u
      exact congrArg (List.cons v) (ih (by simp_all [listWords]))

private theorem answer_injective {α : Type} {enc : α → List ℤ} (h : Function.Injective enc) :
    Function.Injective (answerWords enc) := by
  intro x y e
  cases x with
  | ok v =>
    cases y with
    | ok u => exact congrArg Except.ok (h (List.cons.inj e).2)
    | error s => have := (List.cons.inj e).1; change (0 : ℤ) = -((s.ctorIdx+1 : ℕ) : ℤ) at this; omega
  | error s =>
    cases y with
    | ok u => have := (List.cons.inj e).1; change -((s.ctorIdx+1 : ℕ) : ℤ) = 0 at this; omega
    | error t =>
      have tags := (List.cons.inj e).1
      change -((s.ctorIdx+1 : ℕ) : ℤ) = -((t.ctorIdx+1 : ℕ) : ℤ) at tags
      cases s <;> cases t <;> first | rfl | contradiction

theorem answer_list_injective {n : ℕ} :
    Function.Injective (answerWords (listWords (n := n))) := by
  exact answer_injective list_injective

theorem answer_vec_injective {n : ℕ} :
    Function.Injective (answerWords (wordsV (n := n))) := by
  exact answer_injective vector_injective

theorem root_good (x : Ctx) : (root x).Good x := by
  refine ⟨rfl,x.call.2.1,?_,trivial,?_⟩
  · simp only [root]
    cases h : x.k.val <;> simp [entryTop]
  · intro i hi; simp [root] at hi

private theorem prefix_width (x : Ctx) : WordBound x.a (wordsB x.a.B ++ gridWords x.d) := by
  intro z hz
  exact x.call.2.2 z (List.mem_append_left _ (List.mem_append_left _ hz))

private theorem level_width (a : Input) {j : ℕ} (hj : j ≤ treeDepth a.n) : bits (j : ℤ) ≤ payloadBits a :=
  (cast_bits_le hj).trans (seeded_bits a (z := (treeDepth a.n : ℤ)) (by
    simp [seeded,ctx,configWords,parameters]))

theorem leaf_available (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .leaf)
    (nw : NodeWordsBound x.r) : (leafReq x σ).domain x.r ∧ (leafReq x σ).widthOK := by
  have h := good.top
  rw [top] at h
  have node : NodeAt x.r x.a x.d 0 σ.c := h ▸ good.node
  refine ⟨node,?_⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (prefix_width x z) (nw _ _ _ _ node z)

theorem shift_available (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) :
    (shiftReq x).domain x.r ∧ (shiftReq x).widthOK := by
  refine ⟨good.node.active,?_⟩
  intro z hz
  change z ∈ [1] ++ wordsB x.a.B ++ gridWords x.d at hz
  rw [List.append_assoc] at hz
  rcases List.mem_append.mp hz with h | h
  · have e : z = 1 := List.mem_singleton.mp h
    subst z
    change 1 ≤ payloadBits _
    unfold payloadBits
    omega
  · exact prefix_width x z h

theorem merge_available (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (xs ys : List (Vec x.a.n))
    (top : σ.top = .merge xs ys) (lw : ListWordsBound x.r) :
    (mergeReq x σ xs ys).domain x.r ∧ (mergeReq x σ xs ys).widthOK := by
  have h := good.top
  rw [top] at h
  obtain ⟨j,v,level,hv,ha,hb⟩ := h
  have parent : NodeAt x.r x.a x.d (j+1) σ.c := level ▸ good.node
  refine ⟨⟨j,σ.c,v,parent,hv,by rw [level],ha,hb⟩,?_⟩
  intro z hz
  change z ∈ ((wordsB x.a.B ++ gridWords x.d) ++ [((treeDepth x.a.n-σ.level : ℕ) : ℤ)]) ++
    listWords xs ++ listWords ys at hz
  simp only [List.mem_append,List.mem_singleton] at hz
  rcases hz with ((hz|rfl)|hz)|hz
  · exact prefix_width x z (List.mem_append.mpr hz)
  · exact level_width _ (Nat.sub_le ..)
  · exact lw _ _ _ _ (parent.left hv) _ ha z hz
  · exact lw _ _ _ _ (parent.right hv) _ hb z hz

theorem offset_good (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .fresh)
    (v : Vec x.a.n) (hv : Except.ok v ∈ (shift x.a.S x.d).value.support) :
    (⟨σ.level-1,v,entryTop _ (σ.level-1),⟨σ.c,v,none⟩ :: σ.ctx⟩ : Node x.a.n).Good x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show σ.level ≠ 0 by
    have pos := good.top; rw [top] at pos; omega)
  have parent : NodeAt x.r x.a x.d (k+1) σ.c := by simpa only [hk] using good.node
  simp only [hk,Nat.succ_sub_one]
  refine ⟨?_,parent.left hv,?_,⟨rfl,good.chain⟩,?_⟩
  · have dep := good.depth; simp only [List.length_cons]; omega
  · cases k <;> simp [entryTop]
  · intro i hi
    cases i with
    | zero => exact ⟨k,rfl,parent,hv,by simp⟩
    | succ i =>
      have g := good.frames i (by simpa using hi)
      simpa only [hk,List.getElem_cons_succ,Nat.add_succ,Nat.succ_add] using g

theorem leaf_result (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .leaf)
    (L : List (Vec x.a.n)) (h : Except.ok L ∈ (leaf x.a.S x.d σ.c).value.support) :
    Except.ok L ∈ (build x.a.S x.d σ.level σ.c).value.support := by
  have h₀ := good.top
  rw [top] at h₀
  simpa only [h₀,build,Comp.value_pay] using h

private theorem andThen_reaches {α β : Type} {c : Comp (Answer α)} {f : α → Comp (Answer β)}
    {v : α} {out : Answer β} (hv : Except.ok v ∈ c.value.support)
    (ho : out ∈ (f v).value.support) : out ∈ (andThen c f).value.support := by
  rw [andThen,Comp.value_bind]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨Except.ok v,hv,ho⟩

theorem merge_result (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (xs ys : List (Vec x.a.n))
    (top : σ.top = .merge xs ys) (L : List (Vec x.a.n))
    (h : Except.ok L ∈ (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys).value.support) :
    Except.ok L ∈ (build x.a.S x.d σ.level σ.c).value.support := by
  have step := good.top
  rw [top] at step
  obtain ⟨j,v,level,hv,hx,hy⟩ := step
  rw [level] at h ⊢
  simp only [build,Comp.value_pay]
  exact andThen_reaches hv (andThen_reaches hx (andThen_reaches hy h))

/-- The completed list is exactly what the suspended parent was waiting for. -/
theorem deliver_good (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (L : List (Vec x.a.n))
    (h : Except.ok L ∈ (build x.a.S x.d σ.level σ.c).value.support) :
    match deliver x.basis σ.level L σ.ctx with
    | .next σ' => σ'.Good x
    | .done _ => σ.ctx = [] := by
  obtain ⟨k,c,t,stack⟩ := σ
  cases stack with
  | nil => rfl
  | cons f rest =>
    obtain ⟨p,v,left⟩ := f
    have hd := good.depth
    have hc := good.chain
    obtain ⟨j,eqj,parent,offset,previous⟩ := good.frames 0 (by simp)
    change k+1+0 = j+1 at eqj
    have ej : j = k := by omega
    subst j
    have tail (i) (hi : i < rest.length) := good.frames (i+1) (by simpa using hi)
    cases left with
    | none =>
      change v = c ∧ Chain x p rest at hc
      obtain ⟨rfl,hrest⟩ := hc
      refine ⟨hd,parent.right offset,?_,⟨rfl,hrest⟩,?_⟩
      · cases k <;> simp [entryTop]
      · intro i hi
        cases i with
        | zero => exact ⟨k,rfl,parent,offset,fun xs he => (Option.some.inj he) ▸ h⟩
        | succ i => exact tail i (by simpa using hi)
    | some xs =>
      change reduceCoset x.basis (v-p) = c ∧ Chain x p rest at hc
      refine ⟨?_,parent,⟨k,v,rfl,offset,previous xs rfl,?_⟩,hc.2,?_⟩
      · change k+( _ :: rest).length = x.k.val at hd
        simp only [List.length_cons] at hd
        change k+1+rest.length = _; omega
      · simpa only [hc.1] using h
      · intro i hi
        simpa only [List.getElem_cons_succ,Nat.add_succ,Nat.succ_add] using tail i hi

theorem answer_vec_length {n : ℕ} (res : Answer (Vec n)) :
    (answerWords wordsV res).length ≤ 2*n+1 := by
  cases res <;> simp [answerWords,vec_length]

theorem answer_list_length {n : ℕ} (res : Answer (List (Vec n)))
    (cap : ∀ L, res = .ok L → L.length ≤ Lcap n) :
    (answerWords listWords res).length ≤ 2+2*n*Lcap n := by
  cases res with
  | error e => simp [answerWords]; omega
  | ok xs =>
    have le := Nat.mul_le_mul_left (2*n) (cap xs rfl)
    simp only [answerWords,List.length_cons,listWords_length]
    omega

end LinftySVP.Layered.Main.Impl.Build
