import LinftySVP.Layered.Impl.Leaf.Propose
import LinftySVP.Layered.Impl.Leaf.Advance
import LinftySVP.Layered.Impl.Leaf.LoopLaw

/-! The accumulated list is decoded from the actual retained region, and
the frozen loop uses the same continuation law throughout its countdown. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.LoopRun

open Algorithm Structured Model Kit Workspace LoopState
open scoped Classical
open private wordsV_length from LinftySVP.Layered.Main.Interface
open private Adapters.stored_chunk from LinftySVP.Layered.Impl.AdaptersReadback

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def list (x : View a w d c) (m : Memory) : List (Vec a.n) :=
  List.ofFn (fun i : Fin (m 9).toNat => Selection.readPoint (x.retained+i.val*(2*a.n)) m)

def decode (x : View a w d c) (m : Memory) : Answer (List (Vec a.n)) :=
  if m 5 = 0 then .ok (list x m) else if m 5 = -4 then .error .list else .error .random

theorem list_eq {x : View a w d c} {j : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (data : Live x j xs m) : list x m = xs := by
  have sz : (m 9).toNat = xs.length := by rw [data.count,Int.toNat_natCast]
  apply List.ext_getElem (by simp [list,sz])
  intro i hi h
  have rep : (List.ofFn (fun j : Fin xs.length => wordsV xs[j.val])).flatten = xs.flatMap wordsV := by
    rw [List.ofFn_getElem_eq_map, List.flatMap_def]
  have initial : Copy.Stored m x.retained (List.ofFn (fun j : Fin xs.length => wordsV xs[j.val])).flatten := by
    rw [rep]
    exact data.stored
  have stored := Adapters.stored_chunk (fun j : Fin xs.length => wordsV xs[j.val])
    (fun _ => wordsV_length _) initial ⟨i,h⟩
  simp only [list,List.getElem_ofFn]
  exact Selection.read_point stored

def TagValid {n : ℕ} (ans : Answer (List (Vec n))) :=
  ∀ e, ans = .error e → e = .random ∨ e = .list

structure Represented (x : View a w d c) (left : ℕ) (xs : List (Vec a.n))
    (ans : Answer (List (Vec a.n))) (m : Memory) : Prop where
  live : Live x left xs m
  tag : m 5 = leafTag ans
  list : ∀ ys, ans = .ok ys → ys = xs
  stopped : ∀ e, ans = .error e → left = 0
  valid : TagValid ans
  bound : left ≤ ⌈proposals d⌉₊
  room : xs.length+left ≤ ⌈proposals d⌉₊
  width : ∀ v ∈ LoopState.words xs, bits v ≤ (w.env 0).width

def Invariant (x : View a w d c) (m₀ m : Memory) : Prop :=
  ∃ j xs ans, Represented x j xs ans m ∧ SameOutside (footprint w) m₀ m

theorem read {x : View a w d c} {m : Memory} {j : ℕ} {xs : List (Vec a.n)} {ans : Answer (List (Vec a.n))}
    (h : Represented x j xs ans m) : decode x m = ans := by
  cases ans with
  | ok ys =>
    obtain rfl : ys = xs := h.list ys rfl
    simp [decode,h.tag,leafTag,list_eq h.live]
  | error e =>
    rcases h.valid e rfl with rfl|rfl <;> norm_num [decode,h.tag,leafTag,Stop.ctorIdx]

theorem transfer {x : View a w d c} {m : Memory} {j : ℕ} {xs : List (Vec a.n)} {ans : Answer (List (Vec a.n))}
    (h : Represented x j xs ans m) : Represented x j xs ans (m.update ctl 1) := by
  have frame : SameOutside ({ctl} : Finset ℕ) m (m.update ctl 1) := (SameOutside.refl _ _).update (by simp) 1
  exact { h with live := LoopState.keep_regs h.live frame (by decide) (by decide),
                 tag := (frame 5 (by decide)).trans h.tag }

abbrev propose : Text := Propose.code
def body (s : Image) : Text := .seq propose (Advance.bodyTail s)
def bound (d : GridData a.n) := Transform.bound d+Stage.cost+Advance.bound a.n

private theorem retained_update (x : View a w d c) {j : ℕ} {xs : List (Vec a.n)} {ans : Answer (List (Vec a.n))}
    {m u : Memory} (old : Represented x j xs ans m) (pos : 0 < j)
    (decision : Answer (Option (Vec a.n)))
    (sig : Selection.result x.geom.proposal decision u)
    (width : ∀ y, decision = .ok (some y) → ∀ z ∈ wordsV y, bits z ≤ (w.env 0).width)
    {v : Memory}
    (next : Live x (Advance.remaining j (Advance.result xs decision))
      (Advance.retained xs (Advance.result xs decision)) v)
    (tag : v 5 = leafTag (Advance.result xs decision)) :
    Represented x (Advance.remaining j (Advance.result xs decision))
      (Advance.retained xs (Advance.result xs decision)) (Advance.result xs decision) v := by
  generalize e : Advance.result xs decision = out at next tag ⊢
  refine ⟨next,tag,?_,?_,?_,?_,?_,?_⟩
  · intro ys he; rw [he]; rfl
  · intro y hy; rw [hy]; rfl
  · intro z hz
    cases decision with
    | error er =>
      have eq : er = z := Except.error.inj (e.trans hz)
      exact Or.inl (eq.symm.trans sig.1)
    | ok o =>
      cases o with
      | none => cases e.trans hz
      | some y =>
        by_cases h : xs.length < Lcap a.n
        · simp [Advance.result,applyDecision,guardList,h,Except.map] at e
          rw [← e] at hz; cases hz
        · have eq : (Except.error Stop.list : Answer (List (Vec a.n))) = Except.error z := by
            simpa [Advance.result,applyDecision,guardList,h,Except.map] using e.trans hz
          exact Or.inr (Except.error.inj eq).symm
  · cases out <;> simp [Advance.remaining] <;> have := old.bound <;> omega
  · have len : (Advance.retained xs out).length ≤ xs.length+1 := by
      cases decision with
      | error er => rw [← e]; simp [Advance.result,applyDecision,Advance.retained]
      | ok o =>
        cases o with
        | none => rw [← e]; simp [Advance.result,applyDecision,Advance.retained]
        | some y =>
          by_cases h : xs.length < Lcap a.n <;> rw [← e] <;>
            simp [Advance.result,applyDecision,guardList,h,Except.map,Advance.retained]
    have start := old.room
    cases out with
    | error er => simp [Advance.retained,Advance.remaining]; omega
    | ok ys => simp only [Advance.remaining] at *; omega
  · rw [← e]
    cases decision with
    | error er => exact old.width
    | ok o =>
      cases o with
      | none => exact old.width
      | some y =>
        by_cases h : xs.length < Lcap a.n
        · simp only [Advance.result,applyDecision,guardList,h,ite_true,Except.map,Advance.retained,
            LoopState.words,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append]
          intro v hv
          exact hv.elim (old.width v) (width y rfl v)
        · simpa [Advance.result,applyDecision,guardList,h,Except.map,Advance.retained] using old.width

private def advanceOne (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c)
    {j : ℕ} {xs : List (Vec a.n)} {m u : Memory} {ans : Answer (List (Vec a.n))}
    (old : Represented x j xs ans m) (positive : 0 < j) (jCap : j ≤ Lcap a.n)
    (ready : Stage.Ready x j xs u) (kept : SameOutside (footprint w) m u)
    (sig : Selection.result x.geom.proposal (Selection.decode (n := a.n) x.geom.proposal u) u)
    (words : ∀ y, Selection.decode (n := a.n) x.geom.proposal u = .ok (some y) →
      ∀ z ∈ wordsV y, bits z ≤ (w.env 0).width) :
    Prime.Execution w (Advance.bodyTail s) u (Advance.bound a.n)
      (PMF.pure (Advance.result xs (Selection.decode (n := a.n) x.geom.proposal u))) (decode x)
      (fun v => Represented x (Advance.remaining j (decode x v)) (Advance.retained xs (decode x v)) (decode x v) v ∧
        SameOutside (footprint w) m v) := by
  let decision := Selection.decode (n := a.n) x.geom.proposal u
  let step := Advance.path s inst x ready jCap positive decision sig words
  let v := step.choose
  let k := step.choose_spec.choose
  have h := step.choose_spec.choose_spec
  have next := retained_update x old positive decision sig words h.2.2.2.1 h.2.2.2.2
  have reads := read next
  have last : Represented x (Advance.remaining j (decode x v)) (Advance.retained xs (decode x v)) (decode x v) v := by
    rw [reads]
    exact next
  exact (Prime.Execution.deterministic h.1 _ _ ⟨last,kept.trans h.2.2.1⟩ _ reads).weaken
    h.2.1 (fun _ p => p)

def iteration (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c)
    {r : Reduction} (node : NodeAt r a d 0 c) (word : x.req.widthOK) (width : SamplerCache.Widths a d)
    {j : ℕ} {xs : List (Vec a.n)} {m : Memory} {ans : Answer (List (Vec a.n))}
    (entry : Represented x j xs ans m) (pos : 0 < j) :
    Prime.Execution w (body s) m (bound d) (appendStep a.S d c xs).value (decode x)
      (fun v => Represented x (Advance.remaining j (decode x v)) (Advance.retained xs (decode x v)) (decode x v) v ∧
        SameOutside (footprint w) m v) := by
  have cap := entry.bound.trans (count_lt_listCap node).le
  let stage := Propose.execute x entry.live width node word cap
  have value : (appendStep a.S d c xs).value =
      (decision a.S d c).value.bind (fun z => PMF.pure (Advance.result xs z)) := by
    rw [appendStep_decision,value_mapC]
    rfl
  let run := stage.seq (g := fun z => PMF.pure (Advance.result xs z))
    (fun u h => advanceOne s inst x entry pos cap h.1 h.2.1 h.2.2.1 h.2.2.2)
  rw [value]
  simpa only [body,propose,bound,Propose.bound] using run

def program (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c) (m₀ : Memory)
    {r : Reduction} (node : NodeAt r a d 0 c) (word : x.req.widthOK) (width : SamplerCache.Widths a d) :
    LoopLaw.Program a.S d c w (body s) (bound d) where
  inv := Invariant x m₀
  current := decode x
  read_live m hin hp := by
    obtain ⟨j,xs,ans,stored,_⟩ := hin
    have active := stored.live.counter
    cases ans with
    | error e => have zero := stored.stopped e rfl; omega
    | ok ys => exact ⟨ys,read stored⟩
  phys m hin ys hy hp := by
    let j := hin.choose
    let xs := hin.choose_spec.choose
    let ans := hin.choose_spec.choose_spec.choose
    have input := hin.choose_spec.choose_spec.choose_spec
    have eq : ans = .ok ys := (read input.1).symm.trans hy
    have same := input.1.list ys eq
    subst ys
    have p : 0 < j := by have := input.1.live.counter; omega
    let part := iteration s inst x node word width input.1 p
    exact part.weaken le_rfl (fun v h => by
      let out := decode x v
      let saved := transfer h.1
      refine ⟨⟨_,_,out,saved,(input.2.trans h.2).update (Finset.mem_union_left _ (by decide)) 1⟩,
        read saved,?_⟩
      rw [saved.live.counter,input.1.live.counter,Int.toNat_natCast,Int.toNat_natCast]
      cases out <;> rfl)
  closed m hin hoff := by
    obtain ⟨j,xs,ans,input,frame⟩ := hin
    have kept := transfer input
    exact ⟨⟨j,xs,ans,kept,frame.update (Finset.mem_union_left _ (by decide)) 1⟩,
      (read kept).trans (read input).symm⟩
  room := by
    have c := x.child_room
    have l := x.child.above
    change 256 < w.hi
    omega
  word m hin := by
    obtain ⟨j,_,_,stored,_⟩ := hin
    exact stored.live.counter ▸ address_word
      (stored.bound.trans ((count_lt_listCap node).le.trans (Advance.cap_fit x)))

end LinftySVP.Layered.Main.Impl.Leaf.LoopRun
