import LinftySVP.Layered.Impl.Leaf.LoopState
import LinftySVP.Layered.Impl.Leaf.Retention
import LinftySVP.Layered.Impl.Prime.Branch

/-! The half-open comparison controls the real retention draw. Its three
returns are represented by the live flag, the signed status, and the
proposal words already stored in memory. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Selection

open Algorithm Structured Model Kit Workspace LoopState ReduceBasis Pilot
open scoped Classical
open private SamplerCache.width SamplerCache.coinMoves from LinftySVP.Layered.Impl.Leaf.SamplerCache

def readPoint {n : ℕ} (p : ℕ) (m : Memory) : Vec n :=
  fun i => (m (p+2*i.val) : ℚ)/(m (p+2*i.val+1) : ℚ)

theorem read_point {n : ℕ} {p : ℕ} {m : Memory} {v : Vec n}
    (havePoint : Copy.Stored m p (wordsV v)) : readPoint p m = v := by
  funext i
  have hp : Rational.Pair m (p+2*i.val) (v i) := by
    simpa [VectorScan.vec,DotProduct.View.atIndex,Nat.mul_comm] using VectorScan.stores_of_words havePoint i
  change ((_ : ℤ) : ℚ)/((_ : ℤ) : ℚ) = v i
  rw [hp.num,hp.den,Int.cast_natCast,Rat.num_div_den]

def decode {n : ℕ} (p : ℕ) (m : Memory) : Answer (Option (Vec n)) :=
  if m 5 < 0 then .error .random else if 0 < m 3 then .ok (some (readPoint p m)) else .ok none

def result {n : ℕ} (p : ℕ) (ans : Answer (Option (Vec n))) (m : Memory) : Prop :=
  match ans with
  | .error e => e = .random ∧ m 3 = 0 ∧ m 5 = -3
  | .ok none => m 3 = 0 ∧ m 5 = 1
  | .ok (some v) => m 3 = 1 ∧ m 5 = 0 ∧ Copy.Stored m p (wordsV v)

theorem read_result {n : ℕ} {p : ℕ} {m : Memory} {ans : Answer (Option (Vec n))}
    (h : result p ans m) : decode p m = ans := by
  cases ans with
  | error e =>
    obtain ⟨rfl,flag,status⟩ := h
    norm_num [decode,status]
  | ok b =>
    cases b with
    | none => norm_num [decode,h.1,h.2]
    | some v =>
      obtain ⟨flag,status,point⟩ := h
      norm_num [decode,flag,status,read_point point]

def choose {n : ℕ} (v : Vec n) (ans : Answer Bool) : Answer (Option (Vec n)) :=
  ans.map (fun keep => if keep then some v else none)

def law {n : ℕ} (S : ℕ) (d : GridData n) (v : Vec n) : PMF (Answer (Option (Vec n))) :=
  if v ∈ cube (Leaf.radius d) then
    (bernoulli (Leaf.retention d) (attempts n S)).value.map (choose v)
  else PMF.pure (.ok none)

theorem kept {n S : ℕ} {d : GridData n} {v q : Vec n}
    (h : Except.ok (some q) ∈ (law S d v).support) : q = v := by
  unfold law at h
  split at h
  · obtain ⟨o,_,he⟩ := (PMF.mem_support_map_iff ..).mp h
    cases o with
    | error e => cases he
    | ok b => cases b <;> simp [choose,Except.map] at he
              exact he.symm
  · simpa using h

def code : Text := .ifPos 3 (.seq SamplerCache.coin Retention.code) .skip
def bound {n : ℕ} (S : ℕ) (d : GridData n) := 31+CoordinateDraw.ops (Leaf.retention d).den (attempts n S)

private theorem store_retention {n : ℕ} {p : ℕ} {v : Vec n}
    {m : Memory} {ans : Answer Bool} (h : Retention.result ans m)
    (legal : ∀ e, ans = .error e → e = .random)
    (data : Copy.Stored m p (wordsV v)) :
    result p (choose v ans) m := by
  cases ans with
  | error e => exact ⟨legal e rfl,h.1,h.2⟩
  | ok b =>
    cases b
    · exact ⟨h.1,h.2⟩
    · exact ⟨h.1,h.2,data⟩

private theorem retain_frame : Disjoint LoopState.liveRegs (SamplerCache.coinWrites ∪ Retention.writes) := by decide

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

private def sampled (x : View a w d c) {left : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (entry : Live x left xs m) (budget : SamplerCache.Widths a d)
    (count : 0 < ⌈proposals d⌉₊) (v : Vec a.n) (data : Copy.Stored m x.geom.proposal (wordsV v)) :
    Prime.Execution w (.seq SamplerCache.coin Retention.code) m (bound a.S d-1)
      ((bernoulli (Leaf.retention d) (attempts a.n a.S)).value.map (choose v)) (decode (n := a.n) x.geom.proposal)
      (fun u => Live x left xs u ∧ SameOutside (footprint w) m u ∧ result x.geom.proposal (decode (n := a.n) x.geom.proposal u) u) := by
  have low := w.above
  have room : ctl < w.hi := by change 256 < _; have := entry.ready.packet.room; omega
  have high := SamplerCache.width x.fits.2
  have writes : SamplerCache.coinWrites ∪ Retention.writes ⊆ Finset.range 258 := by decide
  have src : 257 < x.geom.proposal := (GeometryLayout.words_bounds (x := x.geom)).2.1
  let stage := SamplerCache.coin_path entry.ready.cache budget room count x.fits.2
  let s := stage.choose
  have step := stage.choose_spec
  have frame := step.2.1
  obtain ⟨args,num,numW⟩ := step.2.2
  let draw := Retention.execution w s (Leaf.retention d) (attempts a.n a.S) (2*Budgets.B a+2)
    args num numW budget.retention.den high (by change 256 < w.hi at room; omega)
    (SamplerCache.draw_width (Leaf.retention d).den_pos x.fits.2 budget.retention.den)
  let D := fun (u : Memory) => decode (n := a.n) x.geom.proposal u
  have out (u : Memory) (hf : SameOutside Retention.writes s u) (signal : Retention.result (Retention.decode u) u) :
      D u = choose v (Retention.decode u) ∧ Live x left xs u ∧ SameOutside (footprint w) m u ∧
        result x.geom.proposal (D u) u := by
    have same := frame.union_trans hf
    have legal (e : Stop) (h : Retention.decode u = .error e) : e = .random := by
      unfold Retention.decode at h
      split at h <;> simp_all
    have pt : Copy.Stored u x.geom.proposal (wordsV v) := by
      intro i hi
      exact (same _ (fun bad => by have := Finset.mem_range.mp (writes bad); omega)).trans (data i hi)
    have state := store_retention signal legal pt
    have eq := read_result state
    refine ⟨eq,LoopState.keep_regs entry same retain_frame writes,same.mono (writes.trans Finset.subset_union_left),?_⟩
    change result x.geom.proposal (decode (n := a.n) x.geom.proposal u) u
    rw [eq]
    exact state
  have lifted : Prime.Execution w Retention.code s
      ((16+CoordinateDraw.ops (Leaf.retention d).den (attempts a.n a.S))+9)
      ((bernoulli (Leaf.retention d) (attempts a.n a.S)).value.map (choose v)) D
      (fun u => Live x left xs u ∧ SameOutside (footprint w) m u ∧ result x.geom.proposal (D u) u) := by
    refine ⟨draw.exec,draw.bounded,?_,?_,draw.time,draw.prefix⟩
    · intro t ht z hz
      obtain ⟨f,sig⟩ := draw.after t ht z hz
      exact (out _ f sig).2
    · intro t ht
      let P := draw.exec.law t
      calc
        P.map (fun z => D z.2.mem) = P.map (fun z => choose v (Retention.decode z.2.mem)) := by
          unfold PMF.map
          apply bind_congr_support
          intro z hz
          obtain ⟨f,sig⟩ := draw.after t ht z hz
          exact congrArg PMF.pure (out _ f sig).1
        _ = _ := (PMF.map_comp ..).symm.trans (congrArg (PMF.map (choose v)) (draw.distribution t ht))
  have comp := Prime.Execution.before step.1 lifted
  change Prime.Execution w _ _ (bound a.S d-1) _ _ _
  rw [show bound a.S d-1 = (1+SamplerCache.coinMoves.length)+
    ((16+CoordinateDraw.ops (Leaf.retention d).den (attempts a.n a.S))+9) by
    unfold bound SamplerCache.coinMoves; simp only [List.length_cons,List.length_nil]; omega]
  exact comp

def execute (x : View a w d c) {left : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (entry : Live x left xs m) (budget : SamplerCache.Widths a d)
    (count : 0 < ⌈proposals d⌉₊) (v : Vec a.n) (data : Copy.Stored m x.geom.proposal (wordsV v))
    (screen : m 3 = 1 ↔ v ∈ cube (Leaf.radius d)) (flag : m 3 = 0 ∨ m 3 = 1) (tag : m 5 = 1) :
    Prime.Execution w code m (bound a.S d) (law a.S d v) (decode (n := a.n) x.geom.proposal)
      (fun u => Live x left xs u ∧ SameOutside (footprint w) m u ∧ result x.geom.proposal (decode (n := a.n) x.geom.proposal u) u) := by
  have room : ctl < w.hi := by change 256 < _; have := entry.ready.packet.room; have := w.above; omega
  by_cases inside : v ∈ cube (Leaf.radius d)
  · have on := screen.mpr inside
    have w1 : bits (1:ℤ) ≤ (w.env 0).width := address_word (addr := 1) (by change 256 < w.hi at room; omega)
    have e := Prime.Execution.ifTrue (r := 3) (x := m) (by change 0 < m 3; rw [on]; decide) room (on ▸ w1)
      (sampled x entry budget count v data) .skip
    rw [law,ite_eq_left inside]
    exact e.weaken (by unfold bound; omega) (fun _ h => h)
  · have eq : m 3 = 0 := flag.resolve_right (fun h => inside (screen.mp h))
    have off : ¬0 < m 3 := by rw [eq]; decide
    have word : bits (m 3) ≤ (w.env 0).width := eq ▸ Nat.zero_le _
    let u := m.update ctl 1
    have trace : Steps w code m u 3 := Steps.ifFalse (r := 3) off room word (Steps.skip w m)
    have bs : SameOutside ({ctl} : Finset ℕ) m u := (SameOutside.refl _ _).update (by simp) 1
    have tag' : u 5 = 1 := (bs 5 (by decide)).trans tag
    have flag' : u 3 = 0 := (bs 3 (by decide)).trans eq
    have rep : result x.geom.proposal (.ok (none : Option (Vec a.n))) u := ⟨flag',tag'⟩
    have actual := read_result rep
    have live := LoopState.keep_regs entry bs (by decide) (by decide)
    rw [law,ite_eq_right inside]
    exact (Prime.Execution.deterministic trace _ _
      ⟨live,bs.mono ((by decide : ({ctl} : Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left),
        by rw [actual]; exact rep⟩ _ actual).weaken (by unfold bound; omega) (fun _ h => h)

end LinftySVP.Layered.Main.Impl.Leaf.Selection
