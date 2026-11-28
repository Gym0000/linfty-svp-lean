import LinftySVP.Layered.Impl.Prime.Search
import LinftySVP.Layered.Impl.Prime.Publish

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

def core : Text := .seq search publish
def encode : Answer ℕ → List ℤ := answerWords (fun p : ℕ => [↑p])

private def signal : Answer ℕ → ℤ
  | .ok _ => 0
  | .error e => -((e.ctorIdx+1 : ℕ) : ℤ)

private def number : Answer ℕ → ℕ
  | .ok p => p | .error _ => 0

private theorem words_eq (y : Answer ℕ) : replyWords (signal y) (number y) = encode y := by
  cases y with | ok _ => rfl | error e => cases e <;> rfl

private theorem error_nonzero (e : Stop) : signal (.error e) ≠ 0 := by cases e <;> decide

private theorem tag_facts {u : Memory} {y : Answer ℕ} (h : reported y u) :
    u 14 = signal y ∧ (signal y = 0 → u 20 = number y) := by
  cases y with
  | ok p => exact ⟨h.1, fun _ => h.2⟩
  | error e =>
    have neg := error_nonzero e
    cases e <;> first | contradiction | exact ⟨h,fun bad => (neg bad).elim⟩

theorem tag_word (y : Answer ℕ) : bits (signal y) ≤ 3 := by
  cases y with | ok p => exact Nat.zero_le _ | error e => cases e <;> decide

private def executionSupport {α : Type} {w t x K} {μ : PMF α} {read : Memory → α} {p : Memory → Prop}
    (f : Execution w t x K μ read p) :
    Execution w t x K μ read (fun m => p m ∧ read m ∈ μ.support) :=
  { f with
    after := by
      intro s hs z hz
      refine ⟨f.after s hs z hz,?_⟩
      rw [← f.distribution s hs]
      exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩ }

def coreBound {w n S Y R T} (l : SearchLimits w n S Y R T) :=
  (18+(T*(SearchLimits.trialMax l.bits (attempts n S) R+3)+3))+12

/-- Search and publish use one return law from their actual entry memory.
Every cell outside the owner's packet and register footprint retains its word. -/
def core_execution {w n S Y R T} (l : SearchLimits w n S Y R T) (x : Memory)
    (data : Prepared Y T R (attempts n S) x) (base : x 0 = w.ptr) (brkReg : x 1 = 257) (top : x 2 = w.hi)
    (room : w.ptr+3 ≤ w.hi) :
    Execution w core x (coreBound l) ((primeLoop n S Y R T).value.map encode) (readPacket w)
      (fun u => SameOutside (footprint w) x u ∧ PacketData w (readPacket w u) u) := by
  let f := executionSupport (search_execution l x data)
  let next (v : Memory) (hv : (SameOutside searchCells x v ∧ v 11 = 0 ∧ reported (readPrime v) v) ∧
      readPrime v ∈ (primeLoop n S Y R T).value.support) :
      Execution w publish v 12 (PMF.pure (encode (readPrime v))) (readPacket w)
        (fun u => SameOutside (footprint w) x u ∧ PacketData w (readPacket w u) u) := by
    let y := readPrime v
    have keep := hv.1.1
    have tag := tag_facts hv.1.2.2
    have ready : Reply w (signal y) (number y) v :=
      ⟨(keep _ (by decide)).trans base,(keep _ (by decide)).trans brkReg,(keep _ (by decide)).trans top,
        (keep _ (by decide)).trans data.one,(keep _ (by decide)).trans data.two,(keep _ (by decide)).trans data.zero,
        tag.1,tag.2⟩
    have sign : signal y ≤ 0 := by cases y with | ok p => exact le_rfl | error e => cases e <;> decide
    have width : bits (signal y) ≤ (w.env 0).width := (tag_word y).trans (by
      have k := Nat.size_le_size l.bankRoom
      change (257 : ℕ).size ≤ w.hi.size at k
      have : (257 : ℕ).size = 9 := by decide
      simp [Window.env,addressBits,FasterSVP.RAM.bitsN]; omega)
    have num : signal y = 0 → bits (number y : ℤ) ≤ (w.env 0).width := by
      have pass : y ∈ (primeLoop n S Y R T).value.support := hv.2
      cases hy : y with
      | ok p => exact fun _ => l.word p (primeLoop_range n S Y R T p (hy ▸ pass)).2
      | error e => exact fun bad => (error_nonzero e bad).elim
    let path := publish_path ready room sign width num
    let u := path.choose
    have ret := path.choose_spec.choose_spec
    have pkt : PacketData w (encode y) u := (words_eq y) ▸ ret.2.2.2
    have obs := packet_unique w (encode y) u ⟨footprint w,pkt.packet⟩
    have sub : searchCells ⊆ footprint w := Finset.Subset.trans
      (by decide : searchCells ⊆ Finset.range 258) (Finset.subset_union_left ..)
    exact (Execution.deterministic ret.1 (readPacket w) (· = u) rfl _ obs).weaken ret.2.1 fun z eqn => by
      subst z; exact ⟨(keep.mono sub).trans ret.2.2.1,by rw [obs]; exact pkt⟩
  exact f.seq (g := fun y => PMF.pure (encode y)) next

/-- Specialization to the schedule in the frozen C3 request. -/
def prepared_execution (a : Input) (ell : ℚ) (w : Window) (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload)
    (x : Memory) (base : x 0 = w.ptr) (brkReg : x 1 = 257) (top : x 2 = w.hi)
    (data : let Y := primeSearchLower a.B ell
            let T := primeTrials a.n Y
            Prepared Y T (mrRounds a.n T) (attempts a.n a.S) x) :
    Execution w core x (coreBound (SearchLimits.ofInput a ell w he fit))
      ((primeSearch a.B ell).value.map encode) (readPacket w)
      (fun u => SameOutside (footprint w) x u ∧ PacketData w (readPacket w u) u) := by
  apply core_execution (SearchLimits.ofInput a ell w he fit) _ data base brkReg top
  have room := fit.1
  have length : 2 ≤ (Request.prime (a := a) ell).payload.length := by
    simp [Request.payload,wordsQ]
  omega

end LinftySVP.Layered.Main.Impl.Prime
