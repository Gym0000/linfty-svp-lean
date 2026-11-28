import LinftySVP.Layered.Impl.Leaf.LoopRun

/-! Install the physical start, bounded proposal loop and packet publication
into the frozen leaf expression. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Returning

open Algorithm Structured Model Kit Workspace LoopState LoopRun
open scoped Classical

def start : Text := .seq StartFull.code (.atom (.const 5 0))
def final : Text := Restore.code

structure Installed (s : Image) : Prop where
  start_eq : s.part .leafStart = start
  propose_eq : s.part .leafPropose = LoopRun.propose
  next_eq : s.part .leafNext = Advance.next
  end_eq : s.part .leafEnd = final
  limit : KnownLimit.Installed s

def code (s : Image) : Text := .seq start (.seq (.whilePos 4 (LoopRun.body s)) final)

theorem installed_text (s : Image) (h : Installed s) : s.text .leaf = code s := by
  change s.leafText = _
  unfold Image.leafText
  rw [h.start_eq,h.propose_eq,h.next_eq,h.end_eq]
  rfl

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def endBound (d : GridData a.n) := 23+16*a.n*⌈proposals d⌉₊
def bound (d : GridData a.n) :=
  StartFull.bound d+1+(⌈proposals d⌉₊*(LoopRun.bound d+3)+3+endBound d)

theorem begin_path {r : Reduction} {m : Memory} (x : View a w d c)
    (entry : PacketData w x.req.payload m) (node : NodeAt r a d 0 c) (words : x.req.widthOK) :
    ∃ u k, Steps w start m u k ∧ k ≤ StartFull.bound d+1 ∧ SamplerCache.Widths a d ∧
      Represented x ⌈proposals d⌉₊ [] (.ok []) u ∧ SameOutside (footprint w) m u := by
  obtain ⟨v,k,ready,kb,frame,data,wide,left,zero⟩ := StartFull.path x entry node words
  have top := x.child_room
  have lo := x.child.above
  have safe : safeOp w v ((Named.Op.const (5 : Fin 256) 0).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits (0:ℤ) = 0 from rfl]
    omega
  let u := v.update 5 0
  have set : Steps w (.atom (.const 5 0)) v u 1 :=
    Steps.atom _ (by intro q h; cases h) safe
  have next : SameOutside ({5} : Finset ℕ) v u := (SameOutside.refl _ _).update (by simp) 0
  have live : Live x ⌈proposals d⌉₊ [] v := ⟨data,left,zero,Nat.zero_le _,by intro i hi; simp [LoopState.words] at hi⟩
  have stored : Represented x ⌈proposals d⌉₊ [] (.ok []) u := by
    refine ⟨LoopState.keep_regs live next (by decide) (by decide),?_,?_,?_,?_,le_rfl,?_,?_⟩
    · change (v.update 5 0) 5 = (0:ℤ)
      simp only [Finsupp.update_apply,ite_true]
    · intro ys eq; exact (Except.ok.inj eq).symm
    · intro e impossible; cases impossible
    · intro e impossible; cases impossible
    · change 0+⌈proposals d⌉₊ ≤ _
      exact (Nat.zero_add _).le
    · intro z hz; cases hz
  exact ⟨u,k+1,ready.seq set,by omega,wide,stored,frame.trans
    (next.mono ((by decide : ({5} : Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left))⟩

theorem end_path (x : View a w d c) {m u₀ : Memory} (post : Invariant x u₀ m) :
    ∃ u k, Steps w final m u k ∧ k ≤ endBound d ∧ SameOutside (footprint w) m u ∧
      PacketData w (answerWords listWords (LoopRun.decode x m)) u := by
  obtain ⟨j,xs,ans,rep,_⟩ := post
  have cap : retainedLength ans ≤ Lcap a.n := by
    cases ans with
    | error e => exact Nat.zero_le _
    | ok ys => have same := rep.list ys rfl; simpa [retainedLength,same] using rep.live.cap
  have cnt : retainedLength ans ≤ ⌈proposals d⌉₊ := by
    cases ans with
    | error e => exact Nat.zero_le _
    | ok ys =>
      simp [retainedLength,(rep.list ys rfl)]
      have := rep.room
      omega
  have data : Copy.Stored m x.retained (retainedWords ans) := by
    cases ans with
    | error e => intro i hi; simp [retainedWords] at hi
    | ok ys => have same := rep.list ys rfl; subst ys; exact rep.live.stored
  have widths : ∀ v ∈ retainedWords ans, bits v ≤ (w.env 0).width := by
    cases ans with
    | error e => simp [retainedWords]
    | ok ys => have same := rep.list ys rfl; subst ys; exact rep.width
  have len : (retainedWords ans).length = 2*a.n*retainedLength ans := by
    cases ans with
    | error e => simp [retainedLength,retainedWords]
    | ok ys => exact words_count ys
  have fitLength : bits (retainedLength ans : ℤ) ≤ (w.env 0).width :=
    address_word (cap.trans (Advance.cap_fit x))
  have ret := rep.live.ready
  have count (ys : List (Vec a.n)) (eq : ans = .ok ys) : m 9 = ys.length := by
    rw [rep.list ys eq]
    exact rep.live.count
  obtain ⟨v,i,begin,ib,frame,setup⟩ := Restore.setup_path x ans ret.packet.base ret.packet.brkReg
    ret.packet.top ret.retained ret.geometry.stride count cap rep.tag data
  have room := x.spill_room
  have pad := packet_capacity a.n a.S
  have child := x.child_room
  have above := w.above
  have lenFit := Nat.mul_le_mul_left (2*a.n) cap
  have vFit : w.ptr+(answerWords listWords ans).length+1 ≤ w.hi := by
    have h : (2*a.n)*Lcap a.n ≤ (4*a.n+16)*Lcap a.n := Nat.mul_le_mul_right _ (by omega)
    unfold View.spill at room
    unfold packetPadding at pad
    cases ans <;> simp [answerWords,listWords_length,retainedLength] at * <;> omega
  have srcFit : x.retained+(retainedWords ans).length ≤ w.hi := by
    have h := x.list_room cap
    unfold View.dest at h
    omega
  obtain ⟨u,run,uf,out⟩ := Leaf.end_path setup x.retained_low srcFit vFit fitLength widths
  rw [read rep]
  refine ⟨u,i+endCost (retainedWords ans).length,begin.seq run,?_,frame.trans uf,out⟩
  unfold endBound endCost
  rw [len]
  have fee := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (2*a.n) cnt)
  rw [show 8*(2*a.n*⌈proposals d⌉₊) = 16*a.n*⌈proposals d⌉₊ by ring] at fee
  omega

end LinftySVP.Layered.Main.Impl.Leaf.Returning
