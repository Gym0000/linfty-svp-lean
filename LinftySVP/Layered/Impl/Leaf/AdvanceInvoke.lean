import LinftySVP.Layered.Impl.Leaf.Stage
import LinftySVP.Layered.Impl.Leaf.Restore
import LinftySVP.Layered.Impl.Leaf.KnownLimit
import LinftySVP.Layered.Impl.Leaf.PreciseNext
import LinftySVP.Layered.Impl.Leaf.Selection

/-! Route the actual proposal flag to the frozen list call. An unretained
point and a random interruption skip the call. The retained point either
appends once or stops at the full list. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Advance

open Algorithm Structured Model Kit Workspace LoopState

open private wordsV_length from LinftySVP.Layered.Main.Interface

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def next : Text := .seq Next.code Restore.breakCode
def bodyTail (s : Image) : Text := .seq (.ifPos 3 (s.invoke .leafLimit (s.part .guard)) .skip) next

def result {n : ℕ} (xs : List (Vec n)) (out : Answer (Option (Vec n))) : Answer (List (Vec n)) :=
  applyDecision xs out

def retained {n : ℕ} (xs : List (Vec n)) : Answer (List (Vec n)) → List (Vec n)
  | .ok ys => ys
  | .error _ => xs

def remaining {n : ℕ} (j : ℕ) : Answer (List (Vec n)) → ℕ
  | .ok _ => j-1
  | .error _ => 0

def bound (n : ℕ) := LimitCall.invokeCost+33+16*n

theorem cap_fit (x : View a w d c) : Lcap a.n ≤ w.hi := by
  have pad := packet_capacity a.n a.S
  have room := x.spill_room
  have h := Nat.le_mul_of_pos_left (Lcap a.n) (show 0 < 4*a.n+16 by omega)
  omega

theorem cap_fit_word (x : View a w d c) : bits (Lcap a.n : ℤ) ≤ (w.env 0).width :=
  address_word (cap_fit x)

theorem word_tag (x : View a w d c) (ans : Next.Outcome) :
    bits (Next.status ans) ≤ (w.env 0).width := by
  have span := x.child_room
  have above := x.child.above
  have a : (Next.status ans).natAbs ≤ 5 := by cases ans with
    | ok out =>
      cases out
      · change 1 ≤ 5; decide
      · change 0 ≤ 5; decide
    | error e => cases e <;> decide
  exact (cast_bits_le a).trans (address_word (addr := 5) (by omega))

structure Returned (x : View a w d c) (j : ℕ) (xs : List (Vec a.n)) (ans : Next.Outcome)
    (m : Memory) : Prop where
  ready : Live x j xs (m.update 257 x.spill)
  tag : m 5 = Next.status ans
  pending : ∀ p, ans = .ok (some p) → Next.Pending w x.req.payload.length x.geom.proposal (x.dest xs.length) p m

theorem keepReg {m : Memory} {b i : ℕ} (h : i ≠ 257) : (m.update 257 b) i = m i := by
  simp [Finsupp.update_apply,h]

private theorem guard_path (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c)
    {j : ℕ} {xs : List (Vec a.n)} {m : Memory} (stage : Stage.Ready x j xs m)
    (cnt : j ≤ Lcap a.n) {y : Vec a.n} (flag : m 3 = 1)
    (point : Copy.Stored m x.geom.proposal (wordsV y))
    (width : ∀ v ∈ wordsV y, bits v ≤ (w.env 0).width) :
    let ans := if xs.length < Lcap a.n then (.ok (some (wordsV y)) : Next.Outcome) else .error .list
    ∃ u k, Steps w (.ifPos 3 (s.invoke .leafLimit (s.part .guard)) .skip) m u k ∧
      k ≤ LimitCall.invokeCost+1 ∧ SameOutside (footprint w) m u ∧ Returned x j xs ans u := by
  dsimp only
  have jW := (cast_bits_le cnt).trans (cap_fit_word x)
  have high := x.child_room
  have low := x.child.above
  have p0 := w.above
  have space := packet_capacity a.n a.S
  unfold packetPadding at space
  have child := x.child_def
  have near : w.ptr+x.req.payload.length+3 < x.child.ptr-1 := by
    unfold View.spill at child
    omega
  have lc : 258 < x.child.ptr := by unfold View.spill at child; omega
  let nested : Window := ⟨x.child.ptr,w.hi,w.width,x.child.above⟩
  have bytes : (Stage.descriptor x j xs.length).length = 6 := rfl
  have s0 : m (w.ptr+x.req.payload.length+1) = x.child.ptr := by
    exact stage.saved 0 (by rw [bytes]; decide)
  have s1 : m (w.ptr+x.req.payload.length+2) = j := by
    have v := stage.saved 1 (by rw [bytes]; decide)
    change m (w.ptr+x.req.payload.length+1+1) = j at v
    rwa [show w.ptr+x.req.payload.length+1+1 = w.ptr+x.req.payload.length+2 by omega] at v
  have s2 : m (w.ptr+x.req.payload.length+3) = xs.length := by
    have v := stage.saved 2 (by rw [bytes]; decide)
    change m (w.ptr+x.req.payload.length+1+2) = xs.length at v
    rwa [show w.ptr+x.req.payload.length+1+2 = w.ptr+x.req.payload.length+3 by omega] at v
  have old := stage.live.ready.packet
  have cap := cap_fit x
  obtain ⟨u,k,run,kb,frame,raw,b0,b1,b2,stay,regs⟩ := KnownLimit.path s inst (c := nested)
    high lc near rfl rfl old.base old.brkReg old.top old.head stage.child stage.live.count stage.cap s0 s1 s2
    (address_word (stage.live.cap.trans cap)) (address_word cap) jW
  have saved (i : ℕ) (lo : w.ptr ≤ i) (hi : i < x.child.ptr-1) : u i = m i :=
    stay i lo hi
  have sp : x.spill = w.ptr+x.req.payload.length+1 := rfl
  have geomLow : w.ptr ≤ x.geom.proposal := by rw [x.proposal_def,sp]; omega
  have invLow := x.geom.proposalEnd
  have invHigh := x.geom.inverseEnd
  have edge : x.dest xs.length+1 ≤ x.child.ptr := x.list_room stage.live.cap
  have retained : x.retained = x.geom.coeff+2*a.n := rfl
  have rlow := x.retained_low
  have word : bits (m 3) ≤ (w.env 0).width := flag ▸ address_word (addr := 1) (by omega)
  have tag : u 5 = Next.status
      (if xs.length < Lcap a.n then (.ok (some (wordsV y)) : Next.Outcome) else .error .list) := by
    rw [raw.result]
    by_cases h : xs.length < Lcap a.n <;> simp only [h,ite_true,ite_false,Next.status]
    rfl
  let v := u.update 257 x.spill
  have counter : v 4 = m 4 := by
    rw [keepReg (by decide),raw.remaining,stage.live.counter]
  have length : v 9 = m 9 := by
    rw [keepReg (by decide),raw.length,stage.live.count]
  have regValues (i : ℕ) (hi : i ∈ abi) : v i = m i := by
    simp only [abi,Control.bankABI,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with ((rfl|rfl|rfl|rfl)|h)|rfl|rfl|rfl|rfl|rfl
    · simpa [v] using b0.trans stage.live.ready.packet.base.symm
    · simpa [v] using b1.trans stage.live.ready.packet.brkReg.symm
    · simpa [v] using b2.trans stage.live.ready.packet.top.symm
    · simpa [v] using (show (x.spill : ℤ) = m 257 from stage.live.ready.packet.brk.symm)
    · have k := Finset.mem_Icc.mp h
      rw [keepReg (by omega)]
      exact regs i (by omega) (by omega)
    · exact counter
    · exact length
    · simpa [v,Finsupp.update_apply] using regs 207 (by decide) (by decide)
    · simpa [v,Finsupp.update_apply] using regs 208 (by decide) (by decide)
    · simpa [v,Finsupp.update_apply] using regs 209 (by decide) (by decide)
  have savedValues : ∀ i ∈ keptCells x xs.length, v i = m i := by
    have sep := x.proposal_def
    have ip := x.geom.proposalEnd
    have ie := x.geom.inverseEnd
    have pr : x.retained = x.geom.coeff+2*a.n := rfl
    have dst := x.list_room stage.live.cap
    intro i hi
    simp [keptCells,packetCells,inverseCells,VectorScan.cells,Finset.mem_Ico] at hi
    have lower : 257 < i := p0.trans_le (by omega)
    have floor : x.retained ≤ x.dest xs.length := Nat.le_add_right .. 
    have early : i < x.dest xs.length := by omega
    have dst : x.dest xs.length ≤ x.child.ptr-1 := Nat.le_sub_of_add_le (x.list_room stage.live.cap)
    exact (keepReg (by omega)).trans (saved i (by omega) (early.trans_le dst))
  have p := stage.live.ready.geometry
  have keep (i : ℕ) (l : 20 ≤ i) (h : i < 256) : v i = m i :=
    (keepReg (by omega)).trans (regs i l h)
  have afterLive : Live x j xs v := LoopState.keep stage.live regValues savedValues
    ⟨(keep 27 (by decide) (by decide)).trans p.dim,(keep 178 (by decide) (by decide)).trans p.two,
      (keep 179 (by decide) (by decide)).trans p.stride,(keep 180 (by decide) (by decide)).trans p.proposal,
      (keep 181 (by decide) (by decide)).trans p.coeff,(keep 182 (by decide) (by decide)).trans p.inverse,
      (keep 183 (by decide) (by decide)).trans p.basis,(keep 184 (by decide) (by decide)).trans p.center⟩
  have physical := Steps.ifTrue (r := 3) (b := .skip) (by change 0 < m 3; rw [flag]; decide)
    (by (change 256 < _; omega)) word run
  refine ⟨u,1+k,physical,by omega,frame,⟨afterLive,tag,?_⟩⟩
  intro p eq
  by_cases alive : xs.length < Lcap a.n
  · obtain rfl : wordsV y = p := by
      rw [ite_eq_left alive] at eq
      exact Option.some.inj (Except.ok.inj eq)
    have source := x.proposal_def
    have map := x.proposal_room
    have dest := x.list_room (show xs.length+1 ≤ Lcap a.n by omega)
    have len : (wordsV y).length = 2*a.n := wordsV_length _
    have nextDest : x.dest (xs.length+1) = x.dest xs.length+(wordsV y).length := by
      rw [len]
      unfold View.dest
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have desc : x.spill+6 < x.child.ptr-1 := by
      have h := x.child_def
      omega
    have d2 : x.geom.proposal+(wordsV y).length ≤ x.dest xs.length := by
      rw [len]
      unfold View.dest
      omega
    have topDst : x.dest xs.length+(wordsV y).length ≤ w.hi := by rw [← nextDest]; omega
    have head : u w.ptr = (x.req.payload.length : ℤ) :=
      (saved _ le_rfl (by omega)).trans old.head
    have s3 : m (w.ptr+x.req.payload.length+4) = x.geom.proposal := by
      have h := stage.saved 3 (by rw [bytes]; decide)
      change m (x.spill+3) = x.geom.proposal at h
      simpa only [View.spill,Nat.add_assoc] using h
    have s4 : m (w.ptr+x.req.payload.length+5) = x.dest xs.length := by
      have h := stage.saved 4 (by rw [bytes]; decide)
      change m (x.spill+4) = x.dest xs.length at h
      simpa only [View.spill,Nat.add_assoc] using h
    have s5 : m (w.ptr+x.req.payload.length+6) = ((wordsV y).length : ℕ) := by
      have h := stage.saved 5 (by rw [bytes]; decide)
      change m (x.spill+5) = (2*a.n : ℕ) at h
      simpa only [View.spill,Nat.add_assoc,len] using h
    have hsp : x.spill = w.ptr+x.req.payload.length+1 := rfl
    refine ⟨b0,head,by omega,(saved _ (by omega) (by omega)).trans s3,
      (saved _ (by omega) (by omega)).trans s4,(saved _ (by omega) (by omega)).trans s5,
      by omega,d2.trans (by omega),by unfold View.dest; omega,topDst,d2,?_,width⟩
    intro i hi
    exact (saved _ (by omega) (by omega)).trans (point i hi)
  · rw [ite_eq_right alive] at eq
    cases eq

def wireChoice {n : ℕ} (xs : List (Vec n)) : Answer (Option (Vec n)) → Next.Outcome
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some y) => if xs.length < Lcap n then .ok (some (wordsV y)) else .error .list

private theorem skip_call (s : Image) (x : View a w d c) {j : ℕ} {xs : List (Vec a.n)}
    {m : Memory} (staged : Stage.Ready x j xs m) (off : m 3 = 0) (ans : Next.Outcome)
    (tag : m 5 = Next.status ans) (noAppend : ∀ p, ans ≠ .ok (some p)) :
    ∃ u, Steps w (.ifPos 3 (s.invoke .leafLimit (s.part .guard)) .skip) m u 3 ∧
      SameOutside (footprint w) m u ∧ Returned x j xs ans u := by
  have top := x.child_room
  have lo := w.above
  have room : ctl < w.hi := by change 256 < _; have := x.child.above; omega
  let v := m.update ctl 1
  have phys := Steps.ifFalse (r := 3) (a := s.invoke .leafLimit (s.part .guard))
    (m := m) (by change ¬0 < m 3; rw [off]; decide) room (off ▸ Nat.zero_le _) (Steps.skip w m)
  have keep : SameOutside ({ctl} : Finset ℕ) m v := (SameOutside.refl _ _).update (by simp) 1
  have same := LoopState.keep_regs staged.live keep (by decide) (by decide)
  have update : v.update 257 x.spill = v :=
    Finsupp.ext fun i => by
      by_cases h : i = 257
      · subst i
        simp [Finsupp.update_apply,show (x.spill : ℤ) = v 257 from same.ready.packet.brk.symm]
      · exact keepReg h
  exact ⟨v,phys,keep.mono ((by decide : ({ctl} : Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left),
    ⟨update.symm ▸ same,(keep 5 (by decide)).trans tag,fun p h => (noAppend p h).elim⟩⟩

theorem invoke_path (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c)
    {j : ℕ} {xs : List (Vec a.n)} {m : Memory} (stage : Stage.Ready x j xs m)
    (cnt : j ≤ Lcap a.n) (ans : Answer (Option (Vec a.n))) (sig : Selection.result x.geom.proposal ans m)
    (fits : ∀ y, ans = .ok (some y) → ∀ z ∈ wordsV y, bits z ≤ (w.env 0).width) :
    ∃ u k, Steps w (.ifPos 3 (s.invoke .leafLimit (s.part .guard)) .skip) m u k ∧
      k ≤ LimitCall.invokeCost+1 ∧ SameOutside (footprint w) m u ∧ Returned x j xs (wireChoice xs ans) u := by
  cases ans with
  | error e =>
    obtain ⟨rfl,flag,tag⟩ := sig
    obtain ⟨u,run,frame,out⟩ := skip_call s x stage flag (.error .random) tag (by simp)
    exact ⟨u,3,run,by decide,frame,out⟩
  | ok choice =>
    cases choice with
    | none =>
      obtain ⟨u,run,frame,out⟩ := skip_call s x stage sig.1 (.ok none) sig.2 (by simp)
      exact ⟨u,3,run,by decide,frame,out⟩
    | some v =>
      exact guard_path s inst x stage cnt sig.1 sig.2.2 (fits v rfl)

end LinftySVP.Layered.Main.Impl.Leaf.Advance
