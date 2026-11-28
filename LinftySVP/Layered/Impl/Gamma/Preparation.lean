import LinftySVP.Layered.Impl.Gamma.Attempt
import LinftySVP.Layered.Impl.Gamma.Sampler

/-! Read the Gamma packet, compute the actual bit length and attempt cap, and
materialize the low-bank arguments of the sampler. -/

noncomputable section
set_option maxRecDepth 12000
namespace LinftySVP.Layered.Main.Impl.Gamma.Preparation
open Algorithm Structured Model Kit Implementation
open Pilot.CoordinateDraw (Params)

def scale (a : Input) := a.n+a.S+payloadBits a+2
def width (a : Input) := 4*(scale a)^2

theorem scale_ge (a : Input) : 10 ≤ scale a := by
  have h : 1 ≤ (a.n+a.S+2)^256 := Nat.one_le_pow _ _ (by omega)
  have b := Nat.mul_le_mul_left (10^20) h
  unfold scale payloadBits
  omega

theorem width_fits (a : Input) {w : Window} (h : stdWidth a ≤ w.width) :
    width a ≤ (w.env 0).width := by
  change 100*(scale a)^6 ≤ w.width at h
  have p := Nat.mul_le_mul (by decide : 4 ≤ 100)
    (Nat.pow_le_pow_right (show 1 ≤ scale a by have := scale_ge a; omega) (by decide : 2 ≤ 6))
  change 4*(scale a)^2 ≤ w.width + _ + 2
  omega

theorem scalar_bounds (a : Input) :
    a.S+2 ≤ width a ∧ 8*a.n+20 ≤ width a ∧
      ClosureThreshold.width a.n a.S+10 ≤ width a ∧ Depth.needed a.n ≤ width a := by
  let t := scale a
  have sq : 10*t ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (scale_ge a)
  have n : a.n ≤ t := by unfold t scale; omega
  have s : a.S+2 ≤ t := by unfold t scale; omega
  have boot : ClosureThreshold.width a.n a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
  have cb : ClosureThreshold.width a.n a.S ≤ t := boot.trans (by unfold t scale; omega)
  have d : depthSearchBound a.n ≤ 304*(a.n+a.S+1)^6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have n' : a.n ≤ (a.n+a.S+1)^6 :=
    (show a.n ≤ a.n+a.S+1 by omega).trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have pow : 1 ≤ (a.n+a.S+1)^6 := Nat.one_le_pow _ _ (by omega)
  have d' : Depth.needed a.n ≤ ClosureThreshold.width a.n a.S := by
    unfold Depth.needed T23ComputedDepth.valueWidth ClosureThreshold.width ClosureThreshold.argument
    omega
  change a.S+2 ≤ 4*t^2 ∧ 8*a.n+20 ≤ 4*t^2 ∧ _+10 ≤ 4*t^2 ∧ _ ≤ 4*t^2
  omega

theorem radixRange {a : Input} {p : ℕ} {ell : ℚ} (hp : PrimeAt a ell p) : 2 ≤ p := by
  have low := (primeLoop_range _ _ _ _ _ _ hp).1
  have two := primeSearchLower_ge_two a.B ell
  omega

theorem rank_pos (a : Input) {p : ℕ} (hp : 2 ≤ p) : 0 < p^a.n-1 := by
  have prom : p ≤ p^a.n := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ p by omega) a.valid.1
  omega

theorem power_width (a : Input) {p : ℕ} (pw : p.size ≤ payloadBits a) :
    addressBits (p^a.n) ≤ (scale a)^2 := by
  let t := scale a
  have d : a.n ≤ t := by unfold t scale; omega
  have q : addressBits p+1 ≤ t := by unfold t scale; change p.size + 1 ≤ _; omega
  have pos : 1 ≤ a.n := a.valid.1
  have product := Nat.mul_le_mul d q
  have pow := Implementation.addressBits_pow_le p a.n
  have eq : a.n*(addressBits p+1) = a.n*addressBits p+a.n := by ring
  rw [eq] at product
  change _ ≤ t^2
  rw [pow_two]
  omega

def rangeInit : Ops := [.add 74 5 10]
def rangeCode : Text := .seq (block rangeInit)
  (.seq (Scalar.power 6 74 75) (.seq (block Range.splitRange) Range.bitCount))
def rangeWrites : Finset ℕ := {70,72,73,74,75,ctl}

local macro "prep_eval" : tactic => `(tactic|
  simp [Scalar.checked,writesIn,evalBlock,Named.Op.lower,bank,Op.instruction,Op.writeAddress,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,show ctl = 256 from rfl, *] <;> omega)

private theorem range_finish {w : Window} {b v : ℕ} {m : Memory}
    (room : 256 < w.hi) (fit : b ≤ (w.env 0).width) (hv : 2 ≤ v) (tw : 2 ≤ b)
    (last : m 75 = (v : ℤ)) (one : m 9 = 1) (word : addressBits v ≤ b) :
    ∃ u, Charge.Steps w b (.seq (block Range.splitRange) Range.bitCount) m u (7+5*Nat.clog 2 (v-1)) ∧
      SameOutside rangeWrites m u ∧
      u 75 = ((v-1 : ℕ) : ℤ) ∧ u 72 = (Nat.clog 2 (v-1) : ℤ) := by
  have e : (v : ℤ)-1 = ((v-1 : ℕ) : ℤ) := by omega
  have e' : ((v-1 : ℕ) : ℤ)-1 = ((v-1-1 : ℕ) : ℤ) := by omega
  have prev : addressBits (v-1) ≤ b := (Nat.size_le_size (Nat.sub_le ..)).trans word
  have ow : bits (1 : ℤ) ≤ b := by change 1 ≤ b; omega
  have tw' : bits (2 : ℤ) ≤ b := tw
  have zw : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have safe : Scalar.checked w.hi b Range.splitRange m := by unfold Range.splitRange; prep_eval
  have touch : writesIn rangeWrites Range.splitRange m := by unfold Range.splitRange rangeWrites; prep_eval
  let z := evalBlock Range.splitRange m
  have keep := evalBlock_frame touch
  have val : z 70 = ((v-1-1 : ℕ) : ℤ) := by unfold z Range.splitRange; prep_eval
  have count : z 72 = 0 := by unfold z Range.splitRange; prep_eval
  have v75 : z 75 = ((v-1 : ℕ) : ℤ) := by unfold z Range.splitRange; prep_eval
  have vx : addressBits (v-1-1) ≤ b := (Nat.size_le_size (Nat.sub_le ..)).trans prev
  have cx : addressBits (0+(v-1-1).size) ≤ b := by
    rw [Nat.zero_add]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans vx
  obtain ⟨u,path,frame,_,ans⟩ := Scalar.bitCount (v-1-1) 0 val count
    ((keep 9 (by decide)).trans one) (by (unfold z Range.splitRange; prep_eval)) room tw fit vx cx
  have eq : Nat.clog 2 (v-1) = (v-1-1).size := Range.clog_eq_size (by omega)
  refine ⟨u,?_,keep.trans (frame.mono (by decide)),(frame 75 (by decide)).trans v75,?_⟩
  · rw [eq,show 7+5*(v-1-1).size = Range.splitRange.length+(5*(v-1-1).size+3) by
      simp [Range.splitRange]; omega]
    exact (safe.block fit).seq path
  · simpa only [eq,Nat.zero_add] using ans

theorem range_run {w : Window} {m : Memory} {n p b : ℕ} (room : 256 < w.hi)
    (fit : b ≤ (w.env 0).width) (hn : 1 ≤ n) (hp : 2 ≤ p) (tw : 2 ≤ b)
    (dim : m 5 = n) (radix : m 6 = p) (one : m 9 = 1) (zero : m 10 = 0)
    (dw : addressBits n ≤ b) (pw : addressBits p ≤ b) (word : addressBits (p^n) ≤ b) :
    ∃ u, Charge.Steps w b rangeCode m u (12+5*n+5*Nat.clog 2 (p^n-1)) ∧
      SameOutside rangeWrites m u ∧
      u 75 = ((p^n-1 : ℕ) : ℤ) ∧ u 72 = (Nat.clog 2 (p^n-1) : ℤ) := by
  have zw : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have safe : Scalar.checked w.hi b rangeInit m := by unfold rangeInit; prep_eval
  have touch : writesIn rangeWrites rangeInit m := by unfold rangeInit rangeWrites; prep_eval
  let t := evalBlock rangeInit m
  have keep := evalBlock_frame touch
  have eq : t 74 = n := by unfold t rangeInit; prep_eval
  obtain ⟨u,path,frame,last⟩ := Scalar.power_run
    (base := (6 : Fin 256)) (exp := (74 : Fin 256)) (dst := (75 : Fin 256))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) room
    (by omega) fit pw dw word ((keep 6 (by decide)).trans radix) eq ((keep 9 (by decide)).trans one)
  have both := keep.trans (frame.mono (by decide : Scalar.powerWrites 74 75 ⊆ rangeWrites))
  have prom : p ≤ p^n := by simpa using Nat.pow_le_pow_right (show 1 ≤ p by omega) hn
  obtain ⟨v,tr,fr,mVal,kVal⟩ :=
    range_finish room fit (hp.trans prom) tw last ((both 9 (by decide)).trans one) word
  refine ⟨v, ?_,both.trans fr,mVal,kVal⟩
  rw [show 12+5*n+5*Nat.clog 2 (p^n-1) = rangeInit.length+(5*n+4+(7+5*Nat.clog 2 (p^n-1))) by
    simp [rangeInit]; omega]
  exact (safe.block fit).seq (path.seq tr)

def workBank := Finset.Icc 3 256

theorem workBank_owned (w : Window) : workBank ⊆ Kit.footprint w := by
  intro i hi
  apply Finset.mem_union_left
  exact Finset.mem_range.mpr (by unfold workBank at hi; have := (Finset.mem_Icc.mp hi).2; omega)

theorem packet_keep {w : Window} {xs : List ℤ} {m u : Memory}
    (packet : PacketData w xs m) (frame : SameOutside workBank m u) : PacketData w xs u := by
  have above := w.above
  have outside (i : ℕ) (hi : 256 < i) : u i = m i := frame i (by simp [workBank]; omega)
  exact ⟨(frame 0 (by decide)).trans packet.base,(frame 1 (by decide)).trans packet.brkReg,
    (frame 2 (by decide)).trans packet.top,(outside 257 (by decide)).trans packet.brk,
    packet.room,(outside w.ptr (by omega)).trans packet.head,
    fun i hi => (outside (w.ptr+1+i) (by omega)).trans (packet.word i hi)⟩

structure Ready (a : Input) (w : Window) (p : ℕ) (m : Memory) : Prop where
  packet : PacketData w (inputWords a.B p) m
  dim : m 5 = a.n
  radix : m 6 = p
  len : m 8 = (inputWords a.B p).length
  one : m 9 = 1
  zero : m 10 = 0
  digitPtr : m 15 = scratchStart w a.n

def prepared : Text := .seq InputSize.code (.seq Attempt.code
  (.seq rangeCode (block Sampler.ops)))
def code : Text := .seq (block headerOps) prepared

theorem body_run {a : Input} {w : Window} {p : ℕ} {m : Memory}
    (data : PacketData w (inputWords a.B p) m)
    (sized : sized w a (Request.gamma p : Request a .gamma).levels (inputWords a.B p))
    (pWidth : p.size ≤ payloadBits a) (hp : 2 ≤ p)
    (dim : m 5 = a.n) (radix : m 6 = p) (length : m 8 = (inputWords a.B p).length)
    (one : m 9 = 1) (zero : m 10 = 0) :
    ∃ u k, Charge.Steps w (width a) prepared m u k ∧ k ≤ 1000*(scale a)^2 ∧
      SameOutside workBank m u ∧ Ready a w p u ∧
      (let c := Sampler.params a p (rank_pos a hp)
       Pilot.CoordinateDraw.pre c (c.m,c.r) (Heap.slice Sampler.footprint u)) := by
  let b := width a
  let t := scale a
  have large : 10 ≤ t := scale_ge a
  have fit : b ≤ (w.env 0).width := width_fits a sized.2
  have ⟨minSize,minRoot,minCalls,minDepth⟩ := scalar_bounds a
  have above := w.above
  have space := scratch_fits sized
  have room : 256 < w.hi := by have := data.room; omega
  obtain ⟨u,i,path,cost,f1,hs⟩ := InputSize.run data dim one zero length minSize fit
  have sPos : 0 < a.S := by
    have eq : a.S = _ := InputSize.size_eq a.B
    omega
  obtain ⟨x,j,mid,extra,f2,attempts⟩ := Attempt.run a.valid.1 sPos room fit minDepth minRoot minCalls
    ((f1 5 (by decide)).trans dim) hs ((f1 9 (by decide)).trans one) ((f1 10 (by decide)).trans zero)
  have bEq : b = 4*t^2 := rfl
  have bPow := power_width a pWidth
  have bLe : t^2 ≤ b := Nat.le_mul_of_pos_left _ (by decide : 0 < 4)
  have bN : addressBits a.n ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have bP : addressBits p ≤ b := pWidth.trans (by
    have hp : payloadBits a ≤ t := by unfold t scale; omega
    have ht := Nat.le_self_pow (by decide : 2 ≠ 0) t
    omega)
  have before := (f1.mono (by decide : InputSize.writes ⊆ workBank)).trans
    (f2.mono (by decide : Attempt.writes ⊆ workBank))
  have stay (i : ℕ) (hi : i < 66) : x i = m i :=
    (f2 i (by simp [Attempt.writes]; omega)).trans (f1 i (by
      simp [InputSize.writes,show ctl = 256 from rfl]; omega))
  obtain ⟨y,range,f3,m75,m72⟩ := range_run room fit a.valid.1 hp (by omega)
    ((stay 5 (by decide)).trans dim) ((stay 6 (by decide)).trans radix)
    ((stay 9 (by decide)).trans one) ((stay 10 (by decide)).trans zero) bN bP (bPow.trans bLe)
  have keep := before.trans (f3.mono (by decide : rangeWrites ⊆ workBank))
  have made (i : ℕ) (hi : i < 66) : y i = m i :=
    (f3 i (by simp [rangeWrites,show ctl = 256 from rfl]; omega)).trans (stay i hi)
  have packet := packet_keep data keep
  have rwidth : addressBits (p^a.n-1) ≤ b := ((Nat.size_le_size (Nat.sub_le ..)).trans bPow).trans bLe
  have awidth := ((ClosureThreshold.attempts_width a.n a.S).trans (show _ ≤ b by omega)).trans fit
  have inputs : Sampler.Input a w p y :=
    ⟨packet.base,(made 5 (by decide)).trans dim,(made 8 (by decide)).trans length,
      (made 9 (by decide)).trans one,(made 10 (by decide)).trans zero,m75,m72,
      (f3 68 (by decide)).trans attempts,by omega⟩
  obtain ⟨setup,fs,digit,draw⟩ := Sampler.initialize_run (b := b) (rank_pos a hp) inputs (rwidth.trans fit) awidth
  have after := keep.trans (fs.mono (by decide : Sampler.writes ⊆ workBank))
  refine ⟨_,_,path.seq (mid.seq (range.seq setup)),?_,after,?_,draw⟩
  · have c : Nat.clog 2 (p^a.n-1) ≤ t^2 :=
      (Nat.clog_le_of_le_pow (Nat.lt_size_self _).le).trans
        ((Nat.size_le_size (Nat.sub_le ..)).trans bPow)
    have ht := Nat.le_self_pow (by decide : 2 ≠ 0) t
    have sizeT : a.S ≤ t := by unfold t scale; omega
    have dimT : a.n ≤ t := by unfold t scale; omega
    change i+(j+(12+5*a.n+5*Nat.clog 2 (p^a.n-1)+24)) ≤ 1000*t^2
    change j ≤ 100*(4*t^2+20) at extra
    omega
  · exact ⟨packet_keep data after,(fs 5 (by decide)).trans inputs.dim,
      (fs 6 (by decide)).trans ((made 6 (by decide)).trans radix),
      (fs 8 (by decide)).trans inputs.len,(fs 9 (by decide)).trans inputs.one,
      (fs 10 (by decide)).trans inputs.zero,digit⟩

end LinftySVP.Layered.Main.Impl.Gamma.Preparation
