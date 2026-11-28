import LinftySVP.Layered.Impl.Leaf.InputScalars
import LinftySVP.Layered.Impl.Leaf.Retry
import LinftySVP.Layered.Impl.Leaf.Modulus
import LinftySVP.Layered.Impl.Leaf.Charge
import LinftySVP.Layered.Impl.Leaf.Sampling

/-! Assemble the exact proposal and retention parameters before the first
proposal. The original wire packet is retained. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.SamplingSetup

open Algorithm Structured Model Kit Parameters ReduceBasis
open private retries_fit from LinftySVP.Layered.Impl.Prime.Original

private def stashAttempts : Ops := [.const 5 0,.add 155 32 5]
private def literals : Ops := [.const 3 1,.const 4 2,.const 5 0]
private def copyRetention : Ops := [.add 156 10 5,.add 157 11 5,.add 30 11 5]
private def copyWidth : Ops := [.add 158 31 5]
private def install : Ops := [.add 4 66 5,.add 32 155 5]

def fromScalars : Text :=
  .seq (block literals) (.seq countCode (.seq (block copyRetention)
    (.seq (Prime.Prepare.clogOf 30 31) (.seq (block copyWidth)
      (.seq modulusCode (block install))))))

private def X (a : Input) := a.n+a.S+payloadBits a+2
def bound (a : Input) := 100*(X a)^3

private theorem bound_width {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    2*bound a+2 ≤ (w.env 0).width := by
  let x := X a
  have px : 2 ≤ x := by unfold x X; omega
  have hp : 8 ≤ x^3 := Nat.pow_le_pow_left px 3
  have pow : 4*x^3 ≤ x^6 := by
    calc 4*x^3 ≤ x^3*x^3 := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  change 100*x^6 ≤ w.width at fit
  change 2*(100*x^3)+2 ≤ w.width+addressBits (max w.hi 0)+2
  omega

private theorem small_payload {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    payloadBits a ≤ (w.env 0).width :=
  (payload_fits_word a).trans (fit.trans (by dsimp [Window.env]; omega))

private theorem threshold_width (a : Input) :
    Implementation.ClosureThreshold.width a.n a.S ≤ payloadBits a := by
  unfold payloadBits bootstrapBits
  omega

private theorem bounds {a : Input} {d : GridData a.n} {c : Vec a.n} {w : Window} {m : Memory}
    (data : InputScalars.Ready a w d c m) :
    CountWidths a.n (bound a) ∧ bits (proposalModulus d : ℤ) ≤ bound a := by
  let x := X a
  let A := payloadBits a
  let n := a.n
  let j := treeDepth n
  have xp : 2 ≤ x := by dsimp [x,X]; omega
  have nx : n ≤ x := by dsimp [n,x,X]; omega
  have ax : A+2 ≤ x := by dsimp [x,A,X]; omega
  have h := InputScalars.bound_le a
  have wp := data.paddedWord
  have wa := data.widthNumWord
  have wi := (Implementation.ClosureThreshold.N_width a.n a.S).trans (threshold_width a)
  have wn := InputScalars.dim_word a
  have hP : bits (paddedNum n j : ℤ) ≤ 64*x := wp.trans (by omega)
  have hA : bits (widthNum n j : ℤ) ≤ 64*x := wa.trans (by omega)
  have both (v : ℕ) (hv : bits (v : ℤ) ≤ 64*x) : bits ((v^n : ℕ) : ℤ) ≤ 64*x^2+1 := by
    have hx := Nat.mul_le_mul nx hv
    have e : x*(64*x) = 64*x^2 := by ring
    rw [e] at hx
    apply (Implementation.addressBits_pow_le v n).trans
    change n*bits (v : ℤ)+1 ≤ _
    omega
  have h1 := both (paddedNum n j) hP
  have h2 := both (widthNum n j) hA
  have h3 : bits (countNum n j : ℤ) ≤ A+(64*x^2+1) := by
    unfold countNum
    rw [Nat.cast_mul]
    exact (Random.bits_mul_le _ _).trans (Nat.add_le_add wi h1)
  have x2 : x ≤ x^2 := Nat.le_self_pow (by decide) _
  have x3 : x^2 ≤ x^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have x3pos : 1 ≤ x^3 := Nat.one_le_pow _ _ (by omega)
  have cW := data.centerWidth
  have radix : bits (((2*halfSide d).toNat : ℕ) : ℤ) ≤ 90*x := by
    have two : bits (2 : ℤ) = 2 := by decide
    have w : bits (2*halfSide d) ≤ 7*InputScalars.bound a+10 :=
      (Random.bits_mul_le _ _).trans (by rw [two]; omega)
    exact (cast_bits_le (by omega)).trans (w.trans (by omega))
  have hM : bits (proposalModulus d : ℤ) ≤ 90*x^2+1 := by
    unfold proposalModulus
    have hx := Nat.mul_le_mul nx radix
    have e : x*(90*x) = 90*x^2 := by ring
    rw [e] at hx
    exact (Implementation.addressBits_pow_le _ _).trans (by
      change n*bits (((2*halfSide d).toNat : ℕ) : ℤ)+1 ≤ _
      omega)
  refine ⟨⟨wn.trans ?_,wi.trans ?_,hA.trans ?_,hP.trans ?_,h1.trans ?_,h3.trans ?_,h2.trans ?_⟩,hM.trans ?_⟩ <;>
    change _ ≤ 100*x^3 <;> omega

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "sampler_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    stashAttempts,literals,copyRetention,copyWidth,install,evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bankAddr,Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,
    Finsupp.update_apply,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,Finset.mem_singleton,
    ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem stash_path {w : Window} {m : Memory} {r : ℕ}
    (room : 256 < w.hi) (retry : m 32 = r) (rw : bits (r : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock stashAttempts m
    Steps w (block stashAttempts) m u 2 ∧ SameOutside {5,155} m u ∧ u 155 = r := by
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  exact ⟨Steps.block _ (by sampler_eval),evalBlock_frame (by sampler_eval),by sampler_eval⟩

private theorem literal_path {w : Window} {m : Memory} (room : 256 < w.hi) :
    let u := evalBlock literals m
    Steps w (block literals) m u 3 ∧ SameOutside {3,4,5} m u ∧ u 3 = 1 ∧ u 4 = 2 ∧ u 5 = 0 := by
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  refine ⟨Steps.block _ (by sampler_eval),evalBlock_frame (by sampler_eval),?_,?_,?_⟩ <;> sampler_eval

private theorem copy_retention_path {w : Window} {m : Memory} {p : ℚ} {B : ℕ}
    (pair : Rational.Pair m 10 p) (zero : m 5 = 0) (words : Rational.Width p B)
    (room : 256 < w.hi) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock copyRetention m
    Steps w (block copyRetention) m u 3 ∧ SameOutside {30,156,157} m u ∧
      Rational.Pair u 156 p ∧ u 30 = p.den := by
  have x := pair.num
  have y : m 11 = _ := pair.den
  have xn := words.num
  have yn := words.den
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨Steps.block _ (by sampler_eval),evalBlock_frame (by sampler_eval),⟨?_,?_⟩,?_⟩ <;> sampler_eval

private theorem copy_width_path {w : Window} {m : Memory} {k : ℕ}
    (input : m 31 = k) (zero : m 5 = 0) (word : bits (k : ℤ) ≤ (w.env 0).width)
    (room : 256 < w.hi) :
    let u := evalBlock copyWidth m
    Steps w (block copyWidth) m u 1 ∧ SameOutside {158} m u ∧ u 158 = k := by
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  exact ⟨Steps.block _ (by sampler_eval),evalBlock_frame (by sampler_eval),by sampler_eval⟩

private theorem install_path {w : Window} {m : Memory} {n r : ℕ}
    (left : m 66 = n) (tries : m 155 = r) (zero : m 5 = 0)
    (nw : bits (n : ℤ) ≤ (w.env 0).width) (rw : bits (r : ℤ) ≤ (w.env 0).width)
    (room : 256 < w.hi) :
    let u := evalBlock install m
    Steps w (block install) m u 2 ∧ SameOutside {4,32} m u ∧ u 4 = n ∧ u 32 = r := by
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨Steps.block _ (by sampler_eval),evalBlock_frame (by sampler_eval),?_,?_⟩ <;> sampler_eval

structure Config (a : Input) (w : Window) (d : GridData a.n) (c : Vec a.n) (m : Memory) : Prop where
  packet : PacketData w (Request.leaf d c : Request a .leaf).payload m
  dim : m 27 = a.n
  empty : m 9 = 0
  left : m 4 = (⌈proposals d⌉₊ : ℤ)
  draw : Sampling.Args (proposalModulus d) (attempts a.n a.S) m
  retention : Rational.Pair m 156 (Leaf.retention d)
  retentionWidth : m 158 = Nat.clog 2 (Leaf.retention d).den
  center : m 47 = halfSide d
  radix : m 46 = 2*halfSide d
  radius : Rational.Pair m 57 (Leaf.radius d)
  delta : Rational.Pair m 48 d.delta

private def stages : Finset ℕ := {3,4,5,30,32,156,157,158} ∪ countWrites ∪ {31,38,39,256} ∪ modulusWrites

def finishBound (a : Input) (d : GridData a.n) :=
  100+27*a.n.size+30*(2*bound a+2)+5*Nat.clog 2 (retention d).den+5*Nat.clog 2 (proposalModulus d)

theorem from_scalars_path {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory} {r : Reduction}
    (scalars : InputScalars.Ready a w d c m) (node : NodeAt r a d 0 c)
    (intensity : m 74 = N a.n) (retry : m 155 = attempts a.n a.S) (fit : stdWidth a ≤ w.width) :
    ∃ u k, Steps w fromScalars m u k ∧ k ≤ finishBound a d ∧ SameOutside (footprint w) m u ∧ Config a w d c u := by
  have room : 256 < w.hi := by have := w.above; have := scalars.packet.room; omega
  have wide := bound_width fit
  obtain ⟨countW,proposalW⟩ := bounds scalars
  obtain ⟨init,ff,one,two,zero⟩ := literal_path (w := w) (m := m) room
  have input : CountArgs d (evalBlock literals m) :=
    ⟨(ff 27 (by decide)).trans scalars.dim,two,(ff 74 (by decide)).trans intensity,
      (ff 82 (by decide)).trans scalars.numerator,(ff 124 (by decide)).trans scalars.padded⟩
  obtain ⟨u,i,count,ic,frame,left,coin,word⟩ :=
    count_path input countW a.valid.1 (mesh_positive node).1 room wide
  have c0 := (frame 5 (by decide)).trans zero
  obtain ⟨stash,sf,coin',den⟩ := copy_retention_path coin c0 word room wide
  have first (i : ℕ) (h0 : i ∉ ({3,4,5} : Finset ℕ)) (h₁ : i ∉ countWrites)
      (h₂ : i ∉ ({30,156,157} : Finset ℕ)) :=
    ((sf i h₂).trans (frame i h₁)).trans (ff i h0)
  have lit1 := (sf 3 (by decide)).trans ((frame 3 (by decide)).trans one)
  have lit2 := (sf 4 (by decide)).trans ((frame 4 (by decide)).trans two)
  have lit0 := (sf 5 (by decide)).trans c0
  obtain ⟨v,j,width,jc,wf,widthWord⟩ := sampler_width_path (retention d).den_pos den lit1 lit2 lit0 room (word.den.trans wide)
  have w0 := (wf 5 (by decide)).trans lit0
  have widthFits : bits (Nat.clog 2 (retention d).den : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := (retention d).den)).le)).trans
      (word.den.trans wide)
  obtain ⟨saveW,kf,word'⟩ := copy_width_path widthWord w0 widthFits room
  have previous (i : ℕ) (a : i ∉ ({31,38,39,256} : Finset ℕ)) (b : i ∉ ({158} : Finset ℕ)) :=
    (kf i b).trans (wf i a)
  have nw : bits (a.n : ℤ) ≤ (w.env 0).width :=
    countW.dim.trans (by omega)
  obtain ⟨z,k,power,kc,pf,modulus,log⟩ := proposal_modulus_path node
    ((previous 27 (by decide) (by decide)).trans ((first 27 (by decide) (by decide) (by decide)).trans scalars.dim))
    ((previous 46 (by decide) (by decide)).trans ((first 46 (by decide) (by decide) (by decide)).trans scalars.radix))
    ((previous 3 (by decide) (by decide)).trans lit1)
    ((previous 4 (by decide) (by decide)).trans lit2)
    ((previous 5 (by decide) (by decide)).trans lit0) (proposalW.trans (by omega)) nw room
  have remaining := (pf 66 (by decide)).trans ((previous 66 (by decide) (by decide)).trans ((sf 66 (by decide)).trans left))
  have rZ := (pf 155 (by decide)).trans ((previous 155 (by decide) (by decide)).trans
    ((first 155 (by decide) (by decide) (by decide)).trans retry))
  have rw : bits (attempts a.n a.S : ℤ) ≤ (w.env 0).width :=
    retries_fit a w fit
  have lw : bits (⌈proposals d⌉₊ : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (count_lt_listCap node).le).trans
      ((Implementation.ClosureThreshold.Lmax_width a.n a.S).trans ((threshold_width a).trans (small_payload fit)))
  obtain ⟨last,lf,count',retry'⟩ := install_path remaining rZ
    ((pf 5 (by decide)).trans ((previous 5 (by decide) (by decide)).trans lit0)) lw rw room
  have frameAll : SameOutside stages m (evalBlock install z) :=
    (((((ff.mono (by decide : ({3,4,5}:Finset ℕ) ⊆ stages)).trans (frame.mono (by decide))).trans
      (sf.mono (by decide))).trans (wf.mono (by decide))).trans (kf.mono (by decide))).trans
      ((pf.mono (by decide)).trans (lf.mono (by decide)))
  have noData : stages ⊆ InputScalars.scratch := by decide
  have keep := frameAll.mono noData
  have domain : InputScalars.scratch ⊆ footprint w := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [InputScalars.scratch] at hi; omega))
  refine ⟨_,3+(i+(3+(j+(1+(k+2))))),init.seq (count.seq (stash.seq (width.seq (saveW.seq (power.seq last))))),
    ?_,keep.mono domain,?_⟩
  · unfold finishBound
    omega
  · refine ⟨InputScalars.packet_keep scalars.packet keep,
      (frameAll 27 (by decide)).trans scalars.dim,(frameAll 9 (by decide)).trans scalars.count,count',
      ⟨(lf 30 (by decide)).trans modulus,(lf 31 (by decide)).trans log,retry'⟩,
      ⟨?_,?_⟩,?_,(frameAll 47 (by decide)).trans scalars.center,(frameAll 46 (by decide)).trans scalars.radix,
      ⟨(frameAll 57 (by decide)).trans scalars.radiusWords.num,(frameAll 58 (by decide)).trans scalars.radiusWords.den⟩,
      ⟨(frameAll 48 (by decide)).trans scalars.delta.num,(frameAll 49 (by decide)).trans scalars.delta.den⟩⟩
    · exact (lf 156 (by decide)).trans ((pf 156 (by decide)).trans
        ((previous 156 (by decide) (by decide)).trans coin'.num))
    · exact (lf 157 (by decide)).trans ((pf 157 (by decide)).trans
        ((previous 157 (by decide) (by decide)).trans coin'.den))
    · exact (lf 158 (by decide)).trans ((pf 158 (by decide)).trans word')

end LinftySVP.Layered.Main.Impl.Leaf.SamplingSetup
