import LinftySVP.Layered.Impl.Leaf.MeasuredScalars
import LinftySVP.Layered.Impl.Leaf.MeasuredSampling

/-! Measure retention normalization from the counted tree-width powers.
The proposal and retention logarithm loops retain their exact bounds. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredCount

open Algorithm Structured Model Kit Parameters ReduceBasis
open SamplingSetup (Config fromScalars)
open private SamplingSetup.bounds SamplingSetup.bound_width SamplingSetup.threshold_width SamplingSetup.small_payload
  SamplingSetup.literals SamplingSetup.copyRetention SamplingSetup.copyWidth SamplingSetup.install SamplingSetup.stages
  SamplingSetup.literal_path SamplingSetup.copy_retention_path SamplingSetup.copy_width_path SamplingSetup.install_path
  from LinftySVP.Layered.Impl.Leaf.SamplingSetup
open private MeasuredDraw.depth_words from LinftySVP.Layered.Impl.Leaf.MeasuredDraw
open private MeasuredInverse.power_succ_mul from LinftySVP.Layered.Impl.Leaf.MeasuredInverse
open private retries_fit from LinftySVP.Layered.Impl.Prime.Original

def words (a : Input) := min (SamplingSetup.bound a) (10^9*a.X^7)

def fuel (a : Input) (d : GridData a.n) :=
  100+27*a.n.size+30*(2*words a+2)+5*Nat.clog 2 (retention d).den+5*Nat.clog 2 (proposalModulus d)

private theorem measured (a : Input) : CountWidths a.n (10^9*a.X^7) := by
  let n := a.n
  let X := a.X
  let W := MeasuredDraw.depthBits a
  let j := treeDepth n
  have deep := MeasuredDraw.depth_words a
  have nn : n ≤ X := by unfold n X Input.X; omega
  have h : W ≤ 10^7*X^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (by decide : 6 ≤ 7))
  have k := Nat.mul_le_mul_right W nn
  change _ ≤ X*(10^7*X^6) at k
  rw [MeasuredInverse.power_succ_mul] at k
  have one := Nat.one_le_pow 7 X a.positive
  have m : (n:ℤ).natAbs.size ≤ X^7 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (nn.trans (Nat.le_self_pow (by decide) X))
  have p : bits ((paddedNum n j^n : ℕ):ℤ) ≤ n*W+1 :=
    (Implementation.addressBits_pow_le _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ deep.2.2.1) 1)
  have q : bits (countDen n j : ℤ) ≤ n*W+1 :=
    (Implementation.addressBits_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ deep.1) 1)
  have b : bits (countNum n j : ℤ) ≤ W+(n*W+1) := by
    unfold countNum
    rw [Nat.cast_mul]
    exact (Random.bits_mul_le _ _).trans (Nat.add_le_add deep.2.2.2 p)
  have wt : W ≤ 10^9*X^7 := by norm_num1 at h ⊢; omega
  have pw : W+(n*W+1) ≤ 10^9*X^7 := by norm_num1 at h k ⊢; omega
  exact ⟨m.trans (Nat.le_mul_of_pos_left _ (by decide)),deep.2.2.2.trans wt,deep.1.trans wt,
    deep.2.2.1.trans wt,p.trans ((Nat.le_add_left _ _).trans pw),b.trans pw,q.trans ((Nat.le_add_left _ _).trans pw)⟩

private theorem widths {a : Input} (x : CountWidths a.n (SamplingSetup.bound a)) : CountWidths a.n (words a) := by
  have y := measured a
  exact ⟨le_min x.dim y.dim,le_min x.intensity y.intensity,le_min x.original y.original,le_min x.padded y.padded,
    le_min x.paddedPower y.paddedPower,le_min x.countNumerator y.countNumerator,
    le_min x.countDenominator y.countDenominator⟩

theorem path {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory} {r : Reduction}
    (scalars : InputScalars.Ready a w d c m) (node : NodeAt r a d 0 c)
    (intensity : m 74 = N a.n) (retry : m 155 = attempts a.n a.S) (fit : stdWidth a ≤ w.width) :
    ∃ u k, Steps w fromScalars m u k ∧ k ≤ fuel a d ∧ SameOutside (footprint w) m u ∧ Config a w d c u := by
  have room : 256 < w.hi := by have := w.above; have := scalars.packet.room; omega
  have wide := SamplingSetup.bound_width fit
  have sub : words a ≤ SamplingSetup.bound a := min_le_left ..
  have fitWords : 2*words a+2 ≤ (w.env 0).width := by omega
  obtain ⟨raw,proposalW⟩ := SamplingSetup.bounds scalars
  have countW := widths raw
  obtain ⟨init,ff,one,two,zero⟩ := SamplingSetup.literal_path (w := w) (m := m) room
  have input : CountArgs d (evalBlock SamplingSetup.literals m) :=
    ⟨(ff 27 (by decide)).trans scalars.dim,two,(ff 74 (by decide)).trans intensity,
      (ff 82 (by decide)).trans scalars.numerator,(ff 124 (by decide)).trans scalars.padded⟩
  obtain ⟨u,i,count,ic,frame,left,coin,word⟩ :=
    count_path input countW a.valid.1 (mesh_positive node).1 room fitWords
  have c0 := (frame 5 (by decide)).trans zero
  obtain ⟨stash,sf,coin',den⟩ := SamplingSetup.copy_retention_path coin c0 word room fitWords
  have first (i : ℕ) (h0 : i ∉ ({3,4,5} : Finset ℕ)) (h₁ : i ∉ countWrites)
      (h₂ : i ∉ ({30,156,157} : Finset ℕ)) :=
    ((sf i h₂).trans (frame i h₁)).trans (ff i h0)
  have lit1 := (sf 3 (by decide)).trans ((frame 3 (by decide)).trans one)
  have lit2 := (sf 4 (by decide)).trans ((frame 4 (by decide)).trans two)
  have lit0 := (sf 5 (by decide)).trans c0
  obtain ⟨v,j,width,jc,wf,widthWord⟩ := sampler_width_path (retention d).den_pos den lit1 lit2 lit0 room (word.den.trans fitWords)
  have w0 := (wf 5 (by decide)).trans lit0
  have widthFits : bits (Nat.clog 2 (retention d).den : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := (retention d).den)).le)).trans
      (word.den.trans fitWords)
  obtain ⟨saveW,kf,word'⟩ := SamplingSetup.copy_width_path widthWord w0 widthFits room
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
      ((Implementation.ClosureThreshold.Lmax_width a.n a.S).trans ((SamplingSetup.threshold_width a).trans (SamplingSetup.small_payload fit)))
  obtain ⟨last,lf,count',retry'⟩ := SamplingSetup.install_path remaining rZ
    ((pf 5 (by decide)).trans ((previous 5 (by decide) (by decide)).trans lit0)) lw rw room
  have frameAll : SameOutside SamplingSetup.stages m (evalBlock SamplingSetup.install z) :=
    (((((ff.mono (by decide : ({3,4,5}:Finset ℕ) ⊆ SamplingSetup.stages)).trans (frame.mono (by decide))).trans
      (sf.mono (by decide))).trans (wf.mono (by decide))).trans (kf.mono (by decide))).trans
      ((pf.mono (by decide)).trans (lf.mono (by decide)))
  have noData : SamplingSetup.stages ⊆ InputScalars.scratch := by decide
  have keep := frameAll.mono noData
  have domain : InputScalars.scratch ⊆ footprint w := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [InputScalars.scratch] at hi; omega))
  refine ⟨_,3+(i+(3+(j+(1+(k+2))))),init.seq (count.seq (stash.seq (width.seq (saveW.seq (power.seq last))))),
    ?_,keep.mono domain,?_⟩
  · unfold fuel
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

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredCount
