import LinftySVP.Layered.Impl.Leaf.ProposalCount
import LinftySVP.Layered.Impl.Prime.Size

/-! Produce the exact modulus and binary digit count for the proposal draw. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Parameters

open Algorithm Structured Model Kit

private def saveModulus : Ops := [.add 30 42 44]
def modulusCode : Text := .seq (powerFrom 46) (.seq (block saveModulus) (Prime.Prepare.clogOf 30 31))
def modulusWrites : Finset ℕ := powerWrites ∪ {30,31,38,39,256}

private theorem clog_pred {b : ℕ} (pos : 0 < b) : Nat.clog 2 b = (b-1).size := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self (b-1); omega)
  · exact Nat.size_le.mpr (by have := Nat.le_pow_clog (by decide : 1 < 2) b; omega)

theorem sampler_width_path {w : Window} {m : Memory} {b : ℕ}
    (pos : 0 < b) (arg : m 30 = b) (one : m 3 = 1) (two : m 4 = 2) (zero : m 5 = 0)
    (room : ctl < w.hi) (width : bits (b : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (Prime.Prepare.clogOf 30 31) m u k ∧ k ≤ 11+5*Nat.clog 2 b ∧
      SameOutside {31,38,39,256} m u ∧ u 31 = (Nat.clog 2 b : ℕ) := by
  have bankRoom : 256 < w.hi := room
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have wx : addressBits b ≤ (w.env 0).width := width
  let t := m.update 39 ((b : ℤ)-1)
  have start : Steps w (.atom (.sub 39 30 3)) m t 1 := by
    have x := Steps.atom (w := w) (m := m) (.sub 39 30 3) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,arg,one,w1,wx]; omega)
    simpa [t,Named.Op.lower,bank,Op.eval,arg,one] using x
  have value : t 39 = (b-1 : ℕ) := by
    simp [t,Nat.cast_sub (show 1 ≤ b by omega)]
  obtain ⟨u,k,loop,cost,frame,out⟩ := Prime.Prepare.size_path (w := w) 39 31 (by decide) (by decide)
    (by decide) room w2 t (by simp [t,Finsupp.update_apply,zero]) (by simp [t,Finsupp.update_apply,one])
    (by simp [t,Finsupp.update_apply,two]) (value ▸ (cast_bits_le (Nat.sub_le b 1)).trans width)
  have eq : (t 39).natAbs.size = Nat.clog 2 b := by rw [value,Int.natAbs_natCast,clog_pred pos]
  change k ≤ 5*(t 39).natAbs.size+10 at cost
  change u 31 = ((t 39).natAbs.size : ℕ) at out
  rw [eq] at cost out
  have keep : SameOutside ({31,38,39,256} : Finset ℕ) m t :=
    (SameOutside.refl _ _).update (by decide) _
  exact ⟨u,1+k,start.seq loop,by omega,keep.trans (frame.mono (by decide)),out⟩

theorem proposal_modulus_path {r a d c} (node : NodeAt r a d 0 c)
    {w : Window} {m : Memory} (dim : m 27 = a.n) (radix : m 46 = 2*halfSide d)
    (one : m 3 = 1) (two : m 4 = 2) (zero : m 5 = 0)
    (width : bits (proposalModulus d : ℤ) ≤ (w.env 0).width)
    (dimension : bits (a.n : ℤ) ≤ (w.env 0).width) (room : ctl < w.hi) :
    ∃ u k, Steps w modulusCode m u k ∧
      k ≤ 19+9*a.n.size+5*Nat.clog 2 (proposalModulus d) ∧ SameOutside modulusWrites m u ∧
      u 30 = proposalModulus d ∧ u 31 = (Nat.clog 2 (proposalModulus d) : ℕ) := by
  let b := (2*halfSide d).toNat
  have npos : 0 < a.n := a.valid.1
  have pp := proposalModulus_positive node
  have bpos : 0 < b := by
    by_contra! hb
    have hz : b = 0 := by omega
    change 0 < b^a.n at pp
    rw [hz,zero_pow npos.ne'] at pp
    omega
  have eq : (b : ℤ) = 2*halfSide d := by
    dsimp [b] at bpos ⊢
    exact Int.toNat_of_nonneg (by omega)
  have wb : bits (b : ℤ) ≤ (w.env 0).width := by
    apply (cast_bits_le _).trans width
    change b ≤ b^a.n
    exact Nat.le_self_pow npos.ne' _
  have bankRoom : 256 < w.hi := room
  obtain ⟨v,i,first,bi,keep,value,z⟩ := power_from_path 46 (by decide) (radix.trans eq.symm) dim two bpos
    dimension wb width room
  have zeroWord : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have val : v 42 = proposalModulus d := value
  have wd : addressBits (proposalModulus d) ≤ (w.env 0).width := width
  have safe : safeBlock w saveModulus v := by
    simp [saveModulus,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,z,val,wd,zeroWord]
    omega
  let x := evalBlock saveModulus v
  have result : x 30 = proposalModulus d := by
    simp [x,saveModulus,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,z,val]
  have frame : SameOutside ({30} : Finset ℕ) v x := by
    apply evalBlock_frame
    simp [saveModulus,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have before (i : ℕ) (h₁ : i ∉ ({30} : Finset ℕ)) (h₂ : i ∉ powerWrites) :
      x i = m i := (frame i h₁).trans (keep i h₂)
  obtain ⟨u,j,next,bj,keep',log⟩ := sampler_width_path pp result
    ((before 3 (by decide) (by decide)).trans one) ((before 4 (by decide) (by decide)).trans two)
    ((before 5 (by decide) (by decide)).trans zero) room width
  refine ⟨u,i+(1+j),first.seq ((Steps.block _ safe).seq next),by omega,
    ((keep.mono (by decide : powerWrites ⊆ modulusWrites)).trans (frame.mono (by decide))).trans
      (keep'.mono (by decide)),(keep' 30 (by decide)).trans result,log⟩

end LinftySVP.Layered.Main.Impl.Leaf.Parameters
