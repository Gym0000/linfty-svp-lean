import LinftySVP.Layered.Impl.Grid.Success
import LinftySVP.Layered.Impl.Grid.Sharp

/-! Pay the entire successful post-sampler path using one of the actual
frozen success charges. This includes the mesh copy in root mode. -/
namespace LinftySVP.Layered.Main.Impl.Grid.SuccessFee
open Algorithm Structured Model Kit

theorem copied_length {n} (d : GridData n) : (PublishPrefix.copied d).length=4+n+2*n*n := by
  have len : (wordsB d.gamma.basis).length=1+2*n*n := by
    change ((n:ℤ)::Gamma.InputSize.fractionWords d.gamma.basis).length=_
    simp [Gamma.InputSize.fraction_length,Nat.add_comm]
  simp [PublishPrefix.copied,wordsQ,gammaWords,len]; omega

private theorem count {n} (d : GridData n) (T : ℕ) :
    Success.fuel d (Bounds.budget n T) ≤ 10^5*(n+2)^10*(T+1) := by
  simp only [Success.fuel,Vectors.fuel,Vectors.vectorSteps,Publish.fuel,copied_length,
    SuccessBounds.K,Nat.size_pow,Bounds.budget]
  ring_nf; omega

theorem paid (a : Input) (d : GridData a.n) :
    Success.fuel d (Bounds.budget a.n (Sharp.width a)) ≤ overhead a.n a.S := by
  let X := a.X
  have s := Initial.size_pos a
  have n : a.n+2 ≤ X := by unfold X Input.X; omega
  have one : 1 ≤ X^94 := Nat.one_le_pow _ _ a.positive
  have bound : Sharp.width a+1 ≤ (10^30+1)*X^94 := by change 10^30*X^94+1 ≤ _; rw [Nat.add_mul]; omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (10^5) (Nat.pow_le_pow_left n 10)) bound
  apply (count ..).trans (h.trans ?_)
  change 10^5*X^10*((10^30+1)*X^94) ≤ 10^60*X^128
  calc
    _ = (10^5*(10^30+1))*(X^10*X^94) := mul_mul_mul_comm _ _ _ _
    _ ≤ 10^60*X^128 := by
      rw [← pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right a.positive (by decide))

theorem physical {a : Input} {w : Window} {m : Memory} {mode : Mode} {d : GridData a.n}
    (nz : d.gamma.basis.det≠0) (v : Vectors.Bases) (k : ℕ) (hw : stdWidth a ≤ w.width)
    (rank : k<(period d)^a.n) (tag : m 239=((k+1:ℕ):ℤ))
    (bounds : Bounds.Inputs d (Sharp.width a)) (room : Vectors.Room w a.n v)
    (alloc : Layout.scratch w a.B mode d ≤ v.basis)
    (space : w.ptr+2+(PublishPrefix.headWords mode d).length+2*a.n ≤ v.digits)
    (width : ∀ z ∈ PublishPrefix.headWords mode d, bits z ≤ (w.env 0).width)
    (input : Success.Entry (a := a) (mode := mode) (Gram.form d a.valid.1 nz) v w m) :
    ∃ u g, Steps w Machine.success m u g ∧ g ≤ overhead a.n a.S ∧
      SameOutside (footprint w) m u ∧ PacketData w (resultWords mode d (point d k)) u := by
  have hB : Bounds.budget a.n (Sharp.width a) ≤ Bounds.budget a.n (payloadBits a) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Sharp.fits_payload a) 1)
  obtain ⟨full,word⟩ := SuccessBounds.window hw
  have small : (SuccessBounds.K a.n (Bounds.budget a.n (Sharp.width a))).size ≤ (w.env 0).width := by
    simp only [SuccessBounds.K,Nat.size_pow] at word ⊢; omega
  obtain ⟨u,g,path,num,frame,out⟩ := Success.run nz v k _ rank tag bounds room alloc space width input (by omega) small
  exact ⟨u,g,path,num.trans (paid a d),frame,out⟩

end LinftySVP.Layered.Main.Impl.Grid.SuccessFee
