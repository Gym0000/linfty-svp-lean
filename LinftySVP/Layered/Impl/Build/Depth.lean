import LinftySVP.Layered.Impl.Parse
import LinftySVP.Layered.Impl.Build.Layout

/-! The merge radius uses absolute tree depth, including for an entry below the root.
Run the same integer comparison loop used by the public parser in the caller's own window. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit

open private Parse.getDepth Parse.depthCells Parse.depthExponent Parse.start_depth Parse.depth_loop
  from LinftySVP.Layered.Impl.Parse

def readDepth : Text := Parse.getDepth

private theorem depth_width (x : Ctx) : Parse.depthExponent x.a.n+1 ≤ (x.w.env 0).width := by
  let X := x.a.n+x.a.S+2
  have pos : 1 ≤ X := by dsimp [X]; omega
  have nx : x.a.n+1 ≤ X := by dsimp [X]; omega
  have hn : x.a.n ≤ X^6 := (show x.a.n ≤ X by omega).trans (Nat.le_self_pow (by decide) _)
  have hd : depthSearchBound x.a.n ≤ 304*X^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nx 6)
  have one : 1 ≤ X^6 := Nat.one_le_pow _ _ pos
  have major : 2000*X^6 ≤ payloadBits x.a := by
    apply (Nat.mul_le_mul (by decide : 2000 ≤ 10^20)
      (Nat.pow_le_pow_right pos (by decide : 6 ≤ 256))).trans
    exact Nat.le_add_left .. 
  have width := (payload_fits_word x.a).trans x.fits.2
  change _ ≤ x.w.width+addressBits (max x.w.hi 0)+2
  unfold Parse.depthExponent
  omega

theorem depth_path (x : Ctx) (m : Memory) (dim : m 11 = x.a.n) (one : m 4 = 1) :
    ∃ u k, Steps x.w readDepth m u k ∧ k ≤ 7*treeDepth x.a.n+17 ∧
      SameOutside (Finset.Ico 25 33 ∪ {256}) m u ∧ u 27 = treeDepth x.a.n := by
  have hi : 256 < x.w.hi := by have := x.w.above; have := x.fits.1; omega
  obtain ⟨u,j,init,hj,frame,st⟩ := Parse.start_depth x.a.valid.1 dim one hi (depth_width x)
  obtain ⟨z,k,loop,hk,fr,out⟩ := Parse.depth_loop x.a.valid.1 st (Nat.zero_add _) hi (depth_width x)
  rw [treeDepth_eq]
  exact ⟨z,j+k,init.seq loop,by omega,frame.trans fr,out⟩

end LinftySVP.Layered.Main.Impl.Build
