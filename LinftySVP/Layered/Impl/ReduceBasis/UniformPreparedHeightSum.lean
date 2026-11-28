import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRational
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightFuelDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MV.Height FasterSVP.GDD26

/-- The last square comes from the last positive-rank iteration. Both the
load and the Euclidean addition execute in the common window. -/
theorem heightSumIn {m r p T X} (B : Mat m (r+1)) (g : ℕ) (bounded : ∀ j, Rational.Width (gsSq B j) g)
    (hi : 257<p) (space : p+2*(r+1) ≤ T) (addrW : T.size ≤ X) (words : 2*sumLimit (r+1) g+1 ≤ X) :
    FragmentIn (seqs sumParts) sumRegs
      (fun v => v 166=(p:ℤ) ∧ v rank.val=((r+1:ℕ):ℤ) ∧ Literals v ∧
        ∀ j : Fin (r+1), Rational.Pair v (p+2*j.val) (gsSq B j))
      (fun u => Rational.Pair u 204 (∑ j,gsSq B j) ∧ Rational.Pair u 202 (gsSq B (Fin.last r)))
      ⟨7+(85+60*sumLimit (r+1) g)*(r+1),T,X⟩ := by
  apply runWithSpec (fun v h => sum_path B p v hi h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w fit v ⟨ptr,dim,lit,squares⟩
  let H := sumLimit (r+1) g
  let W := (sumRegs.erase 116).erase 117
  let body := seqs [getQ square 166 116,qbin .add sumSq sumSq square]
  let Inv (j : ℕ) (a : Memory) := SameOutside sumRegs v a ∧ Rational.Pair a 204 (qsum (gsSq B) j)
  have sub : W⊆sumRegs := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 116 117) a b) (h : Inv j a) : Inv j b :=
    ⟨h.1.trans (f.mono (by decide)),keepPair f (by decide) (by decide) h.2⟩
  have small : g ≤ H := by dsimp [H,sumLimit]; rw [Nat.succ_mul]; omega
  have big : 2*H+1 ≤ X := words
  have oneX : 1 ≤ X := by omega
  have dimW := (Nat.size_le_size (by omega : r+1 ≤ T)).trans addrW
  have steps := FragmentIn.times 116 117 rank body (r+1) (80+60*H) T X Inv W (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) stable (by omega) (max_le oneX dimW) (by
      intro i win cap a pre
      obtain ⟨h,ix,_,_⟩ := pre
      have la := local_literals (h.1.mono (by decide : sumRegs⊆locals 206)) lit
      have value := keepPair (h.1.mono (by decide : sumRegs⊆locals 206)) (outside_data (by decide) (by omega))
        (outside_data (by decide) (by omega)) (squares i)
      obtain ⟨b,k,load,kl,ab,q⟩ := getQIn square 166 116 p i.val T X (gsSq B i) (by decide) (by decide)
        (by decide) hi (by have := i.isLt; omega) addrW (width_mono (bounded i) (by omega)) win cap a
        ⟨(h.1 _ (by decide)).trans ptr,ix,la.2.1,value⟩
      have lb := local_literals (ab.mono (by decide : pairWrites square⊆locals 206)) la
      have width := width_mono (width_sum _ bounded i.val i.isLt.le) (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) 1)
      obtain ⟨c,l,plus,pl,bc,val⟩ := qbinIn .add sumSq sumSq square _ _ H width (width_mono (bounded i) small)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) win ⟨(by omega : 257≤T).trans cap.1,big.trans cap.2⟩
        b ⟨lb,(keepPair ab (by decide) (by decide) h.2),q⟩
      have ac : SameOutside W a c := (ab.mono (by decide)).trans (bc.mono (by decide))
      refine ⟨_,_,load.seq (plus.seq (Steps.skip _ _)),?_,ac,⟨h.1.trans (ac.mono sub),qsum_next (gsSq B) i ▸ val⟩⟩
      change k≤6 at kl
      change l≤74+60*H at pl
      change k+(l+0)≤80+60*H
      omega)
  have room : T ≤ w.hi := fit.1
  have zeroW : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := oneX.trans fit.2
  have zeroSafe : safeBlock w (qset sumSq 0) v := by
    simp [qset,sumSq,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zeroW,oneW] <;> omega
  obtain ⟨_,fr,q⟩ := zeroPair sumSq v (by decide)
  have sf := fr.mono (show ({sumSq.val,sumSq.val+1} : Finset ℕ)⊆sumRegs by decide)
  have ls := local_literals (sf.mono (show sumRegs⊆locals 206 by decide)) lit
  obtain ⟨b,k,loop,fee,_⟩ := steps w fit _ ⟨(⟨sf,by simpa [sumSq] using q⟩),(sf _ (by decide)).trans dim,ls.1,ls.2.1⟩
  refine ⟨_,_,(Steps.block _ zeroSafe).seq (loop.seq (Steps.skip _ _)),?_⟩
  change k ≤ 5+(5+(80+60*H))*(r+1) at fee
  rw [show 5+(80+60*H)=85+60*H by omega] at fee
  change 2+(k+0) ≤ 7+(85+60*H)*(r+1)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
