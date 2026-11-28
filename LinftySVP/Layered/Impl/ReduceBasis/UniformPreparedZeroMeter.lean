import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankZero

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

def zeroWords (m : ℕ) := 4*m+16

theorem zeroMeterRun {w : Window} (m : ℕ) (u : Memory) (cap : 257 ≤ w.hi) (wide : zeroWords m ≤ (w.env 0).width)
    (rowsV : u rows.val=(m:ℤ)) (cols : u rank.val=0) (lit : Literals u) :
    ∃ v k, Steps w basisWidth u v k ∧ k ≤ 29+5*m.size+10*m := by
  have self (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have mSize := self m
  have bounds : 4*m+16 ≤ (w.env 0).width := wide
  have bit (j : ℕ) (hj : j≤4*m+16) : bits (j:ℤ) ≤ (w.env 0).width := (self j).trans (hj.trans bounds)
  obtain ⟨a,i,rowBits,iFee,ua,ra⟩ := bitLengthIn rows 65 (m:ℤ) w ⟨cap,(by change max 2 m.size ≤ _; omega)⟩ u ⟨lit,rowsV⟩
  have litA := local_literals (ua.mono (by decide : insert 65 integerScratch ⊆ locals 66)) lit
  obtain ⟨b,j,colBits,jFee,ab,rb⟩ := bitLengthIn rank 66 0 w ⟨cap,(by change max 2 0 ≤ _; omega)⟩ a
    ⟨litA,(ua _ (by decide)).trans cols⟩
  have ub : SameOutside (locals 67) u b := (ua.mono (by decide)).trans (ab.mono (by decide))
  have mB : b 160=(m:ℤ) := (ub _ (by decide)).trans rowsV
  have dB : b 161=0 := (ub _ (by decide)).trans cols
  have aB : b 65=(m.size:ℤ) := (ab _ (by decide)).trans ra
  have bB : b 66=0 := rb
  let os : Ops := [.add wb 65 66,.add wb wb wb,.add wb wb rows,.add wb wb rank,.const 67 3,.add wb wb 67]
  have safe : safeBlock w os b := by
    simp [os,wb,rows,rank,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,
      Finsupp.update_apply,aB,bB,mB,dB]
    all_goals repeat' apply And.intro
    all_goals try simp only [← Int.natCast_add]
    all_goals first | exact bit 0 (by omega) | exact bit 3 (by omega) | exact bit _ (by omega) |
      (apply (self _).trans; omega) | omega
  let c := evalBlock os b
  have bc : SameOutside ({67,152}:Finset ℕ) b c := evalBlock_frame (by
    simp [os,wb,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have lc := local_literals (bc.mono (by decide : ({67,152}:Finset ℕ)⊆locals 153)) (local_literals ub lit)
  let term := seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,
    block [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]]
  let I (_ : ℕ) (a : Memory) := a 161=0 ∧ Literals a
  have oneW : 1 ≤ zeroWords m := by unfold zeroWords; omega
  have step (i : Fin m) : FragmentIn (MV.times 61 62 rank term) (cursors 61 62)
      (fun v => I i.val v ∧ v 58=(i.val:ℤ) ∧ v 59=((m-i.val:ℕ):ℤ) ∧ v 45=1)
      (I (i.val+1)) ⟨5,257,zeroWords m⟩ := by
    have e := emptyTimesIn 61 62 rank term (by decide) (by decide) (by decide) (by decide)
    apply FragmentIn.widen (A := ⟨5,257,1⟩) (B := ⟨5,257,zeroWords m⟩) _ le_rfl le_rfl oneW
    refine e.retainInput (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩) ?_
    intro u v h fr _
    exact ⟨(fr _ (by decide)).trans h.1.1,local_literals (fr.mono (by decide : cursors 61 62 ⊆ locals 63)) h.1.2⟩
  have loop := FragmentIn.times 58 59 rows _ m 5 257 (zeroWords m) I (cursors 61 62)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ f h => ⟨(f _ (by decide)).trans h.1,local_literals (f.mono (by decide : cursors 58 59 ⊆ locals 60)) h.2⟩)
    le_rfl (by unfold zeroWords; omega) step
  obtain ⟨v,k,outer,fee,_⟩ := loop w ⟨cap,wide⟩ c
    ⟨⟨(bc _ (by decide)).trans dB,lc⟩,(bc _ (by decide)).trans mB,lc.1,lc.2.1⟩
  refine ⟨v,_,rowBits.seq (colBits.seq ((Steps.block os safe).seq (outer.seq (Steps.skip _ _)))),?_⟩
  change i≤9+5*m.size at iFee
  change j≤9 at jFee
  change k≤5+10*m at fee
  change i+(j+(6+(k+0)))≤29+5*m.size+10*m
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
