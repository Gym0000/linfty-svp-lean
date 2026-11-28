import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOccupied
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSlotBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerProbeDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

noncomputable def priorWords {m d} (B : Mat m d) (z : Coeff d) : Option (Coeff d × Bool) → ℕ
  | none => 0
  | some (v,_) => occupiedWords B z v

noncomputable def probeWords {m d} (B : Mat m d) (A : Table d) (z : Coeff d) (j : ℕ) :=
  max 2 (max (A.size+j+1).size (priorWords B z A[j]?.join))

private theorem probeRun {m d p s tb dp T X : ℕ} {B : Mat m d} {A : Table d} {a : Memory}
    (h : Layer.TableInput B A p s tb dp a) (z : Coeff d) (j : Fin A.size) (vec : CoeffAt a dp z)
    (ix : a Relax.key.val=(j.val:ℤ)) (room : ScoreRoom m d p s dp T) (endAt : dp+d≤T)
    (addrW : T.size≤X) (wide : priorWords B z A[j]≤X) (twoX : 2≤X)
    (win : Window) (top : T≤win.hi) (width : X≤(win.env 0).width) :
    ∃ u k, Steps win Layer.probe a u k := by
  let k := Slots.atIndex tb d j.val
  have above := h.stored.above
  have low : tb≤k := Nat.le_add_right ..
  have inside := (Finset.mem_Ico.mp (Slots.member tb j (Nat.le_refl d))).2
  have ordered := h.tableBelow
  have idxRoom : j.val≤T := by
    have y : j.val≤j.val*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
    change tb+j.val*(d+1)+d<tb+A.size*(d+1) at inside
    omega
  obtain ⟨b,l,whereAt,_,ab,ptr⟩ := slotEntryIn Relax.slot Relax.key tb d j.val T X (by decide) room.bank addrW
    (by change k≤T; omega) (by omega) idxRoom win ⟨top,width⟩ a ⟨h.tablePtr,h.matrix.columns,ix,h.literals.2.1⟩
  have bv : b k=Pop.tag A[j] := (ab _ (by simp [Relax.slot]; omega)).trans (Pop.slot_tag (h.stored.entries j))
  have pw := (Nat.size_le_size (by omega : k≤T)).trans addrW
  have tagW : bits (Pop.tag A[j])≤X := by
    cases eq : A[j] with
    | none => exact (Nat.zero_le _ : 0≤X)
    | some v => obtain ⟨v,b⟩ := v; cases b <;> simp [Pop.tag] <;> first | exact twoX | exact (by omega : 1≤X)
  obtain ⟨c,n,load,_,bc,tag⟩ := loadAtIn flag Relax.slot k T X _ room.bank (by omega) pw tagW win
    ⟨top,width⟩ b ⟨ptr,bv⟩
  let early : Finset ℕ := {47,48,192}
  have ac : SameOutside early a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono ((show early⊆Layer.insertRegs by decide).trans Finset.subset_union_left))
  have old := hc.stored.entries j
  have cap := room.bank.trans top
  have word : bits (c flag.val)≤(win.env 0).width := tag ▸ tagW.trans width
  cases eq : A[j] with
  | none =>
    have off : ¬0<c flag.val := by rw [tag,eq]; norm_num [Pop.tag]
    exact ⟨_,_,whereAt.seq (load.seq ((Steps.ifFalse off cap word (Steps.skip win c)).seq (Steps.skip _ _)))⟩
  | some v =>
    obtain ⟨v,pending⟩ := v
    rw [eq] at old wide
    have on : 0<c flag.val := by rw [tag,eq]; cases pending <;> norm_num [Pop.tag]
    obtain ⟨u,n,run⟩ := occupiedRun hc z v k (by omega) ((bc _ (by decide)).trans ptr) (vec.bank ac (by decide))
      (Or.inr ⟨by omega,old.2⟩) room (by omega) addrW wide win top width
    exact ⟨_,_,whereAt.seq (load.seq ((Steps.ifTrue on cap word run).seq (Steps.skip _ _)))⟩

theorem probeIn {m d p s tb dp T X : ℕ} {B : Mat m d} {A : Table d} (z : Coeff d) (j : ℕ)
    (room : ScoreRoom m d p s dp T) (endAt : dp+d≤T) (addrW : T.size≤X) (words : probeWords B A z j≤X) :
    let K := C5.width B + zwidth z + Relax.priorWidth A[j]?.join
    FragmentIn (seqs Layer.probeParts) Layer.probeRegs
      (fun a => Layer.TableInput B A p s tb dp a ∧ CoeffAt a dp z ∧ a Relax.key.val=(j:ℤ))
      (Relax.Decision B 0 (C5.score B 0 z) A tb j) ⟨19+SlideMemory.vectorFee d K+2*scoreTime m d K,T,X⟩ := by
  intro K
  apply runWithSpec (fun _ h => Layer.decision_path h.1 z j h.2.1 h.2.2)
  rintro w fit a ⟨h,vec,ix⟩
  have cap := room.bank.trans fit.1
  have wide : X≤(w.env 0).width := fit.2
  change max 2 (max (A.size+j+1).size (priorWords B z A[j]?.join))≤X at words
  have num : (A.size+j+1).size≤X := by omega
  have rd (i : ℕ) (hi : i≤A.size+j+1) : bits (i:ℤ)≤(w.env 0).width := (Nat.size_le_size hi).trans (num.trans wide)
  have zeroW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  let os : Ops := [.const Relax.oldWidth 0,.const Relax.improve 1]
  let b := evalBlock os a
  have safe : safeBlock w os a := by
    simp [os,Relax.oldWidth,Relax.improve,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      zeroW,show bits (1:ℤ) ≤ _ from rd 1 (by omega)] <;> omega
  have ab := evalBlock_frame (ops := os) (m := a) (d := ({193,194}:Finset ℕ)) (by
    simp [os,Relax.oldWidth,Relax.improve,writesIn,Op.writeAddress,Named.Op.lower,bank])
  let op' : I := .sub flag slots Relax.key
  let c := (op'.lower bank 0).eval b false
  have bn : b 187=(A.size:ℤ) := (ab _ (by decide)).trans h.count
  have bk : b 191=(j:ℤ) := (ab _ (by decide)).trans ix
  have safeTest : safeOp w b (op'.lower bank 0) := by
    simp [op',flag,slots,Relax.key,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,bn,bk,
      show addressBits j≤_ from rd j (by omega),show addressBits A.size≤_ from rd A.size (by omega)] <;> omega
  have test := Steps.atom op' (by simp [op',Named.Op.lower]) safeTest
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47}:Finset ℕ)) _
  let R : Finset ℕ := {47,193,194}
  have ac : SameOutside R a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have cond : c flag.val=(A.size:ℤ)-j := by simp [c,op',slots,Relax.key,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bn,bk]
  have condW : bits (c flag.val)≤(w.env 0).width := by
    rw [cond]
    exact (Nat.size_le_size (by omega : ((A.size:ℤ)-j).natAbs ≤ A.size+j+1)).trans (num.trans wide)
  have branch : ∃ v n, Steps w (.ifPos flag Layer.probe (op (.const Relax.improve 0))) c v n := by
    by_cases hit : j<A.size
    · let i : Fin A.size := ⟨j,hit⟩
      have price : priorWords B z A[i]≤X := by
        have q : priorWords B z A[j]?.join≤X := by omega
        change priorWords B z (A[j]'hit) ≤ X
        simpa only [Array.getElem?_eq_getElem hit,Option.join_some] using q
      obtain ⟨u,n,probe⟩ := probeRun (h.keep (ac.mono ((by decide : R⊆Layer.insertRegs).trans Finset.subset_union_left))) z i
        (vec.bank ac (by decide)) ((ac _ (by decide)).trans ix) room endAt addrW price (by omega) w fit.1 wide
      exact ⟨_,_,Steps.ifTrue (by change 0<c flag.val; rw [cond]; omega) cap condW probe⟩
    · have off : ¬0<c flag.val := by rw [cond]; omega
      have safeOff : safeOp w c ((Named.Op.const Relax.improve 0).lower bank 0) := by
        simp [Relax.improve,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zeroW] <;> omega
      exact ⟨_,_,Steps.ifFalse off cap condW (Steps.atom _ (by simp [Named.Op.lower]) safeOff)⟩
  obtain ⟨out,n,br⟩ := branch
  have path : Steps w (seqs Layer.probeParts) a out _ := (Steps.block os safe).seq ((test.seq br).seq (Steps.skip _ _))
  exact ⟨_,_,path,(Executed.of_steps path) ▸ Layer.decision_count h z j vec ix K (by dsimp [K]; omega)
    (by dsimp [K]; omega) (by dsimp [K]; omega)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
