import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPower
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
set_option linter.unusedSimpArgs false

theorem rankStartIn {m d p T X : ℕ} (B : Mat m d) (hd : 0<d) (ht : 257<p) (space : Rank.limit p m d≤T) (aw : T.size≤X) :
    FragmentIn (seqs Rank.startParts) Rank.startRegs (fun v => UniformPreparedTail.RankEntry B p v ∧ v target.val=0)
      (fun u => Rank.Frame B p 0 (Nat.zero_le _) u ∧ u target.val=0 ∧
        Ledger u (Rank.prefixResult B 0 (Nat.zero_le _)).localOps (Rank.prefixResult B 0 (Nat.zero_le _)).peak)
      ⟨15+5*d,T,X⟩ := by
  rintro win fit v ⟨⟨mat,lit,heap,cash⟩,initial⟩
  obtain ⟨low,_,pitch,save,slots⟩ := rankRoom (m:=m) ht hd
  have cap := low.trans (space.trans fit.1)
  let sv := Rank.savedAt p m d
  have room : sv+2*2^d*d≤T := (Rank.work_le_limit p m d).trans space
  obtain ⟨num,dT⟩ : 2^d≤T ∧ d≤T := by omega
  have rd (j : ℕ) (le : j≤T) : addressBits j≤(win.env 0).width := (Nat.size_le_size le).trans (aw.trans fit.2)
  have oneW : bits (1:ℤ)≤(win.env 0).width := rd 1 (by omega)
  have zW : bits (0:ℤ)≤(win.env 0).width := Nat.zero_le _
  let init : Ops := [mov Rank.fullRank rank,mov Rank.saved arena]
  let a := evalBlock init v
  have r : v 161=(d:ℤ) := mat.columns
  have ar : v 168=(sv:ℤ) := heap
  have safe : safeBlock win init v := by
    simp [init,mov,zero,rank,arena,Rank.fullRank,Rank.saved,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,
      Op.instruction,memoryAddresses,operands,Finsupp.update_apply,r,ar,lit.1,zW,rd d dT,rd sv (by omega)] <;> omega
  have va : SameOutside ({240,241}:Finset ℕ) v a := evalBlock_frame (by
    simp [init,mov,Rank.fullRank,Rank.saved,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have start : a Rank.fullRank.val=(d:ℤ) ∧ a 241=(sv:ℤ) := by
    simp [a,init,mov,zero,rank,arena,Rank.fullRank,Rank.saved,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,r,ar,lit.1]
  have la := local_literals (va.mono (by decide : ({240,241}:Finset ℕ)⊆locals 242)) lit
  obtain ⟨b,j,pow,_,ab,powR⟩ := powerTwoIn Rank.fullRank 248 d T X (by decide) (by decide) (low.trans space) dT num aw win fit a ⟨start.1,la⟩
  have vb : SameOutside Rank.startRegs v b := (va.mono (by decide)).trans (ab.mono (by decide))
  have oldS : b 241=(sv:ℤ) := (ab 241 (by decide)).trans start.2
  have ranked : b 161=(d:ℤ) := (ab 161 (by decide)).trans ((va 161 (by decide)).trans r)
  have power : b 248=((2^d:ℕ):ℤ) := powR
  have zz : b 44=0 := (vb 44 (by decide)).trans lit.1
  have oneB : b 45=1 := (vb 45 (by decide)).trans lit.2.1
  have opsB : b 216=0 := (ab 216 (by decide)).trans ((va 216 (by decide)).trans cash.1)
  let os : Ops := [.mul aux 248 rank,.add aux aux aux,.add Rank.work Rank.saved aux,mov Rank.remaining rank,.const rank 0,
    mov facets Rank.saved,.const count 0,inc ledger]
  have mult : (2^d*d)+(2^d*d)=2*2^d*d := by ring
  have pW : bits (((2^d*d:ℕ):ℤ))≤(win.env 0).width := rd _ (by omega)
  have ppW : bits (((2^d*d+(2^d*d):ℕ):ℤ))≤(win.env 0).width := rd _ (by (rw [mult]; omega))
  have raw : safeBlock win os b := by
    simp [os,aux,Rank.work,Rank.saved,Rank.remaining,rank,facets,count,ledger,mov,inc,one,zero,safeBlock,safeOp,
      Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,oldS,ranked,power,zz,oneB,opsB,zW,oneW]
    all_goals repeat' apply And.intro
    all_goals try simp only [← Nat.cast_ofNat (n:=2) (R:=ℤ),← Nat.cast_pow,← Int.natCast_mul,← Int.natCast_add]
    all_goals first | exact pW | exact ppW | exact rd _ (by omega) | (apply (Sorting.word aw fit.2); omega) | omega
  have path : Steps win (seqs Rank.startParts) v _ _ := (Steps.block init safe).seq (pow.seq ((Steps.block os raw).seq (Steps.skip _ _)))
  obtain ⟨u,ref,fr,frame,paid⟩ := Rank.initial_path B v mat lit heap 0 0 cash
  rw [(ref.memory path)] at path
  have fee := Rank.initial_count B v mat lit
  rw [Executed.of_steps path] at fee
  exact ⟨_,_,path,fee.le,fr,frame,(fr 165 (by decide)).trans initial,by simpa only [Nat.zero_add,Nat.zero_max] using paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
