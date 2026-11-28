import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterPositive
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterScanDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

structure TestIn {m d} (B : Mat m d) (vs : List (Coeff d)) (t : Filter.Tag d) (p s bp kp i dp ops pk : ℕ) (v : Memory) : Prop where
  mat : BasisAt B p s v
  lit : Literals v
  accepted : v Filter.accepted.val=(bp:ℤ)
  count : v Filter.number.val=(vs.length:ℤ)
  keys : v Sort.src.val=(kp:ℤ)
  index : v 228=(i:ℤ)
  record : Sort.Record v (Sort.atRecord kp i) t.key
  diff : v Filter.diff.val=(dp:ℤ)
  data : CoeffAt v t.ptr t.coeff
  old : Packed v bp vs
  width : v wb.val=(C5.width B:ℤ)
  cash : Ledger v ops pk

noncomputable def testSteps {m d} (B : Mat m d) (vs : List (Coeff d)) (t : Filter.Scored d) :=
  Filter.testReserve t.2+(Filter.acceptKey B vs t).localOps-5

theorem testKeyIn {m d p s bp kp i dp T X : ℕ} (B : Mat m d) (vs : List (Coeff d)) (t : Filter.Tag d) (ops pk : ℕ)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (kh : 257<kp) (zh : 257<t.ptr)
    (zBefore : t.ptr+d≤dp) (above : dp+d+d≤bp) (pos : 0≤t.score) (keyEnd : Sort.atRecord kp i+3≤T)
    (bufEnd : bp+vs.length*d≤T) (hm : m≤T) (hd : d≤T) (hs : s≤T) (cntT : vs.length≤T)
    (addrW : T.size≤X) (wide : testWords B vs t.value ops pk≤X) :
    let ans := Filter.acceptKey B vs t.value
    FragmentIn Filter.testKey (Filter.testWrites dp bp d) (TestIn B vs t p s bp kp i dp ops pk)
      (fun u => ∃ loc : ℕ, loc+ans.out.length*d=bp+vs.length*d ∧ u Filter.accepted.val=(loc:ℤ) ∧ u Filter.number.val=(ans.out.length:ℤ) ∧
        Packed u loc ans.out ∧ Ledger u (ops+ans.localOps) (max pk ans.peak)) ⟨testSteps B vs t.value,T,X⟩ := by
  intro ans
  apply runWithSpec (fun v h => by
    obtain ⟨u,loc,ref,fr,out⟩ := Filter.test_path B vs t v h.mat before hi h.lit h.accepted h.count h.keys h.index kh
      h.record h.diff zh h.data h.old zBefore above h.width pos ops pk h.cash
    exact ⟨_,ref,fr,loc,out⟩)
  intro w fit v h
  have qw : Rational.Width t.score X := UniformPreparedScore.width_of _ ((le_max_left ..).trans ((le_max_left ..).trans wide))
  obtain ⟨e,k,read,_,ve,val,ptr⟩ := filterReadIn t.score kh keyEnd (by omega : t.ptr≤T) addrW qw w fit v ⟨h.record,h.keys,h.index,h.lit⟩
  have packed := h.old.keep ve (by
    intro j hit; have lo := (Finset.mem_Ico.mp hit).1
    exact fun x => by have := (Finset.mem_Ico.mp ((show Filter.readRegs⊆Face.bankArea by decide) x)).2; omega)
  have cap : 257≤w.hi := (by omega : 257≤T).trans fit.1
  have tagW : bits (e Filter.key.val)≤(w.env 0).width := val.num ▸ qw.num.trans fit.2
  have branch : ∃ u j, Steps w (.ifPos Filter.key (seqs Filter.positiveParts) .skip) e u j := by
    by_cases positive : 0<e Filter.key.val
    · obtain ⟨u,j,go⟩ := positiveRun B t.coeff t.score vs ops pk before hi zh zBefore above bufEnd hm hd hs cntT addrW wide w fit.1 fit.2 e
        ⟨h.mat.keepBank ve (by decide) (by decide),local_literals (ve.mono (by decide : Filter.readRegs⊆locals 222)) h.lit,
          (ve _ (by decide)).trans h.accepted,(ve _ (by decide)).trans h.count,ptr,(ve _ (by decide)).trans h.diff,
          h.data.keep (by decide : 256≤257) (ve.mono (by decide)),packed,(ve _ (by decide)).trans h.width,val,
          h.cash.keep ve (by decide) (by decide)⟩
      exact ⟨_,_,Steps.ifTrue positive cap tagW go⟩
    · exact ⟨_,_,Steps.ifFalse positive cap tagW (Steps.skip _ _)⟩
  obtain ⟨u,j,br⟩ := branch
  have full := appendSteps (xs := Filter.readParts) (ys := [.ifPos Filter.key (seqs Filter.positiveParts) .skip]) read (br.seq (Steps.skip _ _))
  have fee := Filter.testKey_count B vs t v h.mat before hi h.lit h.accepted h.count h.keys h.index kh h.record h.diff zh h.data h.old
    zBefore above h.width pos ops pk h.cash
  rw [Executed.of_steps (t := Filter.testKey) full] at fee
  exact ⟨_,_,full,by change _≤Filter.testReserve t.value.2+(Filter.acceptKey B vs t.value).localOps-5; change _+5≤Filter.testReserve t.value.2+(Filter.acceptKey B vs t.value).localOps at fee; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
