import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeyRead
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterOrder

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

private theorem save_end (b : Bool) (bp d : ℕ) (room : d≤bp) (z : Coeff d) (vs : List (Coeff d)) :
    saveBase b bp d+(savedList b z vs).length*d=bp+vs.length*d := by
  cases b <;> simp [saveBase,savedList,Nat.add_mul] <;> omega

theorem test_path {m d p s bp kp i dp : ℕ} (B : Mat m d) (vs : List (Coeff d)) (t : Tag d) (v : Memory)
    (mat : BasisAt B p s v) (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ct : v number.val=(vs.length : ℤ)) (keys : v Sort.src.val=(kp : ℤ)) (ix : v 228=(i : ℤ))
    (kH : 257<kp) (keyVal : Sort.Record v (Sort.atRecord kp i) t.key) (diffP : v diff.val=(dp : ℤ))
    (zH : 257<t.ptr) (data : CoeffAt v t.ptr t.coeff) (old : Packed v bp vs) (zBefore : t.ptr+d≤dp) (above : dp+d+d≤bp)
    (wbV : v wb.val=(width B : ℤ)) (positive : 0≤t.score) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let ans := acceptKey B vs t.value
    ∃ (u : Memory) (loc : ℕ), Physical testKey v u ∧ SameOutside (testWrites dp bp d) v u ∧
      loc+ans.out.length*d=bp+vs.length*d ∧ u accepted.val=(loc : ℤ) ∧ u number.val=(ans.out.length : ℤ) ∧
      Packed u loc ans.out ∧ Ledger u (ops+ans.localOps) (max pk ans.peak) := by
  intro ans
  obtain ⟨e,read,ve,val,ptr⟩ := key_read_path v t.score kH keyVal keys ix lit
  have packed := old.keep ve (by
    intro j hit; have lo := (Finset.mem_Ico.mp hit).1; exact fun x => by
      have := (Finset.mem_Ico.mp ((show readRegs⊆Face.bankArea by decide) x)).2; omega)
  have pre : readRegs⊆testWrites dp bp d := (show readRegs⊆testRegs by decide).trans Finset.subset_union_left
  have mk {u} (br : Physical (.ifPos key (seqs positiveParts) .skip) e u) : Physical testKey v u :=
    Physical.append (xs := readParts) (ys := [.ifPos key (seqs positiveParts) .skip]) read (br.seq (Physical.skip _))
  have num := val.num
  by_cases zero : t.score=0
  · have off : ¬0 < e key.val := by simp [num,zero]
    have reset := (SameOutside.refl ({ctl} : Finset ℕ) e).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have fr := (ve.mono pre).trans (reset.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))))
    have eq : ans=C5.paid 0 vs := by simp [ans,Tag.value,acceptKey,zero,Pure.pure]
    rw [eq]
    exact ⟨_,bp,mk (Physical.no (r := key) off (Physical.skip _)),fr,rfl,(reset _ (by decide)).trans ((ve _ (by decide)).trans acceptedP),
      (reset _ (by decide)).trans ((ve _ (by decide)).trans ct),packed.keep reset (by
        intro j hit; have lo := (Finset.mem_Ico.mp hit).1
        simp [show ctl=256 from rfl]; omega),
      by simpa [C5.paid] using (cash.keep ve (by decide) (by decide)).keep reset (by decide) (by decide)⟩
  · have on : 0 < e key.val := num ▸ Rat.num_pos.mpr (lt_of_le_of_ne positive (Ne.symm zero))
    let q := vs.foldlM (compareMember B t.value) true
    obtain ⟨u,pos,eu,loc,len,out,bill⟩ := positive_path B t.coeff t.score vs e (mat.keepBank ve (by decide) (by decide)) before hi
      (local_literals (ve.mono (by decide : readRegs⊆locals 222)) lit) ((ve _ (by decide)).trans acceptedP) ((ve _ (by decide)).trans ct) ptr
      ((ve _ (by decide)).trans diffP) zH (data.keep (by decide : 256≤257) (ve.mono (by decide))) packed zBefore above
      ((ve _ (by decide)).trans wbV) val ops pk (cash.keep ve (by decide) (by decide))
    have eq : ans=⟨savedList q.out t.coeff vs,q.localOps,[],q.peak⟩ := by
      simp [ans,Tag.value,acceptKey,zero,Bind.bind,Pure.pure,paid,q,savedList,member_calls]
    rw [eq]
    exact ⟨u,_,mk (Physical.yes (r := key) on pos),(ve.mono pre).trans
      (eu.mono (Finset.union_subset_union (by decide : positiveRegs⊆testRegs) (by rfl))),save_end q.out bp d (by omega) t.coeff vs,
      loc,len,out,bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
