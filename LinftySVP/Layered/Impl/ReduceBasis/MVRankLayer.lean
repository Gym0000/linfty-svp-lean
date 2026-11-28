import LinftySVP.Layered.Impl.ReduceBasis.MVRankState

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def beginParts : List Text := [block [inc rank,mov arena work],Layer.representatives]
def filterSetup : Ops := [mov facets Enum.output,mov count Enum.length,.mul aux count rank,.add arena facets aux]

theorem layer_path {m d B p r dim v} (h : @Frame m d B p r dim v) (more : r<d) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let C := subbasis B (r+1) more
    let V := (prefixResult B r dim).out
    let ans := C5.representatives C V
    let cp := Layer.scratch (workAt p m d) m (r+1) (2^(r+1))
    ∃ e, Physical (seqs (beginParts++[block filterSetup])) v e ∧ SameOutside (stepArea p m d) v e ∧
      Filter.Source C ans.out p (2*d) cp (cp+ans.out.length*(r+1)) e ∧
      e arena.val=((cp+ans.out.length*(r+1) : ℕ) : ℤ) ∧ Ledger e (ops+ans.localOps) (max pk ans.peak) ∧
      e saved.val=(savedAt p m d : ℤ) ∧ e remaining.val=((d-r : ℕ) : ℤ) ∧ e work.val=(workAt p m d : ℤ) := by
  intro C V ans cp
  let sv := savedAt p m d
  let w := workAt p m d
  let n := 2^(r+1)
  have hp := h.raw.high
  have sH : 257< sv := by dsimp [sv,savedAt]; omega
  have early : sv≤w := Nat.le_add_right ..
  have lower : w≤cp := by dsimp [cp,Layer.scratch,w]; omega
  have oldSize : V.length*r≤2*2^d*d := by
    have pow : 2^r≤(2 : ℕ)^d := Nat.pow_le_pow_right (by decide) dim
    have cap : V.length≤2*2^r := rank_size (subbasis B r dim)
    gcongr <;> omega
  let os : Ops := [inc rank,mov arena work]
  let a := evalBlock os v
  obtain ⟨first, va⟩ := Physical.blockFrame os v {161,168}
  have raw := h.raw.keep (va.mono ((show ({161,168} : Finset ℕ)⊆stepRegs by decide).trans Finset.subset_union_left))
  have rankV : v 161=(r : ℤ) := h.rank
  have workV : v 242=(w : ℤ) := h.arena
  have oneV : v 45=1 := h.lit.2.1
  have zeroV : v 44=0 := h.lit.1
  have now : a rank.val=((r+1 : ℕ) : ℤ) ∧ a arena.val=(w : ℤ) := by
    simp [a,os,rank,arena,work,inc,mov,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rankV,workV,oneV,zeroV]
  have mat : BasisAt C p (2*d) a := ⟨(va _ (by decide)).trans h.rows,now.1,(va _ (by decide)).trans h.basis,
    (va _ (by decide)).trans h.stride,hp,fun i j => raw.cells i ⟨j.val,j.isLt.trans_le more⟩⟩
  have before (i : Fin m) (j : Fin (r+1)) : p+i.val*(2*d)+2*j.val+1< sv := matrix_before p i (⟨j.val,j.isLt.trans_le more⟩ : Fin d)
  have input : Layer.Base C V p (2*d) sv w a :=
    ⟨⟨hp,sH,sH.trans_le early,fun i j => (before i j).trans_le early,by dsimp [w,workAt,sv]; omega,mat.cell,
      h.packed.keep va (by intro k hit; have lo := (Finset.mem_Ico.mp hit).1; change sv≤k at lo; simp; omega)⟩,
      mat,(va _ (by decide)).trans h.facets,(va _ (by decide)).trans h.count,
      local_literals (va.mono (by decide : ({161,168} : Finset ℕ)⊆locals 169)) h.lit⟩
  obtain ⟨b,reps,ab,resultPtr,length,buf,bill,matB,litB,wide⟩ := Layer.reps_path input now.2 ops pk (cash.keep va (by decide) (by decide))
  have bound := (heap_bounds (p := p) (m := m) (r := r+1) (nums := ans.out.length) more (representatives_size C V)).1
  have cover : Layer.repsWrites w m (r+1) n⊆stepArea p m d := Finset.union_subset_union reps_sub (by
    intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact Finset.mem_Ico.mpr ⟨early.trans lo,up.trans_le bound⟩)
  have fr := (va.mono ((show ({161,168} : Finset ℕ)⊆stepRegs by decide).trans Finset.subset_union_left)).trans (ab.mono cover)
  let e := evalBlock filterSetup b
  let T : Finset ℕ := {49,166,167,168}
  obtain ⟨setup, be⟩ := Physical.blockFrame filterSetup b T
  have wb : b 44=0 := litB.1
  have loc : b 198=(cp : ℤ) := resultPtr
  have len : b 199=(ans.out.length : ℤ) := length
  have rc : b 161=((r+1 : ℕ) : ℤ) := matB.columns
  have fields : e facets.val=(cp : ℤ) ∧ e count.val=(ans.out.length : ℤ) ∧ e arena.val=((cp+ans.out.length*(r+1) : ℕ) : ℤ) := by
    simp [e,filterSetup,facets,count,Enum.output,Enum.length,arena,aux,rank,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,loc,len,rc,wb]
  have vf := fr.trans (be.mono ((show T⊆stepRegs by decide).trans Finset.subset_union_left))
  have keep (i : MV.R) (no : i.val∉stepRegs) := vf i.val (by have := i.isLt; simp [stepArea,inWindow,no]; change 257< savedAt p m d at sH; omega)
  refine ⟨e,Physical.append (xs := beginParts) (ys := [block filterSetup]) (first.seq (reps.seq (Physical.skip _))) (setup.seq (Physical.skip _)),
    vf,⟨matB.keepBank be (by decide) (by decide),fun i j => ((before i j).trans_le early).trans_le (lower.trans (Nat.le_add_right ..)),
    buf.keep be (by intro k hit; have lo := (Finset.mem_Ico.mp hit).1; change cp≤k at lo; simp [T]; omega),by omega,le_rfl,
    fields.1,fields.2.1,(be _ (by decide)).trans wide,local_literals (be.mono (by decide : T⊆locals 169)) litB⟩,
    fields.2.2,bill.keep be (by decide) (by decide),(keep saved (by decide)).trans h.old,?_,(keep work (by decide)).trans h.arena⟩
  have small (q : MV.R) (safe : q.val∉Layer.repsRegs) := ab q.val (by have := q.isLt; simp [Layer.repsWrites,safe]; omega)
  exact (be _ (by decide)).trans ((small remaining reps_preserve_remaining).trans ((va _ (by decide)).trans h.left))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
