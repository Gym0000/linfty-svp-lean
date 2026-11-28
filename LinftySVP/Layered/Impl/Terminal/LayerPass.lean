import LinftySVP.Layered.Impl.Terminal.LayerCell
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! A complete physical pass over one binary suffix layer. Previously written
records survive each subsequent cell, and every old count remains readable. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Pass
open Algorithm Structured Kit ReduceBasis
open private Machine.layerCell Machine.nextLayer from LinftySVP.Layered.Impl.Terminal.Buckets

def changed (dst links pitch : ℕ) := insert 164 Cell.regs ∪ (Finset.Ico dst (dst+pitch) ∪
  Finset.Ico links (links+3*pitch))

def count (f : ℕ → ℕ) (stride i : ℕ) := Cell.value i stride (f i) (f (i-stride))

def Wrote (m : Memory) (f : ℕ → ℕ) (srcLinks dst out stride i : ℕ) : Prop :=
  m (dst+i) = (count f stride i : ℤ) ∧
  m (out+3*i) = (f (firstIndex stride i) : ℤ) ∧
  m (out+3*i+1) = ((srcLinks+3*firstIndex stride i : ℕ) : ℤ) ∧
  m (out+3*i+2) = ((srcLinks+3*(firstIndex stride i+stride) : ℕ) : ℤ)

structure Bounds (w : Window) (src links pitch stride : ℕ) : Prop where
  above : 257 < src
  pitchPos : 0 < pitch
  stridePos : 0 < stride
  aligned : 2*stride ∣ pitch
  separate : src+2*pitch ≤ links
  room : links+6*pitch ≤ w.hi

theorem child_within {pitch stride i : ℕ} (pos : 0 < stride) (full : 2*stride ∣ pitch)
    (ix : i < pitch) : firstIndex stride i+stride < pitch := by
  obtain ⟨k,pk⟩ := full
  have lt : i/(2*stride) < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pk,Nat.mul_comm] using ix)
  have capped := Nat.mul_le_mul_right (2*stride) (Nat.succ_le_of_lt lt)
  have tail := Nat.mod_lt i pos
  rw [Nat.succ_mul,Nat.mul_comm k] at capped
  unfold firstIndex
  omega

private def Inv (m : Memory) (_w : Window) (f : ℕ → ℕ) (src links pitch stride left : ℕ) : Prop :=
  ∃ i, i+left=pitch ∧ m 164 = (left : ℤ) ∧ Cell.Cursor m src links stride i
    (src+pitch+i) (links+3*pitch+3*i) ∧
    (∀ j < pitch, m (src+j) = (f j : ℤ)) ∧ ∀ j < i, Wrote m f links (src+pitch) (links+3*pitch) stride j

private theorem stable {m : Memory} {w : Window} {f : ℕ → ℕ} {src links pitch stride k : ℕ}
    (bounds : Bounds w src links pitch stride) (inv : Inv m w f src links pitch stride k) :
    Inv (m.update ctl 1) w f src links pitch stride k := by
  obtain ⟨i,total,l,cur,reads,wrote⟩ := inv
  obtain ⟨low,_,_,_,sep,_⟩ := bounds
  have same (j : ℕ) (ne : j ≠ 256) : (m.update ctl 1) j = m j := by
    simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
  refine ⟨i,total,(same 164 (by decide)).trans l,?_,fun j h => (same _ (by omega)).trans (reads j h),?_⟩
  · obtain ⟨b,c,s,d,idx,dp,jp,o,t,th⟩ := cur
    constructor <;> first | exact (same _ (by decide)).trans b | exact (same _ (by decide)).trans c |
      exact (same _ (by decide)).trans s | exact (same _ (by decide)).trans d | exact (same _ (by decide)).trans idx |
      exact (same _ (by decide)).trans dp | exact (same _ (by decide)).trans jp | exact (same _ (by decide)).trans o |
      exact (same _ (by decide)).trans t | exact (same _ (by decide)).trans th
  · intro j hj
    obtain ⟨a,b,c,d⟩ := wrote j hj
    exact ⟨(same _ (by omega)).trans a,(same _ (by omega)).trans b,(same _ (by omega)).trans c,
      (same _ (by omega)).trans d⟩

private theorem cell {m : Memory} {w : Window} {f : ℕ → ℕ} {src links pitch stride k : ℕ}
    (bounds : Bounds w src links pitch stride) (values : ∀ j < pitch, f j ≤ w.hi ∧ count f stride j ≤ w.hi)
    (inv : Inv m w f src links pitch stride (k+1)) :
    ∃ t ticks, Steps w (.seq Machine.layerCell (.atom (.sub 164 164 Machine.one))) m t ticks ∧ ticks ≤ 28 ∧
      SameOutside (changed (src+pitch) (links+3*pitch) pitch) m t ∧ Inv t w f src links pitch stride k := by
  obtain ⟨low,pp,stPos,aligned,sep,room⟩ := bounds
  obtain ⟨i,total,guard,cur,old,prior⟩ := inv
  have ix : i < pitch := by omega
  have bound := child_within stPos aligned ix
  have read := old (firstIndex stride i) (by omega)
  let dst := src+pitch+i
  let out := links+3*pitch+3*i
  have fit : Cell.Room w src links stride i dst out := by
    dsimp only [dst,out]; constructor <;> omega
  have pre (h : 0 < i/stride%2) : m (src+(i-stride)) = (f (i-stride) : ℤ) := old _ (by omega)
  obtain ⟨u,ticks,run,cost,frame,res⟩ := Cell.path cur fit read (old i ix) pre
    ⟨(values i ix).1,(values _ (by omega)).1,(values _ (by omega)).1,(values i ix).2⟩
  change SameOutside (Cell.writes dst out) m u at frame
  have ctlGt : 256 < w.hi := by omega
  have here : 257 < dst ∧ 257 < out := by dsimp [dst,out]; omega
  have unmoved (j : ℕ) (nj : j ∉ Cell.regs) (hj : j ≠ dst ∧ j ≠ out ∧ j ≠ out+1 ∧ j ≠ out+2) :
      u j = m j := frame j (by simp [Cell.writes,nj,hj])
  have off (j : ℕ) (jlo : j ≤ 256) (nj : j ∉ Cell.regs) := unmoved j nj (by omega)
  have dec : u 164 = ((k+1 : ℕ) : ℤ) := (off 164 (by decide) (by decide)).trans guard
  have lit : u 241 = 1 := (off 241 (by decide) (by decide)).trans cur.one
  have decWidth : bits ((k : ℤ)+1) ≤ (w.env 0).width := by
    simpa using Merge.Rank.address_word w (show k+1 ≤ w.hi by omega)
  have oneWidth : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  let v := u.update 164 k
  have down : Steps w (.atom (.sub 164 164 Machine.one)) u v 1 := by
    simpa [v,Machine.one,Named.Op.lower,bank,Op.eval,dec,lit] using
      Steps.atom (w := w) (m := u) (.sub (164 : Fin 256) 164 Machine.one) (by intro d hh; cases hh) (by
        simp [safeOp,Machine.one,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,dec,lit,oneWidth,decWidth]
        omega)
  have keep (j : ℕ) (ne : j ≠ 164) : v j = u j := by simp [v,Finsupp.update_apply,ne]
  have sameReg (j : ℕ) (r : j ≤ 256) (nd : j ≠ 164) (h : j ∉ Cell.regs) := (keep j nd).trans (off j r h)
  have sub : Cell.writes dst out ⊆ changed (src+pitch) (links+3*pitch) pitch := by
    intro j hj
    rcases Finset.mem_union.mp hj with reg|heap
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem reg)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert,Finset.mem_singleton,dst,out] at heap
      simp only [Finset.mem_union,Finset.mem_Ico]
      omega
  refine ⟨v,ticks+1,run.seq down,by omega,(frame.mono sub).update (Finset.mem_union_left _ (by simp)) _,
    i+1,by omega,by simp [v],?_,?_,?_⟩
  · exact ⟨(sameReg 141 (by decide) (by decide) (by decide)).trans cur.oldCounts,
      (sameReg 157 (by decide) (by decide) (by decide)).trans cur.oldLinks,
      (sameReg 162 (by decide) (by decide) (by decide)).trans cur.stepSize,
      (sameReg 163 (by decide) (by decide) (by decide)).trans cur.double,
      (keep _ (by decide)).trans res.index,
      (keep _ (by decide)).trans (by simpa [dst,Nat.add_assoc] using res.countPtr),
      (keep _ (by decide)).trans (by simpa [out,Nat.mul_succ,Nat.add_assoc] using res.linkPtr),
      (sameReg 241 (by decide) (by decide) (by decide)).trans cur.one,
      (sameReg 242 (by decide) (by decide) (by decide)).trans cur.two,
      (sameReg 243 (by decide) (by decide) (by decide)).trans cur.three⟩
  · intro j hj
    exact (keep _ (by omega)).trans ((unmoved _ (by simp [Cell.regs,show ctl=256 by rfl]; omega)
      (by dsimp [dst,out]; omega)).trans (old j hj))
  · intro j hj
    by_cases atI : j=i
    · subst j
      exact ⟨(keep _ (by omega)).trans res.newCount,(keep _ (by omega)).trans res.first,
        (keep _ (by omega)).trans res.child0,(keep _ (by omega)).trans res.child1⟩
    · obtain ⟨a,b,c,d⟩ := prior j (by omega)
      have untouched (p : ℕ) (lo : 256 < p) (ne : p ≠ dst ∧ p ≠ out ∧ p ≠ out+1 ∧ p ≠ out+2) :=
        (keep _ (by omega : p ≠ 164)).trans (unmoved p (by simp [Cell.regs,show ctl=256 by rfl]; omega) ne)
      exact ⟨(untouched _ (by omega) (by dsimp [dst,out]; omega)).trans a,
        (untouched _ (by omega) (by dsimp [dst,out]; omega)).trans b,
        (untouched _ (by omega) (by dsimp [dst,out]; omega)).trans c,
        (untouched _ (by omega) (by dsimp [dst,out]; omega)).trans d⟩

theorem rows_path {w : Window} {m : Memory} {src links pitch stride : ℕ} (f : ℕ → ℕ)
    (bounds : Bounds w src links pitch stride) (values : ∀ j < pitch, f j ≤ w.hi ∧ count f stride j ≤ w.hi)
    (entry : Cell.Cursor m src links stride 0 (src+pitch) (links+3*pitch)) (counter : m 164 = pitch)
    (stored : ∀ j < pitch, m (src+j) = (f j : ℤ)) :
    ∃ u k, Steps w (Machine.counted 164 Machine.layerCell) m u k ∧ k ≤ 31*pitch+3 ∧
      SameOutside (changed (src+pitch) (links+3*pitch) pitch) m u ∧
      ∀ j < pitch, Wrote u f links (src+pitch) (links+3*pitch) stride j := by
  let I := fun left u => Inv u w f src links pitch stride left
  have low := bounds.above
  have endAt := bounds.room
  have sep := bounds.separate
  have reg : ctl < w.hi := by change 256 < _; omega
  have init : I pitch m := ⟨0,by omega,counter,by simpa using entry,stored,by intros; omega⟩
  have nd {k u} (st : I k u) : u 164 = (k : ℤ) := st.choose_spec.2.1
  have wd {k u} (st : I k u) : bits (u 164) ≤ (w.env 0).width := nd st ▸ Merge.Rank.address_word w
    (by obtain ⟨i,h,_⟩ := st; omega)
  have control : ctl ∈ changed (src+pitch) (links+3*pitch) pitch :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp)))
  obtain ⟨u,k,path,cost,frame,j,total,_,_,_,all⟩ := countDown (counter := (164 : Fin 256)) I 28 reg control
    nd wd (fun h => stable bounds h) (fun h => cell bounds values h) init
  have e : j = pitch := by omega
  exact ⟨u,k,path,cost,frame,e ▸ all⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Pass
