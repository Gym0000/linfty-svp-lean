import LinftySVP.Layered.Impl.Terminal.RecordStore

/-! Every original occurrence consumes one loop iteration and produces its
own physical ID, a bounded residue and an n-bit mask. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit
open private Machine.equal Machine.coordinate Machine.occurrence from LinftySVP.Layered.Impl.Terminal.Index

def sideSwitch := Machine.equal 130 132 (.atom (Machine.mov 131 133)) .skip
def readBases := Machine.loadSlot 111 Machine.Slot.center ++ Machine.loadSlot 112 Machine.Slot.coefficients
def initAccum : Ops := [Machine.mov 110 131,.const 113 0,.const 114 1,.const 127 0]
def rowHead := readBases ++ Machine.loadSlot 128 Machine.Slot.dim ++ initAccum
def headBank : Finset ℕ := {110,111,112,113,114,127,128,245}
def occurrenceBank : Finset ℕ := {131,239,ctl} ∪ headBank ∪ coordWrites ∪ publishRegs

private theorem head {s n : ℕ} {m : Memory} (sp : m 244=s) (dim : m (s+37)=n) (lo : 257 < s) :
    let u := evalBlock rowHead m
    RawPath (block rowHead) m u 13 ∧ SameOutside headBank m u ∧ u 128=(n : ℤ) ∧ u 127=0 := by
  have g := block_frame (D := {111,112,245}) readBases m (by decide)
  have pv := raw_loadSlot 128 37 s _ ((g 244 (by decide)).trans sp) lo
  have dim' := pv.2.trans ((g (s+37) (by simp; omega)).trans dim)
  let v := evalBlock (Machine.loadSlot 128 37) (evalBlock readBases m)
  have t := block_frame (D := {110,113,114,127}) initAccum v (by decide)
  refine ⟨raw_block _ _ (by decide),block_frame _ _ (by decide),?_,?_⟩
  · rw [rowHead,Merge.Signed.eval_append,Merge.Signed.eval_append]; exact (t 128 (by decide)).trans dim'
  · rw [rowHead,Merge.Signed.eval_append]
    simp [initAccum,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

structure Cursor (s n p out loc i : ℕ) (m : Memory) : Prop where
  pointer : m 244=s
  one : m 241=1
  two : m 242=2
  dim : m (s+37)=n
  modulus : m 134=p
  id : m 130=i
  record : m 138=((out+2*i : ℕ) : ℤ)
  mask : m 139=((loc+i : ℕ) : ℤ)

theorem occurrence_path {m : Memory} {s n p out loc i T : ℕ} (c : Cursor s n p out loc i m)
    (high : 257 < s) (space : s+44 ≤ out) (apart : out+2*T ≤ loc) (active : i < T) (pos : 0<p) :
    ∃ (u : Memory) (k key mask : ℕ), RawPath Machine.occurrence m u k ∧ k ≤ 37*n+45 ∧
      SameOutside (occurrenceBank ∪ {out+2*i,out+2*i+1,loc+i}) m u ∧ Cursor s n p out loc (i+1) u ∧
      key < p ∧ mask < 2^n ∧ u (out+2*i)=(key : ℤ) ∧ u (out+2*i+1)=(i : ℤ) ∧ u (loc+i)=(mask : ℤ) := by
  obtain ⟨x,k₁,side,b₁,f⟩ := register_path (D := {131,239,ctl}) sideSwitch (by decide) m
  have cnt := (f _ (by simp [show ctl=256 by rfl]; omega)).trans c.dim
  obtain ⟨init,g,nr,empty⟩ := head ((f 244 (by decide)).trans c.pointer) cnt high
  have fg := f.union_trans g
  obtain ⟨t,k₂,mask,run,b₂,h,maskVal,maskSize⟩ := coordinates_bounded n _ nr empty
    ((fg 241 (by decide)).trans c.one) ((fg 242 (by decide)).trans c.two)
  have prev := fg.union_trans h
  obtain ⟨key,keySize,store,fr,res,idx,storedMask,inc,rc,mk⟩ := store_record
    ((prev 134 (by decide)).trans c.modulus) pos ((prev 130 (by decide)).trans c.id)
    ((prev 138 (by decide)).trans c.record) ((prev 139 (by decide)).trans c.mask)
    maskVal ((prev 241 (by decide)).trans c.one) (by omega) (by omega)
  let u := evalBlock finalOps t
  have all : SameOutside (occurrenceBank ∪ {out+2*i,out+2*i+1,loc+i}) m u :=
    (prev.union_trans fr).mono (by intro z hz; simpa only [occurrenceBank,Finset.mem_union,or_assoc] using hz)
  have keep (x : ℕ) (before : x<out) (nb : x ∉ occurrenceBank) :=
    all x (by simp [nb]; omega)
  have dep : s+37 ∉ occurrenceBank := by
    intro hh; have := Finset.mem_range.mp ((by decide : occurrenceBank ⊆ Finset.range 257) hh); omega
  have bside : k₁ ≤ 8 := b₁.trans (by decide)
  refine ⟨u,_,key,mask,side.seq (init.seq (run.seq (store.seq (.skip u)))),by omega,all,
    ⟨(keep 244 (by omega) (by decide)).trans c.pointer,(keep 241 (by omega) (by decide)).trans c.one,
     (keep 242 (by omega) (by decide)).trans c.two,(keep _ (by omega) dep).trans c.dim,
     (keep 134 (by omega) (by decide)).trans c.modulus,inc,?_,?_⟩,keySize,maskSize,res,idx,storedMask⟩
  · convert rc using 1 <;> push_cast <;> ring
  · simpa [Nat.add_assoc] using mk

end LinftySVP.Layered.Main.Impl.Terminal.Termination
