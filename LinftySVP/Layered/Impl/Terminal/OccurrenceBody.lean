import LinftySVP.Layered.Impl.Terminal.OccurrenceBank
import LinftySVP.Layered.Impl.Terminal.OccurrenceSwitch
import LinftySVP.Layered.Impl.Terminal.OccurrenceHead
import LinftySVP.Layered.Impl.Terminal.OccurrencePublish

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Merge Search Search.Terminal
open private Machine.occurrence Machine.coordinate from LinftySVP.Layered.Impl.Terminal.Index

def key (x : ScanPacket) (i : Fin x.total) := Model.label x.a.B x.grid.gamma x.center (value x i)
def mask (x : ScanPacket) (i : Fin x.total) := Masks.encode (category (Model.inside x.grid.ell) (value x i))
def registers := sideRegs ∪ headBank ∪ Label.rowWrites ∪ ({113,114}:Finset ℕ) ∪ outputRegs
def changed (x : ScanPacket) (i : ℕ) := registers ∪ {x.areas.records+2*i,x.areas.records+2*i+1,x.areas.masks+i}

theorem key_lt (x : ScanPacket) (j : Fin x.a.n) (pivot : Model.pivot x.grid.gamma.u=some j) (small : x.grid.gamma.u j < x.grid.gamma.p)
    (i : Fin x.total) : key x i < x.grid.gamma.p := by
  letI : NeZero x.grid.gamma.p := ⟨by omega⟩
  change Model.label x.a.B x.grid.gamma x.center (value x i) < _
  rw [Model.label,pivot]; exact ZMod.val_lt _

theorem mask_lt (x : ScanPacket) (i : Fin x.total) : mask x i < 2^x.a.n :=
  (ClassVector.ofFn (category (Model.inside x.grid.ell) (value x i))).code.isLt

structure Result (x : ScanPacket) (i : Fin x.total) (u : Memory) : Prop where
  key : u (x.areas.records+2*i.val)=(Occurrences.key x i : ℤ)
  id : u (x.areas.records+2*i.val+1)=(i.val : ℤ)
  mask : u (x.areas.masks+i.val)=(Occurrences.mask x i : ℤ)
  next : Cursor x (i.val+1) u

theorem occurrence (x : ScanPacket) (j : Fin x.a.n) (i : Fin x.total) {m : Memory} (tape : Tape x j m) (bank : Bank x j m)
    (cur : Cursor x i.val m) (fit : x.Fits) (width : Widths x) (wide : stdWidth x.a ≤ x.w.width)
    (pivot : Model.pivot x.grid.gamma.u=some j) (small : x.grid.gamma.u j < x.grid.gamma.p) :
    ∃ u k, Steps x.w Machine.occurrence m u k ∧ k ≤ 37*x.a.n+45 ∧ SameOutside (changed x i.val) m u ∧ Result x i u := by
  have b := bounds x fit; have lo := fit.low; have headRoom := b.start; have high := x.w.above; have rawEnd := b.centerEnd
  have mr := b.masks; have recs := b.records; have co := b.cofactorEnd; have par := fit.parent
  have arena := fit.arena; have toEnd : x.s ≤ x.w.hi := (Nat.le_add_right ..).trans arena
  have row := pointer_room x i
  obtain ⟨v,k₁,sw,b₁,f,ptr⟩ := side_path x i width fit wide cur.id bank.left cur.current bank.right bank.constants.zero
  have heap (a : ℕ) (gt : 257 < a) := f a (by simp [sideRegs,show ctl=256 by rfl]; omega)
  obtain ⟨head,g,count,cursor⟩ := head_path (w := x.w) x.s x.a.n (pointer x i.val) (Layout.center x.w x.a.n) x.areas.cofactors
    ((f 244 (by decide)).trans bank.spill) ((f 240 (by decide)).trans bank.constants.zero) ptr ((heap _ (by omega)).trans tape.center)
    ((heap _ (by omega)).trans tape.cofactor) ((heap _ (by omega)).trans tape.dimension) lo (by omega) (by omega) (by omega) (by omega) (by omega)
  let y := evalBlock rowHead v
  have fg := f.union_trans g
  have keep (a : ℕ) (gt : 257 < a) := fg a (by simp [sideRegs,headBank,show ctl=256 by rfl]; omega)
  have inputs : Tape x j y := tape.keep (fun q a _ => keep q (by omega)) (fun q _ => keep _ (by omega))
  have ctx : Bank x j y := bank.keep (fun p hp => fg _ (Finset.disjoint_left.mp (by decide : Disjoint bankRegs (sideRegs ∪ headBank)) hp))
  have rows := packet_rows x inputs.packet
  obtain ⟨t,k₂,coords,b₂,h,out⟩ := Label.coordinate_row x.a x.grid.ell (Label.coeff x.a j) (value x i) x.center
    (pointer x i.val) (Layout.center x.w x.a.n) x.areas.cofactors (rows.vectors i) rows.center inputs.values
    (by omega) (by have := b.center; omega) (by omega) (row.2.trans toEnd) b.centerEnd b.cofactorEnd (width.rows i) width.center width.scale
    (Label.coefficient_bits x.a j) wide ctx.constants cursor count
  let val := Label.accumulate (Label.coeff x.a j) (value x i) x.center
  have seen (a : ℕ) (mem : a ∈ bankRegs) := h a (Finset.disjoint_left.mp (by decide : Disjoint bankRegs Label.rowWrites) mem)
  have price : Label.Quotients t val.num val.den x.grid.gamma.p (Label.scale x.a j) (Label.rawDet x.a j).natAbs (Label.inverse x.a x.grid.gamma j) :=
    ⟨out.numerator,out.denominator,(seen 134 (by decide)).trans ctx.prime,(seen 135 (by decide)).trans ctx.scale,
      (seen 136 (by decide)).trans ctx.determinant,(seen 137 (by decide)).trans ctx.inverse⟩
  obtain ⟨quot,e,key_⟩ := Label.label_word x.a x.grid.gamma j (value x i) x.center pivot small width.prime
    (width.rows i) width.center (by omega) wide price
  let z := evalBlock keyOps t
  have history := (fg.union_trans h).union_trans e
  have before := (g.union_trans h).union_trans e
  have ix := i.isLt
  have bound := (payload_fits_word x.a).trans (wide.trans (show x.w.width ≤ (x.w.env 0).width by simp [Window.env]; omega))
  have kw : bits (key x i : ℤ) ≤ (x.w.env 0).width := (Nat.size_le_size (key_lt x j pivot small i).le).trans (width.prime.trans bound)
  have widthN : x.a.n ≤ (x.w.env 0).width := by
    have p := Nat.le_self_pow (by decide : (6:ℕ)≠0) (Label.magnitude x.a)
    have n : x.a.n ≤ Label.magnitude x.a := by unfold Label.magnitude; omega
    change 100*(Label.magnitude x.a)^6 ≤ x.w.width at wide; simp [Window.env]; omega
  have mw : bits (mask x i : ℤ) ≤ (x.w.env 0).width := (Nat.size_le.mpr (mask_lt x i)).trans widthN
  obtain ⟨store,fr,keyOut,idOut,maskOut,p',m',next,advance⟩ := publish (w := x.w) (x.areas.records+2*i.val) (x.areas.masks+i.val) i.val
    (pointer x i.val) (2*x.a.n) (mask x i) (key x i) key_ ((history 130 (by decide)).trans cur.id) ((before 131 (by decide)).trans ptr)
    ((history 129 (by decide)).trans bank.stride) ((e 127 (by decide)).trans out.code)
    ((history 138 (by decide)).trans cur.output) ((history 139 (by decide)).trans cur.masks)
    ((history 241 (by decide)).trans bank.constants.one) (by omega) (by omega) (by omega) (by omega) (by omega) fit.width kw mw
  let u := evalBlock publishOps z
  have final := Sequence.blocks keyOps publishOps quot store
  have all := sw.seq (head.seq (coords.seq (final.seq (Steps.skip x.w u))))
  have frame : SameOutside (changed x i.val) m u := (history.union_trans fr).mono (by
    intro j h; simpa only [changed,registers,outputWrites,Finset.mem_union,or_assoc] using h)
  exact ⟨u,_,all,by omega,frame,⟨keyOut,idOut,maskOut,⟨next,(boundary x i.val).2.symm ▸ advance,
    by simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using p',by simpa only [Nat.add_assoc] using m'⟩⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
