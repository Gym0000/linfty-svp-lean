import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertPartsDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Layer (TableInput)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def prepWords {r} (x : Coeff r) (i : ℕ) :=
  let z := Layer.joinedVector x i
  max (max i.size (zwidth x)) (max ((r+1).size+(r+1)+zwidth z+1) (coeffWords z))

theorem insertPrepIn {m r p s tb dp src i T X : ℕ} {B : Mat m (r+1)} {A : Table (r+1)}
    (x : Coeff r) (apart : src=0 ∨ src+r≤dp ∨ dp+r+1≤ src) (srcEnd : src=0 ∨ src+r≤T)
    (dstEnd : dp+(r+1)≤T) (wide : prepWords x i+T.size≤X) :
    let z := Layer.joinedVector x i
    FragmentIn (seqs Layer.prepParts) (Layer.prepInsertRegs ∪ words dp (r+1))
      (fun a => TableInput B A p s tb dp a ∧ a Layer.item.val=(src:ℤ) ∧ a Layer.index.val=(i:ℤ) ∧ CoeffAt a src x)
      (fun a => CoeffAt a dp z ∧ a Relax.key.val=(C5.parity z:ℤ) ∧ a 140=(zwidth z:ℤ))
      ⟨27+20*r+SlideMemory.vectorFee (r+1) (zwidth z),T,X⟩ := by
  intro z
  apply runWithSpec (fun a h => Layer.prep_insert h.1 x h.2.1 h.2.2.1 h.2.2.2 apart)
  rintro w fit a ⟨h,ptr,idx,vector⟩
  have hp : 257<dp := by have := h.stored.above; have := h.tableBelow; omega
  have ws : max (max i.size (zwidth x)) (max ((r+1).size+(r+1)+zwidth z+1) (coeffWords z))+T.size≤X := wide
  have addrW : T.size≤X := by omega
  have val (j : Fin r) : bits (x j)≤X := (SlideMemory.digit_le_width x j).trans (by omega)
  obtain ⟨b,k,join,_,ab,data⟩ := joinIn x dp src i T X hp apart srcEnd dstEnd addrW (by omega) val w fit a
    ⟨h.dest,ptr,idx,h.matrix.columns,h.literals,vector⟩
  have hb := h.keep (ab.mono (Finset.union_subset_union (by decide : Layer.joinRegs⊆Layer.insertRegs) (by rfl)))
  have pw : dp.size≤T.size := Nat.size_le_size (by omega)
  have kw : addressBits dp+addressBits (r+1)+(r+1)+zwidth z+1≤X := by change dp.size+(r+1).size+(r+1)+zwidth z+1≤X; omega
  obtain ⟨e,j,key,_,be,parity⟩ := keyIn z Layer.joined Relax.key dp hp w
    ⟨dstEnd.trans fit.1,kw.trans fit.2⟩ b ⟨hb.dest,hb.matrix.columns,hb.literals,data.elim (by intro eq; omega) And.right⟩
  have he := hb.keep (be.mono ((by decide : keyWrites Relax.key⊆Layer.insertRegs).trans Finset.subset_union_left))
  obtain ⟨c,l,meter,_,ec,width⟩ := coeffWidthIn Layer.joined 140 dp T X z (by decide) (by decide) (by decide) (by decide)
    (by omega) (Or.inr dstEnd) addrW (by omega) w fit e ⟨he.literals,he.matrix.columns,he.dest,data.bank be (by decide)⟩
  have endRun : Steps w (seqs [keyOf Layer.joined Relax.key,coeffWidth Layer.joined 140]) b c _ :=
    key.seq (meter.seq (Steps.skip _ _))
  have done := appendSteps join endRun
  exact ⟨_,_,done,(Executed.of_steps done) ▸ Layer.prep_count h x ptr idx vector apart⟩

theorem insertCommitIn {m d p s tb dp T X : ℕ} {B : Mat m d} {A : Table d} (z : Coeff d)
    (endAt : dp+d≤T) (addrW : T.size≤X) (valW : zwidth z≤X) :
    FragmentIn (.ifPos Relax.improve Layer.writeSettled .skip) (Layer.commitRegs B A z tb)
      (fun a => TableInput B A p s tb dp a ∧ CoeffAt a dp z ∧
        Relax.Decision B 0 (C5.score B 0 z) A tb (C5.parity z) a)
      (fun v => Slots.At (Layer.insertResult B A z) tb v) ⟨8+11*d,T,X⟩ := by
  apply runWithSpec (fun _ h => Layer.commit_path h.1 z h.2.1 h.2.2)
  rintro w fit a ⟨h,vec,choice⟩
  have hi := h.stored.above
  have room := h.tableBelow
  have bankCap : 257≤T := by omega
  have ww (n : ℕ) (hn : n≤T) : bits (n:ℤ)≤(w.env 0).width := (Nat.size_le_size hn).trans (addrW.trans fit.2)
  have go : ∃ v k, Steps w (.ifPos Relax.improve Layer.writeSettled .skip) a v k := by
    by_cases good : Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z)=true
    · have inside : C5.parity z<A.size := by by_contra hn; simp [Relax.eligible,hn] at good
      let j : Fin A.size := ⟨_,inside⟩
      let k := Slots.atIndex tb d j.val
      have atK : a 192=(k:ℤ) := choice.location inside
      have low : tb≤k := Nat.le_add_right ..
      have cell := (Finset.mem_Ico.mp (Slots.member tb j (Nat.le_refl d))).2
      have past : k+1+d≤dp := by change k+d<tb+A.size*(d+1) at cell; omega
      let os : Ops := [.store Relax.slot one,.add Relax.old Relax.slot one]
      let b := evalBlock os a
      have safe : safeBlock w os a := by
        have kt : k<T := by omega
        have wh := fit.1
        change T≤w.hi at wh
        simp [os,Relax.slot,Relax.old,one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,
          Finsupp.update_apply,atK,h.literals.2.1,show (192:ℕ)≠k by omega,show (45:ℕ)≠k by omega,
          show addressBits k≤_ from ww k kt.le,show bits (1:ℤ)≤_ from ww 1 (by omega)] <;> omega
      have fr : SameOutside ({190,k}:Finset ℕ) a b := evalBlock_frame (by
        simp [os,Relax.slot,Relax.old,one,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,Finsupp.update_apply,atK,
          show (192:ℕ)≠k by omega])
      have next : b Relax.old.val=((k+1:ℕ):ℤ) := by
        simp [b,os,Relax.old,Relax.slot,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,atK,
          h.literals.2.1,show (45:ℕ)≠k by omega,show (192:ℕ)≠k by omega]
      have reg (r : R) (ne : r.val≠190) : b r.val=a r.val := fr _ (by have := r.isLt; simp [ne]; omega)
      have lb : Literals b := ⟨(reg 44 (by decide)).trans h.literals.1,(reg 45 (by decide)).trans h.literals.2.1,
        (reg 46 (by decide)).trans h.literals.2.2⟩
      have source : CoeffAt b dp z := Or.inr ⟨(by omega),fun ix =>
        (fr _ (by have := ix.isLt; simp; omega)).trans ((vec.elim (by intro e; omega) And.right) ix)⟩
      obtain ⟨v,l,copy,_,_⟩ := copyIn Relax.old Layer.joined (k+1) dp T X z (by omega) (by decide) (by decide)
        (Or.inr (Or.inr past)) (Or.inr endAt) (by omega) addrW (fun i => (SlideMemory.digit_le_width z i).trans valW)
        w fit b ⟨next,(reg _ (by decide)).trans h.dest,(reg _ (by decide)).trans h.matrix.columns,lb,source⟩
      have tag : a Relax.improve.val=1 := by simpa [good] using choice.improves
      exact ⟨_,_,Steps.ifTrue (tag ▸ (by decide : 0<(1:ℤ))) (bankCap.trans fit.1) (tag ▸ ww 1 (by omega))
        ((Steps.block os safe).seq (copy.seq (Steps.skip _ _)))⟩
    · have tag : a Relax.improve.val=0 := by simpa [good] using choice.improves
      exact ⟨_,_,Steps.ifFalse (tag ▸ (by decide : ¬0<(0:ℤ))) (bankCap.trans fit.1) (tag ▸ ww 0 (by omega)) (Steps.skip _ _)⟩
  obtain ⟨v,k,run⟩ := go
  exact ⟨v,k,run,(Executed.of_steps run) ▸ Layer.commit_count h z vec choice⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
