import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVectorBounds
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBitLength
import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def coeffWords {d} (z : Coeff d) := max 2 (max (zwidth z) (max d.size (1+d*(zwidth z+1)).size))

theorem coeffWidthIn {d} (src dst : R) (p T X : ℕ) (z : Coeff d) (hs : 67 ≤ src.val) (hd : 67≤dst.val)
    (ne : src.val ≠ dst.val) (dr : dst.val ≠ rank.val) (cap : 257≤T) (space : p=0 ∨ p+d≤T)
    (addrW : T.size≤X) (numW : coeffWords z ≤ X) :
    FragmentIn (coeffWidth src dst) (insert dst.val (locals 67))
      (fun u => Literals u ∧ u rank.val=(d:ℤ) ∧ u src.val=(p:ℤ) ∧ CoeffAt u p z)
      (fun u => u dst.val=(zwidth z:ℤ)) ⟨SlideMemory.vectorFee d (zwidth z),T,X⟩ := by
  apply runWithSpec (fun v h => coeffWidth_path src dst p z v hs hd ne dr h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w fit m ⟨lit,ranked,base,stored⟩
  let D := insert dst.val (locals 67)
  let W := insert dst.val (insert 63 (insert 65 (locals 50 ∪ integerScratch)))
  let cell := seqs [getZ 63 src 61,bitLength 63 65,block [.add dst dst 65,inc dst]]
  let Inv (j : ℕ) (a : Memory) := SameOutside D m a ∧ ∃ acc : ℕ, acc≤1+j*(zwidth z+1) ∧ a dst.val=(acc:ℤ)
  have sub : W⊆D := by intro k hk; simp [W,D,integerScratch,locals] at hk ⊢; omega
  have ctr : cursors 61 62⊆D := by intro k hk; simp [cursors,D,locals] at hk ⊢; omega
  have stable (j : ℕ) {a b : Memory} (fr : SameOutside (cursors 61 62) a b) (h : Inv j a) : Inv j b := by
    obtain ⟨f,acc,small,eq⟩ := h
    exact ⟨f.trans (fr.mono ctr),acc,small,(fr _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans eq⟩
  have keepLit {u : Memory} (f : SameOutside D m u) : Literals u := by
    refine ⟨(f _ ?_).trans lit.1,(f _ ?_).trans lit.2.1,(f _ ?_).trans lit.2.2⟩ <;> simp [D,locals,show ctl=256 from rfl] <;> omega
  have twoX : 2≤X := (le_max_left ..).trans numW
  have wZ : zwidth z ≤ X := (le_max_left ..).trans ((le_max_right ..).trans numW)
  have other := (le_max_right ..).trans ((le_max_right ..).trans numW)
  have accum : (1+d*(zwidth z+1)).size≤X := (le_max_right ..).trans other
  have fresh (h : dst.val≠61 ∧ dst.val≠62 ∧ dst.val≠45) :
      61∉W ∧ 62∉W ∧ 45∉W := by simp [W,integerScratch,locals,show ctl=256 from rfl]; omega
  obtain ⟨f61,f62,f45⟩ := fresh (by omega)
  have step := FragmentIn.times 61 62 rank cell d (15+5*zwidth z) T X Inv W (by decide) (by decide)
    (by decide) (by decide) f61 f62 f45 stable cap (max_le (by omega) ((le_max_left ..).trans other)) (by
      intro j win hw a hj
      obtain ⟨⟨f,acc,bound,prev⟩,ix,_,_⟩ := hj
      have ap := (f src.val (by simp [D,ne,outside_reg src hs])).trans base
      have mem : (if p=0 then 0 else a (p+j.val))=z j := by
        rcases stored with ⟨rfl,rfl⟩|⟨hi,read⟩
        · simp
        · simp [show p≠0 by omega,(f _ (by have := dst.isLt; simp [D,locals,show ctl=256 from rfl]; omega)).trans (read j)]
      have whereAt : p=0 ∨ 257<p ∧ p+j.val<T := by
        rcases stored with h|h
        · exact Or.inl h.1
        · exact Or.inr ⟨h.1,by have := h.1; rcases space with eq|room <;> omega⟩
      have digit := SlideMemory.digit_le_width z j
      obtain ⟨b,k,get,gf,ab,value⟩ := getZIn 63 src 61 p j.val T X (z j) cap whereAt addrW (digit.trans wZ) win hw a ⟨ap,ix,mem⟩
      have inc1 : insert (63:ℕ) (locals 50) ⊆ W := by intro k h; simp [W] at h ⊢; tauto
      have inc2 : insert (65:ℕ) integerScratch ⊆ W := by intro k h; simp [W] at h ⊢; tauto
      have fb := f.trans (ab.mono (inc1.trans sub))
      obtain ⟨c,l,met,lf,bc,size⟩ := bitLengthIn 63 65 (z j) win ⟨cap.trans hw.1,(max_le twoX (digit.trans wZ)).trans hw.2⟩
        b ⟨keepLit fb,value⟩
      have fc := fb.trans (bc.mono (inc2.trans sub))
      have pc : c dst.val=(acc:ℤ) := (bc _ (by have := dst.isLt; simp [integerScratch,show ctl=256 from rfl]; omega)).trans
        ((ab _ (by have := dst.isLt; simp [locals,show ctl=256 from rfl]; omega)).trans prev)
      let n := (z j).natAbs.size
      have sz : c 65=(n:ℤ) := size
      have lim := Nat.mul_le_mul_right (zwidth z+1) (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at lim
      have readW (q : ℕ) (le : q≤1+d*(zwidth z+1)) : bits (q:ℤ) ≤ (win.env 0).width :=
        (Nat.size_le_size le).trans (accum.trans hw.2)
      have addW : bits ((acc:ℤ)+n) ≤ (win.env 0).width := by
        simpa only [Nat.cast_add] using readW (acc+n) (by dsimp [n]; omega)
      let os : Ops := [.add dst dst 65,inc dst]
      have safeAdd : safeBlock win os c := by
        have cap' := cap.trans hw.1
        have lc := keepLit fc
        simp [os,inc,one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
          pc,sz,show 45≠dst.val by omega,lc.2.1,show addressBits acc ≤ _ from readW acc (by omega),
          show addressBits n ≤ _ from readW n (by dsimp [n]; omega),addW,show bits (1:ℤ) ≤ _ from (by omega : 1≤X).trans hw.2] <;> omega
      have cf : SameOutside W c (evalBlock os c) := evalBlock_frame (by simp [W,os,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
      have af := ((ab.mono inc1).trans (bc.mono inc2)).trans cf
      have cost : l≤9+5*n := lf
      refine ⟨_,_,get.seq (met.seq ((Steps.block os safeAdd).seq (Steps.skip _ _))),?_,af,f.trans (af.mono sub),acc+n+1,?_,?_⟩
      · change k≤4 at gf
        change k+(l+(2+0))≤15+5*zwidth z
        dsimp [n] at cost; omega
      · rw [Nat.succ_mul]; dsimp [n]; omega
      · simp [os,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show 45≠dst.val by omega,pc,sz,(keepLit fc).2.1])
  let v := m.update dst.val 1
  have mv := (SameOutside.refl D m).update (Finset.mem_insert_self ..) 1
  obtain ⟨c,k,loop,fee,_⟩ := step w fit v ⟨⟨mv,1,by simp,by simp [v]⟩,(mv _ (by
    have : rank.val=161 := rfl; simp [D,locals,show ctl=256 from rfl]; omega)).trans ranked,(keepLit mv).1,(keepLit mv).2.1⟩
  have beginRun : Steps w (op (.const dst 1)) m v 1 :=
    constStep dst 1 (cap.trans fit.1) ((by omega : 1≤X).trans fit.2)
  exact ⟨_,_,beginRun.seq (loop.seq (Steps.skip _ _)),by
    change 1+(k+0) ≤ 1+SlideMeasure.cost d (15+5*zwidth z)
    change k≤SlideMeasure.cost d (15+5*zwidth z) at fee; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
