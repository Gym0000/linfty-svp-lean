import LinftySVP.Layered.Impl.Terminal.CofactorPass

/-! Store the absolute determinant and choose the sign of the numerator
scale, then enter the cofactor loop from its actual three setup registers. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.CofactorPass
open Algorithm Structured Model Kit MatrixFill

def detStore : Ops := Machine.saveSlot Machine.Slot.denominator 63 ++ [.sub 183 Machine.zero 184]
def scaleCode : Text := .ifPos 183 (.atom (.sub 183 Machine.zero 182)) (.atom (Machine.mov 183 182))
def cofactorHead : Ops := Machine.saveSlot Machine.Slot.numeratorScale 183 ++
  Machine.loadSlot 189 Machine.Slot.coefficients ++ Machine.loadSlot 190 Machine.Slot.dim ++ [.const 180 1]
def setupParts : List Text := [block detStore,scaleCode,block cofactorHead]
def setupRegs : Finset ℕ := {180,183,189,190,245,ctl}
def setupWrites (s : ℕ) := setupRegs ∪ {s+42,s+43}

theorem scale_path {w : Window} {m : Memory} {D : ℕ} {raw : ℤ} (test : m 183= -raw)
    (word : m 182=D) (zero : m 240=0) (space : 256 < w.hi) (wide : bits raw ≤ (w.env 0).width)
    (dw : bits (D : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w scaleCode m u k ∧ k ≤ 4 ∧ SameOutside ({183,ctl}:Finset ℕ) m u ∧
      u 183=Label.adjustedScale D raw := by
  have tw : bits (m 183) ≤ (w.env 0).width := by
    rw [test]; change (-raw).natAbs.size ≤ _; rw [Int.natAbs_neg]; exact wide
  have zd : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  change addressBits D ≤ _ at dw
  by_cases h : raw<0
  · have go : 0 < m 183 := by rw [test]; omega
    have op := Steps.atom (w := w) (m := m) (.sub (183 : Fin 256) Machine.zero 182) (by intro d h; cases h)
      (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,word,zero,zd,dw]; omega)
    exact ⟨_,2,Steps.ifTrue go space tw op,by decide,(SameOutside.refl _ m).update (a := 183) (by simp) _,
      by simp [Label.adjustedScale,h,Named.Op.lower,bank,Op.eval,word,zero]⟩
  · have go : ¬0 < m 183 := by rw [test]; omega
    have op := Steps.atom (w := w) (m := m) (Machine.mov 183 182) (by intro d h; cases h)
      (by simp [safeOp,Machine.mov,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,word,zero,zd,dw]; omega)
    exact ⟨_,4,Steps.ifFalse go space tw op,le_rfl,
      ((SameOutside.refl _ m).update (a := 183) (by simp) _).update (by simp) 1,
      by simp [Label.adjustedScale,h,Machine.mov,Named.Op.lower,bank,Op.eval,word,zero,Finsupp.update_apply,show ctl=256 by rfl]⟩

private theorem store_path {w : Window} {m : Memory} {s : ℕ} {raw : ℤ} (rest : Bootstrap.Restored s m)
    (value : m 184=raw) (abs : m 63=(raw.natAbs : ℤ)) (low : 257<s) (room : s+43 < w.hi)
    (wide : bits raw ≤ (w.env 0).width) :
    let u := evalBlock detStore m
    Steps w (block detStore) m u 4 ∧ SameOutside ({245,s+43,183}:Finset ℕ) m u ∧
      u (s+43)=(raw.natAbs : ℤ) ∧ u 183= -raw := by
  obtain ⟨write,f,out⟩ := DirectoryBank.save 63 (by decide) rest.spill abs low room wide
  let x := evalBlock (Machine.saveSlot 43 63) m
  have z : x 240=0 := (f 240 (by simp; omega)).trans rest.zero
  have v : x 184=raw := (f 184 (by simp; omega)).trans value
  let ops : Ops := [.sub 183 Machine.zero 184]
  have safe : safeBlock w ops x := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,z,v,wide,show bits 0=0 by rfl]; omega
  have fr : writesIn {183} ops x := by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have h := evalBlock_frame fr
  rw [show detStore=Machine.saveSlot 43 63++ops from rfl,Merge.Signed.eval_append]
  refine ⟨Merge.Sequence.blocks _ _ write (Steps.block _ safe),(f.union_trans h).mono (by intro i hi; simp at hi ⊢; tauto),
    (h _ (by simp; omega)).trans out,?_⟩
  change (evalBlock ops x) 183= -raw
  simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,z,v]

private theorem head_path {w : Window} {m : Memory} {s C n : ℕ} {v : ℤ} (p : m 244=s) (value : m 183=v)
    (cf : m (s+39)=C) (dim : m (s+37)=n) (low : 257 < s) (room : s+42 < w.hi) (cb : C ≤ w.hi)
    (nb : n ≤ w.hi) (wide : bits v ≤ (w.env 0).width) :
    ∃ u, Steps w (block cofactorHead) m u 10 ∧ SameOutside ({245,180,189,190,s+42}:Finset ℕ) m u ∧
      u (s+42)=v ∧ u 180=1 ∧ u 189=(C : ℤ) ∧ u 190=(n : ℤ) := by
  obtain ⟨a,f,out⟩ := DirectoryBank.save 183 (by decide) p value low room wide
  obtain ⟨b,g,cursor⟩ := DirectoryBank.load 189 ((f 244 (by simp; omega)).trans p)
    ((f _ (by simp; omega)).trans cf) low (by omega) (Merge.Rank.address_word w cb)
  have fg := f.union_trans g
  obtain ⟨c,h,len⟩ := DirectoryBank.load 190 ((fg 244 (by simp; omega)).trans p)
    ((fg _ (by simp; omega)).trans dim) low (by omega) (Merge.Rank.address_word w nb)
  let x := evalBlock (Machine.loadSlot 190 37) (evalBlock (Machine.loadSlot 189 39) (evalBlock (Machine.saveSlot 42 183) m))
  let ops : Ops := [.const 180 1]
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w ops x := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,w1]; omega
  have fr : writesIn {180} ops x := by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have d := evalBlock_frame fr
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ a b) c) (Steps.block _ safe)
  have fghd := (fg.union_trans h).union_trans d
  refine ⟨_,run,fghd.mono (by intro i hi; simp at hi ⊢; tauto),
    ((g.union_trans h).union_trans d _ (by simp; omega)).trans out,?_,
    ((h.union_trans d) _ (by decide)).trans cursor,(d _ (by decide)).trans len⟩
  simp [ops,evalBlock,Named.Op.lower,bank,Op.eval]

theorem setup_path {w : Window} {m : Memory} {s C n D : ℕ} {raw : ℤ} (rest : Bootstrap.Restored s m)
    (value : m 184=raw) (abs : m 63=(raw.natAbs : ℤ)) (den : m 182=D) (cf : m (s+39)=C) (dim : m (s+37)=n)
    (low : 257 < s) (room : s+43 < w.hi) (cb : C ≤ w.hi) (nb : n ≤ w.hi)
    (wide : bits raw ≤ (w.env 0).width) (dw : bits (D : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (Machine.seqs setupParts) m u k ∧ k ≤ 18 ∧ SameOutside (setupWrites s) m u ∧
      u (s+43)=(raw.natAbs : ℤ) ∧ u (s+42)=Label.adjustedScale D raw ∧ u 180=1 ∧ u 189=(C : ℤ) ∧ u 190=(n : ℤ) := by
  obtain ⟨store,f,abs',test⟩ := store_path rest value abs low room wide
  obtain ⟨v,k,sign,b,g,scale⟩ := scale_path test ((f 182 (by simp; omega)).trans den)
    ((f 240 (by simp; omega)).trans rest.zero) (by omega) wide dw
  have fg := f.union_trans g
  have sw : bits (Label.adjustedScale D raw) ≤ (w.env 0).width := by
    unfold Label.adjustedScale; split
    · change (-(D : ℤ)).natAbs.size ≤ _; rw [Int.natAbs_neg]; exact dw
    · exact dw
  obtain ⟨u,hd,h,scaled,sel,ptr,count⟩ := head_path ((fg 244 (by simp [show ctl=256 by rfl]; omega)).trans rest.spill)
    scale ((fg _ (by simp [show ctl=256 by rfl]; omega)).trans cf) ((fg _ (by simp [show ctl=256 by rfl]; omega)).trans dim)
    low (by omega) cb nb sw
  exact ⟨u,_,store.seq (sign.seq (hd.seq (Steps.skip w u))),by omega,
    (fg.union_trans h).mono (by intro i hi; simp [setupWrites,setupRegs] at hi ⊢; tauto),
    ((g.union_trans h) _ (by simp [show ctl=256 by rfl]; omega)).trans abs',scaled,sel,ptr,count⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.CofactorPass
