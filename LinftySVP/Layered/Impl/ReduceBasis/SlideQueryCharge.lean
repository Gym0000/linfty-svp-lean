import LinftySVP.Layered.Impl.ReduceBasis.SlideRecord
import LinftySVP.Layered.Impl.ReduceBasis.MVBasisWidth

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 5000

def chargeCode : Text := .seq basisWidth (.seq (coeffWidth 170 139)
  (.seq (op (.add widthArg wb 139)) charge))
def chargeCells := widthWrites ∪ insert 139 (locals 67) ∪ {154} ∪ billWrites

theorem charged {m d} (B : Mat m d) (z : Coeff d) (rp dst p ops pk : ℕ) (v : Memory)
    (h : Ready B z rp dst p ops pk v) :
    ∃ u, Physical chargeCode v u ∧ SameOutside chargeCells v u ∧
      MV.Ledger u (arithmeticFee (width B+zwidth z)) (max pk (width B+zwidth z)) := by
  obtain ⟨a,measure,fa,w⟩ := basisWidth_path B p (2*d) v h.basis h.literals
  have lit : Literals a := ⟨(fa 44 (by decide)).trans h.literals.1,
    (fa 45 (by decide)).trans h.literals.2.1,(fa 46 (by decide)).trans h.literals.2.2⟩
  have here : CoeffAt a dst z := by
    rcases h.answer with null|⟨hi,vec⟩
    · exact Or.inl null
    · exact Or.inr ⟨hi,fun i => (fa _ (by simp [widthWrites,locals,show ctl=256 from rfl]; omega)).trans (vec i)⟩
  obtain ⟨b,count,fb,zlen⟩ := coeffWidth_path 170 139 dst z a (by decide) (by decide) (by decide) (by decide)
    lit ((fa 161 (by decide)).trans h.basis.columns) ((fa 170 (by decide)).trans h.result) here
  let c := b.update 154 (b 152+b 139)
  have sum : Physical (op (.add widthArg wb 139)) b c := Physical.instruction _ _ (by simp [Named.Op.lower])
  have fc : SameOutside ({154} : Finset ℕ) b c := (SameOutside.refl _ b).update (by decide) _
  have before : SameOutside (widthWrites ∪ insert 139 (locals 67) ∪ {154}) v c :=
    ((fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right) |>.mono Finset.subset_union_left).trans
      (fc.mono Finset.subset_union_right)
  have lit' : Literals c := ⟨(before 44 (by decide)).trans h.literals.1,(before 45 (by decide)).trans h.literals.2.1,
    (before 46 (by decide)).trans h.literals.2.2⟩
  have arg : c widthArg.val=((width B+zwidth z : ℕ) : ℤ) := by
    have wa := (fb 152 (by decide)).trans w
    change b 139=(zwidth z : ℤ) at zlen
    simp [c,widthArg,Finsupp.update_apply,wa,zlen]
  obtain ⟨u,bill,fr,res⟩ := charge_path c _ 0 pk arg
    (h.ledger.keep before (by decide) (by decide)) lit'
  exact ⟨u,measure.seq (count.seq (sum.seq bill)),(before.mono Finset.subset_union_left).trans
    (fr.mono Finset.subset_union_right),by simpa only [Nat.zero_add] using res⟩

def recordRegs : List R := [6,7,5,4,218]
def finishOps : Ops := [.const 141 0,.add 249 3 141,.const 250 1,.add 146 4 141,.add 218 218 216]
def recordCode : Text := .seq (SlideRecord.code 0 recordRegs) (block finishOps)
def recordCells (rp : ℕ) : Finset ℕ := {140,141,143,146,218,249,250} ∪ Finset.Ico rp (rp+5)

structure Published (rp dst p m d work localFee : ℕ) (v : Memory) : Prop where
  fields : v rp=(m : ℤ) ∧ v (rp+1)=(d : ℤ) ∧ v (rp+2)=(p : ℤ) ∧ v (rp+3)=(dst : ℤ) ∧ v (rp+4)=(work : ℤ)
  answer : v 146=(dst : ℤ)
  queries : v 249=(rp : ℤ)
  count : v 250=1
  total : v 218=((work+localFee : ℕ) : ℤ)

theorem publish {rp dst p m d work fee : ℕ} (u : Memory) (above : 257<rp)
    (par : Params u rp dst p m d) (child : u 218=(work : ℤ)) (localOps : u 216=(fee : ℤ)) :
    ∃ v, Physical recordCode u v ∧ SameOutside (recordCells rp) u v ∧ Published rp dst p m d work fee v := by
  obtain ⟨a,copy,fr,read⟩ := SlideRecord.run recordRegs rp 0 u above par.desc (by
    intro r h; simp [recordRegs] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)
  let v := evalBlock finishOps a
  let W : Finset ℕ := {141,146,218,249,250}
  have fg : SameOutside W a v := evalBlock_frame (by simp [W,finishOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have same (i : ℕ) (low : i≤250) (ok : i∉SlideRecord.temps) : a i=u i :=
    fr _ (by simp [SlideRecord.cells,ok]; omega)
  have p₃ := (same 3 (by decide) (by decide)).trans par.desc
  have p₄ := (same 4 (by decide) (by decide)).trans par.answer
  have ops := (same 216 (by decide) (by decide)).trans localOps
  have wk := (same 218 (by decide) (by decide)).trans child
  have fields (i : Fin recordRegs.length) : v (rp+i.val)=u recordRegs[i].val := by
    exact (fg _ (by simp [W]; omega)).trans (by simpa using read i)
  have whole : SameOutside (recordCells rp) u v := (fr.mono (by
    intro i h; simp [SlideRecord.cells,SlideRecord.temps,recordRegs,recordCells] at *; tauto)).trans
    (fg.mono (by intro i h; simp [W,recordCells] at *; tauto))
  refine ⟨v,copy.seq (Physical.blockRun _ _ (by simp [finishOps,Named.Op.lower])),whole,
    ⟨(fields ⟨0,by decide⟩).trans par.rows,(fields ⟨1,by decide⟩).trans par.rank,(fields ⟨2,by decide⟩).trans par.src,(fields ⟨3,by decide⟩).trans par.answer,
      (fields ⟨4,by decide⟩).trans child⟩,?_,?_,?_,?_⟩
  all_goals simp [v,finishOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,p₃,p₄,ops,wk]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
