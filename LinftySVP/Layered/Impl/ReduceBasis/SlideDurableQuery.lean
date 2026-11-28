import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallDense
import LinftySVP.Layered.Impl.ReduceBasis.SlideQuery

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDurable
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideInstall (Data)
open SlideWire (word)

def Header {m d} (_B : Mat m d) (rp bp zp work : ℕ) (u : Memory) :=
  u rp=(m : ℤ) ∧ u (rp+1)=(d : ℤ) ∧ u (rp+2)=(bp : ℤ) ∧ u (rp+3)=(zp : ℤ) ∧ u (rp+4)=(work : ℤ)

def Stored (rp zp : ℕ) (q : Query) (u : Memory) :=
  Header q.basis rp (zp+q.rank) zp q.ops u ∧ Data q.answer zp u ∧ Data (word q.basis) (zp+q.rank) u

theorem read {rp zp q u} (h : Stored rp zp q u) : MV.ConditionPort.readQuery u rp=q := by
  rcases q with ⟨m,d,B,z,work⟩
  rcases h with ⟨⟨hm,hd,hb,hz,hw⟩,coef,rows⟩
  let pack (height rank base ans ops : ℤ) : Query :=
    ⟨height.toNat,rank.toNat,MV.ConditionPort.readBasis u base.toNat height.toNat rank.toNat,
      fun i => u (ans.toNat+i.val),ops.toNat⟩
  change pack (u rp) (u (rp+1)) (u (rp+2)) (u (rp+3)) (u (rp+4))=_
  rw [hm,hd,hb,hz,hw]
  have b : MV.ConditionPort.readBasis u (zp+d) m d=B := by
    funext i j; exact Gram.wordRat_of (SlideWire.toPairs B _ _ rows i j)
  change Query.mk m d (MV.ConditionPort.readBasis u (zp+d) m d) (fun i => u (zp+i.val)) work=_
  rw [b,funext coef]

def patchOps : Ops := [.const 142 2,.add 140 140 142,.store 140 141]
def patchTexts := [SlideWorkspace.get 14 140,SlideWorkspace.get 51 141,Layered.block patchOps]
def writes (rp : ℕ) : Finset ℕ := {155,140,141,142,rp+2}

/-- Paid retargeting of the actual three texts in ask. An arbitrary old
basis pointer is allowed, as the only store replaces descriptor word two. -/
theorem relocate {m d} (B : Mat m d) (z : Coeff d) (work fp rp zp old : ℕ)
    (hf : 257<fp) (hr : 257<rp) (gap : rp+5 ≤ zp) :
    Paid (seqs patchTexts) (writes rp)
      (fun u => u 3=(fp : ℤ) ∧ u (fp+14)=(rp : ℤ) ∧ u (fp+51)=((zp+d : ℕ) : ℤ) ∧
        Header B rp old zp work u ∧ Data z zp u ∧ Data (word B) (zp+d) u)
      (Stored rp zp ⟨m,d,B,z,work⟩) 9 := by
  let bp := zp+d
  let P (u : Memory) := u 3=(fp : ℤ) ∧ u (fp+14)=(rp : ℤ) ∧ u (fp+51)=(bp : ℤ) ∧
    Header B rp old zp work u ∧ Data z zp u ∧ Data (word B) bp u
  let E := writes rp
  let args : List SlideLoad.Arg := [⟨14,140,rp⟩,⟨51,141,bp⟩]
  have sub : SlideLoad.writes args⊆E := by intro i hi; simp [args,SlideLoad.writes,SlideLoad.dests,E,writes] at *; tauto
  have put : SlideSteps.Fragment (Layered.block patchOps) {142,140,rp+2}
      (fun u => u 140=(rp : ℤ) ∧ u 141=(bp : ℤ)) (fun v => v (rp+2)=(bp : ℤ)) := by
    have loc : ((rp : ℤ)+2).toNat=rp+2 := by omega
    apply Fragment.uniformBlock (det := by simp [patchOps,Named.Op.lower])
    · intro u v h g; simp [patchOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,h.1,h.2,g.1,g.2,loc]
    · intro u h
      exact ⟨evalBlock_frame (by simp [patchOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,loc]),
        by simp [patchOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,loc]⟩
  have direct := SlideLoad.run fp hf args (by
    intro x hx; simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> norm_num) (by simp [args])
  have loads := direct.weaken (P' := P) (by
    intro u h; refine ⟨h.1,?_⟩; intro x hx
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl; exact h.2.1; exact h.2.2.1) (fun _ => id)
  let H (u : Memory) := u 140=(rp : ℤ) ∧ u 141=(bp : ℤ)
  have inputs : SlideSteps.Fragment (SlideLoad.code args) E P H :=
    SlideCount.retain loads sub (fun _ _ _ _ r =>
      ⟨r _ (by simp [args] : (⟨14,140,(rp : ℤ)⟩ : SlideLoad.Arg)∈args),
       r _ (by simp [args] : (⟨51,141,(bp : ℤ)⟩ : SlideLoad.Arg)∈args)⟩)
  have body := SlideTidyFrame.seqBefore (args.map (fun (x : SlideLoad.Arg) => SlideWorkspace.get x.slot x.reg)) _
    inputs ((SlideCount.retain put (show ({142,140,rp+2} : Finset ℕ)⊆E by intro i hi; simp [E,writes] at *; tauto)
      (fun _ _ _ _ h => h)).seq (SlideSwitch.skip _ _))
  apply SlideStraightCost.paid (SlideCount.retain body (fun _ h => h) ?_)
    (show SlideStraightCost.price (seqs patchTexts)=some 9 from rfl)
  intro u v h fr val
  obtain ⟨_,_,_,⟨r,c,_,ans,ops⟩,zz,bb⟩ := h
  refine ⟨⟨(fr _ (by simp [E,writes]; omega)).trans r,(fr _ (by simp [E,writes]; omega)).trans c,val,
    (fr _ (by simp [E,writes]; omega)).trans ans,(fr _ (by simp [E,writes]; omega)).trans ops⟩,
    fun i => (fr _ (by simp [E,writes]; omega)).trans (zz i),fun i => (fr _ (by simp [E,writes]; omega)).trans (bb i)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDurable
