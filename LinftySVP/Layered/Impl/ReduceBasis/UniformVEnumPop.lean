import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumPopPending

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

structure PopInput {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb : ℕ) (u : Memory) : Prop where
  prices : Prices B t p s tp u
  cells : Slots.At A tb u
  tablePtr : u table.val=(tb : ℤ)
  size : u slots.val=(A.size : ℤ)

theorem PopInput.keep {m d B t A p s tp tb u v} (h : @PopInput m d B t A p s tp tb u)
    (fr : SameOutside Pop.writes u v) : PopInput B t A p s tp tb v :=
  ⟨h.prices.keep fr (by decide) (by decide),h.cells.keep fr (by decide),
   (fr _ (by decide)).trans h.tablePtr,(fr _ (by decide)).trans h.size⟩

structure PopAcc {d} (tb n : ℕ) (r : Run (Pop.Best d)) (u : Memory) : Prop where
  selected : Pop.Selected u r.out
  bill : MV.Ledger u r.localOps r.peak
  located : Pop.Located tb d n u

theorem PopAcc.keep {d tb n a b} {r : Run (Pop.Best d)} (h : PopAcc tb n r a)
    {D : Finset ℕ} (fr : SameOutside D a b)
    (sub : D ⊆ ({47, 48, 148, 149, 150, 151, ctl} : Finset ℕ) := by decide) : PopAcc tb n r b := by
  have f := fr.mono sub
  exact ⟨Pop.selected_keep h.selected f (by decide) (by decide) (by decide) (by decide) (by decide),
    h.bill.keep f (by decide) (by decide), h.located.keep f (by decide) (by decide)⟩

theorem popVisitU {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb : ℕ)
    (i : Fin A.size) (r : Run (Pop.Best d)) :
    Fragment Pop.visit Pop.visitWrites
      (fun u => PopInput B t A p s tp tb u ∧ u 148=(i.val : ℤ) ∧ PopAcc tb A.size r u)
      (PopAcc tb A.size (Pop.update B t r i.val A[i])) := by
  apply Path.fragment
  · intro u h
    obtain ⟨v,st,fr,sel,bill⟩ := Pop.visit_path B t i.val tb h.1.prices h.1.cells.above h.1.tablePtr h.2.1
      A[i] (h.1.cells.entries i) r h.2.2.selected h.2.2.bill
    obtain ⟨v',st',_,loc⟩ := Pop.visit_loc h.1.prices A h.1.cells h.1.tablePtr i h.2.1 h.2.2.located
    obtain ⟨W,go⟩ := st
    obtain ⟨_,actual,_⟩ := go W.window W.fits_window
    exact ⟨_,⟨W,go⟩,fr,sel,bill,st'.memory actual ▸ loc⟩
  intro a h
  let sp := Slots.atIndex tb d i.val
  obtain ⟨b,base,ab,ptr⟩ := Path.run (slotEntryU 150 148 tb d i.val (by decide)) a
    (fun j => ⟨(h j).1.tablePtr,(h j).1.prices.matrix.columns,(h j).2.1,(h j).1.prices.literals.2.1⟩)
  have hb j := (h j).1.keep ((ab j).mono (by decide))
  let tag := Pop.tag A[i]
  obtain ⟨c,ld,bc,word⟩ := Path.run (loadU 151 150 sp tag) b
    (fun j => ⟨ptr j,Pop.slot_tag ((hb j).cells.entries i)⟩)
  let test := (Named.Op.sub flag 151 one : I)
  have testU : Fragment (op test) {47} (fun v => v 151=tag ∧ v 45=1) (fun v => v 47=tag-1) := by
    apply SlideSwitch.atom (det := by simp [test,Named.Op.lower])
    · intro u v h g
      simp [test,one,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,g.1,h.2,g.2]
    · intro v h
      simp [test,flag,one,Named.Op.lower,bank,Op.eval,h.1,h.2]
      exact (SameOutside.refl _ _).update (by simp) _
  obtain ⟨e,cmp,ce,flagged⟩ := Path.run testU c
    (fun j => ⟨word j,(bc j 45 (by decide)).trans (hb j).prices.literals.2.1⟩)
  let E : Finset ℕ := {47,48,150,151}
  have ae j : SameOutside E (a j) (e j) := (((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))).trans ((ce j).mono (by decide))
  have he j := (h j).1.keep ((ae j).mono (by decide))
  have read : Path (block [.load 151 150,test]) b e := ld.seq (cmp.seq (Path.skip _))
  let inactive := op (.add ledger ledger two)
  by_cases on : 0<tag-1
  · obtain ⟨z,eq⟩ : ∃ z, A[i]=some (z,true) := by
      cases eq : A[i] with
      | none => simp [tag,eq,Pop.tag] at on
      | some x => obtain ⟨z,k⟩ := x; cases k <;> simp_all [tag,Pop.tag]
    have hi (j : {m : Memory // PopInput B t A p s tp tb m ∧ m 148=(i.val : ℤ) ∧ PopAcc tb A.size r m}) : 257<sp := by dsimp [sp,Slots.atIndex]; have := (h j).1.cells.above; omega
    by_cases ne : Nonempty {m : Memory // PopInput B t A p s tp tb m ∧ m 148=(i.val : ℤ) ∧ PopAcc tb A.size r m}
    swap; · exact ⟨a,⟨⟨0,0,0⟩,fun _ _ j => (ne ⟨j⟩).elim⟩⟩
    obtain ⟨j0⟩ := ne
    have vec j : CoeffAt (e j) (sp+1) z := by
      have slot := (he j).cells.entries i
      rw [eq] at slot
      exact Or.inr ⟨by have := hi j; omega,slot.2⟩
    obtain ⟨v,pend,_,_⟩ := Path.run (popPendingU B t z i.val sp p s tp tb A.size (hi j0) r) e
      (fun j =>
        let acc := (h j).2.2.keep (ae j)
        ⟨(he j).prices,(ce j 150 (by decide)).trans ((bc j 150 (by decide)).trans (ptr j)),
          (ae j 148 (by decide)).trans (h j).2.1, vec j, acc.selected, acc.bill, acc.located⟩)
    exact ⟨_,base.seq (read.seq ((Path.yes (r := flag) (s := inactive) flagged on pend).seq (Path.skip _)))⟩
  · obtain ⟨u,stop⟩ := scalarPath inactive [(216,r.localOps),(46,2)] e (by rfl)
      (fun j => ⟨(ae j 216 (by decide)).trans (h j).2.2.bill.1,(he j).prices.literals.2.2,trivial⟩)
    exact ⟨_,base.seq (read.seq ((Path.no (r := flag) (t := Pop.pending) flagged on stop).seq (Path.skip _)))⟩

theorem popIndexU {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb ops pk : ℕ) :
    Fragment Pop.body Pop.writes (fun u => PopInput B t A p s tp tb u ∧ MV.Ledger u ops pk)
      (fun v => Pop.Selected v (C5.popIndex B t A).out ∧ Pop.Located tb d A.size v ∧
        MV.Ledger v (ops+(C5.popIndex B t A).localOps) (max pk (C5.popIndex B t A).peak)) := by
  let res := Pop.scanned B t A ops pk
  let I (k : ℕ) (u : Memory) := PopInput B t A p s tp tb u ∧ PopAcc tb A.size (res k) u
  have visit (i : Fin A.size) : Fragment Pop.visit Pop.visitWrites
      (fun u => I i.val u ∧ u 148=(i.val : ℤ) ∧ u 149=((A.size-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    apply SlideCount.retain ((popVisitU B t A p s tp tb i (res i.val)).weaken
      (fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩) (fun _ => id)) (by rfl)
    intro a b h fr v
    exact ⟨h.1.1.keep (fr.mono Pop.visit_sub),by simpa only [res,Pop.next] using v⟩
  have stable k {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : I k a) : I k b :=
    ⟨h.1.keep (f.mono (by decide)), h.2.keep f⟩
  have loop := UniformSupport.times 148 149 slots Pop.visit A.size I Pop.visitWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun k _ _ => stable k) visit
  let os := qset Pop.score 0 ++ [.const Pop.winner 0,.const Pop.index 0]
  let P (a : Memory) := PopInput B t A p s tp tb a ∧ MV.Ledger a ops pk
  have ini : Fragment (block os) Pop.writes P (fun b => I 0 b ∧ b slots.val=(A.size : ℤ) ∧ b 44=0 ∧ b 45=1) := by
    apply Fragment.uniformBlock (det := by simp [os,qset,Named.Op.lower])
    · intros; rfl
    · intro a h
      let b := evalBlock os a
      have fr : SameOutside {144,145,146,147} a b := evalBlock_frame
        (by simp [os,qset,Pop.score,Pop.winner,Pop.index,writesIn,Named.Op.lower,bank,Op.writeAddress])
      have f := fr.mono (by decide : _ ⊆ Pop.writes)
      have hb := h.1.keep f
      have no : b Pop.winner.val=0 := by simp [b,os,qset,Pop.score,Pop.winner,Pop.index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
      exact ⟨f,⟨hb,no,h.2.keep fr (by decide) (by decide),Or.inl no⟩,hb.size,hb.prices.literals.1,hb.prices.literals.2.1⟩
  have path := ini.seq ((SlideCount.retain loop (by decide : _⊆Pop.writes) (fun _ _ _ _ v => v)).seq (SlideSwitch.skip _ _))
  apply path.weaken (fun _ => id)
  intro v h
  obtain ⟨sel,bill,loc⟩ := h.2
  exact ⟨by simpa only [res,Pop.full] using sel,loc,by simpa only [res,Pop.full] using bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
