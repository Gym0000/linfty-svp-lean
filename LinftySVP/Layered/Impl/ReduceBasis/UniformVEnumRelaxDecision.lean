import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumRelaxValues
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumExecute

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private theorem occupiedRuns {m d} (B : Mat m d) (t : Point m) (w : Coeff d) (x : ℚ) (p s tp k : ℕ) :
    Runs (seqs Relax.occupiedParts) (fun a => Prices B t p s tp a ∧ a Relax.slot.val=(k : ℤ) ∧
      CoeffAt a (k+1) w ∧ Rational.Pair a 188 x) := by
  apply Runs.family
  intro a h
  obtain ⟨b,mv,ab,ptr⟩ := Path.run (addWordU Relax.old Relax.slot one k 1) a
    (fun j => ⟨(h j).2.1,(h j).1.literals.2.1⟩)
  have hb j := (h j).1.keep (ab j) (by decide) (by decide)
  have vec j := (h j).2.2.1.bank (ab j) (by decide)
  obtain ⟨c,measure,bc,_⟩ := Path.run (coeffMeterU .old Relax.old (by decide) (by decide) (k+1) w) b
    (fun j => ⟨(hb j).literals,(hb j).matrix.columns,by simpa using ptr j,vec j⟩)
  have hc j := (hb j).keep (bc j) (by decide) (by decide)
  obtain ⟨e,score,ce,val⟩ := Path.run (scoreU B t w target Relax.old p s tp (k+1) (by decide) (by decide)) c
    (fun j => ⟨(hc j).matrix,(hc j).point,(vec j).keep (by decide : 194≤257) ((bc j).mono (by decide)),
      (hc j).ptr,(bc j _ (by decide)).trans (by simpa using ptr j),(hc j).literals⟩)
  have prior j := keepPair (ce j) (by decide) (by decide) (keepPair (bc j) (by decide) (by decide)
    (keepPair (ab j) (by decide) (by decide) (h j).2.2.2))
  let y := C5.score B t w
  obtain ⟨u,cmp⟩ := scalarPath (seqs [Relax.compareOld]) [(188,x.num),(189,x.den),(108,y.num),(109,y.den)] e
    (by rfl) (fun j => ⟨(prior j).num,(prior j).den,(val j).num,(val j).den,trivial⟩)
  exact ⟨_,mv.seq (measure.seq (score.seq cmp))⟩

structure Probe {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb i : ℕ) (x : ℚ) (a : Memory) : Prop where
  prices : Prices B t p s tp a
  cells : Slots.At A tb a
  tablePtr : a table.val=(tb : ℤ)
  size : a slots.val=(A.size : ℤ)
  key : a Relax.key.val=(i : ℤ)
  value : Rational.Pair a 188 x

theorem Probe.keep {m d B t A p s tp tb i x a b} (h : @Probe m d B t A p s tp tb i x a)
    {D : Finset ℕ} (fr : SameOutside D a b)
    (sub : D ⊆ ({47, 48, 192, 193, 194} : Finset ℕ) := by decide) : Probe B t A p s tp tb i x b := by
  have f := fr.mono sub
  exact ⟨h.prices.keep f (by decide) (by decide), h.cells.keep f (by decide),
    (f _ (by decide)).trans h.tablePtr, (f _ (by decide)).trans h.size, (f _ (by decide)).trans h.key,
    keepPair f (by decide) (by decide) h.value⟩

private theorem inspectRuns {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb : ℕ)
    (i : Fin A.size) (x : ℚ) : Runs Relax.inspect (Probe B t A p s tp tb i.val x) := by
  apply Runs.family
  intro a h
  let k := Slots.atIndex tb d i.val
  obtain ⟨b,base,ab,ptr⟩ := Path.run (slotEntryU Relax.slot Relax.key tb d i.val (by decide)) a
    (fun j => ⟨(h j).tablePtr,(h j).prices.matrix.columns,(h j).key,(h j).prices.literals.2.1⟩)
  let tag := Pop.tag A[i]
  have tab j := (h j).cells.keep (ab j) (by decide)
  obtain ⟨c,rd,bc,flagged⟩ := Path.run (loadU flag Relax.slot k tag) b
    (fun j => ⟨ptr j,Pop.slot_tag ((tab j).entries i)⟩)
  let E : Finset ℕ := {47,48,192}
  have ac j : SameOutside E (a j) (c j) := ((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))
  cases eq : A[i] with
  | none =>
    have off : ¬0<tag := by simp [tag,eq,Pop.tag]
    exact ⟨_,base.seq (rd.seq ((Path.no (r := flag) (t := seqs Relax.occupiedParts) flagged off (Path.skip c)).seq (Path.skip _)))⟩
  | some x' =>
    obtain ⟨z,live⟩ := x'
    have on : 0<tag := by cases live <;> simp [tag,eq,Pop.tag]
    have vec j : CoeffAt (c j) (k+1) z := by
      have htab := (h j).cells.keep (ac j) (by decide)
      have here := htab.entries i
      rw [eq] at here
      have high := htab.above
      exact Or.inr ⟨by dsimp [k,Slots.atIndex]; omega,here.2⟩
    obtain ⟨u,occ⟩ := (occupiedRuns B t z x p s tp k).use c
      (fun j => ⟨(h j).prices.keep (ac j) (by decide) (by decide),(bc j _ (by decide)).trans (ptr j),vec j,
        keepPair (ac j) (by decide) (by decide) (h j).value⟩)
    exact ⟨_,base.seq (rd.seq ((Path.yes (r := flag) (s := .skip) flagged on occ).seq (Path.skip _)))⟩

theorem decisionU {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb i : ℕ) (x : ℚ) :
    Fragment (seqs Relax.decisionParts) Relax.inspectWrites (Probe B t A p s tp tb i x)
      (Relax.Decision B t x A tb i) := by
  apply Path.fragment (fun _ h => Relax.decision_path h.prices tb A i x h.cells h.tablePtr h.size h.key h.value)
  intro a h
  let os : Ops := [.const Relax.oldWidth 0,.const Relax.improve 1]
  let b j := evalBlock os (a j)
  have init : Path (block os) a b := Path.block os a (by simp [os,Named.Op.lower]) (by intros; rfl)
  have ab j : SameOutside {193,194} (a j) (b j) := evalBlock_frame
    (by simp [os,Relax.oldWidth,Relax.improve,writesIn,Named.Op.lower,bank,Op.writeAddress])
  obtain ⟨c,cmp,bc,key⟩ := Path.run (subWordU flag slots Relax.key A.size i) b
    (fun j => ⟨(ab j _ (by decide)).trans (h j).size,(ab j _ (by decide)).trans (h j).key⟩)
  let E : Finset ℕ := {47,193,194}
  have ac j : SameOutside E (a j) (c j) := ((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))
  have pc j := (h j).keep (ac j)
  by_cases inside : i<A.size
  · obtain ⟨u,inspect⟩ := (inspectRuns B t A p s tp tb ⟨i,inside⟩ x).use c pc
    have branch := Path.yes (r := flag) (s := op (.const Relax.improve 0)) key (by omega) inspect
    exact ⟨_,init.seq ((cmp.seq branch).seq (Path.skip _))⟩
  · obtain ⟨u,clear,_,_⟩ := Path.run (SlideSwitch.literal {194} Relax.improve 0 (by decide) (fun _ => True)) c (fun _ => trivial)
    have branch := Path.no (r := flag) (t := Relax.inspect) key (by omega) clear
    exact ⟨_,init.seq ((cmp.seq branch).seq (Path.skip _))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
