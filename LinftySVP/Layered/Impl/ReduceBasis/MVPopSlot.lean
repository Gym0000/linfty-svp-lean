import LinftySVP.Layered.Impl.ReduceBasis.MVPopVisit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def tag {d} : Option (Coeff d × Bool) → ℤ
  | none => 0
  | some (_,b) => if b then 2 else 1

theorem slot_tag {d v p e} (h : @Slots.State d v p e) : v p=tag e := by
  cases e with
  | none => exact h
  | some e => obtain ⟨z,b⟩ := e; exact h.1

theorem visit_path {m d} (B : Mat m d) (t : Point m) (i : ℕ) (tableBase : ℕ) {p s tp a}
    (input : Prices B t p s tp a) (hi : 257<tableBase) (ptr : a table.val=(tableBase : ℤ))
    (ix : a 148=(i : ℤ)) (e : Option (Coeff d × Bool)) (slot : Slots.State a (Slots.atIndex tableBase d i) e)
    (r : Run (Best d)) (old : Selected a r.out) (meter : Ledger a r.localOps r.peak) :
    ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ Selected b (update B t r i e).out ∧
      Ledger b (update B t r i e).localOps (update B t r i e).peak := by
  let k := Slots.atIndex tableBase d i
  have high : 257<k := by dsimp [k,Slots.atIndex]; omega
  obtain ⟨b,start,ab,bp⟩ := Slots.entry_path tableBase d i a 150 148 (by decide) ptr input.matrix.columns ix input.literals.2.1
  let os : Ops := [.load 151 150,.sub flag 151 one]
  let c := evalBlock os b
  obtain ⟨check, bc⟩ := Physical.blockFrame os b {151,47}
  let early : Finset ℕ := {47,48,150,151}
  have ac : SameOutside early a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have addr : b 150=(k : ℤ) := bp
  have word : b k=tag e := (ab _ (by simp; omega)).trans (slot_tag slot)
  have oneV := (ab 45 (by decide)).trans input.literals.2.1
  have key : c flag.val=tag e - 1 := by
    simp [c,os,flag,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addr,word,oneV]
  have price := input.keep ac (by decide) (by decide)
  have selected := selected_keep old ac (by decide) (by decide) (by decide) (by decide) (by decide)
  have bill := meter.keep ac (by decide) (by decide)
  let inactive := op (.add ledger ledger two)
  have skipCase (off : ¬0 < c flag.val) (eq : update B t r i e=r >>= fun x => paid 2 x) :
      ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ Selected b (update B t r i e).out ∧
        Ledger b (update B t r i e).localOps (update B t r i e).peak := by
    let u := (Named.Op.add ledger ledger two).lower bank 0 |>.eval c false
    have pay := Physical.instruction (.add ledger ledger two) c (by simp [Named.Op.lower])
    have branch := Physical.no (r := flag) (a := pending) off pay
    let D : Finset ℕ := {216,ctl}
    have f : SameOutside D c (u.update ctl 1) :=
      ((SameOutside.refl D c).update (by decide : 216∈D) _).update (by decide) 1
    have ops : c 216=(r.localOps : ℤ) := bill.1
    have pk : c 217=(r.peak : ℤ) := bill.2
    refine ⟨_,start.seq (check.seq (branch.seq (Physical.skip _))),(ac.mono (by decide)).trans (f.mono (by decide)),?_,?_⟩
    · rw [eq]; exact selected_keep selected f (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [eq]; constructor <;>
        simp [u,Bind.bind,paid,ledger,peak,two,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,ops,pk,price.literals.2.2]
  cases e with
  | none => exact skipCase (by norm_num [key,tag]) rfl
  | some e =>
    obtain ⟨z,active⟩ := e
    cases active with
    | false => exact skipCase (by norm_num [key,tag]) rfl
    | true =>
      have vec : CoeffAt c (k+1) z := Or.inr ⟨by omega,fun j =>
        (ac _ (by simp [early]; omega)).trans (slot.2 j)⟩
      obtain ⟨h,path,fr,ans,out⟩ := pending_path B t z i k price high ((bc _ (by decide)).trans bp)
        ((ac _ (by decide)).trans ix) vec r selected bill
      have on : 0 < c flag.val := by norm_num [key,tag]
      exact ⟨h,start.seq (check.seq ((Physical.yes (r := flag) (b := inactive) on path).seq (Physical.skip _))),
        (ac.mono (by decide)).trans fr,ans,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
