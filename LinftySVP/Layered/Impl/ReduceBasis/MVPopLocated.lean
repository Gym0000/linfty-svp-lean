import LinftySVP.Layered.Impl.ReduceBasis.MVPopAddress

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem visit_loc {m d B t p s tp a base} (src : @Prices m d B t p s tp a)
    (A : Table d) (tableAt : Slots.At A base a) (ptr : a table.val=(base : ℤ))
    (i : Fin A.size) (ix : a 148=(i.val : ℤ)) (h : Located base d A.size a) :
    ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ Located base d A.size b := by
  let k := Slots.atIndex base d i.val
  have high : 257<k := by dsimp [k,Slots.atIndex]; have := tableAt.above; omega
  obtain ⟨b,start,ab,bp⟩ := Slots.entry_path base d i.val a 150 148 (by decide) ptr src.matrix.columns ix src.literals.2.1
  let os : Ops := [.load 151 150,.sub flag 151 one]
  let c := evalBlock os b
  obtain ⟨check, bc⟩ := Physical.blockFrame os b {151,47}
  let E : Finset ℕ := {47,48,150,151}
  have early : SameOutside E a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have q := h.keep early (by decide) (by decide)
  have tab := tableAt.keep early (by decide)
  have slot := tab.entries i
  have word : b k=tag A[i] := (ab _ (by simp; omega)).trans (slot_tag (tableAt.entries i))
  have addr : b 150=(k : ℤ) := bp
  have o := (ab 45 (by decide)).trans src.literals.2.1
  have key : c flag.val=tag A[i]-1 := by
    simp [c,os,flag,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addr,word,o,k]
  by_cases on : 0 < c flag.val
  · obtain ⟨z,e⟩ : ∃ z, A[i]=some (z,true) := by
      cases e : A[i] with
      | none => simp [key,e,tag] at on
      | some en => obtain ⟨z,b⟩ := en; cases b <;> simp_all [key,tag]
    rw [e] at slot
    have vec : CoeffAt c (k+1) z := Or.inr ⟨by omega,slot.2⟩
    obtain ⟨u,run,fr,loc⟩ := pending_loc (src.keep early (by decide) (by decide)) i z vec
      ((early _ (by decide)).trans ix) ((bc _ (by decide)).trans bp) q
    exact ⟨u,start.seq (check.seq ((Physical.yes (r := flag) on run).seq (Physical.skip _))),
      (early.mono (by decide)).trans fr,loc⟩
  · obtain ⟨u,pay,fr⟩ := flat_path (op (.add ledger ledger two)) (W := {216}) (by decide) c
    have done := (fr.mono (show ({216} : Finset ℕ)⊆({216,ctl} : Finset ℕ) by decide)).update (by decide : ctl∈({216,ctl} : Finset ℕ)) 1
    exact ⟨_,start.seq (check.seq ((Physical.no (r := flag) (a := pending) on pay).seq (Physical.skip _))),
      (early.mono (by decide)).trans (done.mono (by decide)),q.keep done (by decide) (by decide)⟩

theorem located_path {m d B t p s tp v base} (src : @Prices m d B t p s tp v) (A : Table d) (tableAt : Slots.At A base v)
    (ptr : v table.val=(base : ℤ)) (len : v slots.val=(A.size : ℤ)) :
    ∃ b, Physical body v b ∧ Located base d A.size b := by
  let os := qset score 0 ++ [.const winner 0,.const index 0]
  let a := evalBlock os v
  obtain ⟨init, fr⟩ := Physical.blockFrame os v writes
  have no : a winner.val=0 := by simp [a,os,score,winner,index,qset,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have la := local_literals (fr.mono (by decide : writes⊆locals 256)) src.literals
  obtain ⟨b,scan,_,out⟩ := framedTimes 148 149 slots visit A.size writes visitWrites
    (fun _ => Located base d A.size) fr (Or.inl no) ((fr _ (by decide)).trans len) la.1 la.2.1
    (fun _ _ _ f h => h.keep f (by decide) (by decide)) (fun i _ prior h ix =>
      visit_loc (src.keep prior (by decide) (by decide)) A (tableAt.keep prior (by decide))
        ((prior _ (by decide)).trans ptr) i ix h)
  exact ⟨b,init.seq (scan.seq (Physical.skip _)),out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
