import LinftySVP.Layered.Impl.ReduceBasis.MVFaceVisit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def seedRun (d ops pk : ℕ) : Run (ℚ × Coeff d) := ⟨(0,0),ops,[],pk⟩
def scanned {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk k : ℕ) :=
  (V.take k).foldl (absorb B t) (seedRun d ops pk)
theorem scanned_next {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) (i : Fin V.length) :
    scanned B t V ops pk (i.val+1)=absorb B t (scanned B t V ops pk i.val) V[i] := by
  unfold scanned
  rw [List.take_succ_eq_append_getElem i.isLt,List.foldl_append]
  rfl
theorem scanned_full {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :
    scanned B t V ops pk V.length =
      ⟨(C5.face B t V).out,ops+(C5.face B t V).localOps,(C5.face B t V).calls,max pk (C5.face B t V).peak⟩ := by
  unfold scanned
  rw [List.take_length]
  unfold absorb
  rw [fold_run]
  rfl

theorem no_calls {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) : (C5.face B t V).calls=[] := by
  rw [← fold_eq]
  suffices all : ∀ (r : Run (ℚ × Coeff d)), r.calls=[] → (V.foldl (absorb B t) r).calls=[] from all _ rfl
  induction V with
  | nil => exact fun _ h => h
  | cons _ _ ih => intro r h; apply ih; simpa [absorb,Bind.bind,C5.arithmetic] using h

theorem body_path {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) {p s tp vp v}
    (input : Input B t V p s tp vp v) (ops pk : ℕ) (meter : Ledger v ops pk) :
    ∃ b, Physical body v b ∧ SameOutside writes v b ∧ Selected (C5.face B t V).out b ∧
      Ledger b (ops+(C5.face B t V).localOps) (max pk (C5.face B t V).peak) := by
  let res := scanned B t V ops pk
  let P (j : ℕ) (b : Memory) := Selected (res j).out b ∧ Ledger b (res j).localOps (res j).peak
  let os := qset ratio 0 ++ [.const winner 0]
  let a := evalBlock os v
  obtain ⟨init, fr⟩ := Physical.blockFrame os v {132,133,134}
  have fa := fr.mono (show ({132,133,134} : Finset ℕ)⊆writes by decide)
  have sel : Selected ((0,0) : ℚ × Coeff d) a := by
    refine ⟨?_,0,?_,Or.inl ⟨rfl,rfl⟩⟩
    · constructor <;> simp [a,os,qset,ratio,winner,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
    · simp [a,os,qset,ratio,winner,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have source := input.keep fa
  obtain ⟨b,scan,frame,selB,bill⟩ := framedTimes 136 137 count visit V.length writes visitWrites P
    fa ⟨sel,meter.keep fr (by decide) (by decide)⟩ source.listLen source.literals.1 source.literals.2.1
    (fun _ _ _ f h => ⟨h.1.keep f (by decide) (by decide) (by decide) (by decide),h.2.keep f (by decide) (by decide)⟩)
    (fun i _ prior h ix => by
      obtain ⟨b,run,f,select,pay⟩ := visit_path B t V i (input.keep prior) ix (res i.val) h.1 h.2
      exact ⟨b,run,f,by simpa only [res,scanned_next] using select,by simpa only [res,scanned_next] using pay⟩)
  exact ⟨b,init.seq (scan.seq (Physical.skip _)),frame,by simpa only [res,scanned_full] using selB,
    by simpa only [res,scanned_full] using bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
