import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxStore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def accept {m d} (B : Mat m d) (t : Point m) (lo : ℚ) (A : Table d) (z : Coeff d) :=
  eligible B t (C5.score B t z) A (C5.parity z) && decide (lo≤C5.score B t z)
def resultTable {m d} (B : Mat m d) (t : Point m) (lo : ℚ) (A : Table d) (z : Coeff d) :=
  if accept B t lo A z then A.setIfInBounds (C5.parity z) (some (z,true)) else A

theorem model_eq {m d} (B : Mat m d) (t : Point m) (u : Coeff d) (bound : ℚ) (A : Table d) (v : Coeff d) :
    C5.relax B t u bound A v=C5.arithmetic (price B t u v A) (resultTable B t bound A (u+v)) := by
  have read (x : Coeff d) : (vectorView x).read=x := by funext i; simp [vectorView]
  unfold C5.relax
  simp only [read]
  dsimp only [price,priorWidth,resultTable,accept,eligible,better]
  by_cases h : C5.parity (u+v)<A.size
  · rcases e : A[C5.parity (u+v)] with _|⟨w,b⟩ <;> simp [h,e,Bool.and_comm]
  · simp [h,Array.setIfInBounds]

def commitCode := Named.Stmt.ifPos improve (qle lo q store .skip) .skip
def commitWrites {m d} (B : Mat m d) (t : Point m) (bound : ℚ) (A : Table d) (z : Coeff d) (tb : ℕ) :=
  insert 190 vecTemps ∪ (if accept B t bound A z then words (Slots.atIndex tb d (C5.parity z)) (d+1) else ∅)

theorem commit_path {m d B t x y bound A p s tp xp yp dp tb a}
    (h : @Input m d B t x y bound A p s tp xp yp dp tb a) (z : Coeff d)
    (vec : CoeffAt a dp z) (decision : Decision B t (C5.score B t z) A tb (C5.parity z) a)
    (value : Rational.Pair a 188 (C5.score B t z)) :
    ∃ b, Physical commitCode a b ∧ SameOutside (commitWrites B t bound A z tb) a b ∧
      Slots.At (resultTable B t bound A z) tb b := by
  let j := C5.parity z
  let qv := C5.score B t z
  let D := commitWrites B t bound A z tb
  have basic : insert 190 vecTemps⊆D := Finset.subset_union_left
  by_cases ok : eligible B t qv A j=true
  · have on : 0 < a improve.val := by rw [decision.improves]; change 0 < (if eligible B t qv A j then (1 : ℤ) else 0); simp [ok]
    have inside : j<A.size := by
      by_contra hn
      simp [eligible,hn] at ok
    let k : Fin A.size := ⟨j,inside⟩
    let os : Ops := [.mul addr q (lo+1),.mul aux lo (q+1),.sub flag aux addr]
    let c := evalBlock os a
    obtain ⟨less,cmp,fr⟩ := qlt_path (a := q) (b := lo) value h.lower (by decide) (by decide) (by decide) (by decide)
    have skipFrame := fr.mono (show ({47,48,49} : Finset ℕ)⊆insert 190 vecTemps by decide)
    have hc := h.keep (fr.mono ((show ({47,48,49} : Finset ℕ)⊆registers by decide).trans Finset.subset_union_left))
    by_cases low : bound≤qv
    · have accepted : accept B t bound A z=true := by change (eligible B t qv A j && decide (bound≤qv))=true; simp [ok,low]
      obtain ⟨b,write,wb,table⟩ := store_path z A k dp tb c hc.cells ((fr _ (by decide)).trans (decision.location inside))
        hc.dest hc.placement.above hc.placement.table (vec.keep (by decide : 256≤257) (fr.mono (by decide)))
        hc.prices.matrix.columns hc.prices.literals
      have off : ¬0 < c flag.val := fun pos => (not_lt_of_ge low) (less.mp pos)
      have br := Physical.no (r := flag) (a := (.skip : Text)) off write
      have eq : D=storeWrites (Slots.atIndex tb d k.val) d := by simp [D,commitWrites,accepted,storeWrites,k,j]
      have w : SameOutside D a b := (skipFrame.mono basic).trans (eq ▸ wb)
      have reset := (SameOutside.refl ({ctl} : Finset ℕ) b).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
      exact ⟨_,Physical.yes (r := improve) on (cmp.seq br),w.update (basic (by decide)) 1,by
        simpa [resultTable,accepted,k,j] using table.keep reset (by decide)⟩
    · have rejected : accept B t bound A z=false := by change (eligible B t qv A j && decide (bound≤qv))=false; simp [low]
      have pos := less.mpr (lt_of_not_ge low)
      have br := Physical.yes (r := flag) (b := store) pos (Physical.skip c)
      exact ⟨c,Physical.yes (r := improve) on (cmp.seq br),skipFrame.mono basic,by simpa [resultTable,rejected] using hc.cells⟩
  · have no : eligible B t qv A j=false := Bool.eq_false_iff.mpr ok
    have off : ¬0 < a improve.val := by rw [decision.improves]; change ¬0 < (if eligible B t qv A j then (1 : ℤ) else 0); simp [no]
    have reset := (SameOutside.refl ({ctl} : Finset ℕ) a).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have rejected : accept B t bound A z=false := by change (eligible B t qv A j && decide (bound≤qv))=false; simp [no]
    exact ⟨_,Physical.no (r := improve) off (Physical.skip a),reset.mono ((show ({ctl} : Finset ℕ)⊆insert 190 vecTemps by decide).trans basic),
      by simpa [resultTable,rejected] using h.cells.keep reset (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
