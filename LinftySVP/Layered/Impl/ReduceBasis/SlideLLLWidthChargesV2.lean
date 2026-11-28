import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFuelFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideDotCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost LLL Preprocessing FasterSVP.GDD26
open private SlideVolume.accPaid from LinftySVP.Layered.Impl.ReduceBasis.SlideDenominatorFeeV2

private theorem cellPaid {K} {l : Layout K} {h : Headers} {a : Grid K} {e k}
    (src : AtCell l h e k) (safe : EntrySafe e) (q : ℚ) (hq : a k=some q)
    (W : ℕ) (bound : Rational.Width q W) (x : ℤ) (acc : h 50=some x) (empty : h 41=none ∧ h 42=none) :
    Within (chargeCell e) (l.store h a) (l.store (Function.update h 50 (some (x+(encRat q).length))) a) (51+10*W) := by
  let h₁ := Function.update h (41 : Port) (some q.num)
  let h₂ := Function.update h₁ (41 : Port) (some (bits q.num : ℤ))
  let h₃ := Function.update h₂ (42 : Port) (some (q.den : ℤ))
  let h₄ := Function.update h₃ (42 : Port) (some (bits (q.den : ℤ) : ℤ))
  let first := readFieldPath (a := a) src false 41 q hq
  have nx := SlideVolume.bitsPaid l h₁ a 41 41 q.num (by simp [h₁])
  obtain ⟨a₁,a₂,a₃,a₄⟩ := safe
  have lo (p : Port) (hl : p.val<41) : p≠41 := fun ep => by subst p; change 41<41 at hl; omega
  have src₂ := cellUpdate (cellUpdate src 41 q.num (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄))
    41 (bits q.num : ℤ) (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄)
  let second := readFieldPath (a := a) src₂ true 42 q hq
  have dx := SlideVolume.bitsPaid l h₃ a 42 42 (q.den : ℤ) (by simp [h₃])
  have ok : defined sumLengths h₄ := by
    simp [sumLengths,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,acc,Function.update_apply]
  obtain ⟨add⟩ := arithPath l a sumLengths h₄ ok
  have f := Within.ofStraight ⟨first⟩ (show SlideStraightCost.price (readField e false 41)=some 10 from rfl)
  have g := Within.ofStraight ⟨second⟩ (show SlideStraightCost.price (readField e true 42)=some 10 from rfl)
  have c := Within.ofStraight ⟨add⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic sumLengths)=some 5 from rfl)
  obtain ⟨path,len⟩ := f.seq (nx.seq (g.seq (dx.seq c)))
  refine ⟨path.weaken ?_,len.trans ?_⟩
  swap
  · have hx := bound.num; have hy := bound.den; omega
  apply headers_inc
  have n : bits q.num=q.num.natAbs.size := rfl
  have d : bits (q.den : ℤ)=q.den.size := rfl
  intro i z hit
  by_cases p : i=50 <;> by_cases b : i=41 <;> by_cases c : i=42 <;>
    simp_all [sumLengths,result,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,Function.update_apply,
      Encoding.encRat_length,Nat.cast_add,Nat.cast_mul,n,d] <;> omega

private theorem shapePaid {K : Type} {m d : ℕ} (l : Layout K) (h : Headers) (a : Grid K) (rd : Port) (low : rd.val < 16)
    (height : h rd=some (m : ℤ)) (rank : h 1=some (d : ℤ)) (empty : h 41=none ∧ h 42=none) :
    Within (shapeCode rd) (l.store h a) (l.store (Function.update h 50 (some (shape m d : ℤ))) a) (32+5*(m.size+d.size)) := by
  let h₁ := Function.update h (41 : Port) (some (bits (m : ℤ) : ℤ))
  let h₂ := Function.update h₁ (42 : Port) (some (bits (d : ℤ) : ℤ))
  have x := SlideVolume.bitsPaid l h a rd 41 (m : ℤ) height
  have y := SlideVolume.bitsPaid l h₁ a 1 42 (d : ℤ) (by simp [h₁,rank])
  have ne (i : Port) (e : 16 ≤ i.val) : rd≠i := by rintro rfl; omega
  have ok : defined (shapeOps rd) h₂ := by
    simp [shapeOps,defined,Arith.ready,Arith.val,Arith.dst,Arith.update,h₂,h₁,rank,height,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Function.update_apply]
  obtain ⟨finish⟩ := arithPath l a _ _ ok
  have calcShape := Within.ofStraight ⟨finish⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic (shapeOps rd))=some 6 from rfl)
  obtain ⟨path,bound⟩ := x.seq (y.seq calcShape)
  refine ⟨path.weaken ?_,bound.trans ?_⟩
  swap
  · change (13+5*m.size)+(13+5*d.size+6) ≤ _; omega
  apply headers_inc
  have bm : bits (m : ℤ)=m.size := rfl
  have bd : bits (d : ℤ)=d.size := rfl
  intro i z hv
  by_cases e : i=50 <;> by_cases f : i=41 <;> by_cases g : i=42 <;>
    simp_all [shape,shapeOps,result,Arith.update,Arith.dst,Arith.val,h₁,h₂,Function.update_apply,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Nat.cast_add,Nat.cast_mul] <;> omega

def widthFee {m d} (B : Mat m d) :=
  (32+5*(m.size+d.size)) + (5+((5+((51+10*width B)+6)*d)+6)*m)

theorem widthPaid {K m d} (l : Layout K) (h : Headers) (a : Grid K) (rows : Counter) (e : Entry)
    (B : Mat m d) (read : Readable l h a e B) (safe : EntrySafe e)
    (ri : rows.index=20) (rl : rows.left=21) (low : rows.length.val < 16)
    (md : h rows.length=some (m : ℤ)) (rank : h 1=some (d : ℤ))
    (fr : Gram.Free rows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none) :
    Within (widthCode rows e) (l.store h a) (l.store (Function.update h 50 (some (width B : ℤ))) a) (widthFee B) := by
  let term (i : Fin m) (j : Fin d) : ℤ := field (B i j)
  let line (i : Fin m) := ∑ j, term i j
  let val (k : ℕ) : ℤ := shape m d+prefSum line k
  let init := Function.update h (50 : Port) (some (shape m d : ℤ))
  have ne : rows.length≠50 := by intro eq; rw [eq] at low; change 50 < 16 at low; omega
  have fr' : Gram.Free rows init := by simpa [Gram.Free,init,ri,rl] using fr
  have whole := SlideVolume.accPaid rows l a init 50 m (5+((51+10*width B)+6)*d) val (Gram.cols.code (chargeCell e)) (by simp [init,ne,md])
    (by rw [ri]; decide) (by rw [rl]; decide) ne fr' (by simp [init,val])
  have each (i : Fin m) :
      let cur := rows.env (Function.update init 50 (some (val i.val))) m i.val
      Within (Gram.cols.code (chargeCell e)) (l.store cur a) (l.store (Function.update cur 50 (some (val (i.val+1)))) a) (5+((51+10*width B)+6)*d) := by
    intro cur
    let sub (k : ℕ) := val i.val+prefSum (term i) k
    have dim : cur 1=some (d : ℤ) := by simp [cur,Counter.env,ri,rl,init,rank]
    have cf : Gram.Free Gram.cols cur := by simpa [Gram.Free,Gram.cols,cur,Counter.env,ri,rl,init] using fc
    have loop := SlideVolume.accPaid Gram.cols l a cur 50 d (51+10*width B) sub (chargeCell e) dim (by decide) (by decide) (by decide) cf
      (by simp [cur,Counter.env,ri,rl,sub])
    have enter (j : Fin d) :
        let hh := Gram.cols.env (Function.update cur 50 (some (sub j.val))) d j.val
        Within (chargeCell e) (l.store hh a) (l.store (Function.update hh 50 (some (sub (j.val+1)))) a) (51+10*width B) := by
      intro hh
      have fixed : Agrees h hh := by
        intro p hf
        have different (t : Port) (ht : ¬Fixed t) : p≠t := fun eq => ht (eq ▸ hf)
        simp [hh,cur,Counter.env,Gram.cols,ri,rl,init,different 50 (by simp [Fixed]),different 16 (by simp [Fixed]),
          different 17 (by simp [Fixed]),different 20 (by simp [Fixed]),different 21 (by simp [Fixed])]
      obtain ⟨key,loc,stored⟩ := read hh i j fixed (by simp [hh,cur,Counter.env,Gram.cols,ri,rl]) (by simp [hh,Counter.env,Gram.cols])
      have free : hh 41=none ∧ hh 42=none := by simpa [hh,cur,Counter.env,Gram.cols,ri,rl,init] using empty
      have charge := cellPaid loc safe (B i j) stored (width B) (SlideArrayCost.widthAt B i j le_rfl) (sub j.val) (by simp [hh,Counter.env,Gram.cols]) free
      simpa only [sub,field,term,sum_step,add_assoc] using charge
    have finish := loop enter
    simpa [sub,val,sum_step,line,add_assoc] using finish
  have start := shapePaid l h a rows.length low md rank empty
  have total := whole each
  have bv : val m=(width B : ℤ) := by
    simp [val,field,term,line,shape,C5.width,Encoding.size_eq_sum,encNat_length,← Nat.size_eq_bits_len]; ring
  apply start.seq
  simpa [init,bv,Function.update_idem] using total

theorem basisMeterPaid {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (a : StateData m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none) :
    let l := layout p m d hp bg
    Within basisWidth (l.store h a.grid) (l.store (Function.update h 50 (some (width a.gram.basis : ℤ))) a.grid) (widthFee a.gram.basis) := by
  intro l
  apply widthPaid l h a.grid Gram.rows _ a.gram.basis _ (by simp [EntrySafe,Gram.elem,Gram.basisCol,uCol]) rfl rfl (by decide) s.n s.rank fr fc empty
  intro g i j same ri cj
  let gs := (s.move same).toStatic
  let loc := ((gs.basisAt (hp := hp) (bg := fun _ => none) ri cj).left (SizePass.extra p m d hp (fun _ => none))
    (SizePass.separated hp _)).left (auxLayout p m d hp bg) (separated hp bg)
  exact ⟨_,loc,rfl⟩

theorem changeMeterPaid {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (a : StateData m d)
    (U : Change d) (stored : ∀ i j, a.u i j=some (U i j : ℚ))
    (fr : Gram.Free SizePass.rankRows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none) :
    let l := layout p m d hp bg
    Within changeWidth (l.store h a.grid) (l.store (Function.update h 50 (some (width (intMatrixRat U) : ℤ))) a.grid) (widthFee (intMatrixRat U).transpose) := by
  intro l; rw [← transpose_width (intMatrixRat U)]
  apply widthPaid l h a.grid SizePass.rankRows _ (intMatrixRat U).transpose _ (by simp [EntrySafe,Gram.elem,Gram.basisCol,uCol]) rfl rfl
    (by decide) s.rank s.rank fr fc empty
  intro g i j same ri cj
  exact ⟨_,(s.move same).uAt (hp := hp) (bg := bg) cj ri,stored j i⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
