import LinftySVP.Layered.Impl.ReduceBasis.Kern3Address

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26

theorem identityT {T X p m d : ℕ} (hp : 257 < p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (fc : Gram.Free Gram.cols h) (fr : Gram.Free SizePass.rankRows h)
    (room : addressTop p m d ≤ T) (hx : T.size ≤ X) :
    TPath T X LLL.identity ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store h {a with u := fun i j => some ((1 : Change d) i j : ℚ)}.grid) := by
  let l := LLL.layout p m d hp bg
  let ht := trim h
  let s := (trimShape sh).static
  obtain ⟨top,rank⟩ := limit_bounds hp (limit_le room)
  let E : Env T X l ht := ⟨trimmedHead hp room sh,arenaBounds hp room bg,top,hx⟩
  let f (i j : Fin d) := ((1 : Change d) i j : ℚ)
  have tab : BRow T X l ht LLL.identity a.grid {a with u := fun i j => some ((1 : Change d) i j : ℚ)}.grid
      (loopSteps d (loopSteps d 18)) := by
    rw [← LLL.paintU a f]
    apply tabulateB (LLL.uPlane m d) l ht Gram.cols SizePass.rankRows a.grid f LLL.diagCell s.rank
      (trimFree fc) ?_ top (by omega) (by omega) hx
    · intro j i g
      let st := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
        SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
      let E' := (E.counter Gram.cols (show d ≤ T by omega) j.isLt.le).counter SizePass.rankRows (show d ≤ T by omega) i.isLt.le
      have ri : SizePass.rankRows.env (Gram.cols.env ht d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
      have cj : SizePass.rankRows.env (Gram.cols.env ht d j.val) d i.val 16=some (j.val : ℤ) := by simp [SizePass.rankRows,Gram.cols,Counter.env]
      let loc := st.uAt (hp := hp) (bg := bg) ri cj
      have wi := bits_nat ((Nat.size_le_size (show i.val ≤ T by omega)).trans hx)
      have wj := bits_nat ((Nat.size_le_size (show j.val ≤ T by omega)).trans hx)
      have z0 := Kern.literalB (a := g) E' loc 0 (by simp [FasterSVP.RAM.bits])
      have z1 := Kern.literalB (a := g) E' loc 1 (bits_le (by norm_num) (by omega) hx)
      apply testLessB (S := 14) l _ g 20 16 _ _ ri cj top wi wj (bits_neg_le (by rw [abs_le]; omega) hx)
      · intro lt
        have ne : i≠j := fun e => by subst i; omega
        simpa [f,Matrix.one_apply,ne,LLL.uPlane] using (z0.mono (show 10 ≤ 14 by decide))
      · intro ge
        apply testLessB (S := 10) l _ g 16 20 _ _ cj ri top wj wi (bits_neg_le (by rw [abs_le]; omega) hx)
        · intro lt
          have ne : i≠j := fun e => by subst i; omega
          simpa [f,Matrix.one_apply,ne,LLL.uPlane] using z0
        · intro le
          have eq : i=j := Fin.ext (by omega)
          simpa [f,Matrix.one_apply,eq,LLL.uPlane] using z1
    · intro j
      obtain ⟨u,v⟩ := trimFree fr
      simpa [ht,SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨u,v⟩
  exact TPath.ofB (recoverB (LLL.identityPath (hp := hp) (bg := bg) sh.static a fc fr) tab (trim_inc l a.grid h))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
