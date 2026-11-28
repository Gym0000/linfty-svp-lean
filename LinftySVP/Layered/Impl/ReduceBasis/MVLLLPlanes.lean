import LinftySVP.Layered.Impl.ReduceBasis.LLLEntry

/-! Retain the working basis alongside its coefficient change when LLL stops
or exhausts its fuel. Both planes are already written by the LLL iteration. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

private theorem planesStop {p m d} (hp : 257<p) (bg : Store) (A : Mat m d) (U : Change d)
    (n ops peak wb : ℕ) :
    let l := layout p m d hp bg
    let h := tagged (active p m d (n+1) (ops+1) peak wb) 0
    let out := active p m d 0 ops peak wb
    let F := (initialData (reduceSuffix A 0) (updated A U)).grid
    Nonempty (Path onStop (l.store h (reducedData A U).grid) (l.store out F)) := by
  intro l h out F
  have ok : defined stopOps h := by simp [stopOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,h,tagged,active]
  obtain ⟨run⟩ := arithPath l (reducedData A U).grid stopOps h ok
  refine ⟨run.weaken (Included.trans (b := l.store out (reducedData A U).grid) ?_ ?_)⟩
  · apply Gram.grid_le
    rintro ((k|k)|k) z hz
    · cases k <;> simp_all [F,initialData,reducedData,StateData.grid,SizePass.image,Gram.Data.start,Gram.Data.grid,Gram.stage]
    · cases k <;> simp_all [F,initialData,reducedData,StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid]
    · cases k <;> simp_all [F,initialData,reducedData,StateData.grid,StateData.aux]
  · apply headers_inc
    intro i z hx
    by_cases ix : i=30 <;> by_cases op : i=56 <;> by_cases tag : i=29 <;> by_cases aux : i=61
    all_goals simp_all [h,out,tagged,active,stopOps,result,Arith.update,Arith.val,Arith.dst,Function.update_apply,
      headers,SizePass.headers,Gram.headers]

theorem planesLoop {p m d} (hp : 257 < p) (bg : Store) (B : Mat m d) (fuel : ℕ)
    (A : Mat m d) (U : Change d) (ops peak : ℕ) (rel : applyChange B U=A) :
    let l := layout p m d hp bg
    let q := tailLoop B fuel A U ops peak
    let h := active p m d fuel (ops+1) peak (C5.width B)
    let done := active p m d 0 q.localOps q.peak (C5.width B)
    Nonempty (Path loopCode (l.store h (initialData A U).grid) (l.store done (initialData (applyChange B q.out) q.out).grid)) := by
  induction fuel generalizing A U ops peak with
  | zero =>
    intro l q h done
    let finish := Path.done (r := Port.reg 30) (body := body) (l.store h (initialData A U).grid)
      (l.publicStore _ _) 0 (by simp [h,active]) (by decide)
    simpa only [loopCode,done,h,q,tailLoop,rel] using Nonempty.intro finish
  | succ k ih =>
    intro l q h done
    let wb := C5.width B
    let C := reduceSuffix A 0
    let V := updated A U
    have combined : applyChange B V=C := by
      unfold V updated; rw [apply_combine,rel]; rfl
    let w := chargeWidth B A C V
    let paid := ops+arithmeticFee w
    let peak' := max peak w
    let r := reducedData A U
    obtain ⟨pass⟩ := chargedPath hp bg B A U (k+1) (ops+1) peak
    let mid := tagged (active p m d (k+1) (paid+1) peak' wb) (LLLCache.tagValue C)
    have ready : Path chargedIteration (l.store h (initialData A U).grid) (l.store mid r.grid) := by
      simpa only [mid,wb,peak',w,V,C,r,h,paid,Nat.add_right_comm ops 1] using pass
    have test : l.store mid r.grid (Port.reg 29).val=some (LLLCache.tagValue C : ℤ) := by simp [mid,tagged]
    have guard : l.store h (initialData A U).grid (Port.reg 30).val=some ((k+1 : ℕ) : ℤ) := by simp [h,active]
    cases hit : badPair C with
    | none =>
      have tag : LLLCache.tagValue C=0 := by simp [LLLCache.tagValue,hit]
      let o := active p m d 0 paid peak' wb
      have result : q=⟨V,paid,[],peak'⟩ := by simp only [q,tailLoop,show badPair (reduceSuffix A 0)=none from hit] <;> rfl
      obtain ⟨stop⟩ := planesStop hp bg A U k paid peak' wb
      have no : Path onStop (l.store mid r.grid) (l.store o (initialData C V).grid) := by simpa only [mid,tag] using stop
      obtain ⟨branch⟩ := conditional (yes := onHit) (no := onStop) (Port.reg 29) _ test
        (l.publicStore o (initialData C V).grid ctl (by simp [temps]))
        (fun pos => False.elim (by rw [tag] at pos; omega)) (fun _ => ⟨no⟩)
      let leave := Path.done (r := Port.reg 30) (body := body) (l.store o (initialData C V).grid) (l.publicStore _ _)
        0 (by simp [o,active]) (by decide)
      have run := Path.more ((k+1 : ℕ) : ℤ) guard (by positivity) (l.publicStore _ _) (ready.seq branch) leave
      simpa only [loopCode,body,next,done,result,o,wb,combined] using Nonempty.intro run
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨eq,tag⟩ := adjacent hit
      let A' := swap C i j
      let U' := swap V i j
      let after := active p m d k (paid+1) peak' wb
      have result : q=tailLoop B k A' U' paid peak' := by simp only [q,tailLoop,show badPair (reduceSuffix A 0)=some (i,j) from hit] <;> rfl
      obtain ⟨yes⟩ := hitPath hp bg A U k (paid+1) peak' wb i j hit
      obtain ⟨branch⟩ := conditional (yes := onHit) (no := onStop) (Port.reg 29) _ test
        (l.publicStore after (initialData A' U').grid ctl (by simp [temps]))
        (fun _ => ⟨yes⟩) (fun neg => False.elim (by rw [tag] at neg; omega))
      obtain ⟨tail⟩ := ih A' U' paid peak' (by dsimp [U',A']; rw [apply_swap,combined])
      have run := Path.more ((k+1 : ℕ) : ℤ) guard (by positivity) (l.publicStore _ _) (ready.seq branch) tail
      simpa only [loopCode,body,next,done,result] using Nonempty.intro run

/-- From the three raw registers, the original LLL text returns the
transformed basis in the first plane and the selected change in uBase. -/
theorem arrayPlanes {p m d} (hp : 257<p) (B : Mat m d) :
    let l := layout p m d hp (fun _ => none)
    let q := lll B
    Invocation l arrayCode (basicHeaders p m d) (active p m d 0 q.localOps q.peak (C5.width B))
      (bare B).grid (initialData (applyChange B q.out) q.out).grid := by
  intro l q bg
  obtain ⟨prep⟩ := preparePath (l.withBG bg) (bare B).grid p m d
  obtain ⟨start⟩ := startPath hp bg B
  obtain ⟨loop⟩ := planesLoop hp bg B (initialFuel B) B 1 (arithmeticFee (initialWidth B)) (initialWidth B)
    (by simp [intMatrixRat])
  rw [fromBasis_eq] at loop
  exact ⟨prep.seq (start.seq loop)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
