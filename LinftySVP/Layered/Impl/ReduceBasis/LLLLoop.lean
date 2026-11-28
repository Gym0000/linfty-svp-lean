import LinftySVP.Layered.Impl.ReduceBasis.LLLBranches

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

theorem noCalls {m d} (B A : Mat m d) (k : ℕ) (U : Change d) (ops peak : ℕ) :
    (tailLoop B k A U ops peak).calls=[] := by
  induction k generalizing A U ops peak with
  | zero => rfl
  | succ k ih =>
    rw [tailLoop]; split
    · rfl
    · apply ih

/-- Zero fuel pays the base unit. A successful pass removes that unit from
the preloaded ledger, and a swap keeps it for the next loop test. -/
theorem loopPath {p m d} (hp : 257 < p) (bg : Store) (B : Mat m d) (fuel : ℕ)
    (A : Mat m d) (U : Change d) (ops peak : ℕ) :
    let l := layout p m d hp bg
    let q := tailLoop B fuel A U ops peak
    let h := active p m d fuel (ops+1) peak (C5.width B)
    let done := active p m d 0 q.localOps q.peak (C5.width B)
    Nonempty (Path loopCode (l.store h (initialData A U).grid) (l.store done (onlyU q.out))) := by
  induction fuel generalizing A U ops peak with
  | zero =>
    intro l q h done
    let finish := Path.done (r := Port.reg 30) (body := body) (l.store h (initialData A U).grid)
      (l.publicStore _ _) 0 (by simp [h,active]) (by decide)
    exact ⟨finish.weaken (returnU hp bg _ U (fun _ _ => rfl))⟩
  | succ k ih =>
    intro l q h done
    let wb := C5.width B
    let C := reduceSuffix A 0
    let V := updated A U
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
      obtain ⟨stop⟩ := stopPath hp bg A U k paid peak' wb
      have no : Path onStop (l.store mid r.grid) (l.store o (onlyU V)) := by simpa only [mid,tag] using stop
      obtain ⟨branch⟩ := conditional (yes := onHit) (no := onStop) (Port.reg 29) _ test
        (l.publicStore o (onlyU V) ctl (by simp [temps]))
        (fun pos => False.elim (by rw [tag] at pos; omega)) (fun _ => ⟨no⟩)
      let leave := Path.done (r := Port.reg 30) (body := body) (l.store o (onlyU V)) (l.publicStore _ _)
        0 (by simp [o,active]) (by decide)
      have run := Path.more ((k+1 : ℕ) : ℤ) guard (by positivity) (l.publicStore _ _) (ready.seq branch) leave
      simpa only [loopCode,body,next,done,result,o,wb] using Nonempty.intro run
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
      obtain ⟨tail⟩ := ih A' U' paid peak'
      have run := Path.more ((k+1 : ℕ) : ℤ) guard (by positivity) (l.publicStore _ _) (ready.seq branch) tail
      simpa only [loopCode,body,next,done,result] using Nonempty.intro run

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
