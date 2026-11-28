import LinftySVP.Layered.Impl.ReduceBasis.MVHeapReads

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

/-- A prefix-length port distinct from the active matrix rank. This copies
the first r coordinates before a (r+1)-dimensional layer insertion. -/
theorem prefixCopy_path {d} (len dst src : R) (p q : ℕ) (x : Coeff d) (a : Memory)
    (high : 257<p) (dh : 120≤dst.val) (sh : 120 ≤ src.val) (lenH : 120≤len.val)
    (toPtr : a dst.val=(p : ℤ)) (fromPtr : a src.val=(q : ℤ)) (size : a len.val=(d : ℤ))
    (lit : Literals a) (read : CoeffAt a q x) (apart : q=0 ∨ q+d≤p ∨ p+d≤q) :
    let copied := times 116 117 len (seqs [getZ 118 src 116,setZ dst 116 118])
    ∃ b, Physical copied a b ∧ SameOutside (vecTemps∪words p d) a b ∧ CoeffAt b p x := by
  intro copied
  have safe : ReadableDuring q p d := by
    rcases apart with rfl | left | right
    · intro _ ne; exact (ne rfl).elim
    · exact ReadableDuring.left left
    · exact ReadableDuring.right right
  refine vectorOutput high (vectorLoopAt len (by omega) p high x _ a size lit ?_)
  intro i v fr ix
  obtain ⟨b,get,vb,val⟩ := fetchDuring (sh := 118) high src sh fromPtr x read i safe fr ix
  have body := vb.mono (show insert 118 (locals 50) ⊆ vecBodyTemps by intro j hj; simp [vecBodyTemps,vecTemps,locals,show ctl=256 from rfl] at hj ⊢; omega)
  obtain ⟨u,set,frame,out⟩ := storeDuring high dst dh toPtr fr body ix val
  exact ⟨u,get.seq (set.seq (Physical.skip _)),frame,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
