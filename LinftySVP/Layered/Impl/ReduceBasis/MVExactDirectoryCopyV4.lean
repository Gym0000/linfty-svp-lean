import LinftySVP.Layered.Impl.ReduceBasis.MVExactCopyV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def descriptorCap (top : ℕ) : List Query → ℕ
  | [] => top
  | q::qs => max (max q.rows (max q.rank q.ops)) (descriptorCap top qs)

theorem cap_origin (top : ℕ) (qs : List Query) : top≤descriptorCap top qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact ih.trans (le_max_right ..)

private theorem cap_query {q : Query} {qs : List Query} (h : q∈qs) (top : ℕ) :
    max q.rows (max q.rank q.ops) ≤ descriptorCap top qs := by
  induction qs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|hit
    · exact le_max_left .. 
    · exact (ih hit).trans (le_max_right ..)

theorem directory_word {limit src qs u} (h : DirectoryBelow limit src qs u)
    (i : Fin (5*qs.length)) : ∃ v≤descriptorCap limit qs, u (src+i.val)=(v:ℤ) := by
  let j : Fin qs.length := ⟨i.val/5,by have := i.isLt; omega⟩
  obtain ⟨bp,zp,_,_,_,be,_,ze,header,_,_⟩ := h j
  obtain ⟨rows,rank,basisPtr,coeffPtr,ops⟩ := header
  have cap := cap_query (List.getElem_mem (l := qs) j.isLt) limit
  change max qs[j].rows (max qs[j].rank qs[j].ops) ≤ descriptorCap limit qs at cap
  have lim := cap_origin limit qs
  have div : 5*j.val+i.val%5=i.val := Nat.div_add_mod i.val 5
  have eq (k : ℕ) (res : i.val%5=k) : src+i.val=src+5*j.val+k := by omega
  rcases (show i.val%5=0 ∨ i.val%5=1 ∨ i.val%5=2 ∨ i.val%5=3 ∨ i.val%5=4 by omega) with h0|h1|h2|h3|h4
  · exact ⟨qs[j].rows,by omega,by simpa [eq _ h0] using rows⟩
  · exact ⟨qs[j].rank,by omega,(congrArg u (eq _ h1)).trans rank⟩
  · exact ⟨bp,by omega,(congrArg u (eq _ h2)).trans basisPtr⟩
  · exact ⟨zp,by omega,(congrArg u (eq _ h3)).trans coeffPtr⟩
  · exact ⟨qs[j].ops,by omega,(congrArg u (eq _ h4)).trans ops⟩

/-- Copying the five descriptor words changes no query payload. Both
the selected basis and coefficients are recovered at their stored addresses. -/
theorem DirectoryBelow.relocate {limit newTop src dst qs u v} (h : DirectoryBelow limit src qs u)
    (le : limit≤newTop) (hd : 257<dst) (room : dst+5*qs.length≤newTop)
    (keep : ∀ i, 257 < i → i < limit → v i=u i)
    (copied : ∀ i : Fin (5*qs.length), v (dst+i.val)=u (src+i.val)) :
    DirectoryBelow newTop dst qs v := by
  intro j
  obtain ⟨bp,zp,_,_,hb,be,hz,ze,head,plane,coeffs⟩ := h j
  have fieldEq (k : ℕ) (hk : k<5) : v (dst+5*j.val+k)=u (src+5*j.val+k) := by
    simpa only [Nat.add_assoc] using copied ⟨5*j.val+k,by omega⟩
  refine ⟨bp,zp,by omega,by omega,hb,be.trans le,hz,ze.trans le,?_,?_,?_⟩
  · obtain ⟨m,d,b,z,w⟩ := head
    have zero : v (dst+5*j.val)=u (src+5*j.val) := by simpa using fieldEq 0 (by decide)
    exact ⟨zero.trans m,(fieldEq 1 (by decide)).trans d,
      (fieldEq 2 (by decide)).trans b,(fieldEq 3 (by decide)).trans z,(fieldEq 4 (by decide)).trans w⟩
  · intro i
    rw [Nat.mul_assoc] at be
    exact (keep _ (by omega) (by omega)).trans (plane i)
  · intro i
    exact (keep _ (by omega) (by omega)).trans (coeffs i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
