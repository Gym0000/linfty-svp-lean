import LinftySVP.Layered.Impl.Preprocess.Memory

/-! The nested reduction packet uses the exact frozen child offset. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit

structure Call where
  a : Input
  w : Window
  ell : ℚ
  g : Gamma a.n

namespace Call

variable (x : Call)

abbrev request : Request x.a .preprocess := .preprocess x.ell x.g
abbrev childRequest : Request x.a .reduceBasis := .reduceBasis x.g.basis

def matrixLen := 2*x.a.n*x.a.n+1
def ellPtr := x.w.ptr+1+x.matrixLen
def gammaPtr := x.ellPtr+2
def basisPtr := x.gammaPtr+1+x.a.n
def spill := x.w.ptr+x.request.payload.length+1
def child := childWindow x.request x.w 1

abbrev Fits := sized x.w x.a x.request.levels x.request.payload

theorem matrix_length (A : RationalBasis x.a.n) : (wordsB A).length = x.matrixLen := by
  have len := Gamma.input_length A 0
  unfold Gamma.inputWords at len
  simp only [List.length_append,List.length_singleton] at len
  unfold matrixLen
  omega

theorem gamma_length (g : Gamma x.a.n) : (gammaWords g).length = 1+x.a.n+x.matrixLen := by
  simp [gammaWords,x.matrix_length,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem total_length : x.request.payload.length = x.matrixLen+2+(1+x.a.n+x.matrixLen) := by
  simp only [Request.payload,List.length_append,wordsQ,List.length_cons,List.length_nil,
    x.matrix_length,x.gamma_length]

theorem spill_end : x.basisPtr+x.matrixLen = x.spill := by
  rw [spill,x.total_length]
  unfold basisPtr gammaPtr ellPtr
  omega

theorem child_ptr : x.child.ptr = x.spill+page x.a.n x.a.S := by
  simp [child,childWindow,Window.atOffset,spill]

theorem child_hi : x.child.hi = x.w.hi := by unfold child childWindow Window.atOffset; rfl

theorem child_sized (h : x.Fits) : sized x.child x.a x.childRequest.levels x.childRequest.payload :=
  (Site.reduction.layout x.request x.childRequest x.w h trivial).2.2.2

theorem savedFits : 2 ≤ page x.a.n x.a.S := by
  have cap := packet_capacity x.a.n x.a.S
  have pad : 2 ≤ packetPadding x.a.n x.a.S := by unfold packetPadding; omega
  omega

theorem space (h : x.Fits) :
    x.w.ptr≤x.w.hi ∧ x.spill+2≤x.child.ptr ∧ x.child.ptr+1+x.matrixLen≤x.w.hi := by
  have child := (x.child_sized h).1
  change x.child.ptr+(wordsB x.g.basis).length+1+2*page x.a.n x.a.S ≤ x.child.hi at child
  rw [x.matrix_length,x.child_hi] at child
  have hc := x.child_ptr
  have pg := x.savedFits
  have sp := x.spill
  have lo : x.w.ptr ≤ x.spill := by unfold spill; omega
  omega

def saved : List ℤ := [(x.child.ptr : ℤ)]
def parked := Main.parked x.request x.w x.child x.saved
def spare := Junk (x.spill+1) (x.child.ptr-1-(x.spill+1))
abbrev childPort (r : Reduction) {N} (sm : SmallSolution N) := protocol r sm x.a x.child x.childRequest

theorem payload_reads {m : Memory} (h : Read m (x.w.ptr+1) x.request.payload) :
    Read m (x.w.ptr+1) (wordsB x.a.B) ∧ Read m x.ellPtr (wordsQ x.ell) ∧
    Read m x.gammaPtr (gammaWords x.g) := by
  have e := read_append.mp (read_append.mp h).1
  refine ⟨e.1,?_,?_⟩
  · simpa only [ellPtr,x.matrix_length] using e.2
  · simpa only [gammaPtr,ellPtr,List.length_append,x.matrix_length,wordsQ,
      List.length_cons,List.length_nil,Nat.add_assoc] using (read_append.mp h).2

theorem gamma_reads {m : Memory} {g : Gamma x.a.n} (h : Read m x.gammaPtr (gammaWords g)) :
    m x.gammaPtr = g.p ∧ Read m (x.gammaPtr+1) (List.ofFn (fun i => (g.u i : ℤ))) ∧
    Read m x.basisPtr (wordsB g.basis) := by
  obtain ⟨hp,ht⟩ := read_cons.mp h
  exact ⟨hp,(read_append.mp ht).1,by simpa [basisPtr] using (read_append.mp ht).2⟩

theorem words_width {w : Window} (fit : stdWidth x.a ≤ w.width) {words : List ℤ}
    (h : WordBound x.a words) : ∀ z ∈ words, bits z ≤ (w.env 0).width :=
  fun z hz => smallWord w ((h z hz).trans ((payload_fits_word x.a).trans fit))

theorem gamma_bound {r : Reduction} (h : callable r x.request x.w) : WordBound x.a (gammaWords x.g) :=
  fun z hz => h.2.2 z (List.mem_append_right _ hz)

theorem basis_bound {r : Reduction} (h : callable r x.request x.w) : WordBound x.a (wordsB x.g.basis) :=
  fun z hz => x.gamma_bound h z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))

theorem child_domain {r : Reduction} (h : x.request.domain r) : x.childRequest.domain r :=
  ⟨valid_of_reachable h.2,x.ell,h.1,x.g,h.2,rfl⟩

end Call

end LinftySVP.Layered.Main.Impl.Preprocess
