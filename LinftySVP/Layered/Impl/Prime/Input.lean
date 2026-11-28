import LinftySVP.Layered.Impl.Prime.Parameters
import LinftySVP.Layered.Impl.Prime.Size

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def pairs (qs : List ℚ) := qs.flatMap wordsQ

theorem pairs_length (qs : List ℚ) : (pairs qs).length = 2*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change (wordsQ q ++ pairs qs).length = _; simp [wordsQ,ih]; omega

theorem payload_eq (a : Input) (ell : ℚ) :
    (Request.prime (a := a) ell).payload = (a.n : ℤ) :: (pairs (entries a.B) ++ wordsQ ell) := by
  simp [Request.payload,wordsB,wordsV,entries,pairs,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_ofFn,Function.comp_def]

theorem entries_length {n} (B : RationalBasis n) : (entries B).length = n*n := by
  simp [entries,List.length_flatten,List.map_ofFn,Function.comp_def]

def readWordsAt (m : Memory) (p : ℕ) (ls : List ℤ) := ∀ i (hi : i < ls.length), m (p+i) = ls[i]

theorem readWordsAt.cons {m p z ls} (h : readWordsAt m p (z::ls)) :
    m p = z ∧ readWordsAt m (p+1) ls := by
  constructor
  · exact h 0 (by simp)
  · intro i hi
    have a := h (i+1) (by simpa using hi)
    change m (p+(i+1)) = ls[i] at a
    rwa [show (p+1)+i = p+(i+1) by omega]

theorem readWordsAt.keep {m u p ls} (h : readWordsAt m p ls) {d : Finset ℕ} (keep : SameOutside d m u)
    (base : 257 < p) (sub : d ⊆ Finset.range 258) : readWordsAt u p ls := by
  intro i hi
  exact (keep _ (fun mem => by have := Finset.mem_range.mp (sub mem); omega)).trans (h i hi)

/-- Exact size accumulated by the signed-pair scan. -/
def pairCost (q : ℚ) := 2*q.num.natAbs.size+2*q.den.size+3
def scanCost (qs : List ℚ) := (qs.map pairCost).sum

theorem scan_cost_eq (a : Input) :
    4*a.n.size+2+scanCost (entries a.B) = a.S := by
  change _ = inputSize a.B
  rw [tagged_size]
  simp [scanCost,entries,pairCost,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,Function.comp_def]

/-- The three contiguous scratch matrices fit above the incoming packet.
The proof covers non-root windows, including a gap holding a parent frame. -/
theorem matrix_room (a : Input) (ell : ℚ) (w : Window)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload) :
    w.ptr+(Request.prime (a := a) ell).payload.length+1+3*(a.n*a.n) ≤ w.hi := by
  have can := packet_capacity a.n a.S
  simp only [packetPadding] at can
  have room := fit.1
  change w.ptr+_+1+2*page a.n a.S ≤ w.hi at room
  omega

structure Original (a : Input) (ell : ℚ) (w : Window) (m : Memory) : Prop where
  packet : PacketData w (a.n :: (pairs (entries a.B) ++ wordsQ ell)) m
  n : m (w.ptr+1) = a.n
  body : readWordsAt m (w.ptr+2) (pairs (entries a.B) ++ wordsQ ell)
  scratch : m 257 = (w.ptr + 2*(a.n*a.n)+4 : ℕ)
  capacity : w.ptr+2*(a.n*a.n)+4+3*(a.n*a.n) ≤ w.hi

theorem original_input (a : Input) (ell : ℚ) (w : Window) (m : Memory)
    (pre : holds ((Request.prime (a := a) ell).input w) m) : Original a ell w m := by
  obtain ⟨d,fit,stored⟩ := pre
  have hd := packetData (show holds (packet w (Request.prime (a := a) ell).payload) m from ⟨d,stored⟩)
  rw [payload_eq] at hd
  have wr : readWordsAt m (w.ptr+1) ((a.n : ℤ) :: (pairs (entries a.B) ++ wordsQ ell)) := hd.word
  have pair := wr.cons
  have brk := hd.brk
  have cap := matrix_room a ell w fit
  rw [payload_eq] at cap
  simp only [List.length_cons,List.length_append,pairs_length,entries_length,wordsQ,List.length_nil] at brk cap
  exact ⟨hd,pair.1,pair.2,by rw [brk]; push_cast; ring,by omega⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
