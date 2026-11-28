import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepPorts

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweep
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def body (move : Text) : Text := .seq (prepare 6) (.seq move (block tickOps))
def loop (move : Text) : Text := .whilePos 140 (body move)
def code (move : Text) : Text := .seq reset (.seq (prepare 5) (.seq move (.seq (block beginOps) (loop move))))

def remaining {m d} (o : Oracle) (B : Mat m d) (i n : ℕ) (U : Change d) : Run (Change d) :=
  (List.range' i n).foldlM (fun V j => moveAt o B V j (d-j) false) U

theorem remaining_succ {m d} (o : Oracle) (B : Mat m d) (U : Change d) (i n : ℕ) :
    remaining o B i (n+1) U =
      (moveAt o B U i (d-i) false >>= fun V => remaining o B (i+1) n V) := rfl

theorem model {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (U : Change d) :
    let q := d-k
    primalSweep o B k U =
      (moveAt o B U 0 q false >>= fun V => remaining o B q (max (k-1) q-q+1) V) := by
  intro q
  have map_shift (i n : ℕ) : (List.range' i n) = (List.range n).map (i+·) := by
    apply List.ext_getElem
    · simp
    · intro j _ _; simp [List.getElem_range']
  simp only [primalSweep,remaining,map_shift,List.foldlM_map,q]


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweep
