import LinftySVP.Layered.Impl.ReduceBasis.SlideProgram
import LinftySVP.Layered.Impl.ReduceBasis.SlideBudget

/-! Concrete external frame encoding and readback for the seven slide entries.
The seed contains only active input data and frame descriptors. Query history,
result storage, and numerical scratch start uninitialized. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePort
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (Words facts)

inductive Entry | install | tidy | moveAt | primalSweep | tour | slideLoop | shortVia
  deriving DecidableEq

def Entry.Out (d : ℕ) : Entry → Type
  | .tour => Bool × Change d
  | .shortVia => Coeff d
  | _ => Change d

structure Args (m d : ℕ) where
  basis : Mat m d
  change : Change d := 1
  coeff : Coeff d := 0
  k : ℕ := 0
  start : ℕ := 0
  len : ℕ := 0
  dual : Bool := false
  fuel : ℕ := 0

def Entry.model {m d} (o : Oracle) (a : Args m d) : (e : Entry) → Run (e.Out d)
  | .install => C5.install a.basis a.coeff
  | .tidy => C5.tidy a.basis a.change
  | .moveAt => C5.moveAt o a.basis a.change a.start a.len a.dual
  | .primalSweep => C5.primalSweep o a.basis a.k a.change
  | .tour => C5.tour o a.basis a.k a.change
  | .slideLoop => C5.slideLoop o a.basis a.k a.fuel a.change
  | .shortVia => C5.shortVia o a.basis a.k

def Entry.slots {m d} (a : Args m d) : Entry → ℕ
  | .install | .tidy => 0
  | .moveAt => 1
  | .primalSweep => SlideHistory.sweepCount d a.k
  | .tour => SlideHistory.tourCount d a.k
  | .slideLoop => a.fuel*SlideHistory.tourCount d a.k
  | .shortVia => SlideHistory.rounds a.basis a.k*SlideHistory.tourCount d a.k+1
def Entry.maxRank {m d} (a : Args m d) : Entry → ℕ
  | .moveAt => a.len | .shortVia => max d a.k | _ => d

theorem shape {m d} (o : Oracle) (a : Args m d) (e : Entry) :
    SlideHistory.Fits m (e.maxRank a) (e.slots a) (e.model o a).calls := by
  cases e with
  | install =>
    rw [Entry.model,SlideHistory.install_calls]; exact ⟨le_rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | tidy => exact ⟨le_rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | moveAt => exact SlideHistory.move .. 
  | primalSweep => exact (SlideHistory.sweep ..).1
  | tour => exact (SlideHistory.tourBound ..).1
  | slideLoop => exact SlideHistory.loopBound ..
  | shortVia => exact SlideHistory.shortBound ..

def basisBase (fp : ℕ) := fp+SlideCalls.frameWords
def changeBase (fp m d : ℕ) := basisBase fp+2*(m*d)
def coeffBase (fp m d : ℕ) := changeBase fp m d+2*(d*d)
def outputBase (fp m d : ℕ) := coeffBase fp m d+d
def descBase (fp m d : ℕ) := outputBase fp m d+max (2*(d*d)) d
def dataBase {m d} (fp : ℕ) (a : Args m d) (e : Entry) := descBase fp m d+5*(e.slots a)
def scratchBase {m d} (fp : ℕ) (a : Args m d) (e : Entry) := dataBase fp a e+(e.slots a)*((1+2*m)*(e.maxRank a))

def changeWords {d} (U : Change d) : List ℤ :=
  (List.finRange d).flatMap fun j => (List.finRange d).flatMap fun i => [U i j,1]

def seed {m d} (fp : ℕ) (a : Args m d) (e : Entry) : Words :=
  let frame := putAt (putAt (∅ : Words) 3 [fp]) fp
    [m,d,basisBase fp,changeBase fp m d,coeffBase fp m d,a.k,a.start,a.len,if a.dual then 1 else 0,a.fuel,
      outputBase fp m d,scratchBase fp a e]
  let hdr := putAt frame (fp+14) [descBase fp m d,dataBase fp a e,0]
  let src := putAt hdr (basisBase fp) (basisData a.basis)
  match e with
  | .install => putAt src (coeffBase fp m d) (zs a.coeff)
  | .shortVia => src
  | _ => putAt src (changeBase fp m d) (changeWords a.change)

def readChange (v : Memory) (p d : ℕ) : Change d := fun i j => v (p+2*(j.val*d+i.val))
def Entry.value (v : Memory) (fp d : ℕ) : (e : Entry) → e.Out d
  | .tour => (decide (0<v (fp+17)),readChange v (v (fp+10)).toNat d)
  | .shortVia => fun i => v ((v (fp+10)).toNat+i.val)
  | .install | .tidy | .moveAt | .primalSweep | .slideLoop => readChange v (v (fp+10)).toNat d

def decode (e : Entry) (fp d desc oldCount : ℕ) (v : Memory) : Run (e.Out d) :=
  ⟨e.value v fp d,(v (fp+12)).toNat,
    (List.range ((v (fp+16)).toNat-oldCount)).map (fun i => ConditionPort.readQuery v (desc+5*i)),
    (v (fp+13)).toNat⟩

def wordsUsed (qs : List Query) : ℕ := (qs.map (fun q => q.rank+2*q.rows*q.rank)).sum

theorem data_fits {m R N qs} (h : SlideHistory.Fits m R N qs) :
    wordsUsed qs ≤ N*((1+2*m)*R) := by
  have bound (xs : List Query) (ok : ∀ q∈xs, q.rows=m ∧ q.rank≤R) :
      wordsUsed xs ≤ xs.length*((1+2*m)*R) := by
    induction xs with
    | nil => simp [wordsUsed]
    | cons x xs ih =>
      obtain ⟨eq,le⟩ := ok x (by simp)
      have cost : x.rank+2*x.rows*x.rank ≤ (1+2*m)*R := by
        calc
          _ = (1+2*m)*x.rank := by rw [eq]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ le
      have tail := ih (fun q hq => ok q (by simp [hq]))
      change x.rank+2*x.rows*x.rank+wordsUsed xs≤_
      calc
        _ ≤ (1+2*m)*R+xs.length*((1+2*m)*R) := Nat.add_le_add cost tail
        _ = _ := by simp only [List.length_cons]; ring
  exact (bound qs h.shape).trans (Nat.mul_le_mul_right _ h.count)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePort
