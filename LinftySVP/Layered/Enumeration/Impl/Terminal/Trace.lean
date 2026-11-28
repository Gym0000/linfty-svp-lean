import LinftySVP.Layered.Enumeration.Impl.Terminal.Code
import LinftySVP.Layered.Impl.Terminal.ScanCursor

/-! The same cursor that drives the physical light and heavy scans, retaining both original IDs. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal

open Algorithm Structured LinftySVP.Layered.Main Main.Model Moments
open Main.Impl.Terminal
open Search.Terminal

inductive ScanEvent (n : ℕ)
  | setup (cost : ℕ)
  | report (occurrence : ReportOccurrence n)
  | close

def ScanEvent.forget {n} : ScanEvent n → Events.Event n
  | .setup cost => .setup cost
  | .report o => .report (o.left,o.right)
  | .close => .close

def groupEvents {n} (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (g : Search.Terminal.Group (TaggedID L R)) : List (ScanEvent n) :=
  .setup (groupSetup n fee (leftIds g).length (rightIds g).length) ::
    (groupOccurrences L R ell g).map .report ++ [ScanEvent.close]

def advance {n} (fee : ℕ) (st : TerminalTrace n × ℕ) (e : ScanEvent n) : TerminalTrace n × ℕ :=
  let (t,left) := st
  if t.stop.isSome then st else
    match e with
    | .setup k =>
      if k ≤ left then (⟨t.processed,none,t.ops+k⟩,left-k)
      else (⟨t.processed,some .work,t.ops+3⟩,0)
    | .report o =>
      if fee ≤ left then (⟨t.processed ++ [o],none,t.ops+2*fee⟩,left-fee)
      else (⟨t.processed,some .work,t.ops+(2*fee+3)⟩,0)
    | .close => (⟨t.processed,none,t.ops+3⟩,left)

theorem stopped_fold {n} (fee : ℕ) (events : List (ScanEvent n)) (st : TerminalTrace n × ℕ)
    (stop : st.1.stop.isSome) : events.foldl (advance fee) st = st := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have stay : advance fee st e = st := by rcases st with ⟨t,left⟩; simp_all [advance]
    rw [List.foldl_cons,stay,ih]

/-- A failed report guard costs the attempted report but consumes no occurrence. -/
theorem reports_fold {n} (fee : ℕ) (os pre : List (ReportOccurrence n)) (left clock : ℕ) :
    ((os.map ScanEvent.report) ++ [ScanEvent.close]).foldl (advance fee) (⟨pre,none,clock⟩,left) =
      let t := scanTrace fee os left
      (⟨pre++t.processed,t.stop,clock+t.ops⟩,left-os.length*fee) := by
  induction os generalizing pre left clock with
  | nil => simp [scanTrace,advance]
  | cons o os ih =>
    by_cases paid : fee ≤ left
    · simp only [List.map_cons,List.cons_append,List.foldl_cons,advance,Option.isSome_none,
        Bool.false_eq_true,ite_false,ite_eq_left paid,scanTrace,guardWork_def,List.length_cons,Nat.succ_mul]
      rw [ih]
      simp only [List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,Nat.sub_sub]
      congr 1
      omega
    · simp only [List.map_cons,List.cons_append,List.foldl_cons,advance,Option.isSome_none,
        Bool.false_eq_true,ite_false,ite_eq_right paid,scanTrace,guardWork_def,List.length_cons,Nat.succ_mul]
      rw [stopped_fold (stop := rfl)]
      simp only [List.append_nil,Prod.mk.injEq,true_and]
      omega

theorem group_fold {n} (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (g : Search.Terminal.Group (TaggedID L R)) (st : TerminalTrace n × ℕ) :
    (groupEvents L R ell fee g).foldl (advance fee) st = groupTrace L R ell fee st g := by
  rcases st with ⟨⟨pre,stop,clock⟩,left⟩
  cases stop with
  | some e => rw [stopped_fold (stop := rfl)]; rfl
  | none =>
    by_cases paid : groupSetup n fee (leftIds g).length (rightIds g).length ≤ left
    · simp only [groupEvents,List.cons_append,List.foldl_cons,advance,groupTrace,guardWork_def,
        Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_left paid,reports_fold]
    · simp only [groupEvents,List.cons_append,List.foldl_cons,advance,groupTrace,guardWork_def,
        Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_right paid]
      exact stopped_fold _ _ _ rfl

theorem groups_fold {n} (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (gs : List (Search.Terminal.Group (TaggedID L R))) (st : TerminalTrace n × ℕ) :
    (gs.flatMap (groupEvents L R ell fee)).foldl (advance fee) st =
      gs.foldl (groupTrace L R ell fee) st := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons,List.foldl_append,group_fold,List.foldl_cons,ih]

def eventsFor {n} (B : RationalBasis n) (g : GridData n) (z : Vec n) (xs ys : List (Vec n))
    (fee : ℕ) : List (ScanEvent n) :=
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  (labelGroups L R (label B g.gamma z)).flatMap (groupEvents L R g.ell fee)

/-- Exact equality, including the prefix, stop and search cost, for every work balance. -/
theorem trace_eq_events {n} (B : RationalBasis n) (g : GridData n) (z : Vec n) (xs ys : List (Vec n))
    (fee work : ℕ) :
    terminalTrace B fee work g z xs ys =
      let start := (1+xs.length+ys.length)*fee
      if start ≤ work then
        ((eventsFor B g z xs ys fee).foldl (advance fee) (⟨[],none,start⟩,work-start)).1
      else ⟨[],some .work,3⟩ := by
  simp only [terminalTrace,guardWork_def,eventsFor,groups_fold]
  by_cases h : (1+xs.length+ys.length)*fee ≤ work <;> simp [h]

open Main.Impl.Terminal.Termination (ScanPacket)
open Directory.ModelGroups

def cursorReport (x : ScanPacket) (ij : Main.Impl.Terminal.Execution.PairId x) : ScanEvent x.a.n :=
  .report (ReportOccurrence.ofPair (L x) (R x) ij)

/-- ID pairs are read at the physical cursor before projecting them to vector values. -/
def cursorEvents {x : ScanPacket} : Main.Impl.Terminal.Execution.State x → List (ScanEvent x.a.n)
  | .done => []
  | .setup _ g gs => (g::gs).flatMap (groupEvents (L x) (R x) x.grid.ell x.fee)
  | .pair v i k hi j gs =>
    (((v.lefts[i], j) :: v.pairsFrom i (k+1)).map (cursorReport x)) ++
      .close :: gs.flatMap (groupEvents (L x) (R x) x.grid.ell x.fee)

theorem group_forget (x : ScanPacket) (g : Gr x) :
    (groupEvents (L x) (R x) x.grid.ell x.fee g).map ScanEvent.forget = Events.forGroup x g := by
  simp only [groupEvents,groupOccurrences,List.map_cons,List.map_append,List.map_map,
    Events.forGroup,Main.Impl.Terminal.groupPairs]
  rfl

theorem cursor_forget {x : ScanPacket} (state : Main.Impl.Terminal.Execution.State x) :
    (cursorEvents state).map ScanEvent.forget = state.events := by
  have mapped (ls : List (Main.Impl.Terminal.Execution.PairId x)) :
      (ls.map (cursorReport x)).map ScanEvent.forget =
        ls.map (Main.Impl.Terminal.Execution.rep x) := by rw [List.map_map]; rfl
  cases state <;> simp only [cursorEvents,Main.Impl.Terminal.Execution.State.events,
    Main.Impl.Terminal.Execution.tailEvents,List.map_append,mapped,List.map_cons,List.map_nil,
    List.map_flatMap,group_forget] <;> rfl

end LinftySVP.Layered.Enumeration.Impl.Terminal
