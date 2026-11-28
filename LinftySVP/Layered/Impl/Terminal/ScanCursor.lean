import LinftySVP.Layered.Impl.Terminal.ModelGroupCursor
import LinftySVP.Layered.Impl.Terminal.ScanEvents
import LinftySVP.Layered.Impl.Terminal.ScanPrices
import LinftySVP.Layered.Impl.Terminal.ExactNext

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Moments Kit Termination ScanPacket Directory Directory.ModelGroups Seek

abbrev PairId (x : ScanPacket) := Fin x.left.length × Fin x.right.length

def rep (x : ScanPacket) (ij : PairId x) : Events.Event x.a.n := .report ((L x).value ij.1,(R x).value ij.2)
def tailEvents (x : ScanPacket) (ps : List (PairId x)) (gs : List (Gr x)) :=
  ps.map (rep x) ++ Events.Event.close :: gs.flatMap (Events.forGroup x)

def reservation (x : ScanPacket) (gs : List (Gr x)) := (gs.map (fun gr => (1+(items x gr).length)*(scanReserve x.a.n+21))).sum

inductive State (x : ScanPacket)
  | done
  | setup (first : ℕ) (gr : Gr x) (gs : List (Gr x))
  | pair (g : View x) (i rank : ℕ) (hi : i < g.lefts.length) (j : Fin x.right.length) (gs : List (Gr x))

def State.events {x : ScanPacket} : State x → List (Events.Event x.a.n)
  | .done => []
  | .setup _ gr gs => (gr::gs).flatMap (Events.forGroup x)
  | .pair g i k hi j gs => tailEvents x ((g.lefts[i],j)::g.pairsFrom i (k+1)) gs

def State.credit {x : ScanPacket} : State x → ℕ
  | .done => 0
  | .setup _ gr gs => (1+(items x gr).length)*scanReserve x.a.n+reservation x gs
  | .pair g i k _ _ gs => g.potential i (k+1)*GroupView.rowCost x.a.n+reservation x gs

def State.atMem {x : ScanPacket} (d : Catalog x) (b : Candidate x.a.B) (m : Memory) : State x → Prop
  | .done => m 4=0 ∧ End.Input x.w x.areas.incumbent (wordsV b.val) 0 m
  | .setup first gr gs => (gr::gs).Sublist (groupsOf x) ∧ d.stream.drop first=flatten x (gr::gs) ∧ Ready x gr first m
  | .pair g i k hi j gs => Attached d g ∧ g.Heap m ∧ m (x.s+20)=g.stop ∧ g.Ticket i k m ∧
      Addresses g.tables.spill (g.lhs+g.lefts[i].val*g.stride) (g.rhs+j.val*g.stride) m ∧ k+1 ≤ g.maxRank ∧
      gs.Sublist (groupsOf x) ∧ d.stream.drop g.stop=flatten x gs

theorem group_events {x : ScanPacket} (gr : Gr x) (gs : List (Gr x)) (first : ℕ) (g : View x) (h : Represents x g gr) :
    (State.setup first gr gs).events=Events.Event.setup (Terminal.setup x.a.n x.fee (Search.Terminal.threshold x.a.n)
      (Search.Terminal.leftIds gr).length (Search.Terminal.rightIds gr).length) :: tailEvents x (g.pairsFrom 0 0) gs := by
  simp only [State.events,List.flatMap_cons,Events.forGroup,tailEvents,h.enumerates,groupPairs,List.map_map,List.cons_append,List.append_assoc]
  rfl

theorem reservation_head (x : ScanPacket) (g : Gr x) (gs : List (Gr x)) (first : ℕ) :
    21*groupSize x (g::gs)+(State.setup first g gs).credit ≤ reservation x (g::gs) := by
  change 21*(items x g).length+((1+(items x g).length)*scanReserve x.a.n+reservation x gs) ≤ _
  simp only [reservation,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem spent_close (x : ScanPacket) (c : Bool) (gs : List (Events.Event x.a.n)) (b : Candidate x.a.B) (cash clock : ℕ) :
    ((if c then [Events.Event.close] else [])++gs).foldl (Events.advance x.fee) ((⟨b,none⟩,cash),clock) =
      gs.foldl (Events.advance x.fee) ((⟨b,none⟩,cash),clock+(if c then 3 else 0)) := by
  cases c <;> simp [Events.advance]

end LinftySVP.Layered.Main.Impl.Terminal.Execution
