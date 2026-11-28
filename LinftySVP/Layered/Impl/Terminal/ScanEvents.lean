import LinftySVP.Layered.Impl.Terminal.ModelGroups
import LinftySVP.Layered.Impl.Terminal.Groups
import LinftySVP.Layered.Impl.Terminal.Retrieval

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Events
open Algorithm Model Moments Search.Terminal Directory.ModelGroups Termination

inductive Event (n : ℕ)
  | setup (cost : ℕ)
  | report (pair : Vec n × Vec n)
  | close

def advance {n : ℕ} {B : RationalBasis n} (fee : ℕ) (st : RunState B) (e : Event n) : RunState B :=
  let ((v,left),clock) := st
  if v.stop.isSome then st else
    match e with
    | .setup price => if price ≤ left then ((v,left-price),clock+price) else ((⟨v.best,some .work⟩,0),clock+3)
    | .report p => if fee ≤ left then ((⟨applyPair v.best p,none⟩,left-fee),clock+2*fee)
        else ((⟨v.best,some .work⟩,0),clock+(2*fee+3))
    | .close => ((v,left),clock+3)

def forGroup (x : ScanPacket) (g : Gr x) : List (Event x.a.n) :=
  .setup (Terminal.setup x.a.n x.fee (threshold x.a.n) (leftIds g).length (rightIds g).length) ::
  (groupPairs (L x) (R x) x.grid.ell (threshold x.a.n) g).map Event.report ++ [.close]

theorem stopped {n : ℕ} {B : RationalBasis n} (fee : ℕ) (es : List (Event n)) (st : RunState B) (stop : st.1.1.stop.isSome=true) :
    es.foldl (advance fee) st=st := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have dead : advance fee st e=st := by rcases st with ⟨⟨v,l⟩,c⟩; simpa only [advance] using (ite_eq_left stop)
    rw [List.foldl_cons,dead,ih]

theorem reports {n : ℕ} {B : RationalBasis n} (fee : ℕ) (ps : List (Vec n × Vec n)) (left clock : ℕ) (b : Candidate B) :
    ((ps.map Event.report)++[Event.close]).foldl (advance fee) ((⟨b,none⟩,left),clock) =
      let k := admitted fee ps.length left
      ((prefixResult ps k b,left-ps.length*fee),clock+scanCharge fee ps.length k) := by
  induction ps generalizing left clock b with
  | nil => simp [advance,admitted,scanCharge,prefixResult]
  | cons p ps ih =>
    simp only [List.map_cons,List.cons_append,List.foldl_cons,List.length_cons,admitted]
    by_cases ok : fee ≤ left
    · simp only [advance,Option.isSome_none,Bool.false_eq_true,if_false,if_pos ok]
      rw [ih]
      simp only [prefixResult,scanCharge,List.length_cons,List.take_succ_cons,List.foldl_cons,Nat.add_lt_add_iff_right,
        Nat.sub_sub,Nat.succ_mul]
      congr 1 <;> first | ring | omega
    · simp only [advance,Option.isSome_none,Bool.false_eq_true,if_false,if_neg ok]
      rw [stopped (stop := rfl)]
      have all := Nat.le_mul_of_pos_left fee (Nat.succ_pos ps.length)
      change fee ≤ (ps.length+1)*fee at all
      simp [prefixResult,scanCharge,Nat.sub_eq_zero_of_le (by omega : left ≤ (ps.length+1)*fee)]

theorem group (x : ScanPacket) (g : Gr x) (st : RunState x.a.B) :
    (forGroup x g).foldl (advance x.fee) st=runGroup (L x) (R x) x.grid.ell x.fee (threshold x.a.n) st g := by
  rcases st with ⟨⟨⟨b,tag⟩,left⟩,clock⟩
  cases tag with
  | some err => rw [stopped (stop := rfl)]; rfl
  | none =>
    let price := Terminal.setup x.a.n x.fee (threshold x.a.n) (leftIds g).length (rightIds g).length
    let ps := groupPairs (L x) (R x) x.grid.ell (threshold x.a.n) g
    change ((Event.setup price)::(ps.map Event.report++[Event.close])).foldl _ _=visit x.fee price ps _
    by_cases enough : price ≤ left
    · simp only [List.foldl_cons,advance,Option.isSome_none,Bool.false_eq_true,if_false,if_pos enough]
      rw [reports]; simp [visit,enough,Nat.add_assoc]
    · simp only [List.foldl_cons,advance,Option.isSome_none,Bool.false_eq_true,if_false,if_neg enough]
      rw [stopped (stop := rfl)]; simp [visit,enough]

theorem all_groups (x : ScanPacket) (gs : List (Gr x)) (st : RunState x.a.B) :
    (gs.flatMap (forGroup x)).foldl (advance x.fee) st=gs.foldl (runGroup (L x) (R x) x.grid.ell x.fee (threshold x.a.n)) st := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons,List.foldl_append,group,List.foldl_cons,ih]

theorem grouped_events (x : ScanPacket) (work : ℕ) (afford : (1+x.total)*x.fee ≤ work) :
    let startup := (1+x.total)*x.fee
    let st := ((groupsOf x).flatMap (forGroup x)).foldl (advance x.fee) ((⟨x.original,none⟩,work-startup),0)
    groupedRun x.fee work x.grid x.center x.left x.right x.original=(st.1.1,startup+st.2) := by
  intro startup st
  let init : RunState x.a.B := ((⟨x.original,none⟩,work-startup),0)
  have start : (1+x.left.length+x.right.length)*x.fee=startup := by dsimp only [startup,ScanPacket.total]; rw [Nat.add_assoc]
  have h := all_groups x (groupsOf x) init
  unfold groupedRun
  have paid : startup ≤ work := afford
  rw [start,ite_eq_left paid]
  exact congrArg (fun state : RunState x.a.B => (state.1.1,startup+state.2)) h.symm

theorem terminal_with_events (x : ScanPacket) (work : ℕ) (afford : (1+x.total)*x.fee ≤ work) :
    let startup := (1+x.total)*x.fee
    let st := ((groupsOf x).flatMap (forGroup x)).foldl (advance x.fee) ((⟨x.original,none⟩,work-startup),0)
    terminalWith x.fee work x.grid x.center x.left x.right x.original=costed (startup+st.2) st.1.1 := by
  intro startup st
  rw [terminalWith_eq]
  have real := grouped_events x work afford
  change groupedRun x.fee work x.grid x.center x.left x.right x.original=(st.1.1,startup+st.2) at real
  rw [real]

def terminal_events (x : ScanPacket) (afford : (1+x.total)*x.fee ≤ Wcap x.a.n x.a.S) :=
  terminal_with_events x (Wcap x.a.n x.a.S) afford

end LinftySVP.Layered.Main.Impl.Terminal.Events
