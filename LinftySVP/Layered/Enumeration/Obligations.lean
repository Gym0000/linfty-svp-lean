import LinftySVP.Layered.Enumeration.Adapters
import LinftySVP.Layered.Impl.Terminal.Groups

/-! Local certificate rows and their acyclic consumers. The witness selects
finite text and numeric prices. All observations and model laws are fixed. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model
open scoped Classical

section TerminalAccounting
open Main.Impl.Terminal Moments

private theorem scanTrace_charge {n} (fee : ℕ) (os : List (ReportOccurrence n)) (left : ℕ) :
    let done := admitted fee os.length left
    (scanTrace fee os left).ops = scanCharge fee os.length done ∧
    (scanTrace fee os left).stop = (if done < os.length then some .work else none) := by
  induction os generalizing left with
  | nil => simp [scanTrace,admitted,scanCharge]
  | cons o os ih =>
    by_cases paid : fee ≤ left
    · obtain ⟨ticks,stop⟩ := ih (left-fee)
      simp only [List.length_cons,admitted,scanTrace,guardWork_def,ite_eq_left paid,
        Nat.add_lt_add_iff_right,ticks,stop,and_true]
      simp only [scanCharge,Nat.add_lt_add_iff_right]
      ring
    · simp [scanTrace,guardWork_def,admitted,scanCharge,paid]

private def sameCharge {n B} (start : ℕ) (t : TerminalTrace n × ℕ) (s : @RunState n B) : Prop :=
  t.1.stop = s.1.1.stop ∧ t.2 = s.1.2 ∧ t.1.ops = start+s.2

private theorem groupTrace_charge {n B start} (L R : OccurrenceList (Vec n)) (ell : ℚ)
    (fee : ℕ) (g : Search.Terminal.Group (Search.Terminal.TaggedID L R))
    (t : TerminalTrace n × ℕ) (s : @RunState n B) (h : sameCharge start t s) :
    sameCharge start (groupTrace L R ell fee t g)
      (runGroup L R ell fee (Search.Terminal.threshold n) s g) := by
  rcases t with ⟨t,left⟩
  rcases s with ⟨⟨b,rest⟩,ops⟩
  obtain ⟨stop,rfl,ticks⟩ := h
  let os := groupOccurrences L R ell g
  have lens : os.length = (groupPairs L R ell (Search.Terminal.threshold n) g).length := by
    simp [os,groupOccurrences,groupPairs]
  have unified : setup n fee (Search.Terminal.threshold n)
      (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length =
      groupSetup n fee (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length := rfl
  change t.stop = b.stop at stop
  change t.ops = start+ops at ticks
  simp only [sameCharge,groupTrace,runGroup,visit,stop,guardWork_def,unified]
  by_cases halted : b.stop.isSome
  · simp [halted,stop,ticks]
  · simp only [ite_eq_right halted]
    by_cases paid : groupSetup n fee (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length ≤ left
    · simp only [ite_eq_left paid,prefixResult]
      obtain ⟨cost,flag⟩ := scanTrace_charge fee os
        (left-groupSetup n fee (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length)
      dsimp only [os] at cost flag lens
      simp only [cost,flag,lens,ticks,Nat.add_assoc,and_self]
    · simp [paid,ticks,Nat.add_assoc]

/-- The enumeration trace and the original terminal have the same charge even on
a stopped visit. Thus the old terminal job bound prices this particular trace. -/
theorem terminalTrace_charge {n} (B : RationalBasis n) (fee work : ℕ) (d : GridData n)
    (z : Vec n) (xs ys : List (Vec n)) (best : Candidate B) :
    (terminalTrace B fee work d z xs ys).ops = (groupedRun fee work d z xs ys best).2 := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let start := (1+xs.length+ys.length)*fee
  have fold (gs : List (Search.Terminal.Group (Search.Terminal.TaggedID L R))) (t s)
      (agree : sameCharge (B := B) start t s) :
      sameCharge start (gs.foldl (groupTrace L R d.ell fee) t)
        (gs.foldl (runGroup L R d.ell fee (Search.Terminal.threshold n)) s) := by
    induction gs generalizing t s with
    | nil => exact agree
    | cons g gs ih => exact ih _ _ (groupTrace_charge L R d.ell fee g t s agree)
  by_cases paid : start ≤ work
  · have init : sameCharge (B := B) start (⟨[],none,start⟩,work-start)
        ((⟨best,none⟩,work-start),0) := ⟨rfl,rfl,(Nat.add_zero _).symm⟩
    dsimp only [start] at paid
    simpa only [terminalTrace,groupedRun,guardWork_def,ite_eq_left paid] using
      (fold (Search.Terminal.labelGroups L R (label B d.gamma z)) _ _ init).2.2
  · dsimp only [start] at paid
    simp only [terminalTrace,groupedRun,guardWork_def,ite_eq_right paid]

private theorem charge_of_counted {α : Type} {law : Comp α} {result : α × ℕ} {K : ℕ}
    (eqn : law = costed result.2 result.1) (bound : law.OpsLe K) : result.2 ≤ K := by
  rw [eqn] at bound
  exact bound (result.1,result.2) (by rw [costed,Comp.dist_pay_pure,PMF.mem_support_pure_iff])

private theorem trace_ops_of_terminal {n : ℕ} {B : RationalBasis n} (fee work : ℕ)
    (d : GridData n) (z : Vec n) (xs ys : List (Vec n)) (b : Candidate B) (K : ℕ)
    (h : (terminalWith fee work d z xs ys b).OpsLe K) :
    (terminalTrace B fee work d z xs ys).ops ≤ K :=
  (terminalTrace_charge B fee work d z xs ys b).le.trans
    (charge_of_counted (law := terminalWith fee work d z xs ys b)
      (result := groupedRun fee work d z xs ys b) (terminalWith_eq fee work d z xs ys b) h)

theorem terminalTrace_ops_of_job {a : Input} {r : Reduction} {K : ℕ} (d : GridData a.n)
    (z : Vec a.n) (xs ys : List (Vec a.n)) (b : Candidate a.B)
    (bound : (Job.terminal d z xs ys b).fits r a K) :
    (terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) d z xs ys).ops ≤ K :=
  trace_ops_of_terminal (overhead a.n a.S) (Wcap a.n a.S) d z xs ys b K bound

end TerminalAccounting

/-- One basic run visits at most `scaleCountBound` scales. Seven phase calls include
both trees. The terminal and its parent each receive packet glue; each processed
occurrence has three callback fees. The last two terms pay the call boundaries
and per-scale control. The outer callback pays setup and finish. -/
def Prices.basicWork (p : Prices) (a : Input) (phase : ℕ) :=
  let cb := p.callback.atInput a
  cb + scaleCountBound a.n a.S * (7*phase + 2*packetGlue a.n a.S +
    (1+Wcap a.n a.S)*(3*cb) + 7*(enterOps+leaveOps) + cb)

/-- Pure bounds for the selected prices and base. The same phase envelope
covers all six job kinds on all reached scales, including both tree calls. -/
structure ResourceBounds (p : Prices) (base : Main.Obligations) : Prop where
  valid : p.Valid
  coord_bits : ∀ (a : Input) (x : Vec a.n), x ∈ lattice a.B → WordBound a (wordsV x) →
    ∀ i, bits (coord a.B x i) ≤ p.coordinate.atInput a
  write_fits : ∀ (a : Input) (j : Journal a.n) (h : Heap), journalRep p a j h →
    Write.Fits (p.window a) (p.vectors a) a.n (ordered a j.active) ∧
      (encodeVectorList (ordered a j.active)).length ≤ p.outputRoom a
  basic_cover : ∃ C k : ℕ, ∀ a : Input,
    let K := exponentialPolyBound C k a.n a.S
    (∀ ell ∈ scaleGrid a.B a.valid.1, ∀ j : Job a, j.reached base.image.reduction a ell →
      j.fits base.image.reduction a K) ∧
    p.basicWork a K ≤ p.basicFee a

theorem ResourceBounds.checkedKeys {p base} (bounds : ResourceBounds p base) (a : Input)
    (x : Vec a.n) (width : WordBound a (wordsV x)) : checkedKeys p a x :=
  fun mem _ => bounds.coord_bits a x mem width

namespace Image
variable (s : Image)

abbrev CodeCert (i : Id) (code : Text) :=
  ∀ a w (q : Request a i), available s.prices s.base.image.reduction a w q →
    Certificate code (port s.prices s.base.image.reduction a w q)

/-- The same fuel witness covers every represented memory before L is chosen. -/
structure LocalRow (i : Id) (code : Text) where
  certificate : s.CodeCert i code
  refines : ∀ a w q ok L, s.limit ≤ L →
    Contract (certificate a w q ok) (s.prices.window a) L

abbrev Row (i : Id) := s.LocalRow i (s.text i)

def install {i : Id} {code : Text} (ht : s.text i = code)
    (row : s.LocalRow i code) : s.Row i := by
  cases ht
  exact row

def Row.component {s : Image} {i : Id} (row : s.Row i) (a : Input) (w : Window)
    (q : Request a i) (ok : available s.prices s.base.image.reduction a w q) (L : ℕ) (hl : s.limit ≤ L) :
    Component (s.text i) (port s.prices s.base.image.reduction a w q) (s.prices.window a) L :=
  ⟨row.certificate a w q ok, row.refines a w q ok L hl⟩

private theorem coordinateTagged (p : Prices) (r : Reduction) (a : Input)
    (c : Window) (z : Vec a.n) (x : Unit) (y : List ℤ)
    (hy : y ∈ (costed (p.callback.atInput a) (coordinateReply a z)).value.support) :
    TaggedReturn c (port p r a c (.coordinates z)) x y := by
  refine ⟨hy,?_⟩
  rw [costed_value,PMF.mem_support_pure_iff] at hy
  subst y
  by_cases ok : z ∈ lattice a.B ∧ z ≠ 0
  · exact ⟨0,List.ofFn (coord a.B z),Or.inl rfl,fun _ h => by simpa [coordinateReply,ok] using h.2⟩
  · exact ⟨-1,[],Or.inr ⟨.prime,rfl⟩,fun _ h => by simpa [coordinateReply,ok] using h.2⟩

private theorem tagged {p r a c} {site : Site} (test : site.flagSite.testsTag = true)
    (req : Request a site.child) (x : (port p r a c req).In) (y : (port p r a c req).Out)
    (hy : y ∈ ((port p r a c req).model x).value.support) :
    TaggedReturn c (port p r a c req) x y := by
  cases site <;> simp only [Site.flagSite, Main.Site.testsTag, Bool.false_eq_true] at test
  cases req with
  | coordinates z => exact coordinateTagged p r a c z x y hy

theorem assemble (site : Site) (row : s.Row site.child) (interior : site ≠ .write) : s.CallAt site := by
  intro a w c req mode ok cap hi oldHi oldWidth parent saved gap L hl q x
  let F := callFrame w c parent saved
  have bounds := windowBounds s.prices a
  let en := liftWindow (s.prices.window a)
    (Main.Impl.Adapters.enterComponent site.flagSite w c (q.pre x ∗ F) (cap.trans_le hi) L)
    (oldHi.trans bounds.1) (oldWidth.trans bounds.2)
  obtain ⟨ex⟩ := s.returnAdapter site interior a w c req mode ok cap hi oldHi oldWidth parent saved gap L hl x
  let child := (row.component a c req ok L hl).framedInput x F
  cases ht : site.flagSite.testsTag <;> simp only [leavePort, ht] at ex
  · exact ⟨en.thenCall (child.thenCall ex)⟩
  · let safe := child.ensure (TaggedReturn c q x) (fun _ y hy => tagged ht req x y hy)
    exact ⟨en.thenCall (safe.thenCall ex)⟩

/-- Lift the published fixed-list writer to a single list-input row. The bound
is uniform in the represented list and the actual per-list charge is retained. -/
private def writerPaths (p : Prices) (a : Input) (r : Reduction) (w : Window) :
    Main.Impl.Kit.Realization Write.text (port p r a w .write) (p.window a) (fun vs => some vs)
      (fun vs => 25*min (encodeVectorList vs).length (p.outputRoom a)+88) where
  ceiling := 25*p.outputRoom a+88
  paths m entry := by
    obtain ⟨vs,d,h⟩ := entry
    change writerReady p a vs (Heap.slice d m) at h
    obtain ⟨fit,room,unique,ready⟩ := h
    let old := Write.realization fit
    obtain ⟨u,k,tr,hk,post⟩ := old.paths m ⟨(),d,ready⟩
    change k ≤ 25*(encodeVectorList vs).length+88 at hk
    refine ⟨u,k,tr,by omega,?_⟩
    intro xs F hs
    change holds (writerReady p a xs ∗ F) m at hs
    have same : xs = vs :=
      (readsAs_holds (fun _ (h : writerReady p a xs _) => h.2.2.1) (holds_left hs)).symm.trans
        (readsAs_holds (h := writerReady p a vs) (fun _ h => h.2.2.1) ⟨d,fit,room,unique,ready⟩)
    subst xs
    have input := holds_mono (sep_mono (fun _ (h : writerReady p a vs _) => h.2.2.2)
      (fun _ h => h : F ⊢ₕ F)) hs
    exact ⟨(post () F input).1, by simpa only [Nat.min_eq_left room] using hk⟩

def writerRow : s.Row .writeAll where
  certificate a w q _ := by
    cases q
    exact (writerPaths s.prices a s.base.image.reduction w).certificate
  refines a w q ok L _ := by
    cases q
    apply (writerPaths s.prices a s.base.image.reduction w).contract L (fun _ => rfl)
    intro y m h
    cases y with
    | none => exact h.choose_spec.elim
    | some vs => exact Write.port_decode (p := s.prices.vectors a) (vs := vs) _ m h

/-- The radix owner prices the records in the final epoch on the same
certificate later composed with the writer. The uniform port is derived. -/
structure RadixRow where
  certificate : s.CodeCert .radixDedup (s.text .radixDedup)
  active : ∀ a w (ok : available s.prices s.base.image.reduction a w .dedup) L,
    s.limit ≤ L → ∀ j : Journal a.n,
    Refines (certificate a w .dedup ok).exec
      (fun _ : Unit => (packet w (s.prices.handle a) ∗ journalRep s.prices a j) ∗ auxiliary s.prices a)
      (writerReady s.prices a) (readVectors s.prices a)
      (fun _ => costed ((j.rows.length-j.first+1)*s.prices.callback.atInput a) (ordered a j.active))
      ((s.prices.window a).unit L) L ((s.prices.window a).env L)

private theorem unpackJournal {p a w S F mem} (hs : holds ((resultRep p a w (p.slots a) S ∗ auxiliary p a) ∗ F) mem) :
    ∃ j : Journal a.n, j.active = S ∧ j.rows.length ≤ p.slots a ∧
      holds (((packet w (p.handle a) ∗ journalRep p a j) ∗ auxiliary p a) ∗ F) mem := by
  obtain ⟨d,own,fr,⟨core,aux,⟨pk,lg,hpk,⟨j,cap,hset,hj⟩,dis,he⟩,haux,da,ea⟩,hf,df,ef⟩ := hs
  exact ⟨j,hset,cap,d,own,fr,⟨core,aux,⟨pk,lg,hpk,hj,dis,he⟩,haux,da,ea⟩,hf,df,ef⟩

private theorem radixWiden {s : Image} (row : s.RadixRow) {a w ok L} (hl : s.limit ≤ L)
    (j : Journal a.n) (cap : j.rows.length ≤ s.prices.slots a) :
    Refines (row.certificate a w .dedup ok).exec
      (fun _ : Unit => (packet w (s.prices.handle a) ∗ journalRep s.prices a j) ∗ auxiliary s.prices a)
      (writerReady s.prices a) (readVectors s.prices a)
      (fun _ => costed ((s.prices.slots a+1)*s.prices.callback.atInput a) (ordered a j.active))
      ((s.prices.window a).unit L) L ((s.prices.window a).env L) := by
  apply (row.active a w ok L hl j).model_mono
  · intro _
    simp only [costed_value]
  · intro _ y k hk
    simp only [costed,Comp.dist_pay_pure,PMF.mem_support_pure_iff,Prod.mk.injEq] at hk ⊢
    refine ⟨(s.prices.slots a+1)*s.prices.callback.atInput a,⟨hk.1,rfl⟩,hk.2.le.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Nat.sub_le _ _).trans cap) 1)

def RadixRow.row {s : Image} (radix : s.RadixRow) : s.Row .radixDedup where
  certificate := radix.certificate
  refines a w q ok L hl := by
    cases q
    refine ⟨fun S _ hs => ⟨S,hs⟩,fun _ _ hh => readsAs_holds (fun _ (h : writerReady s.prices a _ _) => h.2.2.1) hh,
      ?_,?_,?_,?_⟩
    · intro S st F hs
      obtain ⟨j,rfl,cap,input⟩ := unpackJournal hs
      exact (radixWiden radix hl j cap).represents () st F input
    · intro S st F hs
      obtain ⟨j,rfl,cap,input⟩ := unpackJournal hs
      exact (radixWiden radix hl j cap).distribution () st F input
    · intro S st F hs
      obtain ⟨j,rfl,cap,input⟩ := unpackJournal hs
      exact (radixWiden radix hl j cap).time () st F input
    · intro S prog st F hs
      obtain ⟨j,rfl,cap,input⟩ := unpackJournal hs
      exact (radixWiden radix hl j cap).prefix () prog st F input

end Image

/-- Physical constructors receive the common resource proof and the calls available
at their sites. The fixed writer already supplies the default last row. -/
structure Obligations where
  image : Image
  resources : ResourceBounds image.prices image.base
  checkCoordinates : ResourceBounds image.prices image.base → image.Row .checkCoordinates
  candidateSet : ResourceBounds image.prices image.base →
    image.CallAt .coordinates → image.Row .candidateSet
  terminalCollect : ResourceBounds image.prices image.base →
    image.base.image.CallAt image.base.image.reduction image.base.image.smallSolver .reportBudget →
    image.CallAt .reportUpdate → image.Row .terminalCollect
  basicCollect : ResourceBounds image.prices image.base → (∀ k : SearchSite, k ≠ .reportBudget →
    image.base.image.CallAt image.base.image.reduction image.base.image.smallSolver k.original) →
    image.CallAt .terminal → image.Row .basicCollect
  amplifyCollect : ResourceBounds image.prices image.base →
    image.CallAt .round → image.CallAt .roundUpdate → image.Row .amplifyCollect
  exactSmallAll : ResourceBounds image.prices image.base → image.Row .exactSmallAll
  dispatchAll : ResourceBounds image.prices image.base →
    image.CallAt .seed → image.CallAt .smallSolver → image.CallAt .largeSolver → image.Row .dispatchAll
  radixDedup : ResourceBounds image.prices image.base → image.RadixRow
  writeAll : ResourceBounds image.prices image.base → image.Row .writeAll := fun _ => image.writerRow

def program (O : Obligations) : Program := O.image.program

namespace Obligations
variable (O : Obligations)

def dispatchRow : O.image.Row .dispatchAll :=
  let s := O.image
  let call {site} (h : site ≠ .write) (row : s.Row site.child) := s.assemble site row h
  let cand := O.candidateSet O.resources (call (site := .coordinates) (by decide) (O.checkCoordinates O.resources))
  let term := O.terminalCollect O.resources (s.originalCall .reportBudget) (call (site := .reportUpdate) (by decide) cand)
  let basic := O.basicCollect O.resources (fun k _ => s.originalCall k) (call (site := .terminal) (by decide) term)
  let amp := O.amplifyCollect O.resources (call (site := .round) (by decide) basic) (call (site := .roundUpdate) (by decide) cand)
  O.dispatchAll O.resources (call (site := .seed) (by decide) cand) (call (site := .smallSolver) (by decide) (O.exactSmallAll O.resources))
    (call (site := .largeSolver) (by decide) amp)

end Obligations
end LinftySVP.Layered.Enumeration
