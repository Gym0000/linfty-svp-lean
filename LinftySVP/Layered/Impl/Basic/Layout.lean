import LinftySVP.Layered.Impl.Basic.Stage

/-! Memory layout of a basic run and the contract of its caller-owned code.
The spill page starts with five header words, then the incumbent and a log of
the values returned so far in the current trial. `Paths` states what the
three loop parts and the fourteen marshalling fragments do on raw memory. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

/-- The scale grid of the input, in the order of the model. -/
abbrev grid (a : Input) : List ℚ := scaleGrid a.B a.valid.1

/-- The scale processed while `rem` scales remain. -/
def scaleOf (a : Input) (rem : ℕ) : ℚ := (grid a).getD ((grid a).length-rem) 0

/-- Address of that scale's two words inside the caller's seeded packet. -/
def scalePtr (a : Input) (w : Window) (rem : ℕ) : ℕ :=
  w.ptr+2*a.n*a.n+7+2*((grid a).length-rem)

def gridLen (n : ℕ) : ℕ := 6+n+2*n*n

/-- Largest log of one trial: grid, root offset and two capped lists. -/
def logCap (a : Input) : ℕ := 8+3*a.n+2*(a.n*a.n)+4*(a.n*Lcap a.n)

/-- Live words of the spill page: child pointer, remaining scales, scale
pointer, log length, a zero, the incumbent and the log. -/
def savedWords (a : Input) (w c : Window) (rem : ℕ) (bw log : List ℤ) : List ℤ :=
  [(c.ptr : ℤ),(rem : ℤ),(scalePtr a w rem : ℤ),(log.length : ℤ),0] ++ bw ++ log

/-- Raw memory between two fragments of the loop. -/
structure Home (a : Input) (w c : Window) (rem : ℕ) (bw log : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  parent : Stored m w.ptr (((seeded a).length : ℤ) :: seeded a)
  saved : Stored m (w.ptr+(seeded a).length+1) (savedWords a w c rem bw log)

/-- Words staged at each site from the scale, the log and the incumbent. -/
def sitePayload (a : Input) (site : Site) (ell log bw : List ℤ) : List ℤ :=
  match site with
  | .prime => wordsB a.B ++ ell
  | .gamma => wordsB a.B ++ log
  | .preprocess => wordsB a.B ++ ell ++ log
  | .root => [0] ++ wordsB a.B ++ log ++ ell
  | .firstTree | .secondTree =>
      wordsB a.B ++ log.take (gridLen a.n) ++ [(treeDepth a.n : ℤ)] ++
        (log.drop (gridLen a.n)).take (2*a.n)
  | .terminal => wordsB a.B ++ log ++ bw
  | _ => []

/-- The log after the return `y` has been read back. -/
def siteLog (site : Site) (log y : List ℤ) : List ℤ :=
  match site with
  | .firstTree | .secondTree => log ++ y.drop 1
  | .terminal => log
  | _ => y.drop 1

/-- The incumbent words after the return `y` has been read back. -/
def siteBest (site : Site) (bw y : List ℤ) : List ℤ :=
  match site with
  | .terminal => y.drop 1
  | _ => bw

def LogShape (a : Input) (site : Site) (log : List ℤ) : Prop :=
  match site with
  | .gamma => log.length = 1
  | .firstTree | .secondTree => gridLen a.n+2*a.n ≤ log.length
  | _ => True

/-- Raw memory after a return has been read back. The child packet is still
in place, and register 3 holds the tag plus one. -/
structure Landed (a : Input) (w c : Window) (site : Site) (rem : ℕ) (bw log y : List ℤ)
    (u : Memory) : Prop where
  home : Home a w c rem (siteBest site bw y) (siteLog site log y) u
  packet : PacketData c y (u.update 0 c.ptr)
  flag : u 3 = y.headI+1

theorem Landed.unique {a : Input} {w c : Window} {site : Site} {rem : ℕ} {bw log y y' : List ℤ}
    {u : Memory} (h : Landed a w c site rem bw log y u) (h' : Landed a w c site rem bw log y' u) :
    y = y' := packet_words_unique h.packet h'.packet

/-- Operation charges of the caller-owned fragments. -/
structure Charges where
  start : ℕ
  next : ℕ
  finish : ℕ
  prep : Site → ℕ
  recv : Site → ℕ

def Charges.costs (k : Charges) : Costs where
  prime := k.prep .prime+k.recv .prime+13
  gamma := k.prep .gamma+k.recv .gamma+13
  prep := k.prep .preprocess+k.recv .preprocess+13
  root := k.prep .root+k.recv .root+13
  first := k.prep .firstTree+k.recv .firstTree+13
  second := k.prep .secondTree+k.recv .secondTree+13
  term := k.prep .terminal+k.recv .terminal+13

/-- Deterministic paths of the three loop parts and of the marshalling code
at the seven sites, on raw memory of the caller window. -/
structure Paths (s : Image) (a : Input) (w c : Window) (k : Charges) : Prop where
  start : ∀ m, PacketData w (seeded a) m → ∃ u j, Steps w (s.part .scalesStart) m u j ∧
    j ≤ k.start ∧ SameOutside (footprint w) m u ∧
    Home a w c (grid a).length (wordsV (initial a.B a.valid).val) [] u ∧
    u 4 = ((grid a).length : ℤ)
  prepare : ∀ (site : Site) (rem : ℕ) (bw log : List ℤ) (m : Memory), site.parent = .basic →
    0 < rem → rem ≤ (grid a).length → bw.length = 2*a.n → LogShape a site log →
    log.length ≤ logCap a →
    (∀ z ∈ sitePayload a site (wordsQ (scaleOf a rem)) log bw, bits z ≤ (w.env 0).width) →
    c.ptr+(sitePayload a site (wordsQ (scaleOf a rem)) log bw).length+1 ≤ w.hi →
    (savedWords a w c rem bw log).length+1 ≤ page a.n a.S →
    Home a w c rem bw log m →
    ∃ u j, Steps w (s.prepare site) m u j ∧ j ≤ k.prep site ∧ SameOutside (footprint w) m u ∧
      Staged w c (seeded a) (savedWords a w c rem bw log)
        (sitePayload a site (wordsQ (scaleOf a rem)) log bw) u
  receive : ∀ (site : Site) (rem : ℕ) (bw log y : List ℤ) (u : Memory), site.parent = .basic →
    rem ≤ (grid a).length → bw.length = 2*a.n → y ≠ [] →
    (∀ z ∈ y, bits z ≤ (w.env 0).width) → (site = .terminal → y.length = 1+2*a.n) →
    log.length ≤ logCap a → (siteLog site log y).length ≤ logCap a →
    (savedWords a w c rem bw log).length+1 ≤ page a.n a.S →
    (savedWords a w c rem (siteBest site bw y) (siteLog site log y)).length+1 ≤ page a.n a.S →
    Resumed w c site (seeded a) (savedWords a w c rem bw log) y u →
    ∃ u' j, Steps w (s.receive site) u u' j ∧ j ≤ k.recv site ∧ SameOutside (footprint w) u u' ∧
      Landed a w c site rem bw log y u'
  next : ∀ (rem : ℕ) (bw log : List ℤ) (m : Memory), 0 < rem → rem ≤ (grid a).length →
    bw.length = 2*a.n → (savedWords a w c rem bw log).length+1 ≤ page a.n a.S →
    Home a w c rem bw log m →
    ∃ u j, Steps w (s.part .scaleNext) m u j ∧ j ≤ k.next ∧ SameOutside (footprint w) m u ∧
      Home a w c (rem-1) bw [] u ∧ u 4 = ((rem-1 : ℕ) : ℤ)
  finish : ∀ (bw log : List ℤ) (m : Memory), bw.length = 2*a.n →
    (∀ z ∈ bw, bits z ≤ (w.env 0).width) →
    (savedWords a w c 0 bw log).length+1 ≤ page a.n a.S → Home a w c 0 bw log m →
    ∃ u j, Steps w (s.part .scalesEnd) m u j ∧ j ≤ k.finish ∧ SameOutside (footprint w) m u ∧
      PacketData w bw u

/-- One wrapped call at a basic site, between two home memories. -/
theorem site_usim {s : Image} {a : Input} {w c : Window} {k : Charges} (P : Paths s a w c k)
    (g : Geometry w c (seeded a) (page a.n a.S)) {site : Site} (mine : site.parent = .basic)
    {L lv rem : ℕ} {bw log ys : List ℤ} {N : Comp (List ℤ)} {dec : Memory → List ℤ}
    (hys : sitePayload a site (wordsQ (scaleOf a rem)) log bw = ys)
    (comp : Component (s.call site (s.text site.child)) ⟨Unit,List ℤ,
        fun _ => staged w c (localPre c a lv ys ∗
          Parked w c (seeded a) (savedWords a w c rem bw log)),
        fun y => resumed site w c (packet c y ∗ Parked w c (seeded a) (savedWords a w c rem bw log)),
        dec,fun _ => (costed enterOps ()).bind fun _ => N.bind fun y => costed leaveOps y⟩ w L)
    (sz : sized c a lv ys)
    (pos : 0 < rem) (le : rem ≤ (grid a).length) (bwLen : bw.length = 2*a.n)
    (shape : LogShape a site log) (wide : payloadBits a ≤ (w.env 0).width)
    (words : ∀ z ∈ ys, bits z ≤ payloadBits a)
    (fits : (savedWords a w c rem bw log).length+1 ≤ page a.n a.S) (cap : log.length ≤ logCap a)
    (ret : ∀ y ∈ N.value.support, y ≠ [] ∧ (∀ z ∈ y, bits z ≤ payloadBits a) ∧
      (site = .terminal → y.length = 1+2*a.n) ∧
      (savedWords a w c rem (siteBest site bw y) (siteLog site log y)).length+1 ≤ page a.n a.S ∧
      (siteLog site log y).length ≤ logCap a)
    (F : HProp) :
    USim w L (lowered (s.invoke site (s.text site.child)))
      (fun m => Owns w F m ∧ Home a w c rem bw log m)
      (Comp.pay (k.prep site+k.recv site+13) N)
      (fun y u => Owns w F u ∧ Landed a w c site rem bw log y u) := by
  subst hys
  have room : c.ptr+(sitePayload a site (wordsQ (scaleOf a rem)) log bw).length+1 ≤ w.hi := by
    have h := sz.1
    rw [g.top] at h
    omega
  refine invoke_usim g comp (fun h hp => ⟨sz,hp⟩) fits (fun y hy => (ret y hy).1) ?_ ?_ F
  · intro mem hm
    exact P.prepare site rem bw log mem mine pos le bwLen shape cap
      (fun z hz => (words z hz).trans wide) room fits hm
  · intro y hy u hu
    obtain ⟨ne,yw,term,fit',cap'⟩ := ret y hy
    exact P.receive site rem bw log y u mine le bwLen ne (fun z hz => (yw z hz).trans wide) term
      cap cap' fits fit' hu

end LinftySVP.Layered.Main.Impl.Basic
