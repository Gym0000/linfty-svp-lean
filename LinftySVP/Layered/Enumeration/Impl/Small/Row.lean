import LinftySVP.Layered.Enumeration.Impl.Small.Append
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Small

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf
open scoped Classical

private theorem sep_domain {P Q : HProp} {D E : Finset ℕ}
    (p : ∀ h, P h → HasDomain h D) (q : ∀ h, Q h → HasDomain h E)
    {h : Heap} (hh : (P ∗ Q) h) : HasDomain h (D ∪ E) := by
  obtain ⟨l,r,hl,hr,_,eq⟩ := hh
  intro i
  rw [Finset.mem_union,← p l hl i,← q r hr i,eq]
  cases x : l i <;> cases y : r i <;> simp [x,y]

private theorem disjoint_log {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) (hn : a.n = 1) :
    Disjoint (footprint w) (p.logCells a) := by
  have bounds := logBounds p a hn
  apply Finset.disjoint_left.mpr
  intro i hw hl
  simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,Prices.logCells] at hw hl
  omega

private theorem writes_owned {p : Prices} {a : Input} {w : Window} (hn : a.n = 1) :
    appendWrites (p.logBase a) ⊆ footprint w ∪ p.logCells a := by
  have bounds := logBounds p a hn
  intro i hi
  simp only [appendWrites,Finset.mem_insert,Finset.mem_singleton] at hi
  simp only [footprint,Prices.logCells,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
  omega

private theorem append_preserves_packet {p : Prices} {a : Input} {w : Window} {m u : Memory}
    (hn : a.n = 1) (hi : w.hi ≤ (rootWindow a).hi)
    (pk : PacketData w (wordsB a.B ++ p.handle a) m)
    (frame : SameOutside (appendWrites (p.logBase a)) m u) :
    PacketData w (wordsB a.B ++ p.handle a) u := by
  have bounds := logBounds p a hn
  have above := w.above
  have room := pk.room
  have stable (i : ℕ) (ok : i ≤ 2 ∨ i = 257 ∨ w.ptr ≤ i ∧ i < w.hi) : u i = m i := by
    apply frame
    simp only [appendWrites,Finset.mem_insert,Finset.mem_singleton]
    omega
  exact ⟨(stable 0 (Or.inl (by decide))).trans pk.base,(stable 1 (Or.inl (by decide))).trans pk.brkReg,
    (stable 2 (Or.inl (by decide))).trans pk.top,(stable 257 (Or.inr (Or.inl rfl))).trans pk.brk,room,
    (stable w.ptr (by omega)).trans pk.head,fun i h =>
      (stable (w.ptr+1+i) (by omega)).trans (pk.word i h)⟩

private theorem close_packet {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (pk : PacketData w (wordsB a.B ++ p.handle a) m) :
    ∃ u, Steps (p.window a) (Amplify.returnHandle 6) m u 65 ∧
      SameOutside (footprint w) m u ∧ PacketData w (p.handle a) u := by
  let parent := wordsB a.B ++ p.handle a
  have split : parent.length = (wordsB a.B).length+6 := by simp [parent,Amplify.handle_length]
  have room : w.ptr+parent.length+1 ≤ w.hi := pk.room
  have suffix := Main.Impl.Terminal.Packet.right (xs := wordsB a.B) pk.word
  have off : w.ptr+parent.length+1-6 = (w.ptr+1)+(wordsB a.B).length := by omega
  exact Amplify.returnHandle_path (parent := parent) (rewind := 6) hi pk.base pk.brkReg pk.top pk.head
    (by omega) (by omega) (by omega) (by omega) (off.symm ▸ suffix)

private theorem retains_log {p : Prices} {a : Input} {w : Window} {m u : Memory} {j : Journal a.n}
    (hi : w.hi ≤ (rootWindow a).hi) (hn : a.n = 1) (cap : j.rows.length ≤ p.slots a)
    (stored : Copy.Stored m (p.logBase a) (journalWords a j))
    (frame : SameOutside (footprint w) m u) :
    Copy.Stored u (p.logBase a) (journalWords a j) := by
  intro i h
  have mem : p.logBase a+i ∈ p.logCells a := by
    rw [journal_domain_eq p a j cap]
    exact Finset.mem_union_left _ (Finset.mem_Ico.mpr (by omega : _))
  exact (frame _ (fun inPacket => Finset.disjoint_left.mp (disjoint_log hi hn) inPacket mem)).trans (stored i h)

private theorem log_room (p : Prices) (a : Input) : (oppositeJournal a).rows.length ≤ p.slots a :=
  Nat.le_add_right .. 

private theorem small_path (p : Prices) (a : Input) (w : Window) (hi : w.hi ≤ (rootWindow a).hi)
    (hn : a.n = 1) {F : HProp} {m : Memory}
    (entry : holds ((localPre w a 3 (wordsB a.B ++ p.handle a) ∗ journalRep p a (.seed a)) ∗ F) m) :
    ∃ u, Steps (p.window a) smallCode.exactSmall m u 89 ∧
      holds (resultRep p a w 2 (smallSet a) ∗ F) u := by
  let P := localPre w a 3 (wordsB a.B ++ p.handle a)
  have pkt : holds (packet w (wordsB a.B ++ p.handle a)) m :=
    holds_mono (fun _ (hp : P _) => hp.2) (holds_left (holds_left entry))
  have seed := holds_right (holds_left entry)
  let pk := packetData pkt
  obtain ⟨t,first,ft,jt⟩ := append_path hn hi pk seed
  obtain ⟨u,last,fu,pu⟩ := close_packet hi (append_preserves_packet hn hi pk ft)
  have ju := retains_log hi hn (log_room p a) jt fu
  let D := footprint w ∪ p.logCells a
  have dom : ∀ h, (P ∗ journalRep p a (.seed a)) h → HasDomain h D :=
    fun _ h => sep_domain (fun _ (hp : P _) => packet_domain hp.2) (fun _ => journal_domain) h
  have stable : SameOutside D m u := (ft.mono (writes_owned hn)).trans (fu.mono Finset.subset_union_left)
  obtain ⟨d,old⟩ := seed
  have post : resultRep p a w 2 (smallSet a) (Heap.slice D u) :=
    slice_sep (disjoint_log hi hn) pu.packet
      ⟨oppositeJournal a,le_rfl,opposite_active a,opposite_rep old ju⟩
  exact ⟨u,first.seq last,replaceSlice entry dom stable post⟩

/-- The 24 journal instructions and the 65-instruction descriptor return. -/
def exactSmallNeed : Need := fun _ => ⟨88, 0⟩

private def realization (s : Image) (a : Input) (w : Window)
    (ok : available s.prices s.base.image.reduction a w .small)
    (covered : Covers s.prices exactSmallNeed) :
    Realization smallCode.exactSmall (port s.prices s.base.image.reduction a w .small) (s.prices.window a)
      (fun _ => smallSet a) (fun _ => s.prices.callback.atInput a) where
  ceiling := 89
  paths m hh := by
    have hn : a.n = 1 := by
      have lo := a.valid.1
      have hs : a.n < 2 := ok.2.2
      omega
    obtain ⟨x,h⟩ := hh
    change holds (localPre w a 3 (wordsB a.B ++ s.prices.handle a) ∗ journalRep s.prices a (.seed a)) m at h
    obtain ⟨u,path,_⟩ := small_path s.prices a w ok.1 hn (by simpa using h : holds (_ ∗ emp) m)
    refine ⟨u,89,path,le_rfl,?_⟩
    intro x F hf
    obtain ⟨u',path',post⟩ := small_path s.prices a w ok.1 hn hf
    have e : u = u' := Main.Impl.ReduceBasis.ArrayKernel.uniqueMemory path path'
    subst u'
    exact ⟨post,covered a⟩

private def localRow (s : Image) (covered : Covers s.prices exactSmallNeed) :
    s.LocalRow .exactSmallAll smallCode.exactSmall where
  certificate a w q ok := by
    cases q
    exact (realization s a w ok covered).certificate
  refines a w q ok L _ := by
    cases q
    apply (realization s a w ok covered).contract L (fun _ => rfl)
    intro y m hy
    obtain ⟨d,j,_,active,journal⟩ := holds_right hy
    exact (readCollection_of_journal _ _ j m ⟨d,journal⟩).trans active

def smallExport : SmallExport where
  code := smallCode
  need := exactSmallNeed
  row s installed covered _ := s.install installed (localRow s covered)

end LinftySVP.Layered.Enumeration.Impl.Small
