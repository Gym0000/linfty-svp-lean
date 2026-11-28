import LinftySVP.Layered.Enumeration.Impl.Radix.Geometry

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input rootWindow cap packet WordBound)
open Main.Impl.Kit Main.Model
open Main.Impl.Terminal (vector_length)
open Main.Impl.Terminal.Packet (Stored)
open scoped Classical

def entry (p : Prices) (a : Input) (j : Journal a.n) : HProp :=
  (packet (rootWindow a) (p.handle a) ∗ journalRep p a j) ∗ auxiliary p a

structure Descriptor (p : Prices) (a : Input) (m : Memory) : Prop where
  dimension : m 259 = a.n
  height : m 261 = p.coordinate.atInput a
  log : m 262 = p.logBase a
  slots : m 263 = p.slots a
  vectors : m 264 = p.vectors a

theorem Descriptor.ofPacket {p : Prices} {a : Input} {m : Memory}
    (h : holds (packet (rootWindow a) (p.handle a)) m) : Descriptor p a m :=
  have d := packetData h
  ⟨d.word 0 (by simp [Prices.handle]), d.word 2 (by simp [Prices.handle]),
    d.word 3 (by simp [Prices.handle]), d.word 4 (by simp [Prices.handle]),
    d.word 5 (by simp [Prices.handle])⟩

theorem Descriptor.keep {p : Prices} {a : Input} {m u : Memory}
    (h : Descriptor p a m) (f : ∀ i, 259 ≤ i → i ≤ 264 → u i = m i) :
    Descriptor p a u :=
  ⟨(f 259 (by decide) (by decide)).trans h.dimension,
    (f 261 (by decide) (by decide)).trans h.height,
    (f 262 (by decide) (by decide)).trans h.log,
    (f 263 (by decide) (by decide)).trans h.slots,
    (f 264 (by decide) (by decide)).trans h.vectors⟩

def journalHeader {a : Input} (j : Journal a.n) : List ℤ :=
  [(j.first : ℤ), (j.rows.length : ℤ)] ++ wordsQ j.rho

@[simp] theorem journalHeader_length {a : Input} (j : Journal a.n) :
    (journalHeader j).length = 4 := rfl

@[simp] theorem recordWords_length (a : Input) (v : Vec a.n) :
    (recordWords a v).length = 3*a.n := by simp [recordWords, vector_length]; omega

theorem stored_chunk {α : Type} {m : Memory} {k : ℕ} (f : α → List ℤ)
    (len : ∀ x, (f x).length = k) (xs : List α) (b i : ℕ) (hi : i < xs.length)
    (stored : Stored m b (xs.flatMap f)) : Stored m (b+i*k) (f xs[i]) := by
  induction xs generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simpa using Main.Impl.Terminal.Packet.left (xs := f x) stored
    | succ i =>
      have rest := Main.Impl.Terminal.Packet.right (xs := f x) stored
      rw [len] at rest
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (b+k) i (by simpa using hi) rest

structure LogData (p : Prices) (a : Input) (j : Journal a.n) (m : Memory) : Prop where
  room : j.rows.length ≤ p.slots a
  first_lt : j.first < j.rows.length
  good : ∀ v ∈ j.rows, v ∈ lattice a.B ∧ v ≠ 0 ∧ WordBound a (wordsV v) ∧
    ∀ i, bits (coord a.B v i) ≤ p.coordinate.atInput a
  first : m (p.logBase a) = j.first
  used : m (p.logBase a+1) = j.rows.length
  rows : ∀ i (hi : i < j.rows.length), Stored m (rowBase p a i) (recordWords a j.rows[i])

theorem LogData.ofRep {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (h : holds (journalRep p a j) m) : LogData p a j m := by
  obtain ⟨d,room,live,good,_,words⟩ := h
  have arr : holds (IsArray (p.logBase a) (journalHeader j ++ j.rows.flatMap (recordWords a))) m :=
    holds_left (⟨d,words⟩ : holds (IsArray _ _ ∗ _) m)
  have st : Stored m (p.logBase a) (journalHeader j ++ j.rows.flatMap (recordWords a)) :=
    fun i hi => holds_read arr (fun _ hz => array_value hz hi)
  exact ⟨room,live,good, by simpa [journalHeader] using st 0 (by simp),
    by simpa [journalHeader] using st 1 (by simp only [List.length_append, journalHeader_length]; omega),
    fun i hi => by
      simpa only [journalHeader_length,rowBase,rowsBase] using
        stored_chunk (recordWords a) (recordWords_length a) j.rows _ i hi (Main.Impl.Terminal.Packet.right (xs := journalHeader j) st)⟩

theorem LogData.keep {p : Prices} {a : Input} {j : Journal a.n} {m u : Memory}
    (h : LogData p a j m)
    (f : ∀ i, p.logBase a ≤ i → i < p.indexA a → u i = m i) : LogData p a j u := by
  have base := log_index p a
  refine ⟨h.room,h.first_lt,h.good,(f _ le_rfl (by unfold rowsBase at base; omega)).trans h.first,
    (f _ (by omega) (by unfold rowsBase at base; omega)).trans h.used, fun i hi k hk => ?_⟩
  have above : p.logBase a ≤ rowBase p a i := by unfold rowBase rowsBase; omega
  have bound := row_before_index (p := p) (a := a) (hi.trans_le h.room)
  have hk' : k < 3*a.n := recordWords_length a j.rows[i] ▸ hk
  unfold keyBase at bound
  exact (f _ (by omega) (by omega)).trans (h.rows i hi k hk)

theorem LogData.coords {p : Prices} {a : Input} {j : Journal a.n} {m : Memory} (h : LogData p a j m)
    (i : ℕ) (hi : i < j.rows.length) :
    Stored m (keyBase p a i) (List.ofFn (coord a.B j.rows[i])) := by
  simpa only [keyBase,vector_length] using Main.Impl.Terminal.Packet.right (xs := wordsV j.rows[i]) (h.rows i hi)

theorem LogData.vector {p : Prices} {a : Input} {j : Journal a.n} {m : Memory} (h : LogData p a j m)
    (i : ℕ) (hi : i < j.rows.length) : Stored m (rowBase p a i) (wordsV j.rows[i]) :=
  Main.Impl.Terminal.Packet.left (ys := List.ofFn (coord a.B j.rows[i])) (h.rows i hi)

theorem LogData.live_bounds {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (h : LogData p a j m) : 0 < liveCount j ∧ liveCount j ≤ p.slots a :=
  ⟨Nat.sub_pos_of_lt h.first_lt,(Nat.sub_le ..).trans h.room⟩

theorem entry_data {p : Prices} {a : Input} {j : Journal a.n} {m : Memory} (h : holds (entry p a j) m) :
    Descriptor p a m ∧ LogData p a j m :=
  ⟨Descriptor.ofPacket (holds_left (holds_left h)),LogData.ofRep (holds_right (holds_left h))⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
