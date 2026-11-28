import LinftySVP.Layered.Enumeration.Impl.Small.Code

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Small

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf
open scoped Classical

abbrev seedVector (a : Input) : Vec a.n := (initial a.B a.valid).val

def oppositeJournal (a : Input) : Journal a.n :=
  ⟨[seedVector a, -seedVector a], 0, (Journal.seed a).rho⟩

def journalWords (a : Input) (j : Journal a.n) : List ℤ :=
  [(j.first : ℤ), (j.rows.length : ℤ)] ++ wordsQ j.rho ++ j.rows.flatMap (recordWords a)

theorem bits_neg_word (z : ℤ) : bits (-z) = bits z := by
  simp [bits,FasterSVP.RAM.bits]

theorem coord_neg (a : Input) {v : Vec a.n} (hv : v ∈ lattice a.B) :
    coord a.B (-v) = -coord a.B v := by
  obtain ⟨z,rfl⟩ := (mem_lattice_iff a.B v).mp hv
  rw [← map_neg (latticeMap a.B),coord_latticeMap_pub a.valid.2,coord_latticeMap_pub a.valid.2]

private theorem list_one {α : Type} {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩] := by
  subst n
  simp [List.ofFn_succ]

abbrev firstIndex (a : Input) : Fin a.n := ⟨0, a.valid.1⟩

theorem record_one (a : Input) (hn : a.n = 1) (v : Vec a.n) :
    recordWords a v =
      [(v (firstIndex a)).num, (v (firstIndex a)).den, coord a.B v (firstIndex a)] := by
  simp only [recordWords,wordsV,list_one hn,List.flatten_cons,List.flatten_nil,wordsQ,
    List.nil_append,List.append_nil,firstIndex,List.cons_append]

theorem record_opposite (a : Input) (hn : a.n = 1) {v : Vec a.n} (hv : v ∈ lattice a.B) :
    recordWords a (-v) =
      [-(v (firstIndex a)).num, (v (firstIndex a)).den, -coord a.B v (firstIndex a)] := by
  rw [record_one a hn,coord_neg a hv]
  simp only [Pi.neg_apply,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den]

theorem neg_width (a : Input) {v : Vec a.n} (hw : WordBound a (wordsV v)) :
    WordBound a (wordsV (-v)) := by
  intro z hz
  have unpack {x : Vec a.n} {t : ℤ} :
      t ∈ wordsV x ↔ ∃ i, t ∈ wordsQ (x i) := by
    simp [wordsV,List.mem_flatten,List.mem_ofFn]
  obtain ⟨i,hi⟩ := unpack.mp hz
  simp only [wordsQ,Pi.neg_apply,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,List.mem_cons,
    List.mem_nil_iff,or_false] at hi
  rcases hi with rfl | rfl
  · rw [bits_neg_word]
    exact hw _ (unpack.mpr ⟨i, by simp [wordsQ]⟩)
  · exact hw _ (unpack.mpr ⟨i, by simp [wordsQ]⟩)

private theorem norm_neg (a : Input) (v : Vec a.n) :
    Implementation.rationalInfNorm (-v) = Implementation.rationalInfNorm v := by
  apply Rat.cast_injective (α := ℝ)
  rw [Implementation.rationalInfNorm_cast,Implementation.rationalInfNorm_cast]
  simp [infNorm]

theorem opposite_active (a : Input) : (oppositeJournal a).active = smallSet a := by
  simp [oppositeJournal,Journal.active,smallSet]

theorem journalWords_length (a : Input) (j : Journal a.n) :
    (journalWords a j).length = 4 + 3*a.n*j.rows.length := by
  have stride (v : Vec a.n) : (recordWords a v).length = 3*a.n := by
    simp [recordWords,Main.Impl.Terminal.vector_length]; omega
  have rows (xs : List (Vec a.n)) :
      (xs.flatMap (recordWords a)).length = 3*a.n*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [stride,ih,Nat.mul_add,Nat.add_comm]
  simp [journalWords,wordsQ,rows]; omega

theorem journal_domain_eq (p : Prices) (a : Input) (j : Journal a.n)
    (bound : j.rows.length ≤ p.slots a) :
    let log := p.logBase a
    let len := (journalWords a j).length
    let rest := (p.slots a-j.rows.length)*(3*a.n)
    p.logCells a = cellRange log len ∪ cellRange (log+len) rest := by
  have total : (journalWords a j).length + (p.slots a-j.rows.length)*(3*a.n) =
      4 + p.slots a*(3*a.n) := by
    rw [journalWords_length,Nat.add_assoc,Nat.mul_comm (3*a.n) j.rows.length,
      ← Nat.add_mul,Nat.add_sub_of_le bound]
  dsimp only
  ext i
  simp only [Prices.logCells,Prices.indexA,cellRange,Finset.mem_Ico,Finset.mem_union]
  omega

private theorem domain_parts {d e : Finset ℕ} {x y : ℕ → ℤ} {h : Heap}
    (eq : h = fun i => (Heap.slice d x i).or (Heap.slice e y i)) :
    HasDomain h (d ∪ e) := by
  intro i
  rw [eq]
  by_cases hd : i ∈ d <;> by_cases he : i ∈ e <;> simp [Heap.slice,hd,he]

theorem journal_domain {p : Prices} {a : Input} {j : Journal a.n} {h : Heap}
    (rep : journalRep p a j h) : HasDomain h (p.logCells a) := by
  obtain ⟨l,r,hl,⟨v,hr⟩,_,join⟩ := rep.2.2.2.2
  change IsArray (p.logBase a) (journalWords a j) l at hl
  unfold IsArray at hl
  have off : p.logBase a+4+3*a.n*j.rows.length = p.logBase a+(journalWords a j).length := by
    rw [journalWords_length]; omega
  rw [off] at hr
  rw [journal_domain_eq p a j rep.1]
  exact domain_parts (by rw [join,hl,hr])

theorem journal_stored {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (rep : holds (journalRep p a j) m) : Copy.Stored m (p.logBase a) (journalWords a j) := by
  obtain ⟨d,_,_,_,_,parts⟩ := rep
  have arr : holds (IsArray (p.logBase a) (journalWords a j)) m :=
    holds_left (⟨d,parts⟩ : holds (IsArray (p.logBase a) (journalWords a j) ∗ _) m)
  intro i hi
  exact holds_read arr (fun _ h => array_value h hi)

private theorem array_junk_of_stored {m : Memory} {b : ℕ} {xs : List ℤ} (k : ℕ)
    (stored : Copy.Stored m b xs) :
    (IsArray b xs ∗ Junk (b+xs.length) k)
      (Heap.slice (cellRange b xs.length ∪ cellRange (b+xs.length) k) m) := by
  apply slice_sep
  · apply Finset.disjoint_left.mpr
    simp only [cellRange,Finset.mem_Ico]
    omega
  · apply Heap.slice_congr
    intro i hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
    have eq := stored (i-b) (by omega)
    rw [Nat.add_sub_of_le lo] at eq
    rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact eq
  · exact ⟨m,rfl⟩

private theorem layout_of_stored {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (room : j.rows.length ≤ p.slots a)
    (stored : Copy.Stored m (p.logBase a) (journalWords a j)) :
    (IsArray (p.logBase a) (journalWords a j) ∗
      Junk (p.logBase a+4+3*a.n*j.rows.length) ((p.slots a-j.rows.length)*(3*a.n)))
      (Heap.slice (p.logCells a) m) := by
  have len := journalWords_length a j
  have off : p.logBase a+4+3*a.n*j.rows.length = p.logBase a+(journalWords a j).length := by omega
  rw [off,journal_domain_eq p a j room]
  exact array_junk_of_stored _ stored

theorem opposite_rep {p : Prices} {a : Input} {h : Heap} {m : Memory}
    (old : journalRep p a (.seed a) h)
    (stored : Copy.Stored m (p.logBase a) (journalWords a (oppositeJournal a))) :
    journalRep p a (oppositeJournal a) (Heap.slice (p.logCells a) m) := by
  let v := seedVector a
  let j := oppositeJournal a
  have cap : j.rows.length ≤ p.slots a := by simp [j,oppositeJournal,Prices.slots]
  have facts := old.2.2.1 v (by simp [Journal.seed,v])
  have negFacts : -v ∈ lattice a.B ∧ -v ≠ 0 ∧ WordBound a (wordsV (-v)) ∧
      ∀ i, bits (coord a.B (-v) i) ≤ p.coordinate.atInput a := by
    refine ⟨neg_mem_lattice facts.1,neg_ne_zero.mpr facts.2.1,neg_width a facts.2.2.1,?_⟩
    intro i
    rw [coord_neg a facts.1,Pi.neg_apply,bits_neg_word]
    exact facts.2.2.2 i
  refine ⟨cap, by simp [oppositeJournal], ?_, ?_, ?_⟩
  · intro x hx
    simp only [oppositeJournal,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · exact facts
    · exact negFacts
  · intro x hx
    rw [opposite_active] at hx
    simp only [smallSet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact norm_neg a v
  · exact layout_of_stored cap stored

end LinftySVP.Layered.Enumeration.Impl.Small
