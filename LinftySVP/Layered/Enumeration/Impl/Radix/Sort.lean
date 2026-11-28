import LinftySVP.Layered.Enumeration.Impl.Radix.Order

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input Text ctl)
open Main.Impl.Kit
open Main.Impl.Terminal.Directory.Sort
open Search.Terminal.Radix (rounds)

def sortFootprint (p : Prices) (a : Input) :=
  Finset.range 257 ∪ Finset.Ico (p.indexA a) (p.vectors a)

structure SortInput (p : Prices) (a : Input) (j : Journal a.n) (m : Memory) : Prop where
  frame : m 244 = p.indexA a
  source : m (p.indexA a+14) = bufferA p a
  temp : m (p.indexA a+31) = bufferB p a
  count : m (p.indexA a+30) = liveCount j
  mask : m (p.indexA a+33) = ((2^p.keyWidth a-1 : ℕ) : ℤ)
  zero : m 240 = 0
  one : m 241 = 1
  two : m 242 = 2
  data : Pairs m (bufferA p a) (records p a j)

structure SortedData (p : Prices) (a : Input) (j : Journal a.n) (src : ℕ) (m : Memory) : Prop where
  source : src = bufferA p a ∨ src = bufferB p a
  frame : m 244 = p.indexA a
  ptr : m (p.indexA a+14) = src
  data : Pairs m src (rounds (p.keyWidth a) (records p a j))

theorem sortFootprint_in_window (p : Prices) (a : Input) :
    sortFootprint p a ⊆ Finset.range (p.window a).hi := by
  have lo := window_low p a; have hi := (p.handle_addresses_lt a).2.2.2.1
  intro i; simp only [sortFootprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega

private theorem sort_regs : headerRegs ∪ roundRegs ⊆ Finset.range 257 := by decide

theorem sort_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (lg : LogData p a j m) (input : SortInput p a j m) :
    ∃ u k src, Steps (p.window a) Main.Impl.Terminal.Machine.sortRecords m u k ∧
      k ≤ fuel (liveCount j) (p.keyWidth a) ∧ SameOutside (sortFootprint p a) m u ∧
      SortedData p a j src u := by
  have hs := lg.live_bounds.2; have lo := log_low p a; have li := log_index p a
  have la : p.logBase a ≤ p.indexA a := by unfold rowsBase at li; omega
  obtain ⟨sa,sb,ab,bv⟩ := buffers_bounds p a; have hi := (p.handle_addresses_lt a).2.2.2.1
  have twice := Nat.mul_le_mul_left 2 hs; have psize := size_modulus (p.keyWidth a)
  obtain ⟨u,k,src,dst,run,time,keep,sides,next,_,done⟩ :=
    Priced.sort_records (w := p.window a) (records p a j) (s := p.indexA a) (by omega)
      sa sb (by rw [records_length]; exact Or.inl (by omega)) input.data
      input.frame input.source input.temp (by rw [records_length]; exact input.count)
      input.mask input.zero input.one input.two
      (by rw [records_length]; omega) (by rw [records_length]; omega)
      (fun _ => record_words lg) (by rw [psize]; exact key_width p a)
  rw [records_length,psize] at time
  have ha : p.indexA a ≤ bufferA p a := by unfold bufferA; omega
  have away : 244 ∉ changed (p.indexA a) (bufferA p a) (bufferB p a) (records p a j).length := by
    simp only [changed,buffers,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton,records_length,not_or]
    exact ⟨⟨(by decide),(by decide),by omega,by omega⟩,by decide,by omega,by omega⟩
  have frame : SameOutside (sortFootprint p a) m u := keep.mono fun i hi => by
    change i ∈ headerRegs ∪ buffers _ _ _ ∪ _ at hi
    simp only [buffers,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton,records_length] at hi
    rcases hi with (h | (h | h | h)) | (rfl | rfl | rfl)
    · exact Finset.mem_union_left _ (sort_regs (Finset.mem_union_left _ h))
    · exact Finset.mem_union_left _ (sort_regs (Finset.mem_union_right _ h))
    all_goals simp only [sortFootprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega
  exact ⟨u,k,src,run,time,frame,
    ⟨sides.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),(keep 244 away).trans input.frame,next,psize ▸ done⟩⟩

theorem SortedData.bounds {p : Prices} {a : Input} {j : Journal a.n} {src : ℕ} {m : Memory}
    (h : SortedData p a j src m) (cap : liveCount j ≤ p.slots a) :
    p.indexA a+44 ≤ src ∧ src+2*liveCount j ≤ p.vectors a := by
  obtain ⟨sa,sb,ab,bv⟩ := buffers_bounds p a; have hc := Nat.mul_le_mul_left 2 cap
  rcases h.source with rfl | rfl <;> omega

end LinftySVP.Layered.Enumeration.Impl.Radix
