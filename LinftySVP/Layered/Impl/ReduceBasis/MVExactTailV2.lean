import LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn
import LinftySVP.Layered.Impl.ReduceBasis.SlideDurableQuery

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5
open SlideInstall (Data)
open SlideWire (word)

/-- Flattening moves the five-word descriptors, while each child's basis
and answer remain in its original durable allocation below the tail. -/
def RecordBelow (fp rp : ℕ) (q : Query) (u : Memory) : Prop :=
  ∃ bp zp : ℕ, 257 < rp ∧ rp+5 ≤ fp ∧ 257 < bp ∧ bp+2*q.rows*q.rank ≤ fp ∧
    257 < zp ∧ zp+q.rank ≤ fp ∧ SlideDurable.Header q.basis rp bp zp q.ops u ∧
    Data (word q.basis) bp u ∧ Data q.answer zp u

def DirectoryBelow (fp dir : ℕ) (qs : List Query) (u : Memory) : Prop :=
  ∀ i : Fin qs.length, RecordBelow fp (dir+5*i.val) qs[i] u

theorem RecordBelow.read {fp rp q u} (h : RecordBelow fp rp q u) :
    ConditionPort.readQuery u rp = q := by
  obtain ⟨bp,zp,_,_,_,_,_,_,head,rows,coeff⟩ := h
  rcases q with ⟨m,d,B,z,ops⟩
  obtain ⟨hm,hd,hb,hz,hw⟩ := head
  let pack (height rank base ans work : ℤ) : Query :=
    ⟨height.toNat,rank.toNat,ConditionPort.readBasis u base.toNat height.toNat rank.toNat,
      fun i => u (ans.toNat+i.val),work.toNat⟩
  change pack (u rp) (u (rp+1)) (u (rp+2)) (u (rp+3)) (u (rp+4)) = _
  rw [hm,hd,hb,hz,hw]
  have basis : ConditionPort.readBasis u bp m d = B := by
    funext i j
    exact Gram.wordRat_of (SlideWire.toPairs B _ _ rows i j)
  change Query.mk m d (ConditionPort.readBasis u bp m d) (fun i => u (zp+i.val)) ops = _
  rw [basis,funext coeff]

theorem DirectoryBelow.read {fp dir qs u} (h : DirectoryBelow fp dir qs u) :
    (List.range qs.length).map (fun i => ConditionPort.readQuery u (dir+5*i)) = qs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa using (h ⟨i,hi⟩).read

theorem RecordBelow.keep {fp rp q u v D} (h : RecordBelow fp rp q u)
    (frame : SameOutside D u v) (free : ∀ i, 257 < i → i < fp → i ∉ D) :
    RecordBelow fp rp q v := by
  obtain ⟨bp,zp,hr,er,hb,eb,hz,ez,head,rows,coeff⟩ := h
  have eq (i : ℕ) (lo : 257 < i) (hi : i < fp) := frame i (free i lo hi)
  refine ⟨bp,zp,hr,er,hb,eb,hz,ez,?_,?_,?_⟩
  · obtain ⟨m,d,b,z,w⟩ := head
    exact ⟨(eq _ hr (by omega)).trans m,(eq _ (by omega) (by omega)).trans d,
      (eq _ (by omega) (by omega)).trans b,(eq _ (by omega) (by omega)).trans z,
      (eq _ (by omega) (by omega)).trans w⟩
  · intro i
    have mul : 2*q.rows*q.rank = 2*(q.rows*q.rank) := by ring
    exact (eq _ (by omega) (by omega)).trans (rows i)
  · intro i
    exact (eq _ (by omega) (by omega)).trans (coeff i)

theorem DirectoryBelow.keep {fp dir qs u v D} (h : DirectoryBelow fp dir qs u)
    (frame : SameOutside D u v) (free : ∀ i, 257 < i → i < fp → i ∉ D) :
    DirectoryBelow fp dir qs v := fun i => (h i).keep frame free

/-- The common mapped tail retains every occurrence, including duplicate
query records; descriptors need not share a contiguous payload allocation. -/
theorem tail_directory {m d fp dir qs u v}
    (h : DirectoryBelow fp dir qs u) (frame : SameOutside (Mapped.tailWrites fp m d) u v) :
    DirectoryBelow fp dir qs v := by
  apply h.keep frame
  intro i lo hi
  simp only [Mapped.tailWrites,Face.bankArea,Finset.mem_union,Finset.mem_Ico]
  omega

theorem mapped_decode {m d fp dir} (B : Mat m d) (s : Run (Change d)) {v : Memory}
    (ret : Mapped.Result (mappedSVP B s) fp (Mapped.nested s) dir s.calls.length v)
    (history : DirectoryBelow fp dir s.calls v) :
    SlideOracle.decode v d = mappedSVP B s := by
  obtain ⟨dst,ptr,pos,_,_,vec⟩ := ret.ptr
  have ans : SlideOracle.answer v d = (mappedSVP B s).out := by
    funext i
    simp only [SlideOracle.answer,SlideOracle.answerPtr,ptr,Int.toNat_natCast,
      show dst ≠ 0 by omega,ite_false]
    exact vec i
  have hist : (ConditionPort.decode v d).calls = s.calls := by
    change (List.range (v 250).toNat).map (fun i => ConditionPort.readQuery v ((v 249).toNat+5*i)) = _
    rw [ret.history.1,ret.history.2,Int.toNat_natCast,Int.toNat_natCast]
    exact history.read
  have calls : (mappedSVP B s).calls = s.calls := by rw [Mapped.fields]
  conv_rhs => rw [show mappedSVP B s =
    ⟨(mappedSVP B s).out,(mappedSVP B s).localOps,(mappedSVP B s).calls,(mappedSVP B s).peak⟩ from rfl]
  simp only [SlideOracle.decode,ans,ledger,peak]
  change Run.mk _ (v 216).toNat _ (v 217).toNat = _
  rw [ret.ops,ret.peak,Int.toNat_natCast,Int.toNat_natCast,calls]
  exact congrArg (fun log => Run.mk _ _ log _) hist

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
