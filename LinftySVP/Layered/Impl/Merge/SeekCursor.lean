import LinftySVP.Layered.Impl.Merge.Cursor

/-! Interpret the physical seek result as the next occurrence or a completed
scan. A left suffix has its original packet address after every backward edge. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Cursor
open Algorithm Structured Kit Model Schedule
open Machine (Reg)

variable (A : Instance)

def SearchResult (pre xs : List (Vec A.n)) (acc : List (Vec A.n)) (money : ℕ) (m : Memory) : Prop :=
  (Closed A acc none m ∧ Schedule.rows A xs = []) ∨ ∃ c : Schedule.Cursor A,
    Ready A c acc money m ∧ c.suffix = Schedule.rows A xs ∧ c.tail.length+1 = (rest A xs).length

theorem seek (pre xs : List (Vec A.n)) (acc : List (Vec A.n)) (money : ℕ)
    (parts : A.xs = pre++xs) {red} (call : A.callable red) (sz : A.size) (m : Memory)
    (h : Carry A acc money m) (left : m 55 = (A.left+2*A.n*pre.length : ℕ)) (cnt : m 56 = xs.length) (five : m 5 = 0) :
    ∃ z k, Steps A.w Machine.seek m z k ∧ k ≤ (26*A.n+20)*(xs.length-(rest A xs).length+1)+7 ∧
      SameOutside (insert 69 Seek.writes) m z ∧ SearchResult A pre xs acc money z := by
  let D := insert 69 Seek.writes
  have fit := A.req.listsFit_of_domain red call.1
  obtain ⟨high,l,r,ry,_,arena,layer⟩ := A.split sz fit.2
  have area : A.base+A.C ≤ A.w.hi := (Nat.add_le_add_left (Nat.le_mul_of_pos_left A.C (Nat.succ_pos A.n)) _).trans layer
  have root := Bank.seek h.live.pins area
  have count := Seek.countRow_of_stored A.R A.Y h.table
  have input := Buffer.left_rows A h.live.packet pre xs parts
  let p := A.left+2*A.n*pre.length
  have room : p+2*A.n*xs.length ≤ A.w.hi := by
    rw [parts,List.length_append,Nat.mul_add] at r
    have limit : A.right+A.ys.length*(2*A.n) ≤ A.w.hi := arena.2.2.2.2.1
    dsimp [p]; omega
  have npos : 1 ≤ A.n := A.a.valid.1
  have leftBound : xs.length ≤ A.w.hi := by have le := Nat.le_mul_of_pos_left xs.length (show 0 < 2*A.n by omega); omega
  have rightBound : A.Y.length ≤ A.w.hi :=
    (Nat.le_add_left _ A.ids).trans (show A.ids+A.ys.length ≤ _ from arena.2.2.2.1)
  obtain ⟨meas,width⟩ := WireFacts.payload_width call.2
  have location := WireFacts.scale call.1
  have radii := WireFacts.radius_size A.a A.d.ell (A.level+1) (by omega) meas.1 meas.2
  have sizes (x : Vec A.n) (mem : x ∈ xs) (i : Fin A.n) : Key.Size A.R (x i) (WireFacts.B A.a) := by
    obtain ⟨nw,dw⟩ := width x (List.mem_append_left _ (parts ▸ List.mem_append_right pre mem)) i
    exact ⟨nw,dw,radii.1,radii.2⟩
  obtain ⟨z,k,run,cost,f,rank,found⟩ := Seek.steps A.R A.Y (WireFacts.B A.a) A.base xs p m root count input left cnt
    (by dsimp [p]; omega) room leftBound rightBound sizes (by have := WireFacts.wide A.a sz; omega)
  have pf := Bank.pins_keep h.live.pins f (by decide)
  have pkt := StartBank.packet h.live.packet (f.mono (show D ⊆ StartBank.writes by decide))
  have keep (i : ℕ) (above : 256 < i) := f i (by
    have all : D ⊆ Finset.range 257 := by decide
    intro b; have := Finset.mem_range.mp (all b); omega)
  have baseHi : 256 < A.base := by dsimp [Instance.base,Instance.b,Frame.start]; omega
  have outHi : 256 < A.output := by dsimp [Instance.output,Instance.ids,Instance.offsets]; omega
  have tbl := A.table_keep h.table (fun i ge _ => keep i (by omega))
  have retained := Buffer.preserve h.retained (fun i ge _ => keep i (by omega))
  have A5 := (f 5 (by decide)).trans five
  have len := (f 63 (by decide)).trans h.len
  have phase := (f 65 (by decide)).trans h.phase
  have balance := (f 44 (by decide)).trans h.money
  refine ⟨z,k,run,cost,f,?_⟩
  cases e : rest A xs with
  | nil =>
    have result := found.row
    change Seek.remaining A.R A.Y xs = [] at e
    rw [e] at result
    exact Or.inl ⟨⟨pkt,pf,retained,len,result.1,A5,(f 66 (by decide)).trans (by
      -- The work guard and every successful report enter this phase with a zero status.
      exact h.status)⟩,no_pairs A e⟩
  | cons x tl =>
    let c := first A pre xs parts e
    have shape := found.row
    have countR := found.count
    change Seek.remaining A.R A.Y xs = x::tl at e
    rw [e] at shape countR
    have cp := first_ptr A pre xs parts e
    have ptr : z 55 = (c.leftAddress:ℕ) := cp.symm ▸ found.ptr
    have tail : z 56 = (c.tail.length+1:ℕ) := countR
    have hit : Row A c z := ⟨ptr,tail,shape.2.1,shape.2.2,rank⟩
    have cfit : c.leftAddress ≤ A.w.hi := (Nat.le_add_right ..).trans ((Cursor.room c).2.1.trans (by
      change A.b ≤ A.w.hi; dsimp [Instance.b,Frame.start]; exact h.live.packet.room))
    have lenFit : c.tail.length+1 ≤ A.w.hi := by
      have lim : c.tail.length+1 ≤ A.xs.length := by rw [c.split]; simp
      have np := Nat.le_mul_of_pos_left A.xs.length (show 0 < 2*A.n by omega)
      have sz := A.split sz fit.2
      have lr : A.left+2*A.n*A.xs.length ≤ A.right := sz.2.2.1
      have upper : A.right+A.ys.length*(2*A.n) ≤ A.w.hi := arena.2.2.2.2.1
      omega
    have nm : (A.idsFor c.x).length ≤ A.w.hi := (Search.InternalWork.queryIds_nodup A.Y (ternary A.R.value) c.x).length_le_card.trans
      (by simpa using rightBound)
    have Cfit : A.C ≤ A.w.hi := (Nat.le_add_left _ A.offsets).trans arena.2.1
    have widths := Bank.widths_keep h.live.widths f (by
      intro r hr mem
      have inter : (Machine.savedRegs.map Fin.val).toFinset ∩ D ⊆ ({55,56,67,68,69}:Finset ℕ) := by decide
      have slots := inter (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),mem⟩)
      simp only [Finset.mem_insert,Finset.mem_singleton] at slots
      rcases slots with eq|eq|eq|eq|eq <;> rw [eq]
      · rw [ptr]; exact Rank.address_word A.w cfit
      · rw [tail]; exact Rank.address_word A.w lenFit
      · rw [hit.key]; exact Rank.address_word A.w ((Key.OfRow true A.R c.x).code.isLt.le.trans Cfit)
      · rw [hit.reports]; exact Rank.address_word A.w nm
      · rw [rank]; exact Nat.zero_le _)
    exact Or.inr ⟨c,⟨⟨⟨pkt,pf,widths⟩,tbl,retained,balance,len,phase,(f 66 (by decide)).trans h.status⟩,hit,shape.1⟩,
      first_suffix A pre xs parts e,by change tl.length+1 = (Seek.remaining A.R A.Y xs).length; rw [e]; rfl⟩

end LinftySVP.Layered.Main.Impl.Merge.Cursor
