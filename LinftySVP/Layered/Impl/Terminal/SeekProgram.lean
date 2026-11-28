import LinftySVP.Layered.Impl.Terminal.SeekWalk
import LinftySVP.Layered.Impl.Terminal.SeekEntry

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Model Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
def seekFuel (n T : ℕ) := (T*(T+1)+T)*(12*n+73)+21*T+100

theorem common_bound (d : GroupView w n L R) (T i k : ℕ) (l : d.lefts.length ≤ T) (r : R ≤ T) :
    d.remaining i k ≤ T*(T+1)+T := by
  have h := d.rightUnique.length_le_card
  rw [Fintype.card_fin] at h
  have max_ : d.maxRank ≤ T := by unfold maxRank; split <;> omega
  have a : d.lefts.length-i ≤ T := by omega
  have b : d.maxRank+1 ≤ T+1 := by omega
  have prod := Nat.mul_le_mul a b
  unfold remaining; omega

theorem Remainder.heap_keep {d : GroupView w n L R} {m v fee dst xs} (h : Remainder d fee dst xs m)
    (keep : ∀ j, d.tables.spill ≤ j → v j=m j) : Remainder d fee dst xs v := by
  have low := d.tables.before
  exact ⟨(keep _ (by omega)).trans h.next,(keep _ (by omega)).trans h.total,(keep _ (by omega)).trans h.rate,
    (keep _ (by omega)).trans h.incumbent,h.records.keep (fun j lo _ => keep j (by omega))⟩

def seekWrites (s : ℕ) := entryRegs ∪ scanWrites s
def Result (d : GroupView w n L R) (fee dst : ℕ) (xs : List Radix.Record) (m u : Memory) : Prop :=
  (SameOutside (seekWrites d.tables.spill) m u ∧ Found d u) ∨
    (SameOutside (seekWrites d.tables.spill ∪ GroupCount.beginWrites d.tables.spill) m u ∧
      GroupCount.Begins d.tables.spill n d.stop L fee dst d.stride xs u)

theorem seek_program (d : GroupView w n L R) (T : ℕ) {i k fee dst : ℕ} {xs : List Radix.Record} {m : Memory}
    (page : Heap d m) (suffix : Remainder d fee dst xs m) (r : Bootstrap.Restored d.tables.spill m)
    (iBound : i ≤ d.lefts.length) (kBound : k ≤ d.maxRank) (leftCap : d.lefts.length ≤ T) (rightCap : R ≤ T) (tailCap : xs.length ≤ T)
    (row : m (d.tables.spill+24)=((d.first+i : ℕ):ℤ)) (pos : m (d.tables.spill+25)=(d.position k : ℤ)) :
    ∃ u k', FuelPath Machine.seek m u k' ∧ k' ≤ seekFuel n T ∧ Result d fee dst xs m u := by
  obtain ⟨start,f,cursor⟩ := seek_entry page r iBound kBound row pos
  have low := d.tables.low
  have view := page.keep (fun j a _ _ => entry_high f j (by omega))
  have tail := suffix.heap_keep (fun j a => entry_high f j (by omega))
  obtain ⟨v,j,scan,bnd,out⟩ := seek_loop d iBound kBound view cursor tail
  let y := evalBlock NoPairs.seekOps m
  have pre : FuelPath (block NoPairs.seekOps) m y 25 := ⟨w,start⟩
  have price := Nat.mul_le_mul_right (12*n+73) (common_bound d T i k leftCap rightCap)
  refine ⟨v,_,pre.seq (scan.seq ⟨w,Steps.skip w v⟩),by unfold seekFuel; omega,?_⟩
  rcases out with ⟨g,found⟩|⟨g,ready⟩
  · exact Or.inl ⟨f.union_trans g,found⟩
  · exact Or.inr ⟨by simpa only [seekWrites,Finset.union_assoc] using f.union_trans g,ready⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
