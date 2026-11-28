import LinftySVP.Layered.Impl.Terminal.SeekSuffix
import LinftySVP.Layered.Impl.Terminal.OneSidedEntry

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Heavy.Builder

variable {w : Window} {n L R : ℕ}
def entryRegs := loadWrites NoPairs.seekLoads ∪ {178}

theorem entry_high {m u : Memory} (f : SameOutside entryRegs m u) (i : ℕ) (hi : 256 < i) : u i=m i :=
  f _ (by simp [entryRegs,loadWrites,NoPairs.seekLoads,loadReg]; omega)

theorem positions (d : GroupView w n L R) (i k : ℕ) (ix : i ≤ d.lefts.length) (kb : k ≤ d.maxRank) :
    d.first+i ≤ w.hi ∧ d.position k ≤ w.hi ∧ d.bit ≤ 1 ∧ d.divide ≤ w.hi ∧ d.stop ≤ w.hi ∧ L ≤ w.hi := by
  have b := d.bounds; have recs := b.records; have mask := b.masks; have top := b.both
  have middle : d.divide=d.first+d.lefts.length := rfl
  have last : d.stop=d.divide+d.rights.length := rfl
  cases mode : d.light <;> simp [position,bit,maxRank,mode] at kb ⊢ <;> omega

theorem seek_entry {d : GroupView w n L R} {m : Memory} {i k : ℕ} (page : Heap d m)
    (r : Bootstrap.Restored d.tables.spill m) (ix : i ≤ d.lefts.length) (kb : k ≤ d.maxRank)
    (row : m (d.tables.spill+24)=((d.first+i : ℕ):ℤ)) (index : m (d.tables.spill+25)=(d.position k : ℤ)) :
    let u := evalBlock NoPairs.seekOps m
    Steps w (block NoPairs.seekOps) m u 25 ∧ SameOutside entryRegs m u ∧ Cursor d i k u := by
  let s := d.tables.spill
  have above : 257 < s := d.tables.low
  have area := d.tables.room.1
  change s+44 ≤ w.hi at area
  have fit := positions d i k ix kb
  have b := d.bounds; have recs := b.records; have masks := b.masks; have top := b.both
  have val (j v : ℕ) (h : (j,v) ∈ d.tables.bindings) := page.slots _ h
  have src := val 14 d.storage.records (by simp [Page.bindings])
  have cat := val 15 d.storage.masks (by simp [Page.bindings])
  have size : m (s+10)=(L : ℤ) := (val 10 _ (by simp [Page.bindings])).trans (congrArg Nat.cast d.leftCount)
  have left : m (s+22)=(d.divide : ℤ) := val 22 _ (by simp [Page.bindings,divide])
  have right : m (s+23)=(d.stop : ℤ) := val 23 _ (by simp [Page.bindings,stop,divide])
  have checked : ∀ e ∈ NoPairs.seekLoads, e.1.val≠244 ∧ s+e.2 < w.hi ∧ bits (m (s+e.2)) ≤ (w.env 0).width := by
    intro e he; simp only [NoPairs.seekLoads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,by dsimp; omega,?_⟩
    all_goals dsimp only [Prod.snd]; first
      | rw [row]; exact Merge.Rank.address_word w fit.1
      | rw [index]; exact Merge.Rank.address_word w fit.2.1
      | rw [page.style]; exact Merge.Rank.address_word w (by omega)
      | rw [src]; exact Merge.Rank.address_word w (by omega)
      | rw [cat]; exact Merge.Rank.address_word w (by omega)
      | rw [size]; exact Merge.Rank.address_word w fit.2.2.2.2.2
      | rw [left]; exact Merge.Rank.address_word w fit.2.2.2.1
      | rw [right]; exact Merge.Rank.address_word w fit.2.2.2.2.1
  have valid : ∀ e ∈ NoPairs.seekLoads, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e he; simp only [NoPairs.seekLoads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have load := loads_path (w := w) NoPairs.seekLoads m r.spill above checked
  obtain ⟨f,read⟩ := loaded NoPairs.seekLoads m r.spill above valid (by decide)
  let t := evalBlock (loads NoPairs.seekLoads) m
  let ops : Ops := [.const 178 1]
  let v := evalBlock ops t
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w ops t := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,one]; omega
  have g := block_frame (D := {178}) ops t (by decide)
  have frame : SameOutside entryRegs m v := f.union_trans g
  have get (a : Fin 256) (j : ℕ) (ok : a.val≠178) (mem : (a,j) ∈ NoPairs.seekLoads) := (g a.val (by simpa using ok)).trans (read _ mem)
  have same (a : ℕ) (ok : a ∉ entryRegs) := frame a ok
  rw [NoPairs.seekOps,Merge.Signed.eval_append]
  exact ⟨Merge.Sequence.blocks _ _ load (Steps.block _ safe),frame,
    ⟨⟨(same 240 (by decide)).trans r.zero,(same 241 (by decide)).trans r.one,(same 242 (by decide)).trans r.two,(same 243 (by decide)).trans r.three,
      (same 244 (by decide)).trans r.spill⟩,(get 140 24 (by decide) (by decide)).trans row,(get 141 25 (by decide) (by decide)).trans index,
      (get 145 26 (by decide) (by decide)).trans page.style,(get 146 14 (by decide) (by decide)).trans src,(get 147 15 (by decide) (by decide)).trans cat,
      (get 150 10 (by decide) (by decide)).trans size,(get 151 22 (by decide) (by decide)).trans left,(get 152 23 (by decide) (by decide)).trans right,
      by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval],(entry_high frame _ (by omega)).trans row,(entry_high frame _ (by omega)).trans index⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
