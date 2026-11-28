import LinftySVP.Layered.Impl.Terminal.RadixDirectory
import LinftySVP.Layered.Impl.Terminal.SlotPrices
import LinftySVP.Layered.Impl.Terminal.RadixPricedRounds

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal
open private Sort.start Sort.finish from LinftySVP.Layered.Impl.Terminal.RadixDirectory

theorem header_path {w : Window} {m : Memory} {s a b n p : ℕ} (spill : m 244=s) (low : 257 < s) (hi : s+33 < w.hi)
    (source : m (s+14)=a) (target : m (s+31)=b) (count : m (s+30)=n) (modulus : m (s+33)=p)
    (one : m 241=1) (ar : a ≤ w.hi) (br : b ≤ w.hi) (nr : n ≤ w.hi) (pw : p.size+3 ≤ (w.env 0).width) :
    Steps w (block header) m (evalBlock header m) 15 := by
  have pval : bits (p : ℤ) ≤ (w.env 0).width := by change p.size ≤ _; omega
  have valid : ∀ e ∈ sortLoads, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e he; simp only [sortLoads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl|rfl <;> decide
  have first := loads_path (w := w) sortLoads m spill low (fun e he => by
    simp only [sortLoads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> dsimp <;> refine ⟨by decide,by omega,?_⟩
    · exact source ▸ Rank.address_word w ar
    · exact target ▸ Rank.address_word w br
    · exact count ▸ Rank.address_word w nr
    · exact modulus ▸ pval)
  obtain ⟨f,read⟩ := loaded sortLoads m spill low valid (by decide)
  let t := evalBlock (loads sortLoads) m
  have mod : t 160=(p : ℤ) := (read (160,33) (by decide)).trans modulus
  have lit : t 241=1 := (f 241 (by decide)).trans one
  let tr : List Signed.Line := [.add 160 160 241 p 1,.lit 151 1,.sub 153 160 151 ((p+1 : ℕ):ℤ) 1]
  have pp : addressBits p ≤ (w.env 0).width := pval
  have nw : bits ((p : ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using stop_word (w := w) p pw
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have checked : Signed.valid w {151,153,160} tr t := by
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,mod,lit,nw,pp,w1] <;> omega
  obtain ⟨safe,_,_⟩ := Signed.trace (by omega) checked
  change safeBlock w openOps t at safe
  rw [header,Signed.eval_append]
  exact Sequence.blocks _ _ first (Steps.block _ safe)

theorem footer_path {w : Window} {m : Memory} {s a b : ℕ} (spill : m 244=s) (low : 257 < s) (room : s+31 < w.hi)
    (a₁ : m 148=a) (b₁ : m 149=b) (ar : a ≤ w.hi) (br : b ≤ w.hi) : Steps w (block footer) m (evalBlock footer m) 6 := by
  obtain ⟨left,f,_⟩ := DirectoryBank.save (w := w) (i := 14) 148 (by decide) spill a₁ low (by omega) (Rank.address_word w ar)
  obtain ⟨right,_,_⟩ := DirectoryBank.save (w := w) (i := 31) 149 (by decide) ((f 244 (by simp; omega)).trans spill)
    ((f 149 (by simp; omega)).trans b₁) low room (Rank.address_word w br)
  rw [footer,Signed.eval_append]; exact Sequence.blocks _ _ left right

theorem sort_records {w : Window} (xs : List Radix.Record) {m : Memory} {s a b p : ℕ} (low : 257 < s)
    (capA : s+44 ≤ a) (capB : s+44 ≤ b) (sep : Separate a b xs.length) (data : Pairs m a xs)
    (sp : m 244=s) (sa : m (s+14)=a) (sb : m (s+31)=b) (count : m (s+30)=xs.length)
    (modulus : m (s+33)=p) (zero : m 240=0) (one : m 241=1) (two : m 242=2)
    (ar : a+2*xs.length ≤ w.hi) (br : b+2*xs.length ≤ w.hi)
    (words : ∀ x ∈ xs, bits x.key ≤ (w.env 0).width ∧ bits x.id ≤ (w.env 0).width) (pw : p.size+3 ≤ (w.env 0).width) :
    ∃ (u : Memory) (k src dst : ℕ), Steps w Machine.sortRecords m u k ∧ k ≤ fuel xs.length p.size ∧
      SameOutside (changed s a b xs.length) m u ∧ Sides a b src dst ∧
      u (s+14)=(src : ℤ) ∧ u (s+31)=(dst : ℤ) ∧ Pairs u src (Radix.rounds p.size xs) := by
  obtain ⟨_,f,bank,guard⟩ := Sort.start sp low sa sb count modulus zero one two
  have head := header_path (w := w) sp low (by omega) sa sb count modulus one (by omega) (by omega) (by omega) pw
  have input : Pairs (evalBlock header m) a xs := data.keep (fun j lo _ => f _ (fun h => by
    have bound := Finset.mem_range.mp ((by decide : headerRegs ⊆ Finset.range 257) h); omega))
  obtain ⟨v,k,x,y,loop,bnd,g,sides,src,dst,sorted⟩ := rounds (w := w) xs p a b (by omega) (by omega) sep 0 p.size a b _
    (by omega) (Or.inl ⟨rfl,rfl⟩) (by simpa using bank) (by simpa using guard) input ar br words pw
  have kept := f.union_trans g
  have sp' : v 244=s := (g 244 (by simp [buffers,roundRegs,Finset.mem_Ico,show ctl=256 by rfl]; omega)).trans
    ((f 244 (by decide)).trans sp)
  obtain ⟨_,h,src',dst'⟩ := Sort.finish sp' low src dst
  have bound : s+44 ≤ x := by rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have cap : x ≤ w.hi ∧ y ≤ w.hi := by rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega⟩
  have end_ := footer_path (w := w) sp' low (by omega) src dst cap.1 cap.2
  exact ⟨_,_,x,y,head.seq (loop.seq (end_.seq (Steps.skip w _))),by unfold fuel; omega,kept.union_trans h,sides,src',dst',
    sorted.keep (fun j lo _ => h _ (by simp; omega))⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
