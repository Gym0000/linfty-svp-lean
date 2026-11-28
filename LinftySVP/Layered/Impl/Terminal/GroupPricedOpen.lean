import LinftySVP.Layered.Impl.Terminal.BeginGroupRaw
import LinftySVP.Layered.Impl.Terminal.SlotPrices

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
open Algorithm Structured Model Kit Termination Merge Search.Terminal
open private Machine.finish from LinftySVP.Layered.Impl.Terminal.Next

theorem open_header {w : Window} {s n i T L src fee dst stride : ℕ} {m : Memory} (h : Slots s n i T L src fee dst stride m)
    (low : 257 < s) (room : s+30 < w.hi) (idx : i ≤ T) (cc : T ≤ w.hi) (lc : L ≤ w.hi) (base : src ≤ w.hi) (pitch : 2^n ≤ w.hi) :
    Steps w (block openOps) m (evalBlock openOps m) 16 := by
  have valid : ∀ e ∈ openFields, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e he; simp only [openFields,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  have load := loads_path (w := w) openFields m h.rest.spill low (fun e he => by
    simp only [openFields,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> refine ⟨by decide,by omega,?_⟩
    · exact h.current ▸ Rank.address_word w (idx.trans cc)
    · exact h.total ▸ Rank.address_word w cc
    · exact h.records ▸ Rank.address_word w base
    · exact h.left ▸ Rank.address_word w lc
    · exact h.pitch ▸ Rank.address_word w pitch)
  obtain ⟨_,read⟩ := loaded openFields m h.rest.spill low valid (by decide)
  let t := evalBlock (loads openFields) m
  have ireg : t 140=(i : ℤ) := (read (140,20) (by decide)).trans h.current
  have total : t 141=(T : ℤ) := (read (141,30) (by decide)).trans h.total
  let ops : Ops := [.sub 145 141 140]
  let tr : List Words.Instruction := [.sub 145 141 140 T i]
  have ok : Words.valid w {145} tr t := by
    simp [tr,Words.valid,Words.Instruction.legal,ireg,total,Words.Instruction.dest,cc,idx]
  have safe := (Words.trace (by change 256 < w.hi; omega) ok).1
  change safeBlock w ops t at safe
  rw [openOps,Signed.eval_append]; exact Sequence.blocks _ _ load (Steps.block _ safe)

theorem finish_header {w : Window} {s dst stride : ℕ} {m : Memory} (spill : m 244=s) (low : 257 < s)
    (ptr : m (s+1)=dst) (len : m (s+2)=stride) (cap : s+2 < w.hi) (dr : dst ≤ w.hi) (nr : stride ≤ w.hi) :
    ∃ u, Steps w (Machine.finish false) m u 8 := by
  let ls : List Load := [(16,1),(18,2)]
  let flags : Ops := [.const 25 0,.const 4 0]
  have load := loads_path (w := w) ls m spill low (fun e he => by
    simp only [ls,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> dsimp <;> refine ⟨by decide,by omega,?_⟩
    · exact ptr ▸ Rank.address_word w dr
    · exact len ▸ Rank.address_word w nr)
  have safe : safeBlock w flags (evalBlock (loads ls) m) := by
    simp [flags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits 0=0 by rfl]; omega
  exact ⟨_,Sequence.blocks (loads ls) flags load (Steps.block _ safe)⟩

theorem root_header {w : Window} {s n i T L src fee : ℕ} {m : Memory} {x : Radix.Record} (b : Start s n i T L src fee m)
    (data : m (src+2*i)=x.key) (low : 257 < src) (room : src+2*i < w.hi) (key : bits x.key ≤ (w.env 0).width) :
    Steps w (block startOps) m (evalBlock startOps m) 6 := by
  let tr : List Signed.Line := [.mul 235 140 242 i 2,.add 235 146 235 src (i*2),.load 142 235 (src+2*i) x.key,
    .add 143 140 240 i 0,.lit 144 0,.lit 145 1]
  have aw (a : ℕ) (h : a ≤ w.hi) : addressBits a ≤ (w.env 0).width := Rank.address_word w h
  have iw := aw i (by omega); have sw := aw src (by omega)
  have prod : bits ((i : ℤ)*2) ≤ (w.env 0).width := by simpa using Rank.address_word w (show i*2 ≤ w.hi by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have ok : Signed.valid w {142,143,144,145,235} tr m := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,b.current,b.source,b.constants.two,b.constants.zero,iw,sw,prod,one,two,data,key,Nat.mul_comm i 2,
      show bits 0=0 by rfl] <;> omega
  exact Steps.block _ (Signed.trace (by omega) ok).1

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
