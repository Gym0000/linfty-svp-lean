import LinftySVP.Layered.Impl.Terminal.GroupCountRaw
import LinftySVP.Layered.Impl.Terminal.RawStores

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
open Algorithm Structured Kit Model Termination

def groupMath : Ops := [.add 151 140 144,.sub 152 143 140,.sub 153 152 144,.sub 154 152 Machine.one,
  .mul 154 154 154,.sub 155 156 154]
def fields : List Save := [(21,140),(22,151),(23,143),(20,143)]
def describe := groupMath++stores fields
def mathRegs : Finset ℕ := {151,152,153,154,155}
def charge (n len l : ℕ) := if len≤Search.Terminal.threshold n then 1+l*(len-l) else 1+2^n+len

structure Group (s first len ls : ℕ) (m : Memory) : Prop where
  start : m (s+21)=first
  leftEnd : m (s+22)=((first+ls : ℕ) : ℤ)
  exit_ : m (s+23)=((first+len : ℕ) : ℤ)
  next : m (s+20)=((first+len : ℕ) : ℤ)

theorem described {m : Memory} {s n first len ls : ℕ} (sp : m 244=s) (low : 257 < s)
    (start : m 140=first) (stop : m 143=((first+len : ℕ) : ℤ)) (left : m 144=ls)
    (pitch : m 156=((2^n : ℕ) : ℤ)) (one : m 241=1) (pos : 0<len) (bound : ls ≤ len) :
    let u := evalBlock describe m
    RawPath (block describe) m u 18 ∧ SameOutside (mathRegs ∪ storeWrites s fields) m u ∧
      Group s first len ls u ∧ u 152=(len : ℤ) ∧ u 153=((len-ls : ℕ) : ℤ) ∧
      (0 < u 155 ↔ len ≤ Search.Terminal.threshold n) := by
  let x := evalBlock groupMath m
  have f := block_frame (D := mathRegs) groupMath m (by decide)
  have d : x 151=((first+ls : ℕ) : ℤ) ∧ x 152=(len : ℤ) ∧ x 153=((len-ls : ℕ) : ℤ) ∧
      x 155= ((2^n : ℕ) : ℤ)-((len : ℤ)-1)*((len : ℤ)-1) := by
    simp [x,groupMath,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,start,stop,left,pitch,one,Nat.cast_sub bound]
  have clean : ∀ e ∈ fields, e.2.val≠245 := by
    intro e he; simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨g,stored⟩ := saved fields x ((f 244 (by decide)).trans sp) low clean (by decide)
  have stable (i : ℕ) (h : i ≤ 240) : evalBlock (stores fields) x i=x i := g i (by simp [fields,storeWrites]; omega)
  refine ⟨raw_block _ _ (by decide),?_,?_,?_,?_,?_⟩ <;> rw [describe,Merge.Signed.eval_append]
  · exact f.union_trans g
  · exact ⟨(stored (21,140) (by decide)).trans ((f 140 (by decide)).trans start),(stored (22,151) (by decide)).trans d.1,
      (stored (23,143) (by decide)).trans ((f 143 (by decide)).trans stop),(stored (20,143) (by decide)).trans ((f 143 (by decide)).trans stop)⟩
  · exact (stable 152 (by decide)).trans d.2.1
  · exact (stable 153 (by decide)).trans d.2.2.1
  · rw [stable 155 (by decide),d.2.2.2,Machine.light_iff n len pos]
    have pred : (len : ℤ)-1=((len-1 : ℕ) : ℤ) := by omega
    rw [pred,← Int.natCast_mul]; omega

def cheapOps := Machine.saveSlot Machine.Slot.light Machine.one ++ [.mul 154 144 153,.add 154 154 Machine.one]
def heavyOps := Machine.saveSlot Machine.Slot.light Machine.zero ++ [.add 154 152 156,.add 154 154 Machine.one]
def branchCode : Text := .ifPos 155 (block cheapOps) (block heavyOps)
def chooseRegs (s : ℕ) : Finset ℕ := {245,154,ctl,s+26}

theorem branch_path {n len ls s : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (one : m 241=1) (zero : m 240=0)
    (left : m 144=ls) (right : m 153=((len-ls : ℕ):ℤ)) (size : m 152=len) (pitch : m 156=((2^n : ℕ):ℤ))
    (test : 0 < m 155 ↔ len≤Search.Terminal.threshold n) :
    ∃ u k, RawPath branchCode m u k ∧ k ≤ 8 ∧ SameOutside (chooseRegs s) m u ∧
      u (s+26)=(if len≤Search.Terminal.threshold n then 1 else 0) ∧ u 154=(charge n len ls : ℤ) := by
  have common (r : Fin 256) (ne : r.val≠245) := raw_saveSlot r 26 s m sp low ne
  by_cases light : len≤Search.Terminal.threshold n
  · let v := evalBlock (Machine.saveSlot 26 Machine.one) m
    have ax := common Machine.one (by decide)
    have f := ax.1
    let ops : Ops := [.mul 154 144 153,.add 154 154 Machine.one]
    have g := block_frame (D := {154}) ops v (by decide)
    have v1 : v 241=1 := (f 241 (by simp; omega)).trans one
    have vl : v 144=ls := (f 144 (by simp; omega)).trans left
    have vr : v 153=((len-ls : ℕ):ℤ) := (f 153 (by simp; omega)).trans right
    refine ⟨_,_,.yes (r := (155 : Fin 256)) (test.mpr light) (raw_block cheapOps _ (by decide)),by decide,?_,?_,?_⟩
    all_goals rw [cheapOps,Merge.Signed.eval_append]
    · exact (f.union_trans g).mono (by intro i h; simp [chooseRegs] at h ⊢; tauto)
    · simpa [light] using (g _ (by simp; omega)).trans (ax.2.trans one)
    · change evalBlock ops v 154=_
      simp [ops,charge,light,evalBlock,Named.Op.lower,bank,Op.eval,v1,vl,vr,Finsupp.update_apply,add_comm]
  · let v := evalBlock (Machine.saveSlot 26 Machine.zero) m
    have ax := common Machine.zero (by decide)
    have f := ax.1
    let ops : Ops := [.add 154 152 156,.add 154 154 Machine.one]
    have g := block_frame (D := {154}) ops v (by decide)
    have v1 : v 241=1 := (f 241 (by simp; omega)).trans one
    have vl : v 152=len := (f 152 (by simp; omega)).trans size
    have vr : v 156=((2^n : ℕ):ℤ) := (f 156 (by simp; omega)).trans pitch
    refine ⟨_,_,.no (r := (155 : Fin 256)) (fun h => light (test.mp h)) (raw_block heavyOps _ (by decide)),le_rfl,?_,?_,?_⟩
    all_goals rw [heavyOps,Merge.Signed.eval_append]
    · exact ((f.union_trans g).mono (by intro i h; simp [chooseRegs] at h ⊢; tauto)).update (by simp [chooseRegs]) 1
    · change ((evalBlock ops v).update ctl 1) (s+26)=_
      simpa [Finsupp.update_apply,show ctl=256 by rfl,show s+26≠256 by omega,light] using
        (g (s+26) (by simp; omega)).trans (ax.2.trans zero)
    · change ((evalBlock ops v).update ctl 1) 154=_
      simp [ops,charge,light,evalBlock,Named.Op.lower,bank,Op.eval,v1,vl,vr,Finsupp.update_apply,show ctl=256 by rfl,add_comm,add_left_comm]

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
