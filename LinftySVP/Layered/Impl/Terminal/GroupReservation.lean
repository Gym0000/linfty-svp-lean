import LinftySVP.Layered.Impl.Terminal.GroupChargeRaw
import LinftySVP.Layered.Impl.Terminal.FirstPrices

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
open Algorithm Structured Model Kit Termination Search.Terminal
open private Machine.countGroup from LinftySVP.Layered.Impl.Terminal.Next

def startOps := Machine.keyAt 142 146 140 ++ [Machine.mov 143 140,.const 144 0,.const 145 1]
def priceOps : Ops := [.mul 154 154 157]
def priceFields : List Save := [(27,154),(4,Machine.one)]
def billOps := Machine.loadSlot 157 Machine.Slot.fee ++ priceOps ++ stores priceFields ++ [.const 4 1,.const 25 0]
def billWrites (s : ℕ) := ({4,25,154,157,245}:Finset ℕ) ∪ {s+4,s+27}

theorem bill {s cost fee : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (value : m 154=cost)
    (price : m (s+8)=fee) (one : m 241=1) :
    let u := evalBlock billOps m
    RawPath (block billOps) m u 12 ∧ SameOutside (billWrites s) m u ∧ u (s+27)=((cost*fee : ℕ) : ℤ) ∧
      u (s+4)=1 ∧ u 4=1 ∧ u 25=0 := by
  obtain ⟨f,rate⟩ := raw_loadSlot 157 8 s m sp low
  let x := evalBlock (Machine.loadSlot 157 8) m
  have pr : x 157=fee := rate.trans price
  have cr : x 154=cost := (f 154 (by decide)).trans value
  let y := evalBlock priceOps x
  have total : y 154=((cost*fee : ℕ) : ℤ) := by simp [y,priceOps,evalBlock,Named.Op.lower,bank,Op.eval,pr,cr]
  have fg := f.union_trans (block_frame (D := {154}) priceOps x (by decide))
  have valid : ∀ e ∈ priceFields, e.2.val≠245 := by intro e h; simp [priceFields] at h; rcases h with rfl|rfl <;> decide
  obtain ⟨h,out⟩ := saved priceFields y ((fg 244 (by decide)).trans sp) low valid (by decide)
  let z := evalBlock (stores priceFields) y
  let ops : Ops := [.const 4 1,.const 25 0]
  have last := block_frame (D := {4,25}) ops z (by decide)
  let v := evalBlock ops z
  have val : v 4=1 ∧ v 25=0 := by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have eqn : evalBlock billOps m=v := by rw [billOps,Merge.Signed.eval_append,Merge.Signed.eval_append,Merge.Signed.eval_append]
  refine ⟨raw_block _ _ (by decide),eqn.symm ▸ (((fg.union_trans h).union_trans last).mono ?_),?_,?_,eqn.symm ▸ val⟩
  · intro i h; simp [storeWrites,priceFields,billWrites] at h ⊢; tauto
  · rw [eqn]; exact (last _ (by simp)).trans ((out (27,154) (by decide)).trans total)
  · rw [eqn]; exact (last _ (by simp; omega)).trans ((out (4,Machine.one) (by decide)).trans ((fg 241 (by decide)).trans one))

structure Start (s n first total left base fee : ℕ) (m : Memory) : Prop where
  constants : Bootstrap.Restored s m
  current : m 140=first
  totalReg : m 141=total
  leftReg : m 150=left
  source : m 146=base
  pitch : m 156=((2^n : ℕ) : ℤ)
  rate : m (s+8)=fee

structure Ready (s n first len ls fee : ℕ) (u : Memory) : Prop where
  group_ : Group s first len ls u
  light : u (s+26)=(if len≤Search.Terminal.threshold n then 1 else 0)
  price : u (s+27)=((charge n len ls*fee : ℕ) : ℤ)
  phase : u (s+4)=1
  active : u 4=1
  status : u 25=0

def groupRegs : Finset ℕ := regs ∪ mathRegs ∪ {142,154,157,245,4,25}
def groupWrites (s : ℕ) := groupRegs ∪ {s+21,s+22,s+23,s+20,s+26,s+27,s+4}

private theorem root {s n i T L r fee : ℕ} {m : Memory} {x : Radix.Record} {xs}
    (st : Start s n i T L r fee m) (low : 257<r) (data : Sort.Pairs m (r+2*i) (x::xs)) :
    let u := evalBlock startOps m
    RawPath (block startOps) m u 6 ∧ SameOutside ({142,143,144,145,235}:Finset ℕ) m u ∧ Bank r T L i 0 x.key u ∧ u 145=1 := by
  have keep := block_frame (D := {142,143,144,145,235}) startOps m (by decide)
  have addr : ((r : ℤ)+(i : ℤ)*2).toNat=r+2*i := by omega
  let u := evalBlock startOps m
  have head : u 142=x.key ∧ u 143=i ∧ u 144=0 ∧ u 145=1 := by
    simp [u,startOps,Machine.mov,Machine.keyAt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      st.current,st.source,st.constants.zero,st.constants.two,addr,show r+2*i≠235 by omega,data.1]
  exact ⟨raw_block _ _ (by decide),keep,⟨(keep 146 (by decide)).trans st.source,(keep 141 (by decide)).trans st.totalReg,
    (keep 150 (by decide)).trans st.leftReg,head.2.1,head.2.2.1,head.1,(keep 241 (by decide)).trans st.constants.one,
    (keep 242 (by decide)).trans st.constants.two⟩,head.2.2.2⟩

theorem count_group {s n i T L r fee : ℕ} {m : Memory} (x : Radix.Record) (xs : List Radix.Record)
    (st : Start s n i T L r fee m) (len : i+(x::xs).length=T) (low : 257<s) (lower : 257<r)
    (data : Sort.Pairs m (r+2*i) (x::xs)) :
    let run := front x.key (x::xs)
    ∃ u k, RawPath Machine.countGroup m u k ∧ k ≤ 21*(x::xs).length+47 ∧ SameOutside (groupWrites s) m u ∧
      Ready s n i run.length (leftCount L run) fee u := by
  intro run
  obtain ⟨init,f,start,flag⟩ := root st lower data
  have stored := data.keep (fun j hi _ => f _ (by simp; omega))
  obtain ⟨v,k₁,scan,b,g,cursor,cnt⟩ := loop (x::xs) start len lower stored (by change 0 < evalBlock startOps m 145 ↔ _; rw [flag]; simp)
  have fg := f.union_trans g
  have bank (j : ℕ) (ne : j ∉ ({142,143,144,145,235}:Finset ℕ) ∪ regs) := fg j ne
  change v 144=((0+leftCount L run : ℕ) : ℤ) at cnt
  rw [Nat.zero_add] at cnt
  have high (a : ℕ) (lo : 256 < a) := bank a (by simp [regs,show ctl=256 by rfl]; omega)
  have sp := (bank 244 (by decide)).trans st.constants.spill
  have lit := (bank 241 (by decide)).trans st.constants.one
  obtain ⟨desc,h,group,sz,right,test⟩ := described sp low ((bank 140 (by decide)).trans st.current) cursor cnt
    ((bank 156 (by decide)).trans st.pitch) lit (by simp [run,front]) (List.length_filter_le ..)
  have reg (a : ℕ) (ha : a ≤ 244) (ne : a ∉ mathRegs) := h a (by simp [storeWrites,fields,ne]; omega)
  obtain ⟨u,k₂,br,b₂,f₂,light,charge⟩ := branch_path ((reg 244 (by decide) (by decide)).trans sp) low
    ((reg 241 (by decide) (by decide)).trans lit) ((reg 240 (by decide) (by decide)).trans ((bank 240 (by decide)).trans st.constants.zero))
    ((reg 144 (by decide) (by decide)).trans cnt) right sz ((reg 156 (by decide) (by decide)).trans ((bank 156 (by decide)).trans st.pitch)) test
  have old (j : ℕ) (hi : j ≤ 244) (ne : j≠154) := f₂ j (by simp [chooseRegs,show ctl=256 by rfl]; omega)
  have kept := (fg.union_trans h).union_trans f₂
  have price : u (s+8)=fee := (kept _ (by simp [fields,storeWrites,chooseRegs,mathRegs,regs,show ctl=256 by rfl]; omega)).trans st.rate
  obtain ⟨last,fr,out,phase,active,status⟩ := bill ((old 244 (by decide) (by decide)).trans ((reg 244 (by decide) (by decide)).trans sp))
    low charge price ((old 241 (by decide) (by decide)).trans ((reg 241 (by decide) (by decide)).trans lit))
  let v' := evalBlock billOps u
  have kslot (j : ℕ) (up : j≤23) (ne : j≠4) := (f₂.union_trans fr) (s+j) (by simp [chooseRegs,billWrites,show ctl=256 by rfl]; omega)
  refine ⟨v',_,init.seq (scan.seq (desc.seq (br.seq (last.seq (.skip v'))))),by omega,(kept.union_trans fr).mono ?_,
    ⟨(kslot 21 (by decide) (by decide)).trans group.start,(kslot 22 (by decide) (by decide)).trans group.leftEnd,
     (kslot 23 (by decide) (by decide)).trans group.exit_,(kslot 20 (by decide) (by decide)).trans group.next⟩,
    (fr _ (by simp [billWrites]; omega)).trans light,out,phase,active,status⟩
  intro j hj
  by_cases rr : j ∈ groupRegs
  · exact Finset.mem_union_left _ rr
  · have h₁ : j ∉ ({142,143,144,145,235}:Finset ℕ) := fun e => rr ((by decide : _ ⊆ groupRegs) e)
    have h₄ : j ∉ ({245,154,ctl,4,25,157}:Finset ℕ) := fun e => rr ((by decide : _ ⊆ groupRegs) e)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h₄
    apply Finset.mem_union_right
    simp only [Finset.mem_union] at hj
    rcases hj with (((e|e)|(e|e))|e)|e
    · exact (h₁ e).elim
    · exact ((fun e => rr ((by decide : regs ⊆ groupRegs) e)) e).elim
    · exact ((fun e => rr ((by decide : mathRegs ⊆ groupRegs) e)) e).elim
    all_goals simp [storeWrites,fields,chooseRegs,billWrites] at e ⊢ <;> omega

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
