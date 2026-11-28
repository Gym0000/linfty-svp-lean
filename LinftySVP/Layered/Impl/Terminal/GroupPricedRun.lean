import LinftySVP.Layered.Impl.Terminal.GroupPricedProbe
import LinftySVP.Layered.Impl.Terminal.GroupPricedOpen
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
open Algorithm Structured Model Kit Termination Merge Search.Terminal
open private Priced.id_read from LinftySVP.Layered.Impl.Terminal.GroupPricedProbe
open private GroupCount.matched from LinftySVP.Layered.Impl.Terminal.GroupCountRaw
open private difference_word from LinftySVP.Layered.Impl.Merge.Rank

theorem match_cell {w : Window} {r T l i c id : ℕ} {K : ℤ} {m : Memory} (s : Bank r T l i c K m) (x : Radix.Record)
    (store : m (r+2*i+1)=x.id) (natural : x.id=(id : ℤ)) (low : 257 < r)
    (area : r+2*T ≤ w.hi) (left : l ≤ T) (used : c ≤ i) (active : i < T) (validID : id < T) :
    ∃ u k, Steps w matchArm m u k ∧ k ≤ 10 ∧ SameOutside regs m u ∧
      Bank r T l (i+1) (c+if x.id<(l : ℤ) then 1 else 0) K u ∧ u 145=(T : ℤ)-(i+1 : ℕ) := by
  have room : 256 < w.hi := by omega
  obtain ⟨read,f,sign⟩ := Priced.id_read (w := w) s (store.trans natural) low (by omega) (by omega) (by omega)
  let t := evalBlock identify m
  have cw : addressBits c ≤ (w.env 0).width := Rank.address_word w (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have value : t 144=(c : ℤ) := (f 144 (by decide)).trans s.leftSeen
  have lit : t 241=1 := (f 241 (by decide)).trans s.one
  have wd : bits (t 149) ≤ (w.env 0).width := sign ▸ difference_word w (by omega : l ≤ w.hi) (by omega : id ≤ w.hi)
  let pick : Text := .ifPos 149 (.atom (.add 144 144 Machine.one)) .skip
  have tested : ∃ v k, Steps w pick t v k ∧ k ≤ 3 ∧ SameOutside ({144,ctl}:Finset ℕ) t v := by
    by_cases on : 0 < t 149
    · have add : Steps w (.atom (.add 144 144 Machine.one)) t (t.update 144 ((c+1 : ℕ):ℤ)) 1 := by
        simpa [Named.Op.lower,bank,Op.eval,value,lit] using Steps.atom (w := w) (m := t) (.add (144 : Fin 256) 144 Machine.one)
          (by intro r h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,value,lit,cw,one]; omega)
      exact ⟨_,_,Steps.ifTrue (r := (149 : Fin 256)) on room wd add,by decide,(SameOutside.refl _ _).update (by simp) _⟩
    · exact ⟨_,_,Steps.ifFalse (r := (149 : Fin 256)) on room wd (Steps.skip w t),by decide,(SameOutside.refl _ _).update (by simp) _⟩
  obtain ⟨v,k,branch,b,g⟩ := tested
  have fg := f.union_trans g
  have n : v 141=(T : ℤ) := (fg 141 (by decide)).trans s.limit
  have c1 : v 241=1 := (fg 241 (by decide)).trans s.one
  let tr : List Words.Instruction := [.add 143 143 241 i 1,.sub 145 141 143 T (i+1)]
  have ok : Words.valid w {143,145} tr v := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,(fg 143 (by decide)).trans s.index,n,c1] <;> omega
  have safe := (Words.trace room ok).1
  change safeBlock w advance v at safe
  let u := evalBlock advance v
  have physical : Steps w matchArm m u (5+(k+(2+0))) := read.seq (branch.seq ((Steps.block _ safe).seq (Steps.skip w u)))
  obtain ⟨y,j,raw,_,post⟩ := GroupCount.matched s x store low
  obtain ⟨_,path⟩ := raw.realize
  have same := ReduceBasis.ArrayKernel.uniqueMemory physical path
  exact ⟨u,_,physical,by omega,same.symm ▸ post⟩

theorem scan {w : Window} (xs : List Radix.Record) {r T l i c : ℕ} {K : ℤ} {m : Memory} (s : Bank r T l i c K m)
    (total : i+xs.length=T) (low : 257<r) (data : Sort.Pairs m (r+2*i) xs) (guard : 0 < m 145 ↔ xs≠[])
    (B : ℕ) (wide : 2*(B+1) ≤ (w.env 0).width) (keys : bits K ≤ B)
    (records : ∀ x ∈ xs, bits x.key ≤ B ∧ ∃ id : ℕ, x.id=(id : ℤ) ∧ id < T)
    (capacity : r+2*T ≤ w.hi) (left : l ≤ T) (seen : c ≤ i) (gw : bits (m 145) ≤ (w.env 0).width) :
    ∃ u k, Steps w (.whilePos 145 body) m u k ∧ k ≤ 21*(front K xs).length+13 ∧ SameOutside regs m u ∧
      u 143=((i+(front K xs).length : ℕ) : ℤ) ∧ u 144=((c+leftCount l (front K xs) : ℕ) : ℤ) := by
  have top : ctl < w.hi := by change 256 < w.hi; omega
  induction xs generalizing i c m with
  | nil =>
    refine ⟨_,3,Steps.whileDone (r := (145 : Fin 256)) (fun h => guard.mp h rfl) top gw,by simp [front],(SameOutside.refl _ m).update (by decide) 1,?_,?_⟩
    · simpa [front,Finsupp.update_apply,show ctl=256 by rfl] using s.index
    · simpa [front,leftCount,Finsupp.update_apply,show ctl=256 by rfl] using s.leftSeen
  | cons x xs ih =>
    let v := evalBlock probe m
    have index : i < T := by simp only [List.length_cons] at total; omega
    obtain ⟨kw,id,word,hid⟩ := records x List.mem_cons_self
    obtain ⟨head,f,test,ww⟩ := probe_cell (w := w) s x data.1 low (by omega) kw keys wide
    have on := guard.mpr (List.cons_ne_nil _ _)
    have bank : Bank r T l i c K v := ⟨(f 146 (by decide)).trans s.records,(f 141 (by decide)).trans s.limit,
      (f 150 (by decide)).trans s.leftCount,(f 143 (by decide)).trans s.index,(f 144 (by decide)).trans s.leftSeen,
      (f 142 (by decide)).trans s.saved,(f 241 (by decide)).trans s.one,(f 242 (by decide)).trans s.two⟩
    by_cases eq : x.key=K
    · obtain ⟨t,k,yes,b,g,nxt,flag⟩ := match_cell (w := w) bank x ((f _ (by simp; omega)).trans data.2.1) word low capacity left seen index hid
      let u := (t.update ctl 1).update ctl 1
      have wrap (j : ℕ) (h : j≠256) : u j=t j := by simp [u,Finsupp.update_apply,show ctl=256 by rfl,h]
      have nw : Bank r T l (i+1) (c+if x.id<(l : ℤ) then 1 else 0) K u := by
        obtain ⟨a,b,c,d,e,f,g,h⟩ := nxt; constructor <;> simp [u,Finsupp.update_apply,show ctl=256 by rfl, *]
      have fr : SameOutside regs m u := (((f.mono (by decide)).trans g).update (by decide) 1).update (by decide) 1
      have ix : r+2*i+2=r+2*(i+1) := by omega
      have gt : 0 < u 145 ↔ xs≠[] := by
        rw [wrap 145 (by decide),flag,← List.length_pos_iff]; simp only [List.length_cons] at total; omega
      have nextW : bits (u 145) ≤ (w.env 0).width := by
        rw [wrap 145 (by decide),flag,← Nat.cast_sub (show i+1 ≤ T from index)]
        exact Rank.address_word w (by omega)
      have nextCount : c+(if x.id<(l : ℤ) then 1 else 0) ≤ i+1 := by split <;> omega
      obtain ⟨out,j,tail,bt,keep,idx,count⟩ := ih nw (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using total) (ix ▸ (data.2.2.keep
        (fun j hi _ => fr j (by simp [regs,show ctl=256 by rfl]; omega)))) gt (fun v h => records v (List.mem_cons_of_mem x h)) nextCount nextW
      have active := (Steps.ifFalse (r := (147 : Fin 256)) (a := Machine.set 145 0) (fun h => test.mp h eq) top ww yes)
      refine ⟨out,_,Steps.whileMore (r := (145 : Fin 256)) on top gw (head.seq (active.seq (Steps.skip w _))) tail,
        by simp [front,eq,Nat.mul_succ] at bt ⊢; omega,fr.trans keep,?_,?_⟩
      · simpa [front,eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using idx
      · by_cases lt : x.id<(l : ℤ) <;> simpa [front,leftCount,eq,List.filter_cons,lt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count
    · have fail : Steps w (Machine.set 145 0) v (v.update 145 0) 1 := by
        simpa [Machine.set,Named.Op.lower,Main.bank,Op.eval] using Steps.atom (w := w) (m := v) (.const (145 : Fin 256) 0) (by intro d hd; cases hd)
          (by simp [safeOp,Named.Op.lower,Main.bank,Op.instruction,memoryAddresses,operands,show bits 0=0 by rfl]; omega)
      let y := (v.update 145 0).update ctl 1
      have arm := (Steps.ifTrue (r := (147 : Fin 256)) (b := matchArm) (test.mpr eq) top ww fail).seq (Steps.skip w _)
      have z : y 145=0 := by simp [y,Finsupp.update_apply,show ctl=256 by rfl]
      have tail := Steps.whileDone (r := (145 : Fin 256)) (body := body) (m := y) (by change ¬0 < y 145; omega) top
        (show bits (y 145) ≤ _ from z ▸ Nat.zero_le _)
      have run := Steps.whileMore (r := (145 : Fin 256)) on top gw (head.seq arm) tail
      refine ⟨_,_,run,by simp [front,eq],
        (((f.mono (by decide : _ ⊆ regs)).update (a := 145) (by decide) 0).update (by decide) 1).update (by decide) 1,?_,?_⟩
      · simpa [y,Finsupp.update_apply,show ctl=256 by rfl,front,eq] using bank.index
      · simpa [y,Finsupp.update_apply,show ctl=256 by rfl,front,leftCount,eq] using bank.leftSeen

theorem describe_run {w : Window} {m : Memory} {s n first len ls T B : ℕ} (sp : m 244=s) (low : 257 < s)
    (start : m 140=first) (stop : m 143=((first+len : ℕ):ℤ)) (left : m 144=ls) (pitch : m 156=((2^n : ℕ):ℤ))
    (one : m 241=1) (pos : 0 < len) (parts : ls ≤ len) (total : first+len ≤ T) (room : T ≤ w.hi)
    (area : s+23 < w.hi) (pitchW : (2^n).size ≤ B) (tw : T.size ≤ B) (wide : 2*B+2 ≤ (w.env 0).width) :
    let u := evalBlock describe m
    Steps w (block describe) m u 18 ∧ bits (u 155) ≤ (w.env 0).width := by
  let k := len-1
  let sq : ℤ := (k : ℤ)*k
  let tr : List Signed.Line := [.add 151 140 144 first ls,.sub 152 143 140 (first+len : ℕ) first,.sub 153 152 144 len ls,
    .sub 154 152 241 len 1,.mul 154 154 154 k k,.sub 155 156 154 (2^n : ℕ) sq]
  have sumWord : bits ((first : ℤ)+len) ≤ (w.env 0).width := by simpa only [← Nat.cast_add] using Rank.address_word w (total.trans room)
  have word (q : ℕ) (h : q ≤ T) : addressBits q ≤ (w.env 0).width := Rank.address_word w (h.trans room)
  have fw := word first (by omega); have lw := word ls (by omega); have lenW := word len (by omega)
  have kb : bits (k : ℤ) ≤ B := (Nat.size_le_size ((Nat.sub_le ..).trans (by omega : len ≤ T))).trans tw
  have ksmall : addressBits k ≤ (w.env 0).width := word k ((Nat.sub_le ..).trans (by omega))
  have pw : bits ((2^n : ℕ):ℤ) ≤ B := pitchW
  have square : bits sq ≤ 2*B := (Random.bits_mul_le (k : ℤ) k).trans (by omega)
  have neg := Random.bits_sub_le ((2^n : ℕ):ℤ) sq (pw.trans (by omega : B ≤ 2*B)) square
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have vp : addressBits (2^n) ≤ (w.env 0).width := pitchW.trans (by omega)
  have ks : ((k : ℕ):ℤ)=(len : ℤ)-1 := by simp [k,Nat.cast_sub (show 1 ≤ len by omega)]
  have valid : Signed.valid w mathRegs tr m := by
    dsimp only [sq] at square
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,mathRegs,start,stop,left,pitch,one,fw,lw,lenW,sumWord,ksmall,vp,w1,sq,ks] at * <;> omega
  obtain ⟨safe,f,replay⟩ := Signed.trace (by omega) valid
  change safeBlock w groupMath m at safe; change writesIn mathRegs groupMath m at f; change evalBlock groupMath m=_ at replay
  let t := evalBlock groupMath m
  have fr := evalBlock_frame f
  have out : t 151=((first+ls : ℕ):ℤ) ∧ t 155=((2^n : ℕ):ℤ)-sq := by
    dsimp only [t]; rw [replay]
    simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply]
  have old := (fr 140 (by decide)).trans start; have end_ := (fr 143 (by decide)).trans stop
  have ok : ∀ e ∈ fields, e.2.val≠245 ∧ s+e.1 < w.hi ∧ bits (t e.2.val) ≤ (w.env 0).width := by
    intro e he; simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> dsimp <;> refine ⟨by decide,by omega,?_⟩
    · exact old ▸ Rank.address_word w (by omega : first ≤ w.hi)
    · exact out.1 ▸ Rank.address_word w (by omega : first+ls ≤ w.hi)
    · exact end_ ▸ Rank.address_word w (total.trans room)
    · exact end_ ▸ Rank.address_word w (total.trans room)
  have stores := stores_path (w := w) fields t ((fr 244 (by decide)).trans sp) low ok
  have frame := (saved fields t ((fr 244 (by decide)).trans sp) low (fun e he => (ok e he).1) (by decide)).1
  rw [describe,Signed.eval_append]
  refine ⟨Sequence.blocks _ _ (Steps.block _ safe) stores,?_⟩
  rw [frame 155 (by simp [storeWrites,fields]; omega),out.2]; omega

theorem charge_branch {w : Window} {n len ls s : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (one : m 241=1) (zero : m 240=0)
    (left : m 144=ls) (right : m 153=((len-ls : ℕ):ℤ)) (size : m 152=len) (pitch : m 156=((2^n : ℕ):ℤ))
    (test : 0 < m 155 ↔ len ≤ Search.Terminal.threshold n) (word : bits (m 155) ≤ (w.env 0).width)
    (bounds : ls ≤ len) (lr : len ≤ w.hi) (pr : 2^n ≤ w.hi) (room : s+26 < w.hi) (paid : charge n len ls ≤ w.hi) :
    ∃ u k, Steps w branchCode m u k ∧ k ≤ 8 ∧ SameOutside (chooseRegs s) m u ∧
      u (s+26)=(if len ≤ Search.Terminal.threshold n then 1 else 0) ∧ u 154=(charge n len ls : ℤ) := by
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have both : ∃ u k, Steps w branchCode m u k ∧ k ≤ 8 := by
    by_cases mode : len ≤ Search.Terminal.threshold n
    · obtain ⟨save,f,_⟩ := DirectoryBank.save (w := w) (i := 26) Machine.one (by decide) sp one low room (Rank.address_word w (by omega : 1 ≤ w.hi))
      let t := evalBlock (Machine.saveSlot 26 Machine.one) m
      have l : t 144=ls := (f 144 (by simp; omega)).trans left
      have r : t 153=((len-ls : ℕ):ℤ) := (f 153 (by simp; omega)).trans right
      have lit : t 241=1 := (f 241 (by simp; omega)).trans one
      let ops : Ops := [.mul 154 144 153,.add 154 154 Machine.one]
      let tr : List Words.Instruction := [.mul 154 144 153 ls (len-ls),.add 154 154 241 (ls*(len-ls)) 1]
      have budget : 1+ls*(len-ls) ≤ w.hi := by simpa [charge,mode] using paid
      have good : Words.valid w {154} tr t := by
        simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
          Finsupp.update_apply,l,r,lit] <;> omega
      have safe := (Words.trace top good).1
      have arm := Sequence.blocks _ ops save (Steps.block ops safe)
      exact ⟨_,_,Steps.ifTrue (r := (155 : Fin 256)) (b := block heavyOps) (test.mpr mode) top word arm,by decide⟩
    · obtain ⟨save,f,_⟩ := DirectoryBank.save (w := w) (i := 26) Machine.zero (by decide) sp zero low room (Nat.zero_le _)
      let t := evalBlock (Machine.saveSlot 26 Machine.zero) m
      have l : t 152=len := (f 152 (by simp; omega)).trans size
      have r : t 156=((2^n : ℕ):ℤ) := (f 156 (by simp; omega)).trans pitch
      have lit : t 241=1 := (f 241 (by simp; omega)).trans one
      let ops : Ops := [.add 154 152 156,.add 154 154 Machine.one]
      let tr : List Words.Instruction := [.add 154 152 156 len (2^n),.add 154 154 241 (len+2^n) 1]
      have budget : 1+2^n+len ≤ w.hi := by simpa [charge,mode] using paid
      have good : Words.valid w {154} tr t := by
        simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
          Finsupp.update_apply,l,r,lit] <;> omega
      have safe := (Words.trace top good).1
      have arm := Sequence.blocks _ ops save (Steps.block ops safe)
      exact ⟨_,_,Steps.ifFalse (r := (155 : Fin 256)) (a := block cheapOps) (fun h => mode (test.mp h)) top word arm,by decide⟩
  obtain ⟨u,k,run,cost⟩ := both
  obtain ⟨v,j,raw,_,out⟩ := branch_path sp low one zero left right size pitch test
  obtain ⟨_,physical⟩ := raw.realize
  have eq := ReduceBasis.ArrayKernel.uniqueMemory run physical
  exact ⟨u,k,run,cost,eq.symm ▸ out⟩

theorem bill_run {w : Window} {s cost fee : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (value : m 154=cost)
    (price : m (s+8)=fee) (one : m 241=1) (room : s+27 < w.hi) (work : cost ≤ w.hi)
    (rate : fee ≤ w.hi) (total : cost*fee ≤ w.hi) : Steps w (block billOps) m (evalBlock billOps m) 12 := by
  let tr : List Words.Instruction := [.lit 245 8,.add 245 244 245 s 8,.load 157 245 (s+8) fee,.mul 154 154 157 cost fee,
    .lit 245 27,.add 245 244 245 s 27,.store 245 154 (s+27) (cost*fee),.lit 245 4,.add 245 244 245 s 4,
    .store 245 241 (s+4) 1,.lit 4 1,.lit 25 0]
  have checked : Words.valid w (billWrites s) tr m := by
    simp (disch := omega) [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,billWrites,sp,value,price,one] <;> omega
  exact Steps.block _ (Words.trace (by change 256 < w.hi; omega) checked).1

open private Machine.countGroup from LinftySVP.Layered.Impl.Terminal.Next
open private GroupCount.root from LinftySVP.Layered.Impl.Terminal.GroupReservation

structure Limits (w : Window) (s n T L src fee B : ℕ) : Prop where
  spill : s+44 ≤ w.hi
  source : src+2*T ≤ w.hi
  left : L ≤ T
  rate : fee ≤ w.hi
  positive : 0 < fee
  pitch : 2^n ≤ w.hi
  pitchBits : (2^n).size ≤ B
  countBits : T.size ≤ B
  width : 2*(B+2) ≤ (w.env 0).width
  bill : ∀ len l, 0 < len → len ≤ T → l ≤ len → GroupCount.charge n len l*fee ≤ w.hi

def Values (_w : Window) (T B : ℕ) (rs : List Radix.Record) := ∀ x ∈ rs, bits x.key ≤ B ∧ ∃ id : ℕ, x.id=(id : ℤ) ∧ id < T

theorem count_group {w : Window} {s n i T L r fee : ℕ} {m : Memory} (x : Radix.Record) (xs : List Radix.Record)
    (st : Start s n i T L r fee m) (len : i+(x::xs).length=T) (low : 257<s) (lower : 257<r)
    (data : Sort.Pairs m (r+2*i) (x::xs)) {B : ℕ} (env : Limits w s n T L r fee B)
    (values : Values w T B (x::xs)) :
    let run := front x.key (x::xs)
    ∃ u k, Steps w Machine.countGroup m u k ∧ k ≤ 21*run.length+57 ∧ SameOutside (groupWrites s) m u ∧
      Ready s n i run.length (leftCount L run) fee u := by
  intro run
  obtain ⟨_,f,start,flag⟩ := GroupCount.root st lower data
  have area := env.source; have space := env.spill; have wide := env.width; have ll := env.left; have pit := env.pitch
  have tt : T ≤ w.hi := by omega
  have good : i < T := by simp only [List.length_cons] at len; omega
  have key := (values x List.mem_cons_self).1
  have init := root_header (w := w) st data.1 lower (by omega) (key.trans (by omega))
  have stored := data.keep (fun j hi _ => f _ (by simp; omega))
  obtain ⟨v,k₁,scan,b,g,cursor,cnt⟩ := scan (w := w) (x::xs) start len lower stored (by change 0 < evalBlock startOps m 145 ↔ _; rw [flag]; simp)
    B (by omega) key values area ll (Nat.zero_le _) (by rw [flag]; exact Rank.address_word w (by omega : 1 ≤ w.hi))
  have fg := f.union_trans g
  have bank (j : ℕ) (ne : j ∉ ({142,143,144,145,235}:Finset ℕ) ∪ regs) := fg j ne
  change v 144=((0+leftCount L run : ℕ) : ℤ) at cnt
  rw [Nat.zero_add] at cnt
  have pos : 0 < run.length := by simp [run,front]
  have bound : leftCount L run ≤ run.length := List.length_filter_le ..
  have high (a : ℕ) (lo : 256 < a) := bank a (by simp [regs,show ctl=256 by rfl]; omega)
  have sp := (bank 244 (by decide)).trans st.constants.spill
  have lit := (bank 241 (by decide)).trans st.constants.one
  have span := (List.takeWhile_sublist (fun y : Radix.Record => decide (y.key=x.key)) (l := x::xs)).length_le
  change run.length ≤ (x::xs).length at span
  have next : i+run.length ≤ T := by omega
  have idx := (bank 140 (by decide)).trans st.current
  have pitch := (bank 156 (by decide)).trans st.pitch
  change v 143=((i+run.length : ℕ):ℤ) at cursor
  obtain ⟨desc,word⟩ := describe_run (w := w) sp low idx cursor cnt pitch lit pos bound next tt (by omega) env.pitchBits env.countBits (by omega)
  obtain ⟨_,h,group,sz,right,test⟩ := described sp low idx cursor cnt pitch lit pos bound
  have billBound := env.bill run.length (leftCount L run) pos (by omega) bound
  have work := (Nat.le_mul_of_pos_right (charge n run.length (leftCount L run)) env.positive).trans billBound
  have reg (a : ℕ) (ha : a ≤ 244) (ne : a ∉ mathRegs) := h a (by simp [storeWrites,fields,ne]; omega)
  obtain ⟨u,k₂,br,b₂,f₂,light,charge⟩ := charge_branch (w := w) ((reg 244 (by decide) (by decide)).trans sp) low
    ((reg 241 (by decide) (by decide)).trans lit) ((reg 240 (by decide) (by decide)).trans ((bank 240 (by decide)).trans st.constants.zero))
    ((reg 144 (by decide) (by decide)).trans cnt) right sz ((reg 156 (by decide) (by decide)).trans ((bank 156 (by decide)).trans st.pitch)) test word bound (by omega) pit (by omega) work
  have old (j : ℕ) (hi : j ≤ 244) (ne : j≠154) := f₂ j (by simp [chooseRegs,show ctl=256 by rfl]; omega)
  have kept := (fg.union_trans h).union_trans f₂
  have price : u (s+8)=fee := (kept _ (by simp [fields,storeWrites,chooseRegs,mathRegs,regs,show ctl=256 by rfl]; omega)).trans st.rate
  have last := bill_run (w := w) ((old 244 (by decide) (by decide)).trans ((reg 244 (by decide) (by decide)).trans sp))
    low charge price ((old 241 (by decide) (by decide)).trans ((reg 241 (by decide) (by decide)).trans lit))
    (by omega) work env.rate billBound
  let u' := evalBlock billOps u
  have full : Steps w Machine.countGroup m u' (6+(k₁+(18+(k₂+(12+0))))) := init.seq (scan.seq (desc.seq (br.seq (last.seq (Steps.skip w u')))))
  obtain ⟨z,q,raw,_,rest⟩ := GroupCount.count_group x xs st len low lower data
  obtain ⟨_,physical⟩ := raw.realize
  have eq := ReduceBasis.ArrayKernel.uniqueMemory full physical
  change k₁ ≤ 21*run.length+13 at b
  exact ⟨u',_,full,by omega,eq.symm ▸ rest⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
