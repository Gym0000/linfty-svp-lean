import LinftySVP.Layered.Impl.Terminal.RadixDirectory

/-! Count one sorted run, comparing signed keys and testing combined IDs
against the left-list length. The count loop reads at most the remaining
number of records for any choice of reduction selector. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
open Algorithm Structured Kit Termination Search.Terminal

def probe : Ops := Machine.keyAt 147 146 143 ++ [.sub 147 147 142,.mul 147 147 147]
def identify : Ops := Machine.idAt 148 146 143 ++ [.sub 149 150 148]
def advance : Ops := [.add 143 143 Machine.one,.sub 145 141 143]
def matchArm := Machine.seqs [block identify,.ifPos 149 (.atom (.add 144 144 Machine.one)) .skip,block advance]
def body := Machine.seqs [block probe,.ifPos 147 (Machine.set 145 0) matchArm]
def regs : Finset ℕ := {143,144,145,147,148,149,235,ctl}

structure Bank (recBase total left i counter : ℕ) (key : ℤ) (m : Memory) : Prop where
  records : m 146=recBase
  limit : m 141=total
  leftCount : m 150=left
  index : m 143=i
  leftSeen : m 144=counter
  saved : m 142=key
  one : m 241=1
  two : m 242=2

def front (key : ℤ) (xs : List Radix.Record) := xs.takeWhile (fun x => decide (x.key=key))
def leftCount (l : ℕ) (xs : List Radix.Record) := (xs.filter (fun x => decide (x.id<(l : ℤ)))).length

private theorem probe_path {r T l i c : ℕ} {key : ℤ} {m : Memory} (s : Bank r T l i c key m)
    (x : Radix.Record) (stored : m (r+2*i)=x.key) (low : 257<r) :
    let u := evalBlock probe m
    RawPath (block probe) m u 5 ∧ SameOutside ({147,235}:Finset ℕ) m u ∧ (0 < u 147 ↔ x.key≠key) := by
  have ptr : ((r : ℤ)+(i : ℤ)*2).toNat=r+2*i := by omega
  have no : r+2*i≠235 := by omega
  refine ⟨raw_block _ _ (by decide),block_frame _ _ (by decide),?_⟩
  simp [probe,Machine.keyAt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,s.index,s.records,s.two,s.saved,
    stored,ptr,no,mul_self_pos,sub_eq_zero]

private theorem matched {r T l i c : ℕ} {K : ℤ} {m : Memory} (s : Bank r T l i c K m)
    (x : Radix.Record) (stored : m (r+2*i+1)=x.id) (low : 257<r) :
    ∃ u k, RawPath matchArm m u k ∧ k ≤ 10 ∧ SameOutside regs m u ∧
      Bank r T l (i+1) (c+if x.id<(l : ℤ) then 1 else 0) K u ∧ u 145=(T : ℤ)-(i+1 : ℕ) := by
  let v := evalBlock identify m
  have p := raw_block identify m (by decide)
  have f := block_frame (D := {148,149,235}) identify m (by decide)
  have ptr : ((r : ℤ)+(i : ℤ)*2+1).toNat=r+2*i+1 := by omega
  have no : r+2*i+1≠235 := by omega
  have test : v 149=(l : ℤ)-x.id := by
    simp [v,identify,Machine.idAt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,s.index,s.one,
      s.two,s.records,ptr,no,stored,s.leftCount]
  have cnt : v 144=c := (f 144 (by decide)).trans s.leftSeen
  have one : v 241=1 := (f 241 (by decide)).trans s.one
  have arm : ∃ w k, RawPath (.ifPos 149 (.atom (.add 144 144 Machine.one)) .skip) v w k ∧ k ≤ 3 ∧
      SameOutside ({144,ctl}:Finset ℕ) v w ∧ w 144=((c+if x.id<(l : ℤ) then 1 else 0 : ℕ) : ℤ) := by
    by_cases small : x.id<(l : ℤ)
    · have inc := RawPath.atom v (.add (144 : Fin 256) 144 Machine.one) (by intro d h; cases h)
      exact ⟨_,2,.yes (r := (149 : Fin 256)) (by change 0 < v 149; omega) inc,by decide,
        (SameOutside.refl _ _).update (a := 144) (by simp) _,by simp [Named.Op.lower,bank,Op.eval,cnt,one,small]⟩
    · exact ⟨_,3,.no (r := (149 : Fin 256)) (by change ¬0 < v 149; omega) (.skip _),le_rfl,
        (SameOutside.refl _ v).update (by simp) 1,by simp [Finsupp.update_apply,show ctl=256 by rfl,cnt,small]⟩
  obtain ⟨w,k,branch,b,g,res⟩ := arm
  have fg := f.union_trans g
  have idx : w 143=i := (fg 143 (by decide)).trans s.index
  have ones : w 241=1 := (fg 241 (by decide)).trans s.one
  have top : w 141=T := (fg 141 (by decide)).trans s.limit
  let u := evalBlock advance w
  have h := block_frame (D := {143,145}) advance w (by decide)
  have all := (fg.union_trans h).mono (by decide : _ ⊆ regs)
  have next : u 143=((i+1 : ℕ) : ℤ) ∧ u 145=(T : ℤ)-(i+1 : ℕ) := by
    simp [u,advance,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,idx,top,ones]
  exact ⟨u,_,p.seq (branch.seq ((raw_block _ _ (by decide)).seq (.skip u))),by change 5+(k+(2+0)) ≤ 10; omega,all,
    ⟨(all 146 (by decide)).trans s.records,(all 141 (by decide)).trans s.limit,(all 150 (by decide)).trans s.leftCount,
      next.1,(h 144 (by decide)).trans res,(all 142 (by decide)).trans s.saved,(all 241 (by decide)).trans s.one,
      (all 242 (by decide)).trans s.two⟩,next.2⟩

theorem loop (xs : List Radix.Record) {r T l i c : ℕ} {K : ℤ} {m : Memory} (s : Bank r T l i c K m)
    (total : i+xs.length=T) (low : 257<r) (data : Sort.Pairs m (r+2*i) xs) (guard : 0 < m 145 ↔ xs≠[]) :
    ∃ u k, RawPath (.whilePos 145 body) m u k ∧ k ≤ 21*xs.length+3 ∧ SameOutside regs m u ∧
      u 143=((i+(front K xs).length : ℕ) : ℤ) ∧ u 144=((c+leftCount l (front K xs) : ℕ) : ℤ) := by
  induction xs generalizing i c m with
  | nil =>
    refine ⟨_,3,.done (r := (145 : Fin 256)) (fun h => guard.mp h rfl),by simp,(SameOutside.refl _ m).update (by decide) 1,?_,?_⟩
    · simpa [front,Finsupp.update_apply,show ctl=256 by rfl] using s.index
    · simpa [front,leftCount,Finsupp.update_apply,show ctl=256 by rfl] using s.leftSeen
  | cons x xs ih =>
    let v := evalBlock probe m
    obtain ⟨head,f,test⟩ := probe_path s x data.1 low
    have on := guard.mpr (List.cons_ne_nil _ _)
    have bank : Bank r T l i c K v := ⟨(f 146 (by decide)).trans s.records,(f 141 (by decide)).trans s.limit,
      (f 150 (by decide)).trans s.leftCount,(f 143 (by decide)).trans s.index,(f 144 (by decide)).trans s.leftSeen,
      (f 142 (by decide)).trans s.saved,(f 241 (by decide)).trans s.one,(f 242 (by decide)).trans s.two⟩
    by_cases eq : x.key=K
    · obtain ⟨t,k,yes,b,g,nxt,flag⟩ := matched bank x ((f _ (by simp; omega)).trans data.2.1) low
      let u := (t.update ctl 1).update ctl 1
      have wrap (j : ℕ) (h : j≠256) : u j=t j := by simp [u,Finsupp.update_apply,show ctl=256 by rfl,h]
      have nw : Bank r T l (i+1) (c+if x.id<(l : ℤ) then 1 else 0) K u := by
        obtain ⟨a,b,c,d,e,f,g,h⟩ := nxt; constructor <;> simp [u,Finsupp.update_apply,show ctl=256 by rfl, *]
      have fr : SameOutside regs m u := (((f.mono (by decide)).trans g).update (by decide) 1).update (by decide) 1
      have ix : r+2*i+2=r+2*(i+1) := by omega
      have gt : 0 < u 145 ↔ xs≠[] := by
        rw [wrap 145 (by decide),flag,← List.length_pos_iff]; simp only [List.length_cons] at total; omega
      obtain ⟨out,j,tail,bt,keep,idx,count⟩ := ih nw (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using total) (ix ▸ (data.2.2.keep
        (fun j hi _ => fr j (by simp [regs,show ctl=256 by rfl]; omega)))) gt
      have active := (RawPath.no (r := (147 : Fin 256)) (a := Machine.set 145 0) (fun h => test.mp h eq) yes)
      refine ⟨out,_,.more (r := (145 : Fin 256)) on (head.seq (active.seq (.skip _))) tail,
        by simp only [List.length_cons,Nat.mul_succ]; omega,fr.trans keep,?_,?_⟩
      · simpa [front,eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using idx
      · by_cases lt : x.id<(l : ℤ) <;> simpa [front,leftCount,eq,List.filter_cons,lt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count
    · have fail := RawPath.atom v (.const (145 : Fin 256) 0) (by intro d hd; cases hd)
      let y := (v.update 145 0).update ctl 1
      have arm := (RawPath.yes (r := (147 : Fin 256)) (b := matchArm) (test.mpr eq) fail).seq (.skip _)
      have tail := RawPath.done (r := (145 : Fin 256)) (b := body) (m := y) (by simp [y,Finsupp.update_apply,show ctl=256 by rfl])
      have run := RawPath.more (r := (145 : Fin 256)) on (head.seq arm) tail
      refine ⟨_,_,run,by simp only [List.length_cons,Nat.mul_succ]; omega,
        (((f.mono (by decide : _ ⊆ regs)).update (a := 145) (by decide) 0).update (by decide) 1).update (by decide) 1,?_,?_⟩
      · simpa [y,Finsupp.update_apply,show ctl=256 by rfl,front,eq] using bank.index
      · simpa [y,Finsupp.update_apply,show ctl=256 by rfl,front,leftCount,eq] using bank.leftSeen

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
