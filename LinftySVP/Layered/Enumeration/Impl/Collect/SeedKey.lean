import LinftySVP.Layered.Enumeration.Impl.Collect.SeedRecord

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical
open private Candidate.IntegerPreimage.counted from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

def keyWords {n : ℕ} (col : Fin n) : List ℤ := List.ofFn (Pi.single (M := fun _ => ℤ) col 1)

def keyWrites (dst n : ℕ) : Finset ℕ :=
  ({127,129,132,135,256}:Finset ℕ) ∪ Finset.Ico dst (dst+n)

private def KeyState {n : ℕ} (col : Fin n) (dst : ℕ) (m : Memory) (i : ℕ) (u : Memory) : Prop :=
  SameOutside (keyWrites dst n) m u ∧
  u 127 = i ∧ u 128 = col.val ∧ u 129 = (↑(n-i) : ℤ) ∧ u 132 = (↑(dst+i) : ℤ) ∧
  ∀ j : Fin n, j.val < i → u (dst+j.val) = Pi.single (M := fun _ => ℤ) col 1 j

private theorem keyGuard_path {W : Window} {n : ℕ} {col : Fin n} {i : ℕ} {u : Memory}
    (hn : n*n ≤ W.hi) (top : 257 < W.hi) (lt : i < n)
    (idx : u 127 = i) (goal : u 128 = col.val) :
    Path W ({135}:Finset ℕ) (block [.sub 135 127 128, .mul 135 135 135]) u 2
      (fun v => (0 < v 135 ↔ i ≠ col.val) ∧ bits (v 135) ≤ (W.env 0).width) := by
  let d := (i : ℤ)-col.val; have c := col.isLt
  have nle : n ≤ W.hi := (Nat.le_mul_of_pos_right n (by omega)).trans hn
  have abs : d.natAbs ≤ n := Int.ofNat_le.mp (by rw [Int.natCast_natAbs,abs_le]; dsimp [d]; omega)
  have wd : bits d ≤ (W.env 0).width := (Nat.size_le_size (abs.trans nle)).trans (addressWord W (n := W.hi) le_rfl)
  have sq : bits (d*d) ≤ (W.env 0).width := by
    change (d*d).natAbs.size ≤ _; rw [Int.natAbs_mul]
    exact (Nat.size_le_size ((Nat.mul_le_mul abs abs).trans hn)).trans (addressWord W (n := W.hi) le_rfl)
  have pos : 0 < d*d ↔ i ≠ col.val := by rw [mul_self_pos]; dsimp [d]; omega
  apply Path.block (paid := by decide)
  · collect_eval [idx,goal,wd,d]
  · collect_eval []
  · change (0 < evalBlock _ u 135 ↔ _) ∧ _
    collect_eval [idx,goal,sq,pos,d]
    all_goals simpa [d] using pos

private theorem keyStore_path {W : Window} {m : Memory} {p i n : ℕ} (col : Fin n)
    (lt : i < n) (lo : 257 < p) (hi : p < W.hi)
    (one : m 4 = 1) (zero : m 5 = 0) (ptr : m 132 = p)
    (test : 0 < m 135 ↔ i ≠ col.val) (word : bits (m 135) ≤ (W.env 0).width) :
    Path W ({p,256}:Finset ℕ) (.ifPos 135 (.atom (.store 132 5)) (.atom (.store 132 4))) m 4
      (fun u => u p = Pi.single (M := fun _ => ℤ) col 1 ⟨i,lt⟩) := by
  have ctlHi : ctl < W.hi := by rw [control_eq]; omega
  have write (r : Fin 256) (z : ℤ) (rz : m r.val = z) (zw : bits z ≤ (W.env 0).width) :
      Steps W (.atom (.store 132 r)) m (m.update p z) 1 := by
    have safe : safeOp W m ((Named.Op.store (132 : Fin 256) r).lower bank 0) := by
      collect_eval [ptr,rz,zw]
    simpa [Named.Op.lower,regAddr,Op.eval,ptr,rz] using
      Steps.atom (Named.Op.store (132 : Fin 256) r) (by intro d e; cases e) safe
  by_cases eq : i = col.val
  · exact ⟨_,4,Steps.ifFalse (r := 135) (a := .atom (.store 132 5))
      (by change ¬0 < m 135; simpa [test] using eq) ctlHi word (write 4 1 one (addressWord W (n := 1) (by omega))),
      le_rfl,((SameOutside.refl _ _).update (by simp) _).update (by simp [control_eq]) _,
      by simp [Finsupp.update_apply,show p ≠ ctl by rw [control_eq]; omega,show (⟨i,lt⟩ : Fin n) = col from Fin.ext eq]⟩
  · exact ⟨_,2,Steps.ifTrue (r := 135) (b := .atom (.store 132 4)) (test.mpr eq) ctlHi word (write 5 0 zero (Nat.zero_le _)),
      by decide,(SameOutside.refl _ _).update (by simp) _,
      by simp [Pi.single_apply,show (⟨i,lt⟩ : Fin n) ≠ col from fun e => eq (congrArg Fin.val e)]⟩

private theorem keyAdvance_path {W : Window} {n i dst : ℕ} {m : Memory}
    (lo : 257 < dst) (hi : dst+n ≤ W.hi) (lt : i < n)
    (one : m 4 = 1) (idx : m 127 = i) (left : m 129 = (↑(n-i) : ℤ))
    (ptr : m 132 = (↑(dst+i) : ℤ)) :
    Path W ({127,129,132}:Finset ℕ) (block [.add 132 132 4, .add 127 127 4, .sub 129 129 4]) m 3
      (fun u => u 127 = (↑(i+1) : ℤ) ∧ u 129 = (↑(n-(i+1)) : ℤ) ∧ u 132 = (↑(dst+(i+1)) : ℤ)) := by
  apply Path.block (paid := by decide)
  · collect_eval [one,idx,left,ptr]
  · collect_eval [one,idx,left,ptr]
  · collect_eval [one,idx,left,ptr,(by omega)]

private theorem seedKeyItem_path {W : Window} {n : ℕ} {col : Fin n} {dst i : ℕ} {m u : Memory}
    (lo : 257 < dst) (hi : dst+n ≤ W.hi) (hn : n*n ≤ W.hi) (lt : i < n)
    (one : m 4 = 1) (zero : m 5 = 0) (st : KeyState col dst m i u) :
    Path W (keyWrites dst n) seedKeyItem u 9 (KeyState col dst m (i+1)) := by
  obtain ⟨same,idx,goal,left,ptr,keys⟩ := st
  have r4 := (same 4 (by simp [keyWrites]; omega)).trans one
  have r5 := (same 5 (by simp [keyWrites]; omega)).trans zero
  obtain ⟨v,k,compare,hk,fv,flag,word⟩ := keyGuard_path hn (by omega) lt idx goal
  obtain ⟨t,j,write,hj,ft,key⟩ := keyStore_path col lt (by omega) (by omega)
    ((fv 4 (by decide)).trans r4) ((fv 5 (by decide)).trans r5) ((fv 132 (by decide)).trans ptr) flag word
  have keep (r : ℕ) (bank : r < 257) (scratch : r ≠ 135) (c : r ≠ 256) : t r = u r :=
    (ft r (by simp; omega)).trans (fv r (by simp [scratch]))
  obtain ⟨z,l,next,hl,fz,advance⟩ := keyAdvance_path lo hi lt
    ((keep 4 (by decide) (by decide) (by decide)).trans r4)
    ((keep 127 (by decide) (by decide) (by decide)).trans idx)
    ((keep 129 (by decide) (by decide) (by decide)).trans left)
    ((keep 132 (by decide) (by decide) (by decide)).trans ptr)
  have sub : ({dst+i,256}:Finset ℕ) ⊆ keyWrites dst n := fun p hp => by
    simp only [keyWrites,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at hp ⊢; omega
  have stable := (fv.mono (by simp [keyWrites])).trans ((ft.mono sub).trans (fz.mono (by simp [keyWrites])))
  refine ⟨z,k+(j+l),compare.seq (write.seq next),by omega,stable,same.trans stable,advance.1,
    (stable 128 (by simp [keyWrites]; omega)).trans goal,advance.2.1,advance.2.2,fun q hq => ?_⟩
  rw [fz _ (by simp; omega)]
  by_cases eq : q.val = i
  · exact (Fin.ext eq : q = ⟨i,lt⟩) ▸ key
  · rw [ft _ (by simp; omega),fv _ (by simp; omega)]; exact keys q (by omega)

theorem seedKeys_path {W : Window} {m : Memory} {n b : ℕ} (col : Fin n)
    (lo : 257 < b) (hi : b+n+n+n ≤ W.hi) (hn : n*n ≤ W.hi)
    (zero : m 5 = 0) (one : m 4 = 1) (dim : m 112 = n)
    (dst : m 119 = b) (len : m 114 = (2*n : ℕ)) (found : m 128 = col.val) :
    ∃ t u k, Steps W (block seedKeyStart) m t 3 ∧
      Steps W (.whilePos 129 seedKeyItem) t u k ∧ k ≤ 12*n+3 ∧
      SameOutside (keyWrites (b+2*n) n) m u ∧ Stored u (b+2*n) (keyWords col) := by
  let D := keyWrites (b+2*n) n
  have safe : safeBlock W seedKeyStart m := by
    collect_eval [seedKeyStart,zero,dim,dst,len,(Nat.zero_le _ : bits (0 : ℤ) ≤ (W.env 0).width)]
  have wr : writesIn D seedKeyStart m := by collect_eval [seedKeyStart,D,keyWrites]
  let t := evalBlock seedKeyStart m
  have initial : KeyState col (b+2*n) m 0 t := by
    refine ⟨evalBlock_frame wr,?_⟩ <;> collect_eval [t,seedKeyStart,zero,dim,dst,len,found]
  have ctrl : ctl < W.hi := by rw [control_eq]; omega
  have transfer (i : ℕ) (_ : i ≤ n) (u : Memory) (h : KeyState col (b+2*n) m i u) :
      KeyState col (b+2*n) m i (u.update ctl 1) := by
    obtain ⟨f,rIndex,rCol,rCount,rDst,stored⟩ := h
    exact ⟨f.update (by simp [D,keyWrites,control_eq]) _,by simpa [control_eq] using rIndex,
      by simpa [control_eq] using rCol,by simpa [control_eq] using rCount,by simpa [control_eq] using rDst,
      fun j hj => by simpa [Finsupp.update_apply,show b+2*n+j.val ≠ ctl by rw [control_eq]; omega] using stored j hj⟩
  obtain ⟨u,k,loop,paid,_,out⟩ := Candidate.IntegerPreimage.counted (r := 129) (K := 9)
    ctrl (by simp [D,keyWrites,control_eq] : ctl ∈ D) (show n ≤ W.hi by omega)
    (KeyState col (b+2*n) m) (fun _ _ _ h => h.2.2.2.1) transfer
    (fun _ h _ inv => seedKeyItem_path (by omega) (by omega) hn h one zero inv) 0 (Nat.zero_le _) t initial
  exact ⟨t,u,k,Steps.block _ safe,loop,by omega,out.1,fun j hj => by
    have jl : j < n := by simpa [keyWords] using hj
    simpa only [keyWords,List.getElem_ofFn] using out.2.2.2.2.2 ⟨j,jl⟩ jl⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
