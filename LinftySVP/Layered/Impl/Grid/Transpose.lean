import LinftySVP.Layered.Impl.Grid.Stride
import LinftySVP.Layered.Impl.Grid.Products

namespace LinftySVP.Layered.Main.Impl.Grid.Transpose
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
open scoped Matrix

def regs : Finset ℕ := {200,201,202,203,204,206,ctl}
def writes (o n : ℕ) := regs ∪ Finset.Ico o (o+n*n)
def init : Ops := [Machine.move 200 45,Machine.move 201 199,Machine.move 202 178]
def prepare : Ops := [Machine.move 203 201,Machine.move 204 178]
def bump : Ops := [.add 201 201 176,.sub 202 202 176]

private theorem index_lt {n} (i j : Fin n) : j.val*n+i.val < n*n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at h; have := i.isLt; omega

private theorem other {n o} (r k j : Fin n) (h : r ≠ k) :
    o+j.val*n+r.val ∉ Stride.cells (o+k.val) n n := by
  intro mem
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
  have e : i*n+k.val=j.val*n+r.val := by omega
  have m := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt r.isLt,Nat.mod_eq_of_lt k.isLt] at m
  exact h (Fin.ext m.symm)

private theorem rowWrites {n o} (i : Fin n) : Stride.writes (o+i.val) n n ⊆ writes o n := by
  apply Finset.union_subset_union (by decide : Stride.regs ⊆ regs)
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
  have bound := index_lt i ⟨j,Finset.mem_range.mp hj⟩
  exact Finset.mem_Ico.mpr ⟨by omega,by change j*n+i.val < n*n at bound; omega⟩

structure Fixed {n} (p : ℕ) (A : ZMat n) (f : ℤ) (m : Memory) : Prop where
  one : m 176=1
  zero : m 175=0
  dim : m 178=n
  factor : m 190=f
  matrix : Products.matrixAt m p A

private theorem Fixed.keep {n p o A f m u} (h : @Fixed n p A f m) (hi : 256 < p) (lo : p+n*n ≤ o)
    (frame : SameOutside (writes o n) m u) : Fixed p A f u := by
  have low (i : ℕ) (lo : i<200) := frame i (by simp [writes,regs,show ctl=256 from rfl]; omega)
  refine ⟨(low _ (by decide)).trans h.one,(low _ (by decide)).trans h.zero,
    (low _ (by decide)).trans h.dim,(low _ (by decide)).trans h.factor,?_⟩
  intro i j; have bound := index_lt j i
  exact (frame _ (by simp [writes,regs,show ctl=256 from rfl]; omega)).trans (h.matrix i j)

private def Prior {n} (A : ZMat n) (f : ℤ) (o i : ℕ) (m : Memory) :=
  ∀ r j : Fin n, r.val < i → m (o+j.val*n+r.val)=A r j*f

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
local macro "tr_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,evalBlock,writesIn,
    Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,Machine.move,Named.Op.lower,addr,Op.instruction,
    Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem row {w B n p o} (A : ZMat n) (f : ℤ) (hi : 256 < p) (gap : p+n*n ≤ o)
    (cap : o+n*n+n ≤ w.hi) (fw : bits f ≤ B) (fit : B ≤ (w.env 0).width)
    (words : ∀ i j, bits (A i j) ≤ B ∧ bits (A i j*f) ≤ (w.env 0).width)
    (i : Fin n) (m : Memory) (fixed : Fixed p A f m)
    (src : m 200=(p+i.val*n:ℕ)) (dst : m 201=(o+i.val:ℕ)) (left : m 202=(n-i.val:ℕ))
    (prior : Prior A f o i.val m) :
    ∃ u, Gamma.Charge.Steps w B Machine.transposeRow m u (9*n+7) ∧
      SameOutside (writes o n) m u ∧ u 200=(p+(i.val+1)*n:ℕ) ∧ u 201=(o+(i.val+1):ℕ) ∧
      u 202=(n-(i.val+1):ℕ) ∧ Prior A f o (i.val+1) u := by
  have il := i.isLt
  have bound := Nat.mul_le_mul_right n (Nat.succ_le_of_lt il)
  rw [Nat.succ_mul] at bound
  have sp : addressBits (p+i.val*n) ≤ (w.env 0).width := addressWidth (by omega)
  have dp : addressBits (o+i.val) ≤ (w.env 0).width := addressWidth (by omega)
  have addrW : bits ((o:ℤ)+i.val) ≤ (w.env 0).width := by rw [← Nat.cast_add]; exact dp
  have dw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have leftW : addressBits (n-i.val) ≤ (w.env 0).width := addressWidth (by omega)
  have remW : bits ((n:ℤ)-i.val) ≤ (w.env 0).width := by rw [← Nat.cast_sub il.le]; exact leftW
  have onew : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have one := fixed.one
  have zero := fixed.zero
  have dim := fixed.dim
  let z := evalBlock prepare m
  have start : Gamma.Charge.Steps w B (block prepare) m z 2 := by
    apply Gamma.Charge.Steps.block <;> unfold prepare <;> tr_step
  have sf : SameOutside ({203,204}:Finset ℕ) m z := evalBlock_frame (ops := prepare) (by unfold prepare; tr_step)
  have sr : z 203=(o+i.val:ℕ) ∧ z 204=n := by unfold z prepare; tr_step
  let xs := List.ofFn (A i)
  have len : xs.length=n := List.length_ofFn
  have wr (z : ℤ) (h : z ∈ xs) : bits z ≤ B ∧ bits (z*f) ≤ (w.env 0).width := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact words i j
  have data : Layout.Read z (p+i.val*n) xs := by
    intro j hj
    have eq := fixed.matrix i ⟨j,(len ▸ hj)⟩
    simpa only [xs,List.getElem_ofFn] using (sf _ (by simp; omega)).trans eq
  obtain ⟨v,path,fr,ptr,out⟩ := Stride.run xs (p+i.val*n) (o+i.val) n f z (by omega)
    (by omega) (by rw [len]; omega) (Nat.zero_lt_of_lt il) wr fw fit dw data
    ((sf 200 (by decide)).trans src) sr.1 (len ▸ sr.2) ((sf 176 (by decide)).trans one)
    ((sf 178 (by decide)).trans dim) ((sf 190 (by decide)).trans fixed.factor)
  rw [len] at fr ptr path
  have wr203 : ({203,204}:Finset ℕ) ⊆ writes o n := (by decide : ({203,204}:Finset ℕ) ⊆ regs).trans Finset.subset_union_left
  have sl := (sf.mono wr203).trans (fr.mono (rowWrites i))
  have low (j : ℕ) (clean : j ∉ Stride.regs) (c : j ≠ 203 ∧ j ≠ 204) (jl : j ≤ 256) : v j=m j :=
    (fr j (by simp [Stride.writes,clean,Stride.cells]; intro a _; omega)).trans (sf j (by simp [c.1,c.2]))
  have vo := low 176 (by decide) (by decide) (by decide) |>.trans one
  have vd := low 201 (by decide) (by decide) (by decide) |>.trans dst
  have vl := low 202 (by decide) (by decide) (by decide) |>.trans left
  let u := evalBlock bump v
  have head : Gamma.Charge.Steps w B (block bump) v u 2 := by
    apply Gamma.Charge.Steps.block <;> unfold bump <;> tr_step
  have bf : SameOutside ({201,202}:Finset ℕ) v u := evalBlock_frame (ops := bump) (by unfold bump; tr_step)
  have wf : ({201,202}:Finset ℕ) ⊆ writes o n := (by decide : ({201,202}:Finset ℕ) ⊆ regs).trans Finset.subset_union_left
  refine ⟨u,?_,sl.trans (bf.mono wf),?_,?_,?_,?_⟩
  · rw [show 9*n+7=2+(9*n+3+(2+0)) by omega]
    exact start.seq (path.seq (head.seq (Gamma.Charge.Steps.skip w B u)))
  · exact (bf 200 (by decide)).trans (ptr.trans (congrArg (fun a : ℕ => (a:ℤ)) (by rw [Nat.add_mul]; omega)))
  · unfold u bump; push_cast; tr_step
  · unfold u bump; tr_step
  · intro r j hr
    rw [bf _ (by simp; omega)]
    by_cases eq : r=i
    · rw [eq]
      have val := out j.val (by (rw [len]; exact j.isLt))
      simpa only [xs,List.getElem_ofFn,show o+i.val+j.val*n=o+j.val*n+i.val by omega] using val
    · have before : r.val < i.val := by
        have ne : r.val ≠ i.val := fun e => eq (Fin.ext e)
        omega
      rw [fr _ (fun h => (Finset.mem_union.mp h).elim
          (fun h => by simp [Stride.regs,show ctl=256 from rfl] at h; omega) (other r i j eq)),
        sf _ (by simp; omega)]
      exact prior _ _ before

private theorem prior_ctl {n A f o i m} (prior : @Prior n A f o i m) (hi : 256 < o) :
    Prior A f o i (m.update ctl 1) := by
  intro r j hr
  simpa [Finsupp.update_apply,show ctl=256 from rfl,show o+j.val*n+r.val≠256 by omega] using prior r j hr

private theorem loop {w B n p o} (A : ZMat n) (f : ℤ) (hi : 256 < p) (gap : p+n*n ≤ o)
    (cap : o+n*n+n ≤ w.hi) (fw : bits f ≤ B) (fit : B ≤ (w.env 0).width)
    (words : ∀ i j, bits (A i j) ≤ B ∧ bits (A i j*f) ≤ (w.env 0).width) :
    ∀ left i : ℕ, i+left=n → ∀ m : Memory, Fixed p A f m →
      m 200=(p+i*n:ℕ) → m 201=(o+i:ℕ) → m 202=left → Prior A f o i m →
      ∃ u, Gamma.Charge.Steps w B (.whilePos 202 Machine.transposeRow) m u ((9*n+10)*left+3) ∧
        SameOutside (writes o n) m u ∧ Prior A f o n u := by
  intro left; induction left with
  | zero =>
    intro i eq m fixed src dst off prior
    have reg : 256 < w.hi := by omega
    have ow : bits (m 202) ≤ (w.env 0).width := off ▸ Nat.zero_le _
    have quit := Gamma.Charge.Steps.whileDone (w := w) (b := B) (r := 202) (body := Machine.transposeRow)
      (by change ¬0 < m 202; omega) reg ow
    have ip : i=n := by omega
    exact ⟨_,by simpa using quit,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide : ctl∈regs)) 1,
      ip ▸ prior_ctl prior (by omega)⟩
  | succ left ih =>
    intro i eq m fixed src dst count prior
    let r : Fin n := ⟨i,(by omega)⟩
    have er : m 202=(n-r.val:ℕ) := by change m 202=↑(n-i); omega
    obtain ⟨u,path,fr,us,ud,uc,before⟩ := row A f hi gap cap fw fit words r m fixed src dst er prior
    let t := u.update ctl 1
    have full : SameOutside (writes o n) m t := fr.update (Finset.mem_union_left _ (by decide)) 1
    have us' : t 200=(p+(i+1)*n:ℕ) := by simpa [t,Finsupp.update_apply,show ctl=256 from rfl] using us
    have ud' : t 201=(o+(i+1):ℕ) := by simpa [t,Finsupp.update_apply,show ctl=256 from rfl] using ud
    have uc' : t 202=left := by
      have eqv : n-(i+1)=left := by omega
      simpa [t,Finsupp.update_apply,show ctl=256 from rfl,r,eqv] using uc
    obtain ⟨v,rest,vf,done⟩ := ih (i+1) (by omega) t (fixed.keep hi gap full) us' ud' uc'
      (prior_ctl before (by omega))
    have on : 0 < m 202 := by omega
    have cw : bits (m 202) ≤ (w.env 0).width := count ▸ addressWidth (by omega)
    refine ⟨v,?_,full.trans vf,done⟩
    rw [show (9*n+10)*(left+1)+3=1+(9*n+7)+2+((9*n+10)*left+3) by rw [Nat.mul_succ]; omega]
    exact Gamma.Charge.Steps.whileMore (r := (202:Fin 256)) on (by change 256 < w.hi; omega) cw path rest

theorem run {w B n p o} (A : ZMat n) (f : ℤ) (hi : 256 < p) (gap : p+n*n ≤ o)
    (cap : o+n*n+n ≤ w.hi) (fw : bits f ≤ B) (fit : B ≤ (w.env 0).width)
    (words : ∀ i j, bits (A i j) ≤ B ∧ bits (A i j*f) ≤ (w.env 0).width)
    (m : Memory) (fixed : Fixed p A f m) (input : m 45=p) (output : m 199=o) :
    ∃ u, Gamma.Charge.Steps w B Machine.coefficients m u ((9*n+10)*n+6) ∧ SameOutside (writes o n) m u ∧
      Products.matrixAt u o (fun j i => A i j*f) := by
  have pW : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have oW : addressBits o ≤ (w.env 0).width := addressWidth (by omega)
  have nW : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have zero := fixed.zero
  have dim := fixed.dim
  let z := evalBlock init m
  have start : Gamma.Charge.Steps w B (block init) m z 3 := by
    apply Gamma.Charge.Steps.block <;> unfold init <;> tr_step
  have fs : SameOutside (writes o n) m z := evalBlock_frame (ops := init) (by unfold init writes regs; tr_step)
  have ptrs : z 200=(p+0*n:ℕ) ∧ z 201=(o+0:ℕ) ∧ z 202=n := by unfold z init; tr_step
  obtain ⟨u,path,fr,last⟩ := loop A f hi gap cap fw fit words n 0 (by omega) z (fixed.keep hi gap fs)
    ptrs.1 ptrs.2.1 ptrs.2.2 (fun _ _ h => by omega)
  refine ⟨u,?_,fs.trans fr,fun j i => last i j i.isLt⟩
  rw [show (9*n+10)*n+6=3+((9*n+10)*n+3) by omega]
  exact start.seq path

end LinftySVP.Layered.Main.Impl.Grid.Transpose
