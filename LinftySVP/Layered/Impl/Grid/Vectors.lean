import LinftySVP.Layered.Impl.Grid.Floor
import LinftySVP.Layered.Impl.Grid.Products

/-! The exact two products on the success path. The first result is replaced
in place by its signed floors. The second uses those very integers and leaves
the rank digits live for the final rational subtraction. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Vectors
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
open scoped Matrix
open private Candidate.IntegerPreimage.matrix_vec_magnitude from LinftySVP.Layered.Impl.Candidate

def changeInputs : Ops := [Machine.move 60 196,Machine.move 61 194,Machine.move 62 195]
def code : Text := .seq (block Machine.floorInput) (.seq (Products.mv false)
  (.seq Machine.floorDivisions (.seq (block changeInputs) (Products.mv false))))
def vectorSteps (n : ℕ) := n*(10*n+24)+15
def fuel (n : ℕ) := 2*vectorSteps n + 8*n + 14
def writes (p q n : ℕ) := ({4,5,7,60,61,62} : Finset ℕ) ∪ (Products.writes p n ∪
  (Floor.writes p n ∪ Products.writes q n))

structure Bases where
  basis : ℕ
  coeff : ℕ
  digits : ℕ
  floors : ℕ
  sums : ℕ

structure Room (w : Window) (n : ℕ) (v : Bases) : Prop where
  high : 257 ≤ v.basis
  bc : v.basis+n*n ≤ v.coeff
  cd : v.coeff+n*n ≤ v.digits
  df : v.digits+n ≤ v.floors
  fs : v.floors+n ≤ v.sums
  last : v.sums+n ≤ w.hi

structure Header {n d} (f : @IntegerForm n d) (v : Bases) (m : Memory) : Prop where
  one : m 176=1
  zero : m 175=0
  dim : m 178=n
  value : m 191=f.divisor
  digits : m 193=v.digits
  floors : m 194=v.floors
  sums : m 195=v.sums
  basis : m 196=v.basis
  coeff : m 199=v.coeff

private theorem address (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "vector_step" : tactic => `(tactic|
  simp (disch := omega) [Machine.move,safeBlock,safeOp,writesIn,evalBlock,Named.Op.lower,address,
    Op.instruction,Op.eval,Op.writeAddress,memoryAddresses,operands,Finsupp.update_apply,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem init {n d} (f : @IntegerForm n d) (v : Bases) {w : Window} {m : Memory}
    (room : Room w n v) (h : Header f v m) :
    let u := evalBlock Machine.floorInput m
    Steps w (block Machine.floorInput) m u 6 ∧ SameOutside {4,5,7,60,61,62} m u ∧
      Products.Pointers u n v.coeff v.digits v.floors := by
  obtain ⟨lo,bc,cd,df,fs,cap⟩ := room
  obtain ⟨one,zero,dim,_,digits,floors,_,_,coeff⟩ := h
  have a : addressBits v.coeff ≤ (w.env 0).width := addressWidth (by omega)
  have b : addressBits v.digits ≤ (w.env 0).width := addressWidth (by omega)
  have c : addressBits v.floors ≤ (w.env 0).width := addressWidth (by omega)
  have dw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold Machine.floorInput <;> vector_step

private theorem next {w : Window} {m : Memory} (v : Bases) (n : ℕ) (r : Room w n v)
    (bas : m 196=v.basis) (flo : m 194=v.floors) (sum : m 195=v.sums) (zero : m 175=0) :
    let u := evalBlock changeInputs m
    Steps w (block changeInputs) m u 3 ∧ SameOutside {60,61,62} m u ∧
      u 60=v.basis ∧ u 61=v.floors ∧ u 62=v.sums := by
  obtain ⟨lo,bc,cd,df,fs,cap⟩ := r
  have a : addressBits v.basis ≤ (w.env 0).width := addressWidth (by omega)
  have b : addressBits v.floors ≤ (w.env 0).width := addressWidth (by omega)
  have c : addressBits v.sums ≤ (w.env 0).width := addressWidth (by omega)
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_,?_,?_⟩ <;> unfold changeInputs <;> vector_step

theorem run {w : Window} {m : Memory} {n T : ℕ} {d : GridData n} (f : IntegerForm d) (v : Bases)
    (x : ZVec n) (hn : 0 < n) (room : Room w n v) (header : Header f v m)
    (coef : Products.matrixAt m v.coeff f.coeff) (basis : Products.matrixAt m v.basis f.basis)
    (ranks : Products.vectorAt m v.digits x) (cw : Products.matrixWidth f.coeff T)
    (bw : Products.matrixWidth f.basis T) (xw : Products.vectorWidth x T)
    (divWidth : f.divisor.size ≤ (w.env 0).width) (fit : 2*(2*T+n)+n+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ fuel n ∧ SameOutside (writes v.floors v.sums n) m u ∧
      Products.vectorAt u v.floors (coords f x) ∧ Products.vectorAt u v.sums (f.basis.mulVec (coords f x)) := by
  obtain ⟨hi,bc,cd,df,fs,cap⟩ := room
  obtain ⟨start,fr,r⟩ := init f v ⟨hi,bc,cd,df,fs,cap⟩ header
  have readC : Products.matrixAt _ v.coeff f.coeff := fun i j =>
    (fr _ (by simp; omega)).trans (coef i j)
  have ds : Products.vectorAt _ v.digits x := fun i => (fr _ (by simp; omega)).trans (ranks i)
  have firstRoom : Products.Room w n v.coeff v.digits v.floors n n :=
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,Or.inl (by omega),Or.inl df⟩
  obtain ⟨a,i,multiply,ci,fc,num⟩ := Products.mv_run false f.coeff x hn r firstRoom readC ds cw xw (by omega)
  let rs := f.coeff.mulVec x
  let F := ({4,5,7,60,61,62}:Finset ℕ) ∪ Products.writes v.floors n
  have fa : SameOutside F m a := (fr.mono Finset.subset_union_left).trans (fc.mono Finset.subset_union_right)
  have aboveFloor : 256 < v.floors := by omega
  have fixed (j : ℕ) (jl : 91 ≤ j) (jh : j < 256) : j ∉ F := by
    simp [F,Products.writes,show ctl=256 from rfl]; omega
  have asWords : Layout.Read a v.floors (List.ofFn rs) := by
    intro k hk
    have kh : k<n := by simpa using hk
    have line : a (v.floors+k)=rs ⟨k,kh⟩ := num ⟨k,kh⟩
    simpa only [List.getElem_ofFn] using line
  let E := 2*T+n
  have rawW : ∀ i, (rs i).natAbs ≤ 2^E := by
    intro j
    simpa only [E,two_mul] using Candidate.IntegerPreimage.matrix_vec_magnitude cw xw j
  have valW : ∀ z ∈ List.ofFn rs, bits z ≤ (w.env 0).width := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    have h := Nat.size_le_size (rawW j); rw [Nat.size_pow] at h
    exact h.trans (by dsimp [E]; omega)
  have ncnt : a 178 = (List.ofFn rs).length := by simpa using (fa 178 (fixed _ (by decide) (by decide))).trans header.dim
  obtain ⟨b,divide,fb,fl⟩ := Floor.run (List.ofFn rs) f.divisor v.floors a aboveFloor (by simp; omega)
    divWidth valW asWords ((fa 194 (fixed _ (by decide) (by decide))).trans header.floors) ncnt
    ((fa 176 (fixed _ (by decide) (by decide))).trans header.one)
    ((fa 175 (fixed _ (by decide) (by decide))).trans header.zero)
    ((fa 191 (fixed _ (by decide) (by decide))).trans header.value)
  simp only [List.length_ofFn] at divide fb
  let G := F ∪ Floor.writes v.floors n
  have prior : SameOutside G m b := (fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)
  have kept (j : ℕ) (jl : 91 ≤ j) (jh : j < 200) : j ∉ G := by
    simp [G,F,Products.writes,Floor.writes,Floor.regs,show ctl=256 from rfl]; omega
  obtain ⟨move,fsw,p,q,o⟩ := next v n ⟨hi,bc,cd,df,fs,cap⟩
    ((prior 196 (kept _ (by decide) (by decide))).trans header.basis)
    ((prior 194 (kept _ (by decide) (by decide))).trans header.floors)
    ((prior 195 (kept _ (by decide) (by decide))).trans header.sums)
    ((prior 175 (kept _ (by decide) (by decide))).trans header.zero)
  have smallRegs (j : ℕ) (jh : j < 60) : j ∉ Products.writes v.floors n ∧ j ∉ Floor.writes v.floors n := by
    simp [Products.writes,Floor.writes,Floor.regs,show ctl=256 from rfl]; omega
  have rp : Products.Pointers _ n v.basis v.floors v.sums :=
    ⟨(fsw 4 (by decide)).trans ((fb 4 (smallRegs _ (by decide)).2).trans ((fc 4 (smallRegs _ (by decide)).1).trans r.one)),
     (fsw 5 (by decide)).trans ((fb 5 (smallRegs _ (by decide)).2).trans ((fc 5 (smallRegs _ (by decide)).1).trans r.zero)),
     (fsw 7 (by decide)).trans ((fb 7 (smallRegs _ (by decide)).2).trans ((fc 7 (smallRegs _ (by decide)).1).trans r.dim)),p,q,o⟩
  have bi : Products.matrixAt (evalBlock changeInputs b) v.basis f.basis := by
    intro i j
    have index : i.val*n+j.val<n*n := by
      have t := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt); rw [Nat.succ_mul] at t; have := j.isLt; omega
    have outside : v.basis+i.val*n+j.val ∉ G := by
      simp [G,F,Products.writes,Floor.writes,Floor.regs,show ctl=256 from rfl]; omega
    exact (fsw _ (by simp; omega)).trans ((prior _ outside).trans (basis i j))
  have fi : Products.vectorAt (evalBlock changeInputs b) v.floors (coords f x) := by
    intro j
    have eq := fl j.val (by simpa using j.isLt)
    simpa only [coords,List.getElem_map,List.getElem_ofFn] using (fsw _ (by simp; omega)).trans eq
  have fw : Products.vectorWidth (coords f x) E := fun j =>
    (Int.natAbs_ediv_le_natAbs ..).trans (rawW j)
  have bb : Products.matrixWidth f.basis E := fun i j =>
    (bw i j).trans (Nat.pow_le_pow_right (by decide) (show T ≤ E by dsimp [E]; omega))
  have secondRoom : Products.Room w n v.basis v.floors v.sums n n :=
    ⟨hi,by omega,by omega,by omega,by omega,cap,Or.inl (by omega),Or.inl fs⟩
  obtain ⟨u,j,path,cj,fLast,result⟩ := Products.mv_run false f.basis (coords f x) hn rp secondRoom bi fi bb fw fit
  have inc : G ⊆ writes v.floors v.sums n := Finset.union_subset
    (Finset.union_subset Finset.subset_union_left (Finset.subset_union_left.trans Finset.subset_union_right))
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hh : ({60,61,62}:Finset ℕ) ⊆ writes v.floors v.sums n :=
    (by decide : ({60,61,62}:Finset ℕ) ⊆ {4,5,7,60,61,62}).trans Finset.subset_union_left
  have finalSub : Products.writes v.sums n ⊆ writes v.floors v.sums n :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  refine ⟨u,_,start.seq (multiply.seq (divide.seq (move.seq path))),?_,
    (prior.mono inc).trans ((fsw.mono hh).trans (fLast.mono finalSub)),?_,result⟩
  · unfold fuel vectorSteps; omega
  · intro k
    exact (fLast _ (by have := k.isLt; simp [Products.writes,show ctl=256 from rfl]; omega)).trans (fi k)

end LinftySVP.Layered.Main.Impl.Grid.Vectors
