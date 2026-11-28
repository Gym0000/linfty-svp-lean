import LinftySVP.Layered.Impl.Terminal.Cofactors
import LinftySVP.Layered.Impl.Merge.Rank
import LinftySVP.Layered.Impl.Prime.BirdOuter

/-! The signed determinant in the mutable front buffer of a terminal
cofactor call. The three matrices may be placed anywhere in the window.
The unit-column matrices can be singular. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Bird
open Algorithm Structured Model Kit Prime.Prepare
open Prime.Prepare.Bird
open private Prime.Prepare.Bird.pass Prime.Prepare.Bird.one_pass Prime.Prepare.Bird.swapSet
  from LinftySVP.Layered.Impl.Prime.BirdOuter

def stage (n : ℕ) (A : Array ℤ) (t : ℕ) := (BirdDet.stepEntry n A)^[t] (BirdDet.get n A)

private theorem growth_step (a : Input) (t : ℕ) : 2*a.n*(bound a t*unit a) ≤ bound a (t+1) := by
  calc _ ≤ 2*(a.n+1)*(bound a t*unit a) := by gcongr; omega
       _ = _ := by simp only [bound,growth,pow_succ]; ring

theorem stage_bound (a : Input) (A : Array ℤ) (raw : magnitude a.n (BirdDet.get a.n A) (unit a))
    (t : ℕ) : magnitude a.n (stage a.n A t) (bound a t) := by
  induction t with
  | zero =>
    intro i hi j hj
    exact (raw i hi j hj).trans (by
      change unit a ≤ growth a ^ 1
      rw [pow_one]; exact Nat.le_mul_of_pos_left _ (by positivity))
  | succ t ih =>
    intro i hi j hj
    simpa only [stage,Function.iterate_succ_apply'] using
      (step_size A _ raw ih i hi j hj).trans (growth_step a t)

private theorem width {a : Input} {w : Window} (sized : stdWidth a ≤ w.width) (l : Layout w a.n)
    {A : Array ℤ} (raw : magnitude a.n (BirdDet.get a.n A) (unit a)) {t : ℕ} (ht : t ≤ a.n) :
    Width l (BirdDet.get a.n A) (stage a.n A t) (unit a) (bound a t) :=
  ⟨Nat.one_le_pow _ _ (by decide),Nat.one_le_pow _ _ (by unfold growth unit; positivity),raw,
   stage_bound a A raw t,(cast_bits_le (growth_step a t)).trans (bound_word a sized ht)⟩

private theorem loop {a : Input} {w : Window} (sw : stdWidth a ≤ w.width) (A : Array ℤ)
    (raw : magnitude a.n (BirdDet.get a.n A) (unit a)) (left t : ℕ) (l : Layout w a.n) (m : Memory)
    (data : Data l (BirdDet.get a.n A) (stage a.n A t) m) (count : m 69 = (left : ℤ)) (total : t+left=a.n-1) :
    ∃ u k, ∃ l' : Layout w a.n, Steps w (.whilePos 69 Prime.Prepare.Bird.pass) m u k ∧
      k ≤ left*(passMax a.n+3)+3 ∧ SameOutside (workSet l) m u ∧ workSet l' = workSet l ∧
      Data l' (BirdDet.get a.n A) (stage a.n A (a.n-1)) u := by
  have npos := a.valid.1
  have room : ctl < w.hi := by change 256 < w.hi; have := l.lowA; have := l.capA; omega
  induction left generalizing t m l with
  | zero =>
    have path := Steps.whileDone (w := w) (r := (69 : Reg)) (m := m) (body := Prime.Prepare.Bird.pass)
      (by change ¬0 < m 69; omega) room (count ▸ (show bits (0 : ℤ) ≤ _ from Nat.zero_le _))
    have hold : SameOutside (rowRegs ∪ cellRange l.g (a.n*a.n)) m (m.update ctl 1) :=
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide : ctl ∈ rowRegs)) 1
    exact ⟨_,3,l,path,by simp,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs)) 1,
      rfl, (show t = a.n-1 by omega) ▸ data.keep hold⟩
  | succ j ih =>
    obtain ⟨v,k,body,cost,frame,after,dec⟩ := Prime.Prepare.Bird.one_pass
      (width sw l raw (by omega)) m data j count (by omega)
    let z := v.update ctl 1
    have stable : SameOutside (rowRegs ∪ cellRange l.swap.g (a.n*a.n)) v z :=
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide : ctl ∈ rowRegs)) 1
    have same : SameOutside (workSet l) m z := frame.update (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs)) 1
    have eqn : stage a.n A (t+1) = nextValue a.n (BirdDet.get a.n A) (stage a.n A t) := by
      funext i j; simp [stage,Function.iterate_succ_apply',nextValue,BirdDet.stepEntry_eq]
    obtain ⟨u,k',l',rest,fuel,fr,eqWork,out⟩ := ih (t+1) l.swap z (eqn ▸ after.keep stable)
      (by simpa [z,Finsupp.update_apply,show ctl=256 by rfl] using dec) (by omega)
    have dim : a.n ≤ w.hi := (Nat.le_mul_of_pos_right a.n npos).trans (by have := l.capA; omega)
    exact ⟨u,_,l',Steps.whileMore (r := (69 : Reg)) (by change 0 < m 69; rw [count]; positivity)
      room (count ▸ Merge.Rank.address_word w (by omega)) body rest,by rw [Nat.succ_mul]; omega,
      same.trans ((Prime.Prepare.Bird.swapSet l) ▸ fr),eqWork.trans (Prime.Prepare.Bird.swapSet l),out⟩

private theorem last_signed {n : ℕ} (npos : 0 < n) (A : Array ℤ) (size : A.size = n*n) :
    stage n A (n-1) 0 0 = Label.parity n*(Matrix.ofArray A size).det := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
  exact Label.signed_bird A size

/-- Both the signed retained entry and the routine's absolute return word
are identified on this same execution. Cost is uniform over the cofactor. -/
theorem determinant_path (a : Input) (w : Window) (l : Layout w a.n) (m : Memory) (A : Array ℤ)
    (size : A.size = a.n*a.n) (raw : magnitude a.n (BirdDet.get a.n A) (unit a))
    (data : Data l (BirdDet.get a.n A) (BirdDet.get a.n A) m) (sw : stdWidth a ≤ w.width) :
    ∃ u k, ∃ front : ℕ, Steps w Prime.Prepare.determinant m u k ∧ k ≤ 100*(a.n+1)^4 ∧
      SameOutside (insert 63 (workSet l)) m u ∧ u 61 = (front : ℤ) ∧ 257 < front ∧ front < w.hi ∧
      u front = Label.parity a.n*(Matrix.ofArray A size).det ∧ u 63 = ((Matrix.ofArray A size).det.natAbs : ℤ) := by
  have pos := a.valid.1
  have cap := l.capA
  have low := l.lowA
  have room : ctl < w.hi := by change 256 < w.hi; omega
  have dim : a.n ≤ w.hi := (Nat.le_mul_of_pos_right a.n pos).trans (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  have wn : addressBits a.n ≤ _ := Merge.Rank.address_word w dim
  let x := m.update 69 ((a.n : ℤ)-1)
  have first : Steps w (.atom (.sub 69 6 3)) m x 1 := by
    simpa [x,Op.eval,Named.Op.lower,bank,data.dim,data.one] using
      (Steps.atom (w := w) (m := m) (.sub 69 6 3) (by intro d; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,data.dim,data.one,wn,one]; omega))
  have fixed : SameOutside (workSet l) m x := (SameOutside.refl _ _).update
    (Finset.mem_union_left _ (by decide : 69 ∈ outerRegs)) _
  have init : Data l (BirdDet.get a.n A) (stage a.n A 0) x := by
    obtain ⟨aa,ff,gg,nn,o,z,ai,fi⟩ := data
    constructor
    all_goals first | (solve | simp [x,Finsupp.update_apply, *]) | skip
    · intro i h j h'
      simp [x,Finsupp.update_apply,show l.a+(i*a.n+j) ≠ 69 by omega,ai i h j h']
    · intro i h j h'
      simp [x,stage,Finsupp.update_apply,show l.f+(i*a.n+j) ≠ 69 by have := l.lowF; omega,fi i h j h']
  obtain ⟨v,j,l',passes,cost,fr,_,out⟩ := loop sw A raw (a.n-1) 0 l x init (by simp [x]; omega) (by omega)
  let val := stage a.n A (a.n-1) 0 0
  have word : v l'.f = val := by simpa [val] using out.previous 0 pos 0 pos
  have value := last_signed pos A size
  have width : bits val ≤ (w.env 0).width := by
    have hv := stage_bound a A raw (a.n-1) 0 pos 0 pos
    have up : bound a (a.n-1) ≤ bound a ((a.n-1)+1) :=
      Nat.pow_le_pow_right (by unfold growth unit; positivity) (by omega)
    exact (cast_bits_le (hv.trans up)).trans (bound_word a sw (Nat.sub_le _ _))
  have base := l'.lowF
  have high : l'.f < w.hi := by have := l'.capF; have := Nat.mul_pos pos pos; omega
  have pointer : addressBits l'.f ≤ _ := Merge.Rank.address_word w high.le
  let z := v.update 63 val
  have load : Steps w (.atom (.load 63 61)) v z 1 := by
    simpa [z,Op.eval,Named.Op.lower,bank,out.f,word] using
      (Steps.atom (w := w) (m := v) (.load 63 61) (by intro d; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,out.f,word,width,pointer]; omega))
  let arm : Text := .ifPos 63 .skip (.atom (.sub 63 5 63))
  have done : ∃ u k, Steps w arm z u k ∧ k ≤ 4 ∧
      SameOutside ({63,ctl} : Finset ℕ) z u ∧ u 63 = (val.natAbs : ℤ) := by
    have inp : z 63 = val := by simp [z]
    by_cases h : 0 < val
    · exact ⟨z,1,Steps.ifTrue (r := (63 : Reg)) (m := z) (by change 0 < z 63; omega) room
        (inp ▸ width) (Steps.skip w z),by decide,SameOutside.refl _ _,by rw [inp,Int.natAbs_of_nonneg h.le]⟩
    · have zero : z 5 = 0 := by simp [z,Finsupp.update_apply,out.zero]
      have minus := Steps.atom (w := w) (m := z) (.sub (63 : Reg) 5 63) (by intro d; simp [Named.Op.lower])
        (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero,inp,width,
          show bits 0 = 0 by rfl]; omega)
      refine ⟨_,4,Steps.ifFalse (r := (63 : Reg)) (by change ¬0 < z 63; omega) room (inp ▸ width) minus,
        le_rfl,((SameOutside.refl _ z).update (a := 63) (by simp) _).update (a := ctl) (by simp) 1,?_⟩
      simp [show ctl = 256 by rfl,Finsupp.update_apply,Named.Op.lower,bank,Op.eval,zero,inp,
        Int.ofNat_natAbs_of_nonpos (by omega : val ≤ 0)]
  obtain ⟨u,k,sign,fuel,last,abs⟩ := done
  have sub : ({63,ctl} : Finset ℕ) ⊆ insert 63 (workSet l) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp
    · obtain rfl := Finset.mem_singleton.mp hi
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs))
  have signed : u l'.f = val := (last _ (by simp [show ctl=256 by rfl]; omega)).trans
    (by simpa [z,Finsupp.update_apply,show l'.f ≠ 63 by omega] using word)
  refine ⟨u,_,l'.f,first.seq (passes.seq (load.seq (sign.seq (Steps.skip w _)))),?_,
    (((fixed.trans fr).mono (Finset.subset_insert ..)).update (Finset.mem_insert_self ..) val).trans (last.mono sub),
    (last 61 (by decide)).trans (by simpa [z,Finsupp.update_apply] using out.f),base,high,signed.trans value,?_⟩
  · apply le_trans _ (detSteps_le a.n)
    change 1+(j+(1+(k+0))) ≤ 1+((a.n-1)*(passMax a.n+3)+3)+1+4
    omega
  · rw [abs,show val = _ from value,Int.natAbs_mul]
    simp [Label.parity]

end LinftySVP.Layered.Main.Impl.Terminal.Bird
