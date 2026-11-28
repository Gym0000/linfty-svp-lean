import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumMotionDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit ArrayKernel C5

set_option maxHeartbeats 1100000 in
/-- The neighbor fold includes every address computation and every selected
table update. Its fixed five-step setup and closing guard also occur when the
list is empty. -/
theorem neighbors_debit {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (stored : Slots.At A tb a) (z : Coeff d) (q : ℚ) (vec : CoeffAt a zp z)
    (zpReg : a Relax.u.val=(zp : ℤ)) (price : Rational.Pair a 182 q) (ops pk : ℕ) (cash : Ledger a ops pk) :
    Executed.count neighbors a ≤ (V.foldlM (C5.relax B t z q) A).work+5 := by
  let S := neighborsPrefix B t V z q A ops pk
  let F (j : ℕ) := (S j).localOps
  let cost (j : Fin V.length) := arithmeticFee (Relax.price B t z V[j] (S j.val).out)
  have next (j : Fin V.length) : F (j.val+1)=F j.val+cost j := by
    dsimp only [F,S]; rw [neighbors_next]
    change (S j.val).localOps+(C5.relax B t z q (S j.val).out V[j]).localOps=_
    rw [Relax.model_eq]; rfl
  have allow (j : Fin V.length) : F j.val+(5+0)≤F (j.val+1) := by
    rw [next]
    have per : 64≤cost j := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 8)
    omega
  let W := neighborWrites d n dp tb
  let Inv (i : ℕ) (b : Memory) := SameOutside W a b ∧ Slots.At (S i).out tb b ∧ (S i).out.size=n ∧ Ledger b (S i).localOps (S i).peak
  have ctr : cursors 200 201⊆W := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (k : ℕ) {b c : Memory} (fr : SameOutside (cursors 200 201) b c) (v : Inv k b) : Inv k c :=
    ⟨v.1.trans (fr.mono ctr),v.2.1.keep fr (by decide),v.2.2.1,v.2.2.2.keep fr (by decide) (by decide)⟩
  let os : Ops := [.mul Relax.v 200 rank,.add Relax.v facets Relax.v]
  let stepText := seqs [block os,Relax.body]
  have step (i : Fin V.length) (b : Memory) (v : Inv i.val b) (ix : b 200=(i.val : ℤ))
      (_ : b 201=((V.length-i.val : ℕ) : ℤ)) (_ : b 45=1) :
      ∃ c, Physical stepText b c ∧ SameOutside (probeWrites d n dp tb) b c ∧ Inv (i.val+1) c ∧ F i.val+(5+0)+Executed.count stepText b ≤ F (i.val+1) := by
    obtain ⟨c,e,set,relax,⟨src,cashC⟩,be,frame,cells,size,paid⟩ :=
      neighbor_visit h A z q vec zpReg price ops pk i b v ix
    have billed := Relax.body_debit src _ _ cashC
    rw [Relax.model_eq] at billed
    change 4*(16+Executed.count Relax.body c)≤cost i at billed
    refine ⟨e,set.seq (relax.seq (Physical.skip _)),be,⟨frame,cells,size,paid⟩,?_⟩
    rw [next i]
    change _+_+Executed.count (seqs [block os,Relax.body]) b≤_
    rw [Executed.pair_count set relax,Executed.block os b (by simp [os,Named.Op.lower])]
    change _+(5+0)+(2+_)≤_
    omega
  have init : Inv 0 a := ⟨SameOutside.refl _ _,stored,cap,cash⟩
  have free (j : ℕ) (eq : j=200 ∨ j=201 ∨ j=45) : j∉probeWrites d n dp tb := by
    have hi := h.layout.above; have zd := h.layout.residual; have td := h.ordered
    rcases eq with rfl|rfl|rfl <;> simp [probeWrites,probeRegs,Relax.registers,locals,auxWords,words,tableWords,show ctl=256 from rfl] <;> omega
  have pay := Executed.times_charged F 0 allow (by decide) (by decide) (by decide) (by decide)
    (free 200 (by simp)) (free 201 (by simp)) (free 45 (by simp)) stable step a init h.input.listLen h.input.literals.1 h.input.literals.2.1
  let R := V.foldlM (C5.relax B t z q) A
  have last : S V.length=⟨R.out,ops+R.localOps,R.calls,max pk R.peak⟩ := by
    dsimp only [S,neighborsPrefix]; rw [List.take_length,Face.fold_run]; rfl
  have endF : F V.length=ops+R.localOps := by simp only [F,last]
  have first : F 0=ops := rfl
  rw [first,endF,Nat.zero_mul,Nat.add_zero] at pay
  change ops+Executed.count neighbors a≤5+(ops+R.localOps) at pay
  change _≤R.work+5; have : R.localOps≤R.work := Nat.le_add_right ..; omega

theorem extract_debit {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (old : Slots.At A tb a) (j : Fin A.size) (q : ℚ) (z : Coeff d)
    (selected : Pop.Selected a (some (j.val,q,z))) (located : Pop.Located tb d n a)
    (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    Executed.count extract a≤20+11*d+(around B V t A j.val q z).work := by
  obtain ⟨b,_,tab,cur,zpReg,score,hb,bill,bound⟩ :=
    extract_count_stages h A cap old j q z selected located k ops pk left cash
  have pay := neighbors_debit hb _ (by simpa using cap) tab z q cur zpReg score _ _ bill
  change Executed.count neighbors b ≤ (around B V t A j.val q z).work+5 at pay; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
