import LinftySVP.Layered.Impl.ReduceBasis.MVFilterRecord
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterVectors

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def oriented {d} (minus : Bool) (z : Coeff d) := if minus then -z else z
def keyRegs := vecTemps∪{49,136,137}∪priceRegs widthZ∪locals 110∪recordRegs
def keyWrites (zp d kp : ℕ) := keyRegs∪(words zp d ∪ words kp 3)
def copySign (minus : Bool) := if minus then negative else copyZ vec member

theorem make_path {m d p s sp dp kp i j : ℕ} (B : Mat m d) (z : Coeff d) (minus : Bool) (a : Memory)
    (mat : BasisAt B p s a) (lit : Literals a) (wide : a wb.val=(width B : ℤ))
    (oldZ : CoeffAt a (sp+i*d) z) (left : sp+i*d+d≤dp+j*d) (high : 257<dp)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp)
    (keys : dp+j*d+d≤kp) (src : a facets.val=(sp : ℤ)) (dst : a signed.val=(dp : ℤ))
    (idx : a 228=(i : ℤ)) (cur : a 227=(j : ℤ)) (keyPtr : a Sort.src.val=(kp : ℤ))
    (ops pk bits : ℕ) (cash : Ledger a ops pk) (bitsA : a bitsMax.val=(bits : ℤ)) :
    let V := oriented minus z
    let zp := dp+j*d
    let k := Sort.atRecord kp j
    let q := C5.score B 0 V
    ∃ u, Physical (makeKey minus) a u ∧ SameOutside (keyWrites zp d k) a u ∧ CoeffAt u zp V ∧
      Sort.Record u k (q,(zp : ℤ)) ∧ Ledger u (ops+arithmeticFee (width B+zwidth V)) (max pk (width B+zwidth V)) ∧
      u 227=((j+1 : ℕ) : ℤ) ∧ u 207=(max bits (numBits q) : ℕ) := by
  intro V zp k q
  have zh : 257<zp := by dsimp [zp]; omega
  have kh : 257<kp := by omega
  have endZ : zp+d≤k := by dsimp [k,Sort.atRecord,zp]; omega
  let os : Ops := [.mul aux 227 rank,.add vec signed aux,.mul aux 228 rank,.add member facets aux]
  let b := evalBlock os a
  let T : Finset ℕ := {49,136,137}
  obtain ⟨setup, ab⟩ := Physical.blockFrame os a T
  have dim : a 161=(d : ℤ) := mat.columns
  have sv : a 166=(sp : ℤ) := src
  have dv : a 202=(dp : ℤ) := dst
  have args : b vec.val=(zp : ℤ) ∧ b member.val=((sp+i*d : ℕ) : ℤ) := by
    simp [b,os,zp,vec,member,aux,signed,facets,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,idx,cur,dim,sv,dv]
  have lb := local_literals (ab.mono (by decide : T⊆locals 138)) lit
  have rb := oldZ.keep (by decide : 256≤257) (ab.mono (by decide))
  have copy : ∃ c, Physical (copySign minus) b c ∧ SameOutside (vecTemps∪words zp d) b c ∧ CoeffAt c zp V := by
    cases minus
    · exact copyZ_path vec member zp (sp+i*d) z b zh (by decide) (by decide) args.1 args.2 ((ab _ (by decide)).trans dim) lb rb (ReadableDuring.left left)
    · exact negative_path z zh args.2 args.1 ((ab _ (by decide)).trans dim) lb rb (ReadableDuring.left left)
  obtain ⟨c,sign,bc,word⟩ := copy
  let X := vecTemps∪T
  have ac : SameOutside (X∪words zp d) a c := (ab.mono ((show T⊆X by decide).trans Finset.subset_union_left)).trans
    (bc.mono (Finset.union_subset_union (by decide : vecTemps⊆X) (by rfl)))
  have reg (r : R) (f : r.val∉X) := ac r.val (by have := r.isLt; simp [words,f]; omega)
  have lc := vector_literals zh bc lb
  have ptrC := (outside_cursor zh bc vec (by decide)).trans args.1
  have mc := Height.keep_basis_below mat before high ac (by decide) (by decide) (fun j h => (Nat.le_add_right ..).trans (Finset.mem_Ico.mp h).1)
  have cashC := Ledger.mk ((reg ledger (by decide)).trans cash.1) ((reg peak (by decide)).trans cash.2)
  obtain ⟨e,pay,ce,paid⟩ := coefficient_fee V vec widthZ c zp (width B) ops pk (by decide) (by decide) (by decide) (by decide) (by decide)
    word ptrC mc.columns ((reg wb (by decide)).trans wide) lc cashC (by decide) (by decide)
  have le := local_literals (ce.mono (by decide : priceRegs widthZ⊆locals 256)) lc
  obtain ⟨f,score,ef,value⟩ := origin_score_path B V vec (mc.keepBank ce (by decide) (by decide))
    (word.keep (by decide : 256≤257) (ce.mono (by decide))) ((ce _ (by decide)).trans ptrC) le (by decide)
  let G := priceRegs widthZ∪locals 110
  have cf : SameOutside G c f := (ce.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
  obtain ⟨u,save,fu,record,next,bitsU⟩ := record_path f q kh ((cf _ (by decide)).trans ((reg 227 (by decide)).trans cur))
    ((cf _ (by decide)).trans ((reg Sort.src (by decide)).trans keyPtr)) ((cf _ (by decide)).trans ptrC) value bits
    ((cf _ (by decide)).trans ((reg bitsMax (by decide)).trans bitsA)) (local_literals (cf.mono (by decide : G⊆locals 256)) lc)
  let D := keyWrites zp d k
  have all : SameOutside D a u := ((ac.mono (Finset.union_subset_union (by decide : X⊆keyRegs) Finset.subset_union_left)).trans
    (cf.mono ((show G⊆keyRegs by decide).trans Finset.subset_union_left))).trans
    (fu.mono (Finset.union_subset_union (by decide : recordRegs⊆keyRegs) Finset.subset_union_right))
  have combine := Physical.append (xs := pricedCoefficient vec widthZ) (ys := scoreCode zero vec::recordParts) pay (score.seq save)
  have keepF (r : R) (safe : r.val∉recordRegs) := fu r.val (by have := r.isLt; simp [words,safe]; omega)
  have output := (word.keep (by decide : 256≤257) (cf.mono (by decide))).untouched fu (by
    intro t
    exact Finset.notMem_union.mpr ⟨fun hit => by have := (Finset.mem_Ico.mp ((show recordRegs⊆Face.bankArea by decide) hit)).2; omega,
      fun hit => by have := (Finset.mem_Ico.mp hit).1; have := t.isLt; omega⟩)
  exact ⟨_,setup.seq (sign.seq combine),all,output,record,⟨(keepF ledger (by decide)).trans ((ef _ (by decide)).trans paid.1),
    (keepF peak (by decide)).trans ((ef _ (by decide)).trans paid.2)⟩,next,bitsU⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
