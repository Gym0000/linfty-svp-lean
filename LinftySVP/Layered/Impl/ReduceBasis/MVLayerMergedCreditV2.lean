import LinftySVP.Layered.Impl.ReduceBasis.MVLayerNextFeeV2

/-! The merge lemma for the layer loop (round 8). `insert_with_motion` and
`later_done_paid` both spent the same insertion fold. Here a single use of
the fold pays the insertion loop, the table/motion/control reservation of
`layer_motion_credit`, the two child meters (`childMeters`), and a further
`stepReserve` that funds the following layer's threshold, done-scan header
and loop control, or the final collect when the loop stops. The reservation
fits because every lower parity class is inserted once, and each insertion
carries a full `arithmeticFee (width B)`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
open private C5.init_width from LinftySVP.Layered.Proofs.C5.Cost
open private nat_width from LinftySVP.Layered.Impl.ReduceBasis.MVLayerThresholdDebitV2
set_option maxRecDepth 12000

private theorem nat_width' (i w : ℕ) (lo : 1≤w) (sz : i.size≤w) : Rational.Width (i : ℚ) w :=
  nat_width i w lo sz

theorem target_pwidth {m r} (B : Mat m (r+1)) (rk : FullColRank B) (i : ℕ) (limit : i≤layerFuel B) :
    pwidth (targetValue B i) ≤ 1+m*(4*controlWidth B+1) := by
  let K := controlWidth B
  have ii := nat_width' i K (by dsimp [K,controlWidth]; omega)
    ((layer_index_width B rk i limit).trans (by dsimp [K,controlWidth]; omega))
  have each (j : Fin m) : (targetValue B i j).num.natAbs.size+(targetValue B i j).den.size+1 ≤ 4*K+1 := by
    have wb := SlideArrayCost.widthAt B j (Fin.last r) (show C5.width B≤K by dsimp [K,controlWidth]; omega)
    have w : Rational.Width (targetValue B i j) (K+K) := width_times ii wb
    have n : (targetValue B i j).num.natAbs.size ≤ K+K := w.num
    have d : (targetValue B i j).den.size ≤ K+K := w.den
    omega
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun j _ => each j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  unfold pwidth
  have : m*(4*K+1)=m*(4*controlWidth B+1) := rfl
  omega

theorem childMeters_sixteenth {m r} (B : Mat m (r+1)) (rk : FullColRank B) (i : ℕ) (limit : i≤layerFuel B) :
    16*childMeters B i ≤ arithmeticFee (C5.width B) := by
  let s := C5.width B
  have mr : m ≤ s := by dsimp [s,C5.width]; omega
  have d : r ≤ s := by dsimp [s,C5.width]; omega
  have d1 : r+1 ≤ s := by dsimp [s,C5.width]; omega
  have big : 2 ≤ s := by dsimp [s,C5.width]; omega
  have ms : m.size ≤ s := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans mr
  have rs : r.size ≤ s := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans d
  have ws : C5.width (C5.initCols B) ≤ s := C5.init_width B
  let v := 6*s*s+2*s+2
  let k := 2*(3*(1+s*(v+1))+2)+v+s+1
  have wide : controlWidth B ≤ k := by
    dsimp only [controlWidth,indexWidth,Height.sumLimit,SlideVolume.volumeWidth,v,k,s]; gcongr
  have pw := target_pwidth B rk i limit
  have pk : pwidth (targetValue B i) ≤ 1+s*(4*k+1) := pw.trans (by gcongr)
  calc
    _ ≤ 16*((29+5*s+5*s+(10+(34+5*s)*s)*s)+(5+(5+(27+5*(1+s*(4*k+1))))*s+1)) := by
      unfold childMeters pointTime; gcongr
    _ ≤ arithmeticFee s := by
      dsimp only [k,v,arithmeticFee]; obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le big; rw [e]; ring_nf; omega

/-- Funds, in one layer step, the next threshold (`76+60K`), the next done
scan's fixed part (`6+14·2^(r+1)`), the loop and branch control (`12`), and
the final `mov` and collect of the representatives (`7+(30+11r)·2^(r+1)`). -/
def stepReserve {m r} (B : Mat m (r+1)) := 95+60*controlWidth B+(44+11*r)*2^(r+1)

theorem merged_credit {m r} (B : Mat m (r+1)) (rk : FullColRank B) (V : List (Coeff r))
    (facets : Facets (initCols B) V) (i : ℕ) (limit : i≤layerFuel B) (A : Table (r+1)) :
    let N := 2^r
    let L := (enumerate (initCols B) V ((i : ℚ) • col B (Fin.last r))).out
    let K := controlWidth B
    let tables := (5+9*N)+(6+(19+11*r)*N)+(6+14*(2*N))
    let movement := (20+20*r)+(40+11*r)*N
    let controls := 32+(76+60*K)+(8+(91+60*K)*m)
    2*(tables+movement+controls+childMeters B i+stepReserve B) ≤ (L.foldlM (layerInsert B i) A).work := by
  intro N L K tables movement controls
  let X := arithmeticFee (C5.width B)
  have shape : r≤C5.width B := by unfold C5.width; omega
  have positive : 2≤C5.width B := by unfold C5.width; omega
  have ample : 8*(442+128*r) ≤ 3*X := by
    have mono := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega : 0<C5.width B+2) (by decide : 3≤8))
    have sq : 4^2 ≤ (C5.width B+2)^2 := Nat.pow_le_pow_left (by omega) 2
    have cube : (C5.width B+2)^2*(C5.width B+2)=(C5.width B+2)^3 := by ring
    have lin := Nat.mul_le_mul sq (le_refl (C5.width B+2))
    rw [cube] at lin
    change _ ≤ 3*(64*(C5.width B+2)^8)
    norm_num at lin
    omega
  have cnt : N≤L.length := SlideOracleV2.target_length (enumerate_correct (init_fullRank rk) facets _)
  have pos : 1≤N := Nat.one_le_pow _ _ (by decide)
  have booked : X*L.length ≤ (L.foldlM (layerInsert B i) A).work := SlideOracleV2.insert_credit B i L A
  have control : 8*controls ≤ X := control_eighth B
  have meters : 16*childMeters B i ≤ X := childMeters_sixteenth B rk i limit
  have flat : 2*(tables+movement)+2*((88+22*r)*N) ≤ (442+128*r)*N := by
    have one := Nat.mul_le_mul_left (74+40*r) pos
    dsimp only [tables,movement]; nlinarith only [one]
  have h1 : 8*((442+128*r)*N) ≤ 3*(X*N) := by
    have := Nat.mul_le_mul_right N ample; rw [Nat.mul_assoc,Nat.mul_assoc] at this; exact this
  have h2 : X*N ≤ X*L.length := Nat.mul_le_mul_left X cnt
  have h3 : X ≤ X*N := Nat.le_mul_of_pos_right X pos
  have e2 : (44+11*r)*2^(r+1)=(88+22*r)*N := by rw [pow_succ]; ring
  have small : 95+60*K ≤ controls := by dsimp only [controls]; omega
  unfold stepReserve
  rw [e2]
  change 2*(tables+movement+controls+childMeters B i+(95+60*K+(88+22*r)*N)) ≤ _
  omega

/-- The physical insertion fold, the reservation of `layer_motion_credit`, the
two child meters, and `stepReserve`, all from a single frozen fold. -/
theorem insert_with_motion_merged {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a)
    (rk : FullColRank B) (facets : Facets (initCols B) V) (i ops pk lp : ℕ) (limit : i≤layerFuel B)
    (A : Table (r+1)) (tab : Slots.At A tb a) (cap : A.size=n) (safe : pointAt tb (r+1) n≤lp)
    (ptr : a list.val=(lp : ℤ)) (idx : a index.val=(i : ℤ)) (cash : Ledger a ops pk) :
    let L := (enumerate (initCols B) V ((i : ℚ) • col B (Fin.last r))).out
    let N := 2^r
    let K := controlWidth B
    Packed a lp L → a number.val=(L.length : ℤ) →
      Executed.count insertList a+((5+9*N)+(6+(19+11*r)*N)+(6+14*(2*N))+
        ((20+20*r)+(40+11*r)*N)+(32+(76+60*K)+(8+(91+60*K)*m)))+childMeters B i+stepReserve B ≤
        (L.foldlM (C5.layerInsert B i) A).work := by
  intro L N K data len
  have visits := insert_list_debit h A tab cap i ops pk lp L data safe ptr len idx cash
  have nonempty : L≠[] := by
    have card : N≤L.length := SlideOracleV2.target_length (enumerate_correct (init_fullRank rk) facets _)
    have positive : 0<N := pow_pos (by decide) _
    intro no; rw [no] at card; simp only [List.length_nil] at card; omega
  rw [ite_eq_right nonempty,Nat.add_zero] at visits
  have all := merged_credit B rk V facets i limit A
  change 2*((5+9*N)+(6+(19+11*r)*N)+(6+14*(2*N))+((20+20*r)+(40+11*r)*N)+
    (32+(76+60*K)+(8+(91+60*K)*m))+childMeters B i+stepReserve B)≤(L.foldlM (C5.layerInsert B i) A).work at all
  omega

set_option maxHeartbeats 1600000 in
/-- One non-final layer step at its actual count: the frozen VEnum work and
the frozen insertion fold now pay the whole step, both child meters included,
and leave `stepReserve` for the next threshold/done header or the final collect. -/
theorem next_count_merged {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (i k : ℕ)
    (idx : a index.val=(i : ℤ)) (left : a remaining.val=((k+1 : ℕ) : ℤ)) (A : Table (r+1)) (tab : Slots.At A tb a)
    (cap : A.size=n) (ops pk : ℕ) (cash : Ledger a ops pk) (rk : FasterSVP.GDD26.FullColRank B) (limit : i≤layerFuel B)
    (facets : Facets (C5.initCols B) V) :
    Executed.count next a+(Enum.setupFee r+109+5*r+60*controlWidth B)+stepReserve B ≤
      (neighborResult B V i).work+(inserted B V i A).work := by
  let c := neighborResult B V i
  let pt := pointAt tb (r+1) n
  let cp := scratch tb m (r+1) n
  let dst := Enum.valuesBase cp m r (2^r)
  have th := h.base.data.tableHigh
  have start : tb+n*((r+1)+1)≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have endAt : pt+2*m=cp := rfl
  have room : cp≤dst := by dsimp [dst,Enum.valuesBase,Enum.firstSlot]; omega
  obtain ⟨b,enum,ab,hb,out,len,packed,paid⟩ := child_path h i idx ops pk cash
  have childC := child_count h i idx ops pk cash rk limit facets
  have cReg (reg : R) (f : reg.val∉childRegs) := ab reg.val (by have := reg.isLt; simp [childHeap,f]; omega)
  have tabB := tab.untouched ab (by
    intro j hj; have mem := Finset.mem_Ico.mp hj; rw [cap] at mem
    have bank : j∉childRegs := fun hit => by have := (show childRegs⊆Face.bankArea by decide) hit; simp [Face.bankArea] at this; omega
    apply Finset.notMem_union.mpr; refine ⟨bank,fun hit => ?_⟩
    have low := (Finset.mem_Ico.mp hit).1; change pt ≤ j at low; omega)
  have idxB := (cReg index (by decide)).trans idx
  obtain ⟨e,fold,be,_,_,meter⟩ := insert_list_path hb A tabB cap i _ _ dst c.out packed (by omega) out len idxB paid
  have motion := insert_with_motion_merged hb rk facets i _ _ dst limit A tabB cap (by omega) out idxB paid packed len
  have he := hb.keep be (by decide) (fun _ hit => (Finset.mem_Ico.mp hit).1) (by decide)
  have fReg (reg : R) (free : reg.val∉foldRegs) := be reg.val (by have := reg.isLt; simp [foldWrites,parentWords,free]; omega)
  have remE := (fReg remaining (by decide)).trans ((cReg remaining (by decide)).trans left)
  have ix : e 209=(i : ℤ) := (fReg index (by decide)).trans ((cReg index (by decide)).trans idx)
  have oneE : e 45=1 := he.base.literals.2.1
  let g := e.update 209 ((i+1 : ℕ) : ℤ)
  have incRun : Physical (op (inc index)) e g := by
    simpa [g,inc,op,one,index,Named.Op.lower,bank,Op.eval,ix,oneE] using Physical.instruction (inc index) e (by simp [inc,Named.Op.lower])
  have eg : SameOutside {209} e g := (SameOutside.refl _ _).update (by decide : 209∈({209} : Finset ℕ)) _
  obtain ⟨u,tick,_,_,_⟩ := countFee_path remaining k g _ _ (by decide) (by decide) (by decide)
    ((eg _ (by decide)).trans remE) ((eg _ (by decide : 45∉({209} : Finset ℕ))).trans he.base.literals.2.1) (meter.keep eg (by decide) (by decide))
  have z := Physical.append (xs := [op (inc index)]) (ys := countFee remaining) (incRun.seq (Physical.skip _)) tick
  let feeParts : List Text := [block [inc index,dec remaining],.ifPos remaining .skip (op (inc ledger))]
  have last : Physical (seqs feeParts) e u := z.congr_text (by
    intro pc
    simp [feeParts,countFee,seqs,op,block,lowered,Named.Stmt.lower,Nat.add_assoc,fragment,locations])
  have feeC := Executed.straight_bound last (k := 6) (by rfl)
  have split := Enum.enumerate_split (C5.initCols B) V (targetValue B i)
  have extra := Layer.extra_in_motion r
  change Executed.count (seqs (childParts++(insertList::feeParts))) a+_+_ ≤ _
  rw [Executed.append_count (xs := childParts) (ys := insertList::feeParts) enum (fold.seq last)]
  change _+Executed.count (.seq insertList (seqs feeParts)) b+_+_ ≤ _
  rw [Executed.seq fold last]
  unfold childFee at childC
  unfold childMeters at motion
  change _ ≤ (C5.enumerate (C5.initCols B) V (targetValue B i)).work+(inserted B V i A).work
  change _+_+_+_ ≤ ((C5.enumerate (C5.initCols B) V (targetValue B i)).out.foldlM (C5.layerInsert B i) A).work at motion
  change _ ≤ (C5.enumerate (C5.initCols B) V (targetValue B i)).work+
    ((C5.enumerate (C5.initCols B) V (targetValue B i)).out.foldlM (C5.layerInsert B i) A).work
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
