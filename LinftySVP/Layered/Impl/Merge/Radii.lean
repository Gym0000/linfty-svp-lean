import LinftySVP.Layered.Impl.Merge.WireFields

/-! From the wire scale and level through both unreduced radii, the ordered
list pointers, and the exact setup fee requested from guard C11. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Radii
open Algorithm Structured Kit Model

abbrev seed : Ops := [.add 85 84 13,.mul 51 51 85,.mul 52 52 84,.const 85 20,.const 86 19]
abbrev endOps : Ops := [.mul 53 51 85,.mul 54 52 86,.add 46 42 56,.add 46 46 58,.add 46 46 13,.mul 46 46 45]
def writes := WireFields.fieldsWrites ∪ {46,53,54,85,86,213,ctl}

private theorem seed_run {w : Window} {m : Memory} (x d cub : ℕ)
    (raw : m 51 = x) (den : m 52 = d) (value : m 84 = cub) (one : m 13 = 1) (room : 256 < w.hi)
    (wx : x.size ≤ (w.env 0).width) (wd : d.size ≤ (w.env 0).width)
    (cw : (cub+1).size ≤ (w.env 0).width) :
    let z := evalBlock seed m
    Steps w (block seed) m z 5 ∧ SameOutside ({51,52,85,86}:Finset ℕ) m z ∧
      z 51 = (x*(cub+1) : ℕ) ∧ z 52 = (d*cub : ℕ) ∧ z 85 = 20 ∧ z 86 = 19 := by
  let tr : List Signed.Line := [.add 85 84 13 cub 1,.mul 51 51 85 x (cub+1 : ℕ),.mul 52 52 84 d cub,.lit 85 20,.lit 86 19]
  have w20 : bits (20:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 20 ≤ w.hi)
  have w19 : bits (19:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 19 ≤ w.hi)
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have xx : addressBits x ≤ _ := wx
  have dd : addressBits d ≤ _ := wd
  have cc : addressBits cub ≤ _ := (Nat.size_le_size (Nat.le_succ cub)).trans cw
  have c1 : bits ((cub:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact cw
  have valid : Signed.valid w {51,52,85,86} tr m := by
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.dest,Signed.Line.value,Signed.Line.put,Refines.Arithmetic.eval,
      Finsupp.update_apply,one,value,raw,den,w20,w19,wo,c1,cc,dd,xx]
  obtain ⟨safe,wrote,e⟩ := Signed.trace room valid
  change evalBlock seed m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame wrote,by rw [e]; simp [tr,Signed.replay,Signed.Line.put,
    Signed.Line.dest,Signed.Line.value,Refines.Arithmetic.eval,Finsupp.update_apply]⟩

private theorem finish {w : Window} {m : Memory} (x d C l r fee : ℕ)
    (xn : m 51 = x) (xd : m 52 = d) (tw : m 85 = 20) (nt : m 86 = 19) (one : m 13 = 1)
    (cap : m 42 = C) (left : m 56 = l) (right : m 58 = r) (charge : m 45 = fee) (room : 256 < w.hi)
    (numW : x.size ≤ (w.env 0).width) (denW : d.size ≤ (w.env 0).width)
    (countW : (C+l+r+1).size ≤ (w.env 0).width) (feeW : fee.size ≤ (w.env 0).width) :
    let z := evalBlock endOps m
    Steps w (block endOps) m z 6 ∧ SameOutside ({46,53,54}:Finset ℕ) m z ∧
      z 53 = (x*20 : ℕ) ∧ z 54 = (d*19 : ℕ) ∧ z 46 = ((C+l+r+1)*fee : ℕ) := by
  let tr : List Signed.Line := [.mul 53 51 85 x 20,.mul 54 52 86 d 19,.add 46 42 56 C l,
    .add 46 46 58 (C+l : ℕ) r,.add 46 46 13 (C+l+r : ℕ) 1,.mul 46 46 45 (C+l+r+1 : ℕ) fee]
  have w20 : bits (20:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 20 ≤ w.hi)
  have w19 : bits (19:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 19 ≤ w.hi)
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have nx : addressBits x ≤ _ := numW
  have dx : addressBits d ≤ _ := denW
  have fx : addressBits fee ≤ _ := feeW
  have bw (i : ℕ) (le : i ≤ C+l+r+1) : bits (i:ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans countW
  have c1 : addressBits C ≤ _ := bw C (by omega)
  have l1 : addressBits l ≤ _ := bw l (by omega)
  have r1 : addressBits r ≤ _ := bw r (by omega)
  have s1 := bw (C+l) (by omega)
  have s2 := bw (C+l+r) (by omega)
  have s3 := bw (C+l+r+1) le_rfl
  simp only [Nat.cast_add,Nat.cast_one] at s1 s2 s3
  have valid : Signed.valid w {46,53,54} tr m := by
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.dest,Signed.Line.value,Signed.Line.put,Refines.Arithmetic.eval,
      Finsupp.update_apply,xn,xd,tw,nt,one,cap,left,right,charge,w20,w19,wo,nx,dx,fx,c1,l1,r1,s1,s2,s3]
  obtain ⟨safe,wrote,e⟩ := Signed.trace room valid
  change evalBlock endOps m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame wrote,by rw [e]; simp [tr,Signed.replay,Signed.Line.put,
    Signed.Line.dest,Signed.Line.value,Refines.Arithmetic.eval,Finsupp.update_apply]⟩

structure Output (w : Window) (a : Input) (ell : ℚ) (j l r : ℕ) (m : Memory) : Prop where
  radii : Geometry.Radii m (WireFacts.radius a ell j) (WireFacts.radius a ell (j+1))
  fee : m 46 = (setupFee a.n a.S l r : ℕ)
  stride : m 41 = (2*a.n : ℕ)
  leftCount : m 56 = l
  left : m 55 = (Empty.leftAddr w a.n+1 : ℕ)
  rightCount : m 58 = r
  right : m 57 = (Empty.rightAddr w a.n l+1 : ℕ)

theorem steps {w a d j xs ys red} (m : Memory)
    (packet : PacketData w (Request.merge (a := a) d j xs ys).payload m)
    (call : MergeAt red a d j xs ys) (width : (Request.merge (a := a) d j xs ys).widthOK)
    (sz : sized w a 5 (Request.merge (a := a) d j xs ys).payload)
    (dim : m 40 = a.n) (cap : m 42 = (3^a.n : ℕ)) (fee : m 45 = (overhead a.n a.S : ℕ))
    (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (three : m 15 = 3) :
    ∃ z k, Steps w Machine.wireFields m z k ∧ k ≤ 6*j+47 ∧ SameOutside writes m z ∧
      Output w a d.ell j xs.length ys.length z := by
  let rad := WireFacts.radius a d.ell
  have phase := WireFacts.scale call
  obtain ⟨ellWidth,_⟩ := WireFacts.payload_width width
  have thick := WireFacts.wide a sz
  have payload : payloadBits a ≤ WireFacts.B a := by unfold WireFacts.B; omega
  have small (t : ℕ) (ht : t ≤ j+1) := WireFacts.radius_size a d.ell t (by omega) ellWidth.1 ellWidth.2
  have bankRoom : 256 < w.hi := by have := packet.room; have := w.above; omega
  have levels : j.size ≤ (w.env 0).width := by
    have v : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    have v' : j ≤ WireFacts.B a := by unfold WireFacts.B; omega
    omega
  obtain ⟨scan,fr,parsed⟩ := WireFields.read m packet dim one two three
    (ellWidth.1.trans (by omega)) (ellWidth.2.trans (by omega)) levels
  let u := evalBlock WireFields.fields m
  have cubic := Implementation.addressBits_pow_le a.n 3
  have nBits := Implementation.MatrixParsing.addressBits_le_value a.n
  have cube1 := Implementation.MatrixParsing.addressBits_add_le (a.n^3) 1
  have oneBit : addressBits 1 = 1 := rfl
  have cubicFits : (a.n^3+1).size ≤ (w.env 0).width := by
    change addressBits (a.n^3+1) ≤ _; unfold WireFacts.B at thick; omega
  have positive := a.valid.1
  obtain ⟨v,k,pow,kc,pf,cube⟩ := Powers.literal (w := w) 84 40 3 a.n (by decide) (by decide)
    ((fr 40 (by decide)).trans dim) ((fr 12 (by decide)).trans zero) bankRoom (fun t ht =>
      (Nat.size_le_size ((Nat.pow_le_pow_right positive ht).trans (Nat.le_succ _))).trans cubicFits)
  have actual : (d.ell.num.natAbs : ℤ) = d.ell.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr phase.1.le)
  have vv (i : ℕ) (safe : i ∉ ({84,213}:Finset ℕ)) := pf i safe
  have vu := (pf 13 (by decide)).trans ((fr 13 (by decide)).trans one)
  obtain ⟨seedRun,seedFrame,smallNum,smallDen,tw,nt⟩ := seed_run (w := w) d.ell.num.natAbs d.ell.den (a.n^3)
    ((vv 51 (by decide)).trans (parsed.num.trans actual.symm)) ((vv 52 (by decide)).trans parsed.den)
    cube vu bankRoom (ellWidth.1.trans (by omega)) (ellWidth.2.trans (by omega)) cubicFits
  let t := evalBlock seed v
  have fixed := pf.mono (show {84,213} ⊆ writes by decide)
  have mid := fixed.trans (seedFrame.mono (show {51,52,85,86} ⊆ writes by decide))
  have st83 := (seedFrame 83 (by decide)).trans ((pf 83 (by decide)).trans parsed.level)
  have c1 := (seedFrame 13 (by decide)).trans vu
  obtain ⟨s,loop,lf,sn,sd⟩ := WireFields.scale_loop (w := w) a d.ell j t 0 j (by omega)
    (by simpa [WireFacts.radius] using smallNum) (by simpa [WireFacts.radius] using smallDen)
    st83 c1 tw nt bankRoom levels (fun i hi => ⟨(small i (by omega)).1.trans (by omega),(small i (by omega)).2.trans (by omega)⟩)
  have beyond : SameOutside writes u s := mid.trans (lf.mono (by decide))
  have allBefore := (fr.mono (show WireFields.fieldsWrites ⊆ writes from Finset.subset_union_left)).trans beyond
  have par (i : ℕ) (a1 : i ∉ ({84,213}:Finset ℕ)) (a2 : i ∉ ({51,52,85,86}:Finset ℕ))
      (a3 : i ∉ WireFields.radiusWrites) := (lf i a3).trans ((seedFrame i a2).trans (pf i a1))
  have left := (par 56 (by decide) (by decide) (by decide)).trans parsed.leftCount
  have right := (par 58 (by decide) (by decide) (by decide)).trans parsed.rightCount
  have fit := Request.listsFit_of_domain (Request.merge (a := a) d j xs ys) red call
  have setup := setupFee_le fit.1 fit.2 (S := a.S)
  have reserve : addressBits (Wcap a.n a.S) ≤ WireFacts.B a := by
    apply (Implementation.ClosureThreshold.Wmax_width a.n a.S).trans
    apply le_trans _ payload
    unfold payloadBits bootstrapBits; omega
  have countLe : 3^a.n+xs.length+ys.length+1 ≤ Wcap a.n a.S :=
    (Nat.le_mul_of_pos_right _ (Implementation.ClosureThreshold.price_pos _ _)).trans setup
  obtain ⟨endRun,ef,bn,bd,amount⟩ := finish (w := w) (rad j).num (rad j).den (3^a.n) xs.length ys.length
    (overhead a.n a.S) sn sd ((lf 85 (by decide)).trans tw) ((lf 86 (by decide)).trans nt)
    ((allBefore 13 (by decide)).trans one) ((allBefore 42 (by decide)).trans cap) left right
    ((allBefore 45 (by decide)).trans fee) bankRoom ((small j (by omega)).1.trans (by omega))
    ((small j (by omega)).2.trans (by omega)) ((Nat.size_le_size countLe).trans (reserve.trans (by omega)))
    ((Nat.size_le_size (fee_le_budget a.n a.S)).trans (reserve.trans (by omega)))
  have full := allBefore.trans (ef.mono (show {46,53,54} ⊆ writes by decide))
  have next := WireFacts.radius_next a d.ell j
  refine ⟨_,_,scan.seq (pow.seq (seedRun.seq (loop.seq (endRun.seq (Steps.skip w _))))),by omega,full,
    ⟨(full 12 (by decide)).trans zero,(full 13 (by decide)).trans one,(ef 51 (by decide)).trans sn,
     (ef 52 (by decide)).trans sd,next.1.symm ▸ bn,next.2.symm ▸ bd⟩,amount,
    (ef 41 (by decide)).trans ((par 41 (by decide) (by decide) (by decide)).trans parsed.stride),
    (ef 56 (by decide)).trans left,
    (ef 55 (by decide)).trans ((par 55 (by decide) (by decide) (by decide)).trans parsed.left),
    (ef 58 (by decide)).trans right,
    (ef 57 (by decide)).trans ((par 57 (by decide) (by decide) (by decide)).trans parsed.right)⟩

end LinftySVP.Layered.Main.Impl.Merge.Radii
