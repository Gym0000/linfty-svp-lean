import LinftySVP.Layered.Impl.ReduceBasis.MVHeightGramDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightFuelDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightCopyDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26

private theorem gram_front_count {m d p s cp : ℕ} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (v : Memory)
    (mat : BasisAt B p s v) (ptr : v arena.val=(cp : ℤ)) (hi : 257<cp)
    (sep : ∀ (i : Fin m) (j : Fin d), p+i.val*s+2*j.val+1<cp) (lit : Literals v) :
    Executed.count (seqs gramParts) v ≤ 26+(10+16*d)*m+Kern.gramSteps m d (SlideGramSize.gramWidth B) := by
  obtain ⟨a,saveRun,va,_,next⟩ := save_path v lit
  have ma := mat.keepBank va (by decide) (by decide)
  have la := local_literals (va.mono (by decide : savedRegs⊆locals 228)) lit
  have copyCost := copy_matrix_count B a ma hi sep (next.trans ptr) la
  obtain ⟨b,copy,ab,stored⟩ := copy_matrix_path B p s cp a ma hi sep (next.trans ptr) la
  have reg (r : R) (safe : r.val∉copyRegs) := ab r.val (by have := r.isLt; simp [words,safe]; omega)
  have lb : Literals b := ⟨(reg 44 (by decide)).trans la.1,(reg 45 (by decide)).trans la.2.1,(reg 46 (by decide)).trans la.2.2⟩
  obtain ⟨c,set,bc,stat⟩ := headers_path cp m d b ((reg arena (by decide)).trans ((va _ (by decide)).trans ptr))
    ((reg rows (by decide)).trans ma.height) ((reg rank (by decide)).trans ma.columns) lb
  have read (i : Fin m) (j : Fin d) := keepPair bc (by simp [headerWrites]; omega : cp+2*(i.val*d+j.val)∉headerWrites)
    (by simp [headerWrites]; omega : cp+2*(i.val*d+j.val)+1∉headerWrites) (stored i j)
  let budget : Budget := ⟨0,gramTop cp m d,gramWidthBound B cp⟩
  obtain ⟨e,k,run,spent,_,_⟩ := gram_run B cp hi ad.independent budget.window budget.fits_window.1 budget.fits_window.2 c stat read
  obtain ⟨u,path,_,_⟩ := gram_path B cp hi c stat read
  have gc := (Executed.of_steps run).le.trans spent
  obtain ⟨_,reset,rs⟩ := straight_count (t := constants) (n := 3) rfl u
  let fin := reset.seq (Physical.skip _)
  let endRun := path.seq fin
  have st := Executed.straight_bound set (k := 11) (by rfl)
  have sv := Executed.straight_bound saveRun (k := 7) (by rfl)
  change Executed.count (.seq save (.seq copyBasis (.seq headers (.seq Gram.code (.seq constants .skip))))) v≤_
  rw [Executed.seq saveRun (copy.seq (set.seq endRun)),Executed.seq copy (set.seq endRun),Executed.seq set endRun,
    Executed.seq path fin,Executed.seq reset (Physical.skip _),Executed.skip]
  change Executed.count copyBasis a ≤ 5+(5+(5+(5+11)*d))*m at copyCost
  simp only [show 5+(5+11)*d=5+16*d by omega,show ∀ x : ℕ, 5+(5+x)=10+x by omega] at copyCost
  omega

/-- Budget shared by copy, headers, sums, restore, division and bisection.
The Gram table has its separate quarter of the same matrix charge. -/
private theorem admin_quarter {m d} (B : Mat m d) (pos : 0<d) (mr : d ≤ m) :
    let G := SlideVolume.volumeWidth B
    let H := sumLimit d G
    4*((26+(10+16*d)*m)+(7+(85+60*H)*d)+6+(87+99*H)) ≤ arithmeticFee (width B) := by
  intro G H
  let s := C5.width B
  have bound := SlideLLL.dimCharge B
  have mm : m ≤ s := by dsimp only [s]; omega
  have dd : d ≤ s := by dsimp only [s]; omega
  have big : 5 ≤ s := by dsimp only [s]; omega
  let A := sumLimit s (6*s*s+2*s+2)
  have h : H≤A := by dsimp only [H,G,A,sumLimit,SlideVolume.volumeWidth,s]; gcongr
  calc
    _ ≤ 4*((26+(10+16*s)*s)+(7+(85+60*A)*s)+6+(87+99*A)) := by gcongr
    _ ≤ arithmeticFee s := by
      dsimp only [A,sumLimit,arithmeticFee]
      obtain ⟨z,eq⟩ := Nat.exists_eq_add_of_le big; rw [eq]; ring_nf; omega

/-- The entire prefix-height kernel pays for its dense copy, all Gram
columns, last squared height, sum and integer layer fuel at one execution. -/
theorem code_debit {m r p s cp : ℕ} (B : Mat m (r+1)) (rk : FullColRank B) (v : Memory)
    (mat : BasisAt B p s v) (ptr : v arena.val=(cp : ℤ)) (hi : 257<cp)
    (sep : ∀ (i : Fin m) (j : Fin (r+1)), p+i.val*s+2*j.val+1<cp) (lit : Literals v) :
    2*Executed.count code v ≤ arithmeticFee (width B) := by
  have mr : r+1 ≤ m := by simpa only [Module.finrank_pi,Fintype.card_fin] using rk.fintype_card_le_finrank
  have ad : SlideOracleV2.Admissible B := ⟨by omega,mr,rk⟩
  obtain ⟨b,gram,_,saved,lb,_,ranked,sp,table⟩ := gram_setup B p s cp v mat ptr hi sep lit
  have high : 257<Gram.baseS cp m (r+1) := by simp [Gram.baseS,Gram.baseG]; omega
  obtain ⟨c,sum,bc,total,last⟩ := sum_path B _ b high sp ranked lb table
  have lc := local_literals (bc.mono (by decide : sumRegs⊆locals 206)) lb
  obtain ⟨e,back,ce,_⟩ := restore_path v c (saved.keep bc (by decide)) lc
  have le := local_literals (ce.mono (by decide : restoreRegs⊆locals 169)) lc
  have eSum := keepPair ce (by decide) (by decide) total
  have eLast := keepPair ce (by decide) (by decide) last
  obtain ⟨u,fuelRun,_,_⟩ := fuel_path B e le eSum eLast
  let H := sumLimit (r+1) (SlideVolume.volumeWidth B)
  have squareBounds (j : Fin (r+1)) := (SlideVolume.operands B rk j).2.1
  have fC := fuel_count B e le eSum eLast _ squareBounds
  have sC := sum_count B b high sp ranked lb table _ squareBounds
  have gC := gram_front_count B ad v mat ptr hi sep lit
  have rC := Executed.straight_bound back (k := 6) (by rfl)
  let restoreOnly := back.seq (Physical.skip _)
  let tail := Physical.append (xs := [restore]) (ys := fuelParts) restoreOnly fuelRun
  let mid := Physical.append (xs := sumParts) (ys := [restore]++fuelParts) sum tail
  change 2*Executed.count (seqs (gramParts++(sumParts++([restore]++fuelParts)))) v ≤ _
  rw [Executed.append_count (xs := gramParts) (ys := sumParts++([restore]++fuelParts)) gram mid,
    Executed.append_count (xs := sumParts) (ys := [restore]++fuelParts) sum tail,
    Executed.append_count (xs := [restore]) (ys := fuelParts) restoreOnly fuelRun]
  change 2*(_+(_+(Executed.count (.seq restore .skip) c+_)))≤_
  rw [Executed.seq back (Physical.skip _),Executed.skip]
  have raw := SlideOracleV2.gram_quarter B (ad.positive.trans_le mr) ad.positive
  have adm := admin_quarter B ad.positive mr
  change 4*((26+(10+16*(r+1))*m)+(7+(85+60*H)*(r+1))+6+(87+99*H)) ≤ _ at adm
  change Executed.count (seqs sumParts) b≤7+(85+60*H)*(r+1) at sC
  change Executed.count (seqs fuelParts) e≤87+99*H at fC
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
