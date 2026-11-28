import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterKeysV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterScanV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedTail
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVector
import LinftySVP.Layered.Impl.ReduceBasis.MVRankWork

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
open MV.Filter (refs keysAt auxAt afterKeys endAt signedList)

/-- Intrinsic width of the rational keys before and after any stable merge. -/
noncomputable def sortKeyWidth {m d} (B : Mat m d) (S : List (Coeff d)) :=
  Finset.univ.sup (fun i : Fin S.length => UniformPreparedScore.wq (C5.score B 0 S[i]))

noncomputable def sortWords {m d} (B : Mat m d) (S : List (Coeff d)) := 2*sortKeyWidth B S+1

noncomputable def sortBudget {m d} (B : Mat m d) (S : List (Coeff d)) (T : ℕ) : Budget :=
  ⟨Sorting.sortSteps S.length,T,sortWords B S + T.size⟩

theorem filterSortResource {m d a T : ℕ} (B : Mat m d) (S : List (Coeff d)) (high : 257<a)
    (extent : endAt a d S.length≤T) :
    SortResource (keysAt a d S.length) (auxAt a d S.length) (refs B a S) (sortBudget B S T) := by
  let n := S.length
  let x := keysAt a d n
  let y := auxAt a d n
  let W := sortKeyWidth B S
  let X := sortWords B S + T.size
  have len : (refs B a S).length=n := Filter.refs_length ..
  have low : a+n*d≤x := Nat.le_add_right ..
  have mid : x+3*n=y := rfl
  have past : y+3*n+n*d≤T := extent
  have words : T.size≤X := Nat.le_add_left ..
  have room : Sorting.Room x y (refs B a S).length T X W :=
    ⟨(⟨by omega,by omega,Or.inl (by rw [len,mid])⟩),by omega,by omega,words,Nat.le_add_right ..⟩
  have keys : Sorting.KeysOK W X (refs B a S) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hk
    let ix : Fin S.length := ⟨i,hi⟩
    let f (j : Fin S.length) := UniformPreparedScore.wq (C5.score B 0 S[j])
    have le : UniformPreparedScore.wq (C5.score B 0 S[i]) ≤ W :=
      show f ix ≤ Finset.univ.sup f from Finset.le_sup (f := f) (Finset.mem_univ ix)
    have offset := Nat.mul_le_mul_right d hi.le
    change i*d≤n*d at offset
    exact ⟨UniformPreparedScore.width_of _ le,(Nat.size_le_size (by omega : a+i*d≤T)).trans words⟩
  refine ⟨Sort.sortWrites x y (refs B a S).length,?_⟩
  have eq : (⟨Sorting.sortSteps (refs B a S).length,T,X⟩ : Budget)=sortBudget B S T := by
    rw [Filter.refs_length]; rfl
  rw [← eq]
  exact (Sorting.sortIn (refs B a S) room keys).weaken (fun _ => id) (fun _ _ => True.intro)

private noncomputable def scanEntryOps {m d} (B : Mat m d) (S : List (Coeff d)) (ops : ℕ) :=
  ops+Filter.cost B S+Filter.sortingFee S.length (Filter.keyBits B S) d

noncomputable def filterSteps {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ) :=
  let S := signedList L
  let n := S.length
  13 + ((1+SlideMeasure.cost L.length (keysFee B L ops pk)) + (((21+5*n.size)+Sorting.sortSteps n) +
    (SlideMeasure.cost n (scanFee B S (scanEntryOps B S ops) (max pk (Filter.peakWidth B S)))+2)))

noncomputable def filterWords {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ) :=
  let S := signedList L
  max (keysWords B L ops pk) (max (sortChargeWords S.length d (Filter.keyBits B S) (ops+Filter.cost B S))
    (max (sortWords B S) (max (scanWords B S (scanEntryOps B S ops) (max pk (Filter.peakWidth B S)))
      (Filter.scanRun B L).out.length.size)))

/-- All three phases run in the same physical window. The only
placement-dependent contribution to the width is the single address term. -/
theorem filterV3 {m d p s vp a T : ℕ} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ)
    (hm : m≤T) (hd : d≤T) (hs : s≤T) (extent : endAt a d (2*L.length)≤T) :
    let n := 2*L.length
    let ans := C5.filterFacets B L
    FragmentIn Filter.body (Filter.writeArea a d n) (fun v => Filter.Source B L p s vp a v ∧ v arena.val=(a:ℤ) ∧ Ledger v ops pk)
      (fun u => ∃ start : ℕ, a ≤ start ∧ start+ans.out.length*d≤endAt a d n ∧ u Enum.output.val=(start:ℤ) ∧
        u Enum.length.val=(ans.out.length:ℤ) ∧ Packed u start ans.out ∧ Ledger u (ops+ans.localOps) (max pk ans.peak))
      ⟨filterSteps B L ops pk,T,filterWords B L ops pk+addressBits T⟩ := by
  intro n ans
  by_cases hi : 257<a
  · let S := signedList L
    let op := scanEntryOps B S ops
    let peak := max pk (Filter.peakWidth B S)
    have fit : endAt a d S.length≤T := by simpa only [S,Filter.signed_length] using extent
    have start := filterKeysResource (p:=p) (s:=s) (vp:=vp) B L ops pk hm hd hs extent
    have tested := filterScanIn (p:=p) (s:=s) B S op peak hm hd hs fit
    have all := filterInOfPhases B L p s vp a ops pk _ _ _ start (filterSortResource B S hi fit) tested
    have aT : a≤T := by dsimp [endAt,afterKeys,auxAt,keysAt,Filter.deltaAt] at extent; omega
    apply all.widen
    · rfl
    · change max 257 (max T (max (max 257 T) (max T 257)))≤T
      omega
    · have bound : (max 257 (endAt a d n)).size≤T.size := Nat.size_le_size (max_le (by omega) extent)
      have endW : (endAt a d n).size≤T.size := Nat.size_le_size extent
      dsimp only [filterBudget,Budget.join,keysBudget,sortPairBudget,sortBudget,scanBudget,filterWords,
        scanEntryOps,Algorithm.addressBits,FasterSVP.RAM.bitsN,S,op,peak,n]
      dsimp only [n] at bound endW
      simp only [Filter.signed_length,max_le_iff]
      repeat' apply And.intro
      all_goals omega
  · rintro _ _ _ ⟨base,_,_⟩
    have := base.high
    have := base.room
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
