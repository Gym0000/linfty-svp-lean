import LinftySVP.Layered.Impl.ReduceBasis.ShortPageEnter
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageVolume

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort SlideInvoke SlideInner

theorem fuel_in_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (k : ℕ) :
    let B := Top.projectedBlock (rounds A j.val).out j
    bitsOfVolume B k+1 ≤ page a.n a.S := by
  intro B
  let x := a.n+a.S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have dim : a.n-j.val ≤ x := by dsimp [x]; omega
  have basis := C5.Widths.projected_power reach j
  have w : width B ≤ x^924 := basis.trans (by
    simpa only [←pow_mul] using (Nat.pow_le_pow_left (scale_upper a) 462))
  obtain ⟨c,_,eq,cap⟩ := SlideVolume.prefixInteger B (C5.Widths.projected_rank reach j) (Nat.sub_le (a.n-j.val) k)
  have bound : bitsOfVolume B k+1 ≤ 6*width B*(a.n-j.val)+2 := by
    have size := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
    unfold bitsOfVolume
    rw [eq,Rat.num_natCast,Int.natAbs_natCast]
    omega
  have room : 6*width B*(a.n-j.val)+2 ≤ x^2048 := by
    calc
      _ ≤ 6*x^924*x+2 := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  exact bound.trans (room.trans ((Nat.le_add_left _ _).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^a.n))))

private theorem loopWires_area {m d k qs} (l : SlideShort.Layout m d k qs) (n : ℕ) (i : ℕ) :
    i ∈ destinations (loopFp l) (loopWires l n) ↔
    i=152 ∨ i=155 ∨ i=loopFp l ∨ i=loopFp l+1 ∨ i=loopFp l+2 ∨ i=loopFp l+3 ∨
      i=loopFp l+5 ∨ i=loopFp l+9 ∨ i=loopFp l+10 ∨ i=loopFp l+14 ∨ i=loopFp l+15 ∨ i=loopFp l+16 := by
  simp [destinations,loopWires,or_assoc]

macro "short_loop_transfer_bounds" l:ident : tactic => `(tactic|
  (try simp only [loopWires_area] at *
   try simp only [prepArea,savedArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,loopFp] at *
   short_layout $l))
macro "short_loop_transfer_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; short_loop_transfer_bounds $l)
    | (apply park_plane; intro _ _ _; short_loop_transfer_bounds $l)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· short_loop_transfer_reads l); (· intro i h; short_loop_transfer_bounds l)))
set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dsimp only [xs,cp] at *; short_loop_transfer_reads l); (· intro i h; short_loop_transfer_bounds l)))
theorem loopTransferP {m d k qs} (w : Window) (l : SlideShort.Layout m d k qs) (n : ℕ)
    (hm : m<w.hi) (hd : d<w.hi) (hk : k<w.hi) (fuel : n<w.hi) (room : loopFp l+96<w.hi) :
    let xs := loopWires l n
    Top.PRule w (seqs (transferTexts xs)) (prepArea (loopFp l)) (initial l.work (loopFp l) low xs)
      (passed (loopFp l) xs++savedWords l.work (loopFp l) low) 91 := by
  intro xs
  let cp := loopFp l
  have hf : 257<l.work := by short_layout l
  have sep : l.work+96 ≤ cp := le_rfl
  have pass := passWiresP w l.work cp xs hf sep room (by
    intro y hy; simp only [xs,loopWires,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      dsimp only <;> refine ⟨by decide,by decide,?_⟩ <;> short_layout l)
    (by change ([0,1,2,3,5,9,10,14,15,16]:List ℕ).Nodup; decide)
  have legal : ∀ x∈xs, x.src<96 ∧ x.dst<80 ∧ x.dst≠11 := by
    intro x hx; simp only [xs,loopWires,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have ref := SlideInvoke.prepare l.work cp low xs hf sep legal
    (by change ([0,1,2,3,5,9,10,14,15,16]:List ℕ).Nodup; decide)
  apply recoverPaid ref
  have run : ∃ f, Top.PRule w (seqs (transferTexts xs)) (prepArea cp) (initial l.work cp low xs) [] f := by
    eapply Exists.intro
    apply Top.beginP
    adv (Top.loadP w l.work 11 cp 151 hf (by omega) (by omega))
    adv (Top.toChildP w cp 80 3 (by decide) l.work (by omega) (by omega) (by omega) (by omega))
    adv (saveChildP w cp (by omega) (by omega))
    apply Top.advanceP pass
    · short_loop_transfer_reads l
    · intro i h; dsimp only [xs,cp] at *; short_loop_transfer_bounds l
    adv₂ (innerPointerP w 152 cp 96 (by omega) room)
    adv₂ (Top.toChildP w cp 11 152 (by decide) (cp+96) (by omega) (by omega) (by omega) (room))
    have switch := innerPointerP w 3 cp 0 (by omega) (by omega)
    rw [Nat.add_zero] at switch
    adv₂ switch
    exact Top.finishP (by slide_read_sources)
  obtain ⟨_,path⟩ := run
  exact (InstallWindow.ofPFrag path).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
