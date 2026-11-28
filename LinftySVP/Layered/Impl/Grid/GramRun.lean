import LinftySVP.Layered.Impl.Grid.Gram
import LinftySVP.Layered.Impl.Grid.Products

namespace LinftySVP.Layered.Main.Impl.Grid.GramRun
open Algorithm Structured Model Kit
open scoped Matrix
set_option maxRecDepth 6000
open private Candidate.IntegerPreimage.KernelRegs Candidate.IntegerPreimage.KernelRegs.keep
  Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.adjAddr Candidate.IntegerPreimage.productAddr
  Candidate.IntegerPreimage.areaEnd Candidate.IntegerPreimage.adjWidth Candidate.IntegerPreimage.buildFee
  Candidate.IntegerPreimage.rectanglePlan Candidate.IntegerPreimage.squarePlan
  Candidate.IntegerPreimage.normal_matrix Candidate.IntegerPreimage.build_adj_spec
  Candidate.IntegerPreimage.adj_product_spec Candidate.IntegerPreimage.rectangular_room
  Candidate.IntegerPreimage.rectangle_product Candidate.IntegerPreimage.scaled_magnitude
  Candidate.IntegerPreimage.multiply_magnitude Candidate.IntegerPreimage.times_power
  Candidate.IntegerPreimage.adjustCells Candidate.IntegerPreimage.adjust_low
  Candidate.IntegerPreimage.adjust_gram Candidate.IntegerPreimage.matrixAt_keep
  Candidate.IntegerPreimage.makeGram Candidate.IntegerPreimage.buildAdj Candidate.IntegerPreimage.adjProduct
  Candidate.IntegerPreimage.productWith from LinftySVP.Layered.Impl.Candidate
open private Products.product_writes from LinftySVP.Layered.Impl.Grid.Products

abbrev Headers := Candidate.IntegerPreimage.KernelRegs
abbrev gramAddr := Candidate.IntegerPreimage.gramAddr
abbrev adjAddr := Candidate.IntegerPreimage.adjAddr
abbrev productAddr := Candidate.IntegerPreimage.productAddr
abbrev top (b n : ℕ) := Candidate.IntegerPreimage.areaEnd n b
abbrev width (n T : ℕ) := (n+2)*Candidate.IntegerPreimage.adjWidth (2*T+n) n
abbrev matrixSteps (n : ℕ) := n*(n*(10*n+14)+10)+15
def steps (n : ℕ) := 3*matrixSteps n + Candidate.IntegerPreimage.buildFee n + 1
def writes (b n : ℕ) := Finset.Ico 60 110 ∪ ({189,256} ∪ Finset.Ico (gramAddr b n) (top b n))

private theorem adj_width {n T} (C : ZMat n) (small : Products.matrixWidth C T) :
    Products.matrixWidth (Gram.normal C) (2*T+n) ∧ Products.matrixWidth (Gram.adj C) (width n T) := by
  have G : Products.matrixWidth (Gram.normal C) (2*T+n) := by
    rw [two_mul]
    exact Candidate.IntegerPreimage.multiply_magnitude (L := Cᵀ) (R := C) (fun i j => small j i) small
  refine ⟨G,?_⟩
  have h := Candidate.IntegerPreimage.scaled_magnitude (Gram.normal C) G (n-1) (Nat.sub_le ..)
  intro i j
  exact (h i j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (show n-1 ≤ n+2 by omega)))

private theorem width_base (n T : ℕ) : 2*T+n ≤ width n T := by
  have a : 2*T+n ≤ Candidate.IntegerPreimage.adjWidth (2*T+n) n := by
    unfold Candidate.IntegerPreimage.adjWidth; omega
  exact a.trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem keep_headers {n b m u} (r : Headers n b m) (f : SameOutside (writes b n) m u) (lo : 257 ≤ b) :
    Headers n b u := by
  apply Candidate.IntegerPreimage.KernelRegs.keep r f
  intro i hi
  simp [writes,gramAddr,Candidate.IntegerPreimage.gramAddr] at hi
  omega

private theorem product_sub {b n o} (lo : gramAddr b n ≤ o) (hi : o+n*n ≤ top b n) :
    Products.writes o (n*n) ⊆ writes b n := by
  intro j hj; simp [writes,Products.writes,show ctl=256 from rfl] at hj ⊢; omega

private theorem read_factor {w : Window} {m : Memory} {p : ℕ} {v : ℤ}
    (room : 257 ≤ p) (cap : p < w.hi) (ptr : m 48 = p) (read : m p = v)
    (word : bits v ≤ (w.env 0).width) :
    let u := evalBlock [.load 189 48] m
    Steps w (block [.load 189 48]) m u 1 ∧ SameOutside {189} m u ∧ u 189 = v := by
  have wp : addressBits p ≤ (w.env 0).width :=
    (cast_bits_le cap.le).trans (by simp [Window.env]; omega)
  have addr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_⟩
  · simp [safeBlock,safeOp,Op.instruction,Named.Op.lower,addr,memoryAddresses,operands,ptr,read,word,wp]; omega
  · simp [writesIn,Named.Op.lower,addr,Op.writeAddress]
  · simp [evalBlock,Named.Op.lower,addr,Op.eval,Finsupp.update_apply,ptr,read]

/-- The same run provides C*Q in the old Gram buffer and its signed scalar
in register 189. The input integer array and the caller frame are preserved. -/
theorem run {w : Window} {m : Memory} {n b T : ℕ} (C : ZMat n) (hn : 0 < n)
    (lo : 257 ≤ b) (cap : top b n ≤ w.hi) (r : Headers n b m) (input : Products.matrixAt m b C)
    (small : Products.matrixWidth C T) (fit : 2*width n T+n+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w Gram.products m u k ∧ k ≤ steps n ∧ SameOutside (writes b n) m u ∧
      Products.matrixAt u (gramAddr b n) (C*Gram.adj C) ∧ u 189 = Gram.signed C hn := by
  let G := 2*T+n
  let U := width n T
  have low := width_base n T
  change G ≤ U at low
  have cs : Products.matrixWidth C U := fun i j =>
    (small i j).trans (Nat.pow_le_pow_right (by decide) (show T ≤ U by dsimp [G] at low; omega))
  obtain ⟨gs0,qs⟩ := adj_width C small
  have gs : Products.matrixWidth (Gram.normal C) U := fun i j => (gs0 i j).trans (Nat.pow_le_pow_right (by decide) low)
  have hCap := cap
  unfold top Candidate.IntegerPreimage.areaEnd at hCap
  have n2 := Nat.le_mul_of_pos_right n hn
  have enough : n ≤ w.hi := by omega
  have gstart : gramAddr b n = b+n*n+n := rfl
  have qstart : adjAddr b n = b+2*(n*n)+2*n := rfl
  have pstart : productAddr b n = b+3*(n*n)+2*n := rfl
  have end' : top b n = b+4*(n*n)+2*n := rfl
  have qaddr : Candidate.IntegerPreimage.adjAddr b n = adjAddr b n := rfl
  have gaddr : Candidate.IntegerPreimage.gramAddr b n = gramAddr b n := rfl
  have paddr : Candidate.IntegerPreimage.productAddr b n = productAddr b n := rfl
  obtain ⟨v,i,pathG,ik,ff,gm⟩ := Candidate.IntegerPreimage.normal_matrix C hn lo cap r input small
    (Candidate.IntegerPreimage.times_power n (2*T)) (by (dsimp [G] at *; omega))
  have fg : SameOutside (writes b n) m v :=
    ff.mono ((Products.product_writes true).trans (product_sub (b := b) (n := n)
      (o := gramAddr b n) le_rfl (by omega)))
  have rv := keep_headers r fg lo
  obtain ⟨z,j,pathQ,jk,fq,qm⟩ := Candidate.IntegerPreimage.build_adj_spec (Gram.normal C) gs0 hn lo cap fit rv gm
  have adjSub : Candidate.IntegerPreimage.adjustCells b n ⊆ writes b n := by
    intro x hx
    simp [Candidate.IntegerPreimage.adjustCells,writes,top,gramAddr,Candidate.IntegerPreimage.gramAddr,
      Candidate.IntegerPreimage.adjAddr] at hx ⊢
    omega
  have hQ := fg.trans (fq.mono adjSub)
  have gm' := Candidate.IntegerPreimage.matrixAt_keep gm fq (Candidate.IntegerPreimage.adjust_gram lo)
  have grow := Candidate.IntegerPreimage.times_power n (2*U)
  have bigWidth : max (2*U) (2*U+n)+1 ≤ (w.env 0).width := by simpa [U] using fit
  obtain ⟨t,l,pathP,lk,fp,pm⟩ := Candidate.IntegerPreimage.adj_product_spec (Gram.normal C) (Gram.adj C)
    hn lo cap (keep_headers r hQ lo) gm' qm gs qs grow bigWidth
  have fp' := fp.mono (Products.product_writes (n := n) (c := n) (r := n) (s := n)
    (p := gramAddr b n) (q := adjAddr b n) (o := productAddr b n) false)
  have hP := hQ.trans (fp'.mono (product_sub (by omega) (by omega)))
  have rt := keep_headers r hP lo
  have qnow := Candidate.IntegerPreimage.matrixAt_keep qm fp' (by
    intro x xa xb; simp [Products.writes,show ctl=256 from rfl]; omega)
  have val : t (productAddr b n) = Gram.signed C hn := by simpa [Gram.signed] using pm ⟨0,hn⟩ ⟨0,hn⟩
  have st := Candidate.IntegerPreimage.multiply_magnitude gs qs ⟨0,hn⟩ ⟨0,hn⟩
  have sw : bits (Gram.signed C hn) ≤ (w.env 0).width := by
    have bnd : (Gram.signed C hn).natAbs ≤ 2^(2*U+n) := by
      unfold Gram.signed; rw [two_mul]; exact st
    have := Nat.size_le_size bnd
    rw [Nat.size_pow] at this
    exact this.trans fit
  obtain ⟨read,fr,tag⟩ := read_factor (by omega : 257 ≤ productAddr b n) (by omega) (Candidate.IntegerPreimage.KernelRegs.product rt) val sw
  let y := evalBlock [.load 189 48] t
  have hall := hP.trans (fr.mono (by simp [writes]))
  have ry := keep_headers r hall lo
  have cy := Candidate.IntegerPreimage.matrixAt_keep input hall (by
    intro x xa xb; simp [writes]; omega)
  have qy := Candidate.IntegerPreimage.matrixAt_keep qnow fr (by intro x xa xb; simp; omega)
  have layout := Candidate.IntegerPreimage.rectangular_room (w := w) (n := n) (c := n) (r := n) (s := n)
    (p := b) (q := adjAddr b n) (o := gramAddr b n) false hn le_rfl le_rfl enough enough lo (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega))
  obtain ⟨u,k,last,kb,fl,joint⟩ := Candidate.IntegerPreimage.rectangle_product false 43 47 45 7 7 7
    (by decide) (Candidate.IntegerPreimage.KernelRegs.matrix ry) (Candidate.IntegerPreimage.KernelRegs.adj ry) (Candidate.IntegerPreimage.KernelRegs.gram ry) (Candidate.IntegerPreimage.KernelRegs.dim ry) (Candidate.IntegerPreimage.KernelRegs.dim ry) (Candidate.IntegerPreimage.KernelRegs.dim ry) (Candidate.IntegerPreimage.KernelRegs.one ry) (Candidate.IntegerPreimage.KernelRegs.zero ry) (Candidate.IntegerPreimage.KernelRegs.dim ry) layout le_rfl le_rfl hn
    C (Gram.adj C) cy qy cs qs grow bigWidth
  have dest := fl.mono (Products.product_writes false)
  refine ⟨u,_,pathG.seq (pathQ.seq (pathP.seq (read.seq last))),?_,
    hall.trans (dest.mono (product_sub le_rfl (by omega))),fun i j => joint i j i.isLt j.isLt,?_⟩
  · unfold steps matrixSteps; omega
  · exact (dest 189 (by simp [Products.writes,show ctl=256 from rfl]; omega)).trans tag

end LinftySVP.Layered.Main.Impl.Grid.GramRun
