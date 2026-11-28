import LinftySVP.Layered.Impl.Preprocess.RadiusTest
import LinftySVP.Layered.Impl.Preprocess.Receive

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess.Radius
open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped Classical BigOperators

theorem scan_run (x : Call) {m : Memory} {r : Reduction} (spec : ReductionSpec r)
    (avail : callable r x.request x.w) (fits : x.Fits) (rtn : Received x (r.select x.g.basis) m) :
    ∃ u k, Steps x.w scanRadius m u k ∧ k ≤ (18*x.a.n+16)*x.a.n+36 ∧
      SameOutside scanRegs m u ∧ HeaderData x u ∧
      (0 < u 59 ↔ fmax x.a.n x.ell < (Superlattice.exactColumnRadius (r.select x.g.basis) : ℚ)) ∧
      bits (u 59) ≤ (x.w.env 0).width := by
  let A := r.select x.g.basis
  let y := x.returnedCall A
  have packet : PacketData y.w y.request.payload m := by
    change PacketData x.w (x.returnedCall A).request.payload m
    rw [x.returned_payload]
    exact rtn.packet
  have pw := x.words_width fits.2 (x.gamma_bound avail) (x.g.p : ℤ) (by simp [gammaWords])
  obtain ⟨t,head,hf,h⟩ := headers_run y packet pw
  have h' : HeaderData x t := ⟨h.dim,h.modulus,h.probeLen,h.one,h.zero,
    h.len.trans (congrArg (fun k : ℕ => (k : ℤ)) (x.returned_length A)),h.two,h.gamma,h.digits⟩
  have cp := scan_space x fits
  let v := evalBlock startRadius t
  obtain ⟨start,fs,pos,acc⟩ := start_radius_run x h' cp
  let B := reductionBits x.a
  let C := columns A
  let n := x.a.n
  have len : C.length = n := by simp [C,columns,n]
  have wide : (n+3)*(B+1)+1 ≤ (x.w.env 0).width :=
    (radius_width x.a).trans (fits.2.trans (by simp [Window.env]; omega))
  have hb : 1 ≤ B := by
    have : 1 ≤ widthBase x.a^3 := Nat.one_le_pow _ _ (by unfold widthBase; omega)
    unfold B reductionBits; omega
  have small : 2*B+1 ≤ (x.w.env 0).width := by
    have h := Nat.mul_le_mul_right (B+1) (by omega : 2 ≤ n+3)
    omega
  have hs : n*(B+1)+1 ≤ (x.w.env 0).width := by
    have h := Nat.mul_le_mul_right (B+1) (by omega : n ≤ n+3)
    omega
  have hd : ∀ qs ∈ C, qs.length = n := by
    intro q hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    simp [n]
  have hw : ∀ qs ∈ C, ∀ q ∈ qs, ∀ z ∈ wordsQ q, bits z ≤ B := by
    intro qs hq q he z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact reduction_word x.a spec (valid_of_reachable avail.2.1.2) (x.basis_bound avail) i j hz
  have vf : SameOutside scanRegs m v := hf.trans (fs.mono (by decide))
  have rr := (x.matrix_reads (read_packet rtn.packet)).2
  have far : 257 < x.basisPtr := by have := x.w.above; unfold Call.basisPtr Call.gammaPtr Call.ellPtr; omega
  have data : Read v x.basisPtr (wordsB A) :=
    rr.congr (fun i hi => scan_keeps vf (Or.inr (by omega)))
  have pos' : MatrixCursor v (x.basisPtr+1) n C.length := by rw [len]; exact pos
  obtain ⟨z,k,scan,kb,zm,sz,zw⟩ := matrix_scan x.a.valid.1 hb C hd hw pos'
    (matrix_read data) (by omega) (by (rw [len]; exact cp)) small 0 Fraction.zero acc
    (by
      refine ⟨Nat.zero_le _,?_⟩
      change bits 1 ≤ 0*(B+1)+1
      rw [Nat.zero_mul,Nat.zero_add]
      decide) (by simpa only [Nat.zero_add,len] using hs)
  have sz' : (sumRadius A).atRegs z 38 := sz
  have zw' : (sumRadius A).width (n*(B+1)+1) := by
    change (C.foldl sumColumn Fraction.zero).width _
    rw [Nat.zero_add,len] at zw
    exact zw
  have width' : n*(B+1)+1+B+1 ≤ (x.w.env 0).width := by
    have h := Nat.mul_le_mul_right (B+1) (by omega : n+1 ≤ n+3)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  have kpt : x.gammaPtr < x.w.hi := by unfold Call.basisPtr at cp; omega
  have notTouched (i : ℕ) (hm : i ∉ ({36,37,38,39,43} : Finset ℕ))
      (hn : i ∉ matrixRegs) : z i = t i := (zm i hn).trans (fs i hm)
  have hz : HeaderData x z := by
    constructor
    all_goals first
    | exact (notTouched _ (by decide) (by decide)).trans h'.dim
    | exact (notTouched _ (by decide) (by decide)).trans h'.modulus
    | exact (notTouched _ (by decide) (by decide)).trans h'.probeLen
    | exact (notTouched _ (by decide) (by decide)).trans h'.one
    | exact (notTouched _ (by decide) (by decide)).trans h'.zero
    | exact (notTouched _ (by decide) (by decide)).trans h'.len
    | exact (notTouched _ (by decide) (by decide)).trans h'.two
    | exact (notTouched _ (by decide) (by decide)).trans h'.gamma
    | exact (notTouched _ (by decide) (by decide)).trans h'.digits
  have zwrites := vf.trans (zm.mono matrix_subset)
  have pair := read_ell y (packet_scan packet zwrites)
  have wq : WordBound x.a (wordsQ x.ell) := fun z hz =>
    avail.2.2 z (List.mem_append_left _ (List.mem_append_right _ hz))
  obtain ⟨u,cmp,uf,flag⟩ := limit_run x hz sz' zw' pair wq width' kpt
  have frame := zwrites.trans (uf.mono (by decide : {55,56,57,58,59} ⊆ scanRegs))
  have ho : HeaderData x u :=
    ⟨(uf _ (by decide)).trans hz.dim,(uf _ (by decide)).trans hz.modulus,(uf _ (by decide)).trans hz.probeLen,
     (uf _ (by decide)).trans hz.one,(uf _ (by decide)).trans hz.zero,(uf _ (by decide)).trans hz.len,
     (uf _ (by decide)).trans hz.two,(uf _ (by decide)).trans hz.gamma,(uf _ (by decide)).trans hz.digits⟩
  refine ⟨u,_,head.seq (start.seq (scan.seq cmp)),?_,frame,ho,?_,?_⟩
  · rw [len] at kb
    change k ≤ (18*x.a.n+16)*x.a.n+3 at kb
    change 13+(6+(k+14)) ≤ _
    omega
  · rw [flag,Fraction.diff_pos,limit_value,sum_value]
  · rw [flag]
    exact (Fraction.diff_width zw' (limit_width _ wq)).trans width'

end LinftySVP.Layered.Main.Impl.Preprocess.Radius
