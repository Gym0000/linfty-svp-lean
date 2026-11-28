import LinftySVP.Layered.Impl.Preprocess.Radius
import LinftySVP.Layered.Impl.Preprocess.Publish

/-! Both rejection routes publish the same basis tag. The radius scan executes
only after the reduction receiver has installed a live result. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess
open Algorithm Structured Model Kit
open scoped Classical

def decideRadius : Text := .ifPos 59 basisError publishGamma
def checkRadius : Text := .ifPos 3 (.seq Radius.scanRadius decideRadius) basisError

def radiusFuel (x : Call) :=
  (18*x.a.n+16)*x.a.n+60+8*(1+x.a.n+x.matrixLen)

private theorem select_words (x : Call) {r : Reduction} (spec : ReductionSpec r)
    (avail : callable r x.request x.w) (fits : x.Fits) :
    ∀ z ∈ gammaWords {x.g with basis := r.select x.g.basis}, bits z ≤ (x.w.env 0).width := by
  intro z hz
  simp only [gammaWords,List.mem_cons,List.mem_append] at hz
  rcases hz with tag | digit | entry
  · exact x.words_width fits.2 (x.gamma_bound avail) z (by simp [gammaWords,tag])
  · exact x.words_width fits.2 (x.gamma_bound avail) z (by simp [gammaWords,digit])
  · exact smallWord _ (((read_word_bound x.a spec (valid_of_reachable avail.2.1.2)
      (x.basis_bound avail) entry).trans (reduction_fits _)).trans fits.2)

theorem checkRadius_run (x : Call) {r : Reduction} (spec : ReductionSpec r) (avail : callable r x.request x.w)
    {m : Memory} (fits : x.Fits) (ret : Received x (r.select x.g.basis) m) :
    ∃ u k, Steps x.w checkRadius m u k ∧ k ≤ radiusFuel x ∧ SameOutside (footprint x.w) m u ∧
      PacketData x.w (answer x.ell x.g (r.select x.g.basis)) u := by
  let A := r.select x.g.basis
  let y := x.returnedCall A
  have pack : PacketData y.w y.request.payload m := by
    change PacketData x.w (x.returnedCall A).request.payload m
    rw [x.returned_payload]
    exact ret.packet
  obtain ⟨v,k,scan,fuel,kept,head,flag,word⟩ := Radius.scan_run x spec avail fits ret
  have hh : HeaderData y v := ⟨head.dim,head.modulus,head.probeLen,head.one,head.zero,
    head.len.trans (congrArg (fun k : ℕ => (k : ℤ)) (x.returned_length A).symm),head.two,head.gamma,head.digits⟩
  have room := ret.packet.room
  have above := x.w.above
  rw [x.with_matrix_length A,x.total_length] at room
  have reg : ctl < x.w.hi := by change 256 < x.w.hi; omega
  have flag3 : 0 < m 3 := by rw [ret.flag]; decide
  have w3 : bits (m 3) ≤ (x.w.env 0).width := ret.flag ▸ addrWord x.w (a := 1) (by omega)
  have packet := packet_scan pack kept
  by_cases pass : (Superlattice.exactColumnRadius A : ℚ) ≤ fmax x.a.n x.ell
  · have off : ¬0 < v 59 := fun pos => (not_lt_of_ge pass) (flag.mp pos)
    obtain ⟨z,pub,frame,out⟩ := publishGamma_run y packet hh (select_words x spec avail fits)
    let u := z.update ctl 1
    have touch := ((kept.mono (scan_owned _)).trans frame).update (bank_owned x.w (by decide) : ctl ∈ footprint x.w) 1
    have inner := Steps.ifFalse (r := 59) (a := basisError) off reg word pub
    refine ⟨u,_,Steps.ifTrue (r := 3) (b := basisError) flag3 reg w3 (scan.seq inner),?_,touch,?_⟩
    · change 1+(k+(1+(8*(gammaWords y.g).length+14)+2)) ≤ _
      rw [y.gamma_length y.g]
      unfold radiusFuel
      change 1+(k+(1+(8*(1+x.a.n+x.matrixLen)+14)+2)) ≤ _
      omega
    · change PacketData x.w (answer x.ell x.g A) u
      rw [answer,ite_eq_left pass]
      exact packet_scan out ((SameOutside.refl scanRegs z).update (by decide : ctl ∈ scanRegs) 1)
  · have on : 0 < v 59 := flag.mpr (lt_of_not_ge pass)
    obtain ⟨u,err,frame,out⟩ := error_run packet.base packet.brkReg packet.top (by omega : x.w.ptr+2 ≤ x.w.hi)
    have inner := Steps.ifTrue (r := 59) (b := publishGamma) on reg word err
    refine ⟨u,_,Steps.ifTrue (r := 3) (b := basisError) flag3 reg w3 (scan.seq inner),?_,
      (kept.mono (scan_owned _)).trans frame,?_⟩
    · change 1+(k+(1+8)) ≤ _
      unfold radiusFuel
      omega
    · change PacketData x.w (answer x.ell x.g A) u
      rw [answer,ite_eq_right pass]
      exact out

end LinftySVP.Layered.Main.Impl.Preprocess
