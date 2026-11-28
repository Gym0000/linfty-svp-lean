import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumeArray
import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortLayout
import LinftySVP.Layered.Impl.ReduceBasis.TopC5Remaining

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known Journal reg field basis)
open private SlideVolume.cover from LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

theorem fillVolumeArrayP (w : Window) {m d} (B : Mat m d) (p k : ℕ) (hp : 257<p) (kd : k≤d)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit p m d≤w.hi)
    (wd : Kern.Widths m (SlideGramSize.gramWidth B) (w.env 0).width)
    (vw : 2*SlideVolume.volumeWidth B+1≤(w.env 0).width) :
    let num := (prefixVolume (denominator B) B (d-k)).num
    PRule w SlideVolume.arrayCode (Gram.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,reg 230 k,basis p B]
      [reg 190 (SlideHistory.rounds B k),reg 206 (bits num)] (SlideVolume.arraySteps B k) := by
  intro num
  let l := Gram.layout p m d hp
  let heads := SlideVolume.inputHeads p m d k
  let out := SlideVolume.outHeaders (SlideVolume.heads p m d (d-k)) B (d-k)
  let data := (SlideVolume.powered (Gram.stage B d) (denominator B) (d-k)).grid
  let family := SlideVolume.arrayPath hp B k
  have hx : w.hi.size≤(w.env 0).width := by
    change w.hi.size≤w.width+(max w.hi 0).size+2; rw [Nat.max_zero]; omega
  have path := FillArray.volumeArrayB hp (fun _ => none) B k ad lim kd hx wd vw
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds,
    SlideMemory.basis_holds] at h
  obtain ⟨hm,hd,hp',hk,mat⟩ := h
  have seed : Represents ((l.withBG (fun _ => none)).store heads (Gram.Data.start B).grid) u := by
    apply SlideArray.entry
    · intro i z hit
      by_cases eq : i=70
      · subst i; exact hk.trans (Option.some.inj hit)
      · exact SlideArray.heads u hm hd hp' i z (by simpa [heads,SlideVolume.inputHeads,eq] using hit)
    · intro key q hit
      cases key with
      | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact SlideWire.toPairs B p u mat i j
      | _ => contradiction
  obtain ⟨v,j,path,bd,fr,read⟩ := Kern.boundedFrame2 l (SlideVolume.cover hp) family path w le_rfl le_rfl u seed
  exact ⟨v,j,path,bd,fr,(SlideMemory.scalar_holds ..).mpr (read _ _ ((l.port out data 30).trans rfl)),
    (SlideMemory.scalar_holds ..).mpr (read _ _ ((l.port out data 46).trans rfl)),trivial⟩

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_volume_reads); (· intro i h; top_volume_bounds)))
theorem fillBasicP (w : Window) (fp m d p : ℕ) (hf : 257<fp) (room : fp+96≤w.hi)
    (vm : m<w.hi) (vd : d<w.hi) (vp : p<w.hi) :
    PRule w (SlideWorkspace.basic 0 18 11) SlideDescriptors.bank
      [reg 3 fp,field fp 0 m,field fp 18 d,field fp 11 p] [reg 160 m,reg 161 d,reg 164 p] 9 := by
  apply beginP
  change PFrag w _ _ _ _ (3+(3+(3+0)))
  stp advanceP (loadP w fp 0 m 160 hf (by omega) vm)
  stp advanceP (loadP w fp 18 d 161 hf (by omega) vd)
  stp advanceP (loadP w fp 11 p 164 hf (by omega) vp)
  exact finishP (by top_volume_reads)

def fillVolumeFee {m d} (B : Mat m d) (k : ℕ) :=
  copyCost m d+(9+(3+(SlideVolume.arraySteps B k+(3+(3+0)))))

theorem fillVolumeP (w : Window) {m d} (B : Mat m d) (fp cp src k : ℕ) (hf : 257<fp) (available : fp+96 ≤ cp)
    (buf : SlideMemory.Buffer fp cp src (2*(m*d))) (kd : k≤d)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit cp m d≤w.hi)
    (fuel : SlideHistory.rounds B k<w.hi)
    (wd : Kern.Widths m (SlideGramSize.gramWidth B) (w.env 0).width)
    (vw : 2*SlideVolume.volumeWidth B+1≤(w.env 0).width)
    (wide : ∀ i, bits (SlideWire.word B i)≤(w.env 0).width) :
    PRule w (SlideMatrices.volume 0 18 19 34 33 36) (volumeArea fp cp m d)
      [reg 3 fp,field fp 0 m,field fp 18 d,field fp 19 src,field fp 34 k,field fp 11 cp,basis src B]
      [field fp 33 (SlideHistory.rounds B k),field fp 36 (bits (prefixVolume (denominator B) B (d-k)).num)] (fillVolumeFee B k) := by
  have sh := buf.high; have se := buf.ending; have sf := buf.separated
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at sf
  have length : cp+2*(m*d) ≤ Gram.limit cp m d := by
    dsimp [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have room := lim
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at room
  have bitlim : bits (prefixVolume (denominator B) B (d-k)).num<w.hi := by
    change (prefixVolume (denominator B) B (d-k)).num.natAbs.size<w.hi
    unfold SlideHistory.rounds at fuel; omega
  unfold fillVolumeFee
  apply beginP
  stp advanceP (copyPlaneP w B fp 0 18 19 11 src cp hf sh (by omega)
    (by rcases sf with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by decide) (by decide) (Or.inr se) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) wide)
  stp advanceP (fillBasicP w fp m d cp hf (by omega) (by omega) (by omega) (by omega))
  stp advanceP (loadP w fp 34 k 230 hf (by omega) (by omega))
  stp advanceP (fillVolumeArrayP w B cp k (by omega) kd ad lim wd vw)
  stp advanceP (storeP w fp 33 (SlideHistory.rounds B k) 190 (by decide) hf (by omega) fuel)
  stp advanceP (storeP w fp 36 (bits (prefixVolume (denominator B) B (d-k)).num) 206 (by decide) hf (by omega) bitlim)
  exact finishP (by top_volume_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
