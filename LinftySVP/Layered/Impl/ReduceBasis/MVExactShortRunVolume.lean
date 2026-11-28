import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageVolume

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 Kern SlideVolume FasterSVP.GDD26 Top.FillArray
open SlideMemory (reg field basis)
open private C5.denominator_le_bits from LinftySVP.Layered.Proofs.C5.Cost
open private SlideVolume.cover from LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

/-- The Gram path uses the width of the actual operands; the volume tail
retains the original integer and rational bounds of the same basis. -/
private theorem volumeArray {p m d T X G} (hp : 257<p) (bg : Store) (B : Mat m d) (k : ℕ)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit p m d≤T) (kd : k≤d) (hX : T.size≤X)
    (wd : Widths m G X) (gw : Kern.GramWidth B G) (vw : 2*volumeWidth B+1≤X) :
    let q := d-k
    let l := Gram.layout p m d hp bg
    ∃ fee, BPath T X arrayCode (l.store (inputHeads p m d k) (Gram.Data.start B).grid)
      (l.store (outHeaders (heads p m d q) B q) (powered (Gram.stage B d) (denominator B) q).grid)
      fee := by
  intro q l
  let h := heads p m d q
  let g := Gram.stage B d
  have room := lim
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at room
  have E := gramEnv (m := m) (d := d) (q := q) hp bg lim (by dsimp [q]; omega) hX
  have st : Gram.Static p m d h := by constructor <;> rfl
  have table : Kern.BRow T X l h Gram.code (Gram.Data.start B).grid g.grid (gramSteps m d G) := by
    exact tableB E wd st B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ gw lim (by omega) (by omega)
  have db : (denominator B).size≤width B := Nat.size_le.mpr
    ((C5.denominator_le_bits B).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold C5.width; omega)))
  have vol : width B≤volumeWidth B := by unfold volumeWidth; omega
  have denWidth : (denominator B).size≤X := by omega
  have tail := volumeTailB hp bg st g q (Nat.sub_le ..) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (by intro j; simp [g,Gram.stage]) ad (Env.ofEnv E) (by dsimp [q]; omega) denWidth
    (fun i j => width_mono (gw.basis i j) wd.le) vw
  exact ⟨_,(volumePrepareB l (Gram.Data.start B).grid p m d k hp lim kd hX).seq (table.seq tail)⟩

private theorem volumeArrayRule (w : Window) {m d G} (B : Mat m d) (p k : ℕ) (hp : 257<p) (kd : k≤d)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit p m d≤w.hi)
    (wd : Kern.Widths m G (w.env 0).width) (gw : Kern.GramWidth B G)
    (vw : 2*SlideVolume.volumeWidth B+1≤(w.env 0).width) :
    let num := (prefixVolume (denominator B) B (d-k)).num
    ∃ fee, Top.PRule w SlideVolume.arrayCode (Gram.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,reg 230 k,SlideMemory.basis p B]
      [reg 190 (SlideHistory.rounds B k),reg 206 (bits num)] fee := by
  intro num
  let l := Gram.layout p m d hp
  let heads := SlideVolume.inputHeads p m d k
  let out := SlideVolume.outHeaders (SlideVolume.heads p m d (d-k)) B (d-k)
  let data := (SlideVolume.powered (Gram.stage B d) (denominator B) (d-k)).grid
  let family := SlideVolume.arrayPath hp B k
  obtain ⟨fee,path⟩ := volumeArray hp (fun _ => none) B k ad lim kd (Kern.window_bits w) wd gw vw
  refine ⟨fee,?_⟩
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

open SlideSteps SlideMemory SlideShort

theorem shortVolumeFrame {m d G} (w : Window) (B : Mat m d) (k fp p bp : ℕ) (hf : 257<fp)
    (avail : fp+96 ≤ p) (src : Buffer fp p bp (2*(m*d))) (kd : k≤d) (ad : SlideOracleV2.Admissible B)
    (lim : Gram.limit p m d < w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (wd : Kern.Widths m G (w.env 0).width) (gw : Kern.GramWidth B G)
    (vw : 2*SlideVolume.volumeWidth B+1 ≤ (w.env 0).width)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (fuel : (SlideInner.bitsOfVolume B k+1).size ≤ (w.env 0).width) :
    let b := SlideInner.bitsOfVolume B k
    ∃ f, Top.PRule w (SlideMatrices.volume 0 1 2 5 18 19) (SlideGram.volumeArea fp p m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 5 k,field fp 11 p,SlideMemory.basis bp B]
      [field fp 18 (b+1),field fp 19 b] f := by
  intro b
  have en := src.ending
  have se : bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp := src.separated
  have ⟨n,t⟩ := SlideGram.extent p m d
  obtain ⟨_,raw⟩ := volumeArrayRule w B p k (by omega) kd ad lim.le wd gw vw
  eapply Exists.intro
  apply Top.beginP
  gram_caller_step Top.advanceP (Kern.copyPlaneP' w B fp 0 1 2 11 bp p hf (src.high) (by omega)
    (by omega) (by decide) (by decide) (Or.inr en) (by omega) (by decide) (by decide) (by decide) (by decide)
    mh dh (by omega) (by omega) (by omega) (by omega) wide)
  gram_caller_step Top.advanceP (InstallWindow.basicLoadsP w fp 0 1 11 m d p hf (by omega) (by omega) (by omega) mh dh (by omega))
  gram_caller_step Top.advanceP (Top.loadP w fp 5 k 230 hf (by omega) (by omega))
  gram_caller_step Top.advanceP raw
  gram_caller_step Top.advanceP (InstallWindow.storeWordP w fp 18 (b+1) 190 (by decide) hf (by omega) fuel)
  gram_caller_step Top.advanceP (InstallWindow.storeWordP w fp 19 b 206 (by decide) hf (by omega) ((Nat.size_le_size (Nat.le_succ b)).trans fuel))
  exact Top.finishP (by gram_caller_reads)

open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
open private C5.Widths.pool_power from LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

theorem short_gram_widths {m d} (D : Mat m d) :
    Kern.Widths m (ShortPage.gramData D) (shortWords m d (C5.width D)) := by
  let x := m+d+2
  let G := ShortPage.gramData D
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hm : m ≤ x := by dsimp [x]; omega
  have bd := linearize (W := C5.width D) (k := 56) hx (1+m*(2*G+1)+(3*G+2)+(2*G+1)+G)
    (fun e hw => by simpa only [Nat.add_assoc] using
      (C5.Widths.pool_power hx hm (ShortPage.gram_data_power hx D hm (by (dsimp [x]; omega)) hw)))
  have more := bd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<x) (by decide : 57≤256)))
  change 1+m*(2*G+1)+(3*G+2)+(2*G+1)+G ≤ shortWords m d (C5.width D) at more
  dsimp only [G] at more
  exact ⟨by unfold ShortPage.gramData; omega,by omega,by omega,by omega,by omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
