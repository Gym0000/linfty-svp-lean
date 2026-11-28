import LinftySVP.Layered.Impl.ReduceBasis.SlideIntegerProductFee
import LinftySVP.Layered.Impl.ReduceBasis.SlidePlanePayment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideTransfer (linear)

def cellFee := (SlideStraightCost.price (.seq SlideMatrices.select (SlideMatrices.writeInteger false))).getD 0
def tableFee (d : ℕ) := 5+(5+(cellFee+6)*d+6)*d
theorem cellBound : cellFee≤64 := by decide

theorem paid {n d} (start : ℕ) (V : Change n) (p dst : ℕ) (hd : 257<dst) :
    let A := embed (d := d) start V
    Paid SlideMatrices.embedCode (SlidePlane.region dst d d) (Input d start V p dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear i j) (A i j : ℚ)) (tableFee d) := by
  intro A
  let l := SlideTransfer.rowMap dst d d hd
  let f : Mat d d := fun i j => (A i j : ℚ)
  have go := SlidePlane.paintPaid l f (Input d start V p dst) (.seq SlideMatrices.select (SlideMatrices.writeInteger false)) cellFee (by rfl)
    (fun fr h => h.keep fr) (fun _ h => ⟨h.rows,h.rank⟩) (by
      intro i j
      have sub : scratch⊆SlidePlane.writes (l.word i j) := by
        intro n h; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      let P (m : Memory) := m 161=(d : ℤ) ∧ m 166=(dst : ℤ) ∧ m 180=(i.val : ℤ) ∧ m 178=(j.val : ℤ) ∧ m 142=A i j
      have op : SlideSteps.Fragment SlideMatrices.select (SlidePlane.writes (l.word i j))
          (state start V p dst i j) P := by
        apply SlideCount.retain (selectPath start V p dst i j) sub
        intro a b h fr v
        exact ⟨(fr 161 (by decide)).trans h.1.rank,(fr 166 (by decide)).trans h.1.output,
          (fr 180 (by decide)).trans h.2.1,(fr 178 (by decide)).trans h.2.2,v⟩
      exact op.seq (writePath dst false i j _ hd))
  exact go.widen (fun _ => id) (fun _ h => h.2) le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 (intMatrixRat)

theorem paidProductKernel {d} (U R : Change d) (fp ds p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (seqs [SlideWorkspace.layout ds ds 11,LLL.multiply]) (LLL.owned p d d)
      (params fp ds ds 11 d d p++[change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)])
      [change (LLL.vBase p d d) (combine U R)]
      (38+(SlideProduct.productFee d (width (intMatrixRat U)+width (intMatrixRat R))+0)) := by
  let data := [change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)]
  have room := numericalRoom p d d
  have lo : p≤SizePass.baseU p d d := by simp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have safe : Safe SlideDescriptors.bank data := by
    simp only [data,safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro _ _ _ <;> simp [SlideDescriptors.bank] <;> omega
  have placed := SlideStraightCost.paid (SlideDescriptors.layout fp ds ds 11 d d p hf)
    (show SlideStraightCost.price (SlideWorkspace.layout ds ds 11)=some 38 from rfl)
  let src := params fp ds ds 11 d d p++data
  let P (u : Memory) := SlideDescriptors.Described p d d u ∧ SlideMemory.Known data u
  have go : Paid (SlideWorkspace.layout ds ds 11) (LLL.owned p d d) (SlideMemory.Known src) P 38 := by
    apply SlideInstall.keepPaid placed (by intro i hi; simp [LLL.owned,SlideDescriptors.bank] at *; omega)
      (fun u h => params_ok.mp ((known_append _ _ u).mp h).1)
    exact fun u v h fr got => ⟨got,transport safe fr ((known_append _ _ _).mp h).2⟩
  have sub := (SlideProduct.densePaid U R hp).widen (P' := P) (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun _ h => show SlideMemory.Known [change (LLL.vBase p d d) (combine U R)] _ from ⟨h,trivial⟩) le_rfl
  exact go.seq (sub.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))

theorem paidEmbedRegs {n} (d start : ℕ) (V : Change n) (src dst : ℕ) (hs : 257<src) (hd : 257<dst)
    (sep : src+2*(n*n) ≤ dst ∨ dst+2*(d*d) ≤ src) :
    PaidRule SlideMatrices.embedCode (SlideFrameCopy.external dst (2*(d*d)))
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]
      [basis dst (intMatrixRat (embed (d := d) start V))] (SlideEmbed.tableFee d) := by
  have f := (SlideEmbed.paid (d := d) start V src dst hd).widen
    (P' := SlideMemory.Known [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]) (by
      intro u pre; simp only [known_cons,known_nil,and_true,reg,scalar_holds,change,basis_holds] at pre
      obtain ⟨r,c,b,o,s,n,words⟩ := pre
      exact ⟨r,c,b,o,s,n,hs,hd,sep,fun i j => (SlideWire.toPairs _ _ u words j i).num.trans (Rat.num_intCast _)⟩)
    (fun _ h => h) le_rfl
  exact paidResult f (embedRegs d start V src dst hs hd sep)

theorem paidTransferSquare {d} (A : Mat d d) (fp p dst ds ss os : ℕ) (hf : 257<fp) (hp : 257<p) (hd : 257<dst)
    (sep : p+2*(d*d) ≤ dst ∨ dst+2*(d*d) ≤ p) :
    PaidRule (SlideMatrices.transfer false ds ds ss os) (SlideFrameCopy.external dst (2*(d*d)))
      [reg 3 fp,field fp ds d,field fp ss p,field fp os dst,basis p A] [basis dst A.transpose]
      (SlideTransfer.frameFee false d d) := by
  have f := (SlideTransfer.frame A false fp ds ds ss os p dst hf hp hd sep).widen
    (P' := SlideMemory.Known [reg 3 fp,field fp ds d,field fp ss p,field fp os dst,basis p A]) (by
      rintro u ⟨ptr,rank,src,dest,data,_⟩
      exact ⟨⟨(scalar_holds ..).mp ptr,(scalar_holds ..).mp rank,(scalar_holds ..).mp rank,(scalar_holds ..).mp src⟩,
        (scalar_holds ..).mp dest,SlideTransfer.pairData _ _ _ (SlideWire.toPairs _ _ _ data)⟩)
    (fun _ h => h) le_rfl
  exact paidResult f (transferSquare A fp p dst ds ss os hf hp hd sep)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
