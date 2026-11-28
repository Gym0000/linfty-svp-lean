import LinftySVP.Layered.Impl.ReduceBasis.SlideShortQuery
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortDebit
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortHead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def finishArea {m d k qs} (l : Layout m d k qs) := feeWrites l.fp ∪ headArea l
def resultWords {m d k qs} (l : Layout m d k qs) (r : Run (Coeff d)) :=
  [reg 3 l.fp,field l.fp 10 l.dst,field l.fp 12 r.localOps,field l.fp 13 r.peak,
   field l.fp 14 (l.desc+5*r.calls.length),field l.fp 15 (l.data+SlidePort.wordsUsed r.calls),
   field l.fp 16 r.calls.length,coeff l.dst r.out]

private theorem result_eq {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) :
    let r := C5.slide o B k
    let H := projected o B k
    let q := C5.query o H
    let n := measure o B k
    resultWords l (C5.shortVia o B k) =
      [reg 3 l.fp,field l.fp 10 l.dst,field l.fp 12 (r.localOps+q.localOps+arithmeticFee n),
       field l.fp 13 (max (max r.peak q.peak) n),field l.fp 14 (l.rp+5),field l.fp 15 (l.zp+k+2*(m*k)),
       field l.fp 16 (r.calls.length+1),coeff l.dst (r.out.mulVec (first (o H).out))] := by
  rw [model]
  simp only [resultWords,List.length_append,List.length_cons,List.length_nil,SlideDurable.used_append,
    Layout.rp,Layout.zp,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  simp [SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc,Nat.add_assoc]
  rfl

attribute [local irreducible] C5.slide C5.query C5.shortVia C5.arithmeticFee C5.width measure projected SlidePort.wordsUsed

theorem finishPaid {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) (x : Low) :
    let r := C5.slide o B k
    let H := projected o B k
    Paid (seqs (meterText::headTexts)) (finishArea l)
      (WithHistory l (afterAsk o B l x) (r.calls++[SlideHistory.record o H]))
      (WithHistory l (resultWords l (C5.shortVia o B k)) (C5.shortVia o B k).calls)
      (meterCost l o B+(15+SlideHead.stepFee d)) := by
  intro r H
  let q := C5.query o H
  let ys := afterAsk o B l x
  have eq := result_eq o B l
  dsimp only at eq
  rw [eq]
  let zs := [reg 3 l.fp,field l.fp 10 l.dst,field l.fp 12 (r.localOps+q.localOps+arithmeticFee (measure o B k)),
    field l.fp 13 (max (max r.peak q.peak) (measure o B k)),field l.fp 14 (l.rp+5),
    field l.fp 15 (l.zp+k+2*(m*k)),field l.fp 16 (r.calls.length+1)]
  have path : PaidRule (seqs (meterText::headTexts)) (finishArea l) ys
      (zs++[coeff l.dst (r.out.mulVec (first (o H).out))]) (meterCost l o B+(15+SlideHead.stepFee d)) := by
    apply startPaid
    apply advancePaid (meterPaid l o B (r.localOps+q.localOps) (max r.peak q.peak))
    · slide_read_sources
    · exact Finset.subset_union_left
    apply SlideInstall.keepPaid (headPaid l r.out (o H).out) Finset.subset_union_right
    · intro u h
      apply Journal.read h
      short_meter_reads l
    · intro u v h fr val
      refine (known_append _ _ _).mpr ⟨?_,val⟩
      have prior : Known zs u := Journal.read h (by short_meter_reads l)
      apply transport _ fr prior
      simp only [zs,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals apply (park_scalar ..).mpr; short_head_bounds l
  apply SlideInstall.keepPaid path (fun _ h => h) (fun _ a => a.1)
  intro u v h fr result
  have calls : (C5.shortVia o B k).calls=r.calls++[SlideHistory.record o H] := by rw [model]
  refine ⟨result,calls ▸ SlideDurable.keep fr ?_ h.2⟩
  intro i hi
  simp only [SlideDurable.words,finishArea,feeWrites,meterWrites,headArea,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢
  short_layout l

theorem readResult {m d k qs} (l : Layout m d k qs) (r : Run (Coeff d)) {v : Memory}
    (out : WithHistory l (resultWords l r) r.calls v) :
    v 3=(l.fp : ℤ) ∧ v (l.fp+10)=(l.dst : ℤ) ∧ SlidePort.decode .shortVia l.fp d l.desc 0 v=r ∧
    v (l.fp+14)=((l.desc+5*r.calls.length : ℕ) : ℤ) ∧
    v (l.fp+15)=((l.data+SlidePort.wordsUsed r.calls : ℕ) : ℤ) := by
  obtain ⟨data,packed⟩ := out
  simp only [resultWords,known_cons,known_nil,and_true,reg,field,scalar_holds] at data
  obtain ⟨ptr,dst,work,peak,rp,zp,cnt,ans⟩ := data
  refine ⟨ptr,dst,?_,rp,zp⟩
  obtain ⟨value,n,qs',pk⟩ := r
  have val : SlidePort.Entry.value v l.fp d .shortVia=value := by
    funext i
    change v ((v (l.fp+10)).toNat+i.val)=value i
    rw [dst,Int.toNat_natCast]; exact ans i
  simp only [SlidePort.decode,val,work,peak,cnt,Int.toNat_natCast,Nat.sub_zero,SlideDurable.readAll _ packed]
  rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
