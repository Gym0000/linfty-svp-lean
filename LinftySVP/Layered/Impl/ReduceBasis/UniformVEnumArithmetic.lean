import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumReads
import LinftySVP.Layered.Impl.ReduceBasis.MVSequence
import LinftySVP.Layered.Impl.Grid.Link

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore

theorem Path.certify {t D P Q}
    (uniform : ∀ (a : {m : Memory // P m} → Memory), (∀ j, P (a j)) →
      ∃ b, Path t a b ∧ (∀ j, SameOutside D (a j) (b j)) ∧ ∀ j, Q (b j)) :
    Fragment t D P Q := by
  obtain ⟨b,⟨B,run⟩,fr,out⟩ := uniform Subtype.val Subtype.property
  refine ⟨B,fun w hw m h => ?_⟩
  obtain ⟨n,st,hn⟩ := run w hw ⟨m,h⟩
  exact ⟨_,n,st,hn,fr _,out _⟩

theorem Path.congr {ι : Type*} {a b : ι → Memory} {t s : Text} (f : Path t a b)
    (e : Grid.Link.Equiv t s) : Path s a b := by
  obtain ⟨B,h⟩ := f
  refine ⟨B,fun w hw j => ?_⟩
  obtain ⟨k,st,bd⟩ := h w hw j
  exact ⟨k,Grid.Link.steps e st,bd⟩

theorem Path.append {ι : Type*} {xs ys : List Text} {a b c : ι → Memory}
    (x : Path (seqs xs) a b) (y : Path (seqs ys) b c) : Path (seqs (xs++ys)) a c :=
  (x.seq y).congr (fun pc => (Grid.Link.fragment_seq ..).trans (MV.fragment_append xs ys pc).symm)

theorem Fragment.equiv {t s D P Q} (f : SlideSteps.Fragment t D P Q) (e : Grid.Link.Equiv t s) :
    SlideSteps.Fragment s D P Q := by
  obtain ⟨B,h⟩ := f
  refine ⟨B,fun w fit u hu => ?_⟩
  obtain ⟨v,k,st,bd,fr,hq⟩ := h w fit u hu
  exact ⟨v,k,Grid.Link.steps e st,bd,fr,hq⟩

def scoreRowParts : List Text := [qbin .add 104 102 90,qbin .mul 106 104 104,qbin .add 108 108 106]

theorem scoreRowU (v t x : ℚ) :
    Fragment (seqs scoreRowParts) ((locals 110).erase 100 |>.erase 101)
      (fun u => Literals u ∧ Rational.Pair u 90 v ∧ Rational.Pair u 102 t ∧ Rational.Pair u 108 x)
      (fun result => Rational.Pair result 108 (x+(t+v)*(t+v))) := by
  apply Path.certify
  intro a0 h
  have lit0 j := (h j).1
  have q90_0 j := (h j).2.1
  have q102_0 j := (h j).2.2.1
  have q108_0 j := (h j).2.2.2
  obtain ⟨a1,run1,fr1,q104_1⟩ := Path.run
    (qbinU .add 104 102 90 (t) (v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a0
    (fun j => ⟨lit0 j,q102_0 j,q90_0 j⟩)
  have lit1 j := local_literals ((fr1 j).mono (by decide : _ ⊆ locals 106)) (lit0 j)
  obtain ⟨a2,run2,fr2,q106_2⟩ := Path.run
    (qbinU .mul 106 104 104 (t+v) (t+v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a1
    (fun j => ⟨lit1 j,q104_1 j,q104_1 j⟩)
  have lit2 j := local_literals ((fr2 j).mono (by decide : _ ⊆ locals 108)) (lit1 j)
  obtain ⟨a3,run3,fr3,q108_3⟩ := Path.run
    (qbinU .add 108 108 106 (x) ((t+v)*(t+v)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a2
    (fun j => ⟨lit2 j,keepPair (fr2 j) (by decide) (by decide) (keepPair (fr1 j) (by decide) (by decide) (q108_0 j)),q106_2 j⟩)
  refine ⟨_,(run1.seq (run2.seq (run3.seq (Path.skip a3)))),fun j => ((((fr1 j).mono (by decide : _ ⊆ ((locals 110).erase 100 |>.erase 101))).trans ((fr2 j).mono (by decide))).trans ((fr3 j).mono (by decide))),?_⟩
  intro j
  exact q108_3 j

def ratioRowParts : List Text := [qbin .mul 104 102 90,qbin .add 108 108 104,qbin .mul 106 90 90,qbin .add 110 110 106]

theorem ratioRowU (v t x y : ℚ) :
    Fragment (seqs ratioRowParts) ((locals 112).erase 100 |>.erase 101)
      (fun u => Literals u ∧ Rational.Pair u 90 v ∧ Rational.Pair u 102 t ∧ Rational.Pair u 108 x ∧ Rational.Pair u 110 y)
      (fun result => Rational.Pair result 108 (x+t*v) ∧ Rational.Pair result 110 (y+v*v)) := by
  apply Path.certify
  intro a0 h
  have lit0 j := (h j).1
  have q90_0 j := (h j).2.1
  have q102_0 j := (h j).2.2.1
  have q108_0 j := (h j).2.2.2.1
  have q110_0 j := (h j).2.2.2.2
  obtain ⟨a1,run1,fr1,q104_1⟩ := Path.run
    (qbinU .mul 104 102 90 (t) (v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a0
    (fun j => ⟨lit0 j,q102_0 j,q90_0 j⟩)
  have lit1 j := local_literals ((fr1 j).mono (by decide : _ ⊆ locals 106)) (lit0 j)
  obtain ⟨a2,run2,fr2,q108_2⟩ := Path.run
    (qbinU .add 108 108 104 (x) (t*v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a1
    (fun j => ⟨lit1 j,keepPair (fr1 j) (by decide) (by decide) (q108_0 j),q104_1 j⟩)
  have lit2 j := local_literals ((fr2 j).mono (by decide : _ ⊆ locals 110)) (lit1 j)
  obtain ⟨a3,run3,fr3,q106_3⟩ := Path.run
    (qbinU .mul 106 90 90 (v) (v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a2
    (fun j => ⟨lit2 j,keepPair (fr2 j) (by decide) (by decide) (keepPair (fr1 j) (by decide) (by decide) (q90_0 j)),keepPair (fr2 j) (by decide) (by decide) (keepPair (fr1 j) (by decide) (by decide) (q90_0 j))⟩)
  have lit3 j := local_literals ((fr3 j).mono (by decide : _ ⊆ locals 108)) (lit2 j)
  obtain ⟨a4,run4,fr4,q110_4⟩ := Path.run
    (qbinU .add 110 110 106 (y) (v*v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a3
    (fun j => ⟨lit3 j,keepPair (fr3 j) (by decide) (by decide) (keepPair (fr2 j) (by decide) (by decide) (keepPair (fr1 j) (by decide) (by decide) (q110_0 j))),q106_3 j⟩)
  refine ⟨_,(run1.seq (run2.seq (run3.seq (run4.seq (Path.skip a4))))),fun j => (((((fr1 j).mono (by decide : _ ⊆ ((locals 112).erase 100 |>.erase 101))).trans ((fr2 j).mono (by decide))).trans ((fr3 j).mono (by decide))).trans ((fr4 j).mono (by decide))),?_⟩
  intro j
  exact ⟨keepPair (fr4 j) (by decide) (by decide) (keepPair (fr3 j) (by decide) (by decide) (q108_2 j)),q110_4 j⟩

def ratioFinishParts : List Text := [qbin .add 108 108 108,qbin .div 108 108 110]

theorem ratioFinishU (x y : ℚ) :
    Fragment (seqs ratioFinishParts) ((locals 110).erase 100 |>.erase 101)
      (fun u => Literals u ∧ Rational.Pair u 108 x ∧ Rational.Pair u 110 y)
      (fun result => Rational.Pair result 108 ((x+x)/y)) := by
  apply Path.certify
  intro a0 h
  have lit0 j := (h j).1
  have q108_0 j := (h j).2.1
  have q110_0 j := (h j).2.2
  obtain ⟨a1,run1,fr1,q108_1⟩ := Path.run
    (qbinU .add 108 108 108 (x) (x) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a0
    (fun j => ⟨lit0 j,q108_0 j,q108_0 j⟩)
  have lit1 j := local_literals ((fr1 j).mono (by decide : _ ⊆ locals 110)) (lit0 j)
  obtain ⟨a2,run2,fr2,q108_2⟩ := Path.run
    (qbinU .div 108 108 110 (x+x) (y) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) a1
    (fun j => ⟨lit1 j,q108_1 j,keepPair (fr1 j) (by decide) (by decide) (q110_0 j)⟩)
  refine ⟨_,(run1.seq (run2.seq (Path.skip a2))),fun j => (((fr1 j).mono (by decide : _ ⊆ ((locals 110).erase 100 |>.erase 101))).trans ((fr2 j).mono (by decide))),?_⟩
  intro j
  exact q108_2 j

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
