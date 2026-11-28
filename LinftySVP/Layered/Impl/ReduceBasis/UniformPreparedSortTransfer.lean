import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterRecords
import LinftySVP.Layered.Impl.ReduceBasis.MVSortOne

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

structure Room (p q n T X W : ℕ) : Prop where
  layout : Sort.Layout p q n
  source : p+3*n≤T
  dest : q+3*n≤T
  address : T.size≤X
  words : 2*W+1≤X

theorem Room.flip {p q n T X W} (h : Room p q n T X W) : Room q p n T X W :=
  ⟨h.layout.flip,h.dest,h.source,h.address,h.words⟩

def KeyOK (W X : ℕ) (k : Sort.Key) := Rational.Width k.1 W ∧ bits k.2≤X
def KeysOK (W X : ℕ) (xs : List Sort.Key) := ∀ k∈xs, KeyOK W X k

theorem word {T X : ℕ} {w : Window} (aw : T.size≤X) (wide : X≤(w.env 0).width) (n : ℕ) (hn : n≤T) :
    bits (n:ℤ)≤(w.env 0).width := (Nat.size_le_size hn).trans (aw.trans wide)

theorem transferRun {w : Window} {m : Memory} {old out i T X W : ℕ} (src ix : R) (key : Sort.Key)
    (srcH : 200 ≤ src.val) (ixH : 200 ≤ ix.val) (hi : 257<old) (qh : 257<out) (sep : old+3≤out ∨ out+3≤old)
    (srcEnd : old+3≤T) (dstEnd : out+3≤T) (index : i≤T) (aw : T.size≤X) (wX : W≤X) (keyOK : KeyOK W X key)
    (top : T≤w.hi) (wide : X≤(w.env 0).width) (ptr : m src.val=(old:ℤ)) (dst : m Sort.wp.val=(out:ℤ))
    (pos : m ix.val=(i:ℤ)) (lit : Literals m) (data : Sort.Record m old key) :
    ∃ v k, Steps w (Sort.transfer src ix) m v k := by
  let a := evalBlock (qread 94 src) m
  let b := evalBlock (qwrite Sort.wp 94) a
  have kw := MV.width_mono keyOK.1 wX
  have read := readPairSafe 94 src old T X key.1 hi (by omega) (by decide) (by change src.val≠94; omega)
    aw kw w top wide m ptr lit.2.1 data.value
  obtain ⟨ma,qa⟩ := Sort.fetch_score 94 src m old key.1 hi (by decide) ptr (by change src.val≠94; omega) (by decide) lit.2.1 data.value
  have write := writePairSafe Sort.wp 94 out T X key.1 qh (by omega) (by decide) (by decide) aw kw w top wide a
    ((ma _ (by decide)).trans dst) ((ma _ (by decide)).trans lit.2.1) qa
  obtain ⟨ab,pair⟩ := Sort.save_score Sort.wp 94 a out key.1 qh (by decide) ((ma _ (by decide)).trans dst)
    (by decide) ((ma _ (by decide)).trans lit.2.1) qa
  let G : Finset ℕ := {48,94,95,out,out+1}
  have mb : SameOutside G m b := (ma.mono (by intro j h; simp [G] at h ⊢; tauto)).trans (ab.mono (by intro j h; simp [G] at h ⊢; tauto))
  have register (r : R) (h : 200≤r.val) := mb r.val (by have := r.isLt; simp [G]; omega)
  have p := (register src srcH).trans ptr
  have wp : b 223=(out:ℤ) := (register Sort.wp (by decide)).trans dst
  have cnt := (register ix ixH).trans pos
  have twoB := (mb 46 (by simp [G]; omega)).trans lit.2.2
  have oneB := (mb 45 (by simp [G]; omega)).trans lit.2.1
  have payload := (mb (old+2) (by simp [G]; omega)).trans data.ptr
  obtain ⟨inPos,outPos,ix48,ix96⟩ : ((old:ℤ)+2).toNat=old+2 ∧ ((out:ℤ)+2).toNat=out+2 ∧ ix.val≠48 ∧ ix.val≠96 := by omega
  have ixOut : ix.val≠out+2 := by have := ix.isLt; omega
  have no45 : 45≠out+2 := by omega
  have rd := word aw wide
  have opW : bits ((old:ℤ)+2)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_ofNat] using rd (old+2) (by omega)
  have wpW : bits ((out:ℤ)+2)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_ofNat] using rd (out+2) (by omega)
  let os : Ops := [.add addr src two,.load 96 addr,.add addr Sort.wp two,.store addr 96,inc ix]
  have ok : safeBlock w os b := by
    have cap : 256<w.hi := by omega
    have ixReg := ix.isLt.trans cap
    have srcReg := src.isLt.trans cap
    simp [os,addr,two,one,inc,Sort.wp,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
      p,wp,cnt,twoB,oneB,payload,inPos,outPos,ix48,ix96,ixOut,no45,show old+2≠48 by omega,show 46≠96 by decide,
      show addressBits old≤_ from rd old (by omega),show addressBits out≤_ from rd out (by omega),show addressBits i≤_ from rd i index,
      show bits (1:ℤ)≤_ from rd 1 (by omega),show bits (2:ℤ)≤_ from rd 2 (by omega),opW,wpW,keyOK.2.trans wide,ixReg,srcReg] <;> omega
  have safe := safeAppend _ _ (safeAppend _ _ read write) (by simpa only [eval_append] using ok)
  exact ⟨_,_,Steps.block (qread 94 src++qwrite Sort.wp 94++os) safe⟩

theorem ifLTCases {w : Window} {m : Memory} (a b : R) (x y T X : ℕ) (yes no : Text)
    (ax : m a.val=(x:ℤ)) (byV : m b.val=(y:ℤ)) (hx : x≤T) (hy : y≤T) (aw : T.size≤X)
    (top : 257≤w.hi) (wide : X≤(w.env 0).width)
    (left : x<y → ∀ c, SameOutside {47} m c → ∃ v k, Steps w yes c v k)
    (right : ¬x<y → ∀ c, SameOutside {47} m c → ∃ v k, Steps w no c v k) :
    ∃ v k, Steps w (ifLT a b yes no) m v k := by
  let op' : I := .sub flag b a
  let c := (op'.lower bank 0).eval m false
  have safe : safeOp w m (op'.lower bank 0) := by
    simp [op',flag,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ax,byV,a.isLt.trans top,b.isLt.trans top,
      show addressBits x≤_ from word aw wide x hx,show addressBits y≤_ from word aw wide y hy] <;> omega
  have go := Steps.atom op' (by simp [op',Named.Op.lower]) safe
  have f : SameOutside {47} m c := (SameOutside.refl _ _).update (by decide : 47∈({47}:Finset ℕ)) _
  have eq : c flag.val=(y:ℤ)-x := by simp [c,op',flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ax,byV]
  have val : bits (c flag.val)≤(w.env 0).width := by
    rw [eq]; exact (Nat.size_le_size (by omega : ((y:ℤ)-x).natAbs ≤ T)).trans (aw.trans wide)
  by_cases hit : x<y
  · obtain ⟨v,k,st⟩ := left hit c f
    exact ⟨_,_,go.seq (Steps.ifTrue (by change 0<c flag.val; rw [eq]; omega) top val st)⟩
  · obtain ⟨v,k,st⟩ := right hit c f
    exact ⟨_,_,go.seq (Steps.ifFalse (by change ¬0<c flag.val; rw [eq]; omega) top val st)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
