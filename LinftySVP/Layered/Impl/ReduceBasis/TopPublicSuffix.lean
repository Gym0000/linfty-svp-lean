import LinftySVP.Layered.Impl.ReduceBasis.TopPublicCopy
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicRound

/-! The suffix pass in the public window. Both plane copies, the cursor
store and all bookkeeping are proved here; what remains is the size-reduction
core (descriptor layout, cut load and `SizePass.code`) in the same window. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field)

theorem advanceListP {w : Window} {ts : List Text} {rest : Text} {D E : Finset ℕ} {needs outputs : List Slice}
    {j : Journal} {Q : Memory → Prop} {f g : ℕ} (r : PRule w (seqs ts) D needs outputs f)
    (read : Journal.Reads j needs) (inc : D ⊆ E)
    (next : PFrag w rest E (Journal.At (j.write D outputs)) Q g) :
    PFrag w (SlideLink.before ts rest) E j.At Q (f+g) := by
  intro u h
  obtain ⟨v,i,s,bi,fr,out⟩ := r u (Journal.read h read)
  obtain ⟨z,k,t',bk,fz,hz⟩ := next v (Journal.record h fr out)
  exact ⟨z,i+k,SlideLink.steps ts rest (s.seq t'),Nat.add_le_add bi bk,(fr.mono inc).trans fz,hz⟩

def copyCost (m d : ℕ) : ℕ := 11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))
def suffixFee (n coreFee : ℕ) : ℕ := copyCost n n+(coreFee+(3+(copyCost n n+0)))

/-- The size-reduction core of a suffix pass, read in the public window. -/
abbrev SuffixCore (w : Window) {n} (B : RationalBasis n) (fp p cs cut coreFee : ℕ) : Prop :=
  PRule w (seqs [SlideWorkspace.layout 0 1 11,SlideWorkspace.get cs 174,SizePass.code]) (SizePass.owned p n n)
    [reg 3 fp,field fp 0 n,field fp 1 n,field fp 11 p,field fp cs cut,SlideMemory.basis p B]
    [reg 173 (SizePass.baseR p n n),SlideMemory.basis (SizePass.baseR p n n) (reduceSuffix B cut)] coreFee

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_suffix_reads); (· intro i h; top_suffix_bounds)))
/-- `suffixFrame` in the public window, given its numerical core there. -/
theorem suffixFrameP (w : Window) {n} (B : RationalBasis n) (fp p src dst ss cs cut coreFee : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p)
    (fromB : SlideMemory.Buffer fp p src (2*(n*n))) (toB : SlideMemory.Buffer fp p dst (2*(n*n)))
    (hs : ss<42) (hc : cs<42) (core : SuffixCore w B fp p cs cut coreFee)
    (room : SizePass.limit p n n<w.hi)
    (wideIn : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (wideOut : ∀ i, bits (SlideWire.word (reduceSuffix B cut) i) ≤ (w.env 0).width) :
    PRule w (suffixPass ss cs) (suffixArea fp p n dst)
      [reg 3 fp,field fp 0 n,field fp 1 n,field fp ss src,field fp cs cut,
       field fp 2 dst,field fp 11 p,SlideMemory.basis src B]
      [SlideMemory.basis dst (reduceSuffix B cut)] (suffixFee n coreFee) := by
  have sh := fromB.high; have dh := toB.high
  have se := fromB.ending; have de := toB.ending
  have sf := fromB.separated; have df := toB.separated
  change src+2*(n*n) ≤ fp ∨ fp+96 ≤ src at sf
  change dst+2*(n*n) ≤ fp ∨ fp+96 ≤ dst at df
  have rp : p+2*(n*n) ≤ SizePass.baseR p n n := (SlideMemory.numericalRoom p n n).1
  have rp4 : p+4 ≤ SizePass.baseR p n n := by
    dsimp [SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,
      Gram.baseG]; omega
  have stop : SizePass.baseR p n n+2*(n*n)=SizePass.limit p n n := rfl
  have nn := Nat.le_mul_self n
  unfold suffixFee copyCost
  apply beginP
  stp advanceP (copyPlaneP w B fp 0 1 ss 11 src p hf sh (by omega) (by omega) (by omega) (by decide) (Or.inr se)
    (by omega) (by decide) (by decide) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) wideIn)
  stp advanceListP core
  stp advanceP (storeP w fp 42 (SizePass.baseR p n n) 173 (by decide) hf (by omega) (by omega))
  stp advanceP (copyPlaneP w (reduceSuffix B cut) fp 0 1 42 2 (SizePass.baseR p n n) dst hf (by omega) dh
    (by omega) (by decide) (by decide) (Or.inl (by omega)) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) wideOut)
  exact finishP (by top_suffix_reads)

theorem wordBits {m d} (A : Mat m d) (X : ℕ)
    (h : ∀ r c, bits (A r c).num ≤ X ∧ bits (((A r c).den : ℕ) : ℤ) ≤ X) : ∀ i, bits (SlideWire.word A i) ≤ X := by
  intro i
  unfold SlideWire.word
  generalize SlideWire.coords m d i = k
  obtain ⟨r,c,b⟩ := k
  dsimp only
  split_ifs
  · exact (h r c).1
  · exact (h r c).2

theorem stdBelow {a : Input} {w : Window} (sz : sized w a 2 (wordsB A)) {x : ℕ} (h : x ≤ stdWidth a) :
    x ≤ (w.env 0).width := by
  have := sz.2
  change x ≤ w.width+addressBits (max w.hi 0)+2
  omega

/-- The last pass needs only its size-reduction core and the width of the
final canonical output; the input width is `round_entry_bits`. -/
theorem finalPiece_of_core {a : Input} (A : RationalBasis a.n) (w : Window) (sz : sized w a 2 (wordsB A))
    (h : ReachableRequest a A) (coreFee : ℕ)
    (core : SuffixCore w (rounds A a.n).out (frameBase w a.n) (workBase (frameBase w a.n) a.n) 40 0 coreFee)
    (wideOut : ∀ i, bits (SlideWire.word (reduceSuffix (rounds A a.n).out 0) i) ≤ (w.env 0).width) :
    FinalPiece A w (suffixFee a.n coreFee) := by
  have space := sz.1
  rw [BasisPacket.payload_length] at space
  have hi := w.above
  set fp := frameBase w a.n with hfp
  have fpEq : fp=w.ptr+BasisPacket.length a.n+1 := rfl
  have len : BasisPacket.length a.n=1+2*a.n*a.n := rfl
  have num := numericRoom fp a.n a.S
  have lim : LLL.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+14*a.n+12*(a.n*a.n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring
  have szl : SizePass.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+6*a.n+8*(a.n*a.n) := by
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ
      Gram.baseV Gram.baseS Gram.baseG
    ring
  have hf : 257<fp := by omega
  have pg : 0<page a.n a.S := by unfold page pageFactor; positivity
  have wideIn : ∀ i, bits (SlideWire.word (rounds A a.n).out i) ≤ (w.env 0).width := by
    apply wordBits
    intro r c
    have e := round_entry_bits h le_rfl r c
    exact ⟨stdBelow sz e.1,stdBelow sz e.2⟩
  exact suffixFrameP w (rounds A a.n).out fp (workBase fp a.n) (w.ptr+2) (w.ptr+2) 2 40 0 coreFee hf
    (privateStart fp a.n) entryBuffer entryBuffer (by decide) (by decide) core (by omega) wideIn wideOut

/-- The suffix transaction of round j needs only its size-reduction core and
the width of the lifted basis; the output width is `round_entry_bits`. -/
theorem roundSuffix_of_core {a : Input} (A : RationalBasis a.n) (w : Window) (sz : sized w a 2 (wordsB A))
    (h : ReachableRequest a A) (j : Fin a.n) (coreFee : ℕ)
    (core : SuffixCore w (lifted (rounds A j.val).out j) (frameBase w a.n) (workBase (frameBase w a.n) a.n)
      6 j.val coreFee)
    (wideIn : ∀ i, bits (SlideWire.word (lifted (rounds A j.val).out j) i) ≤ (w.env 0).width) :
    PRule w (suffixPass 23 6)
      (suffixArea (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).work
        a.n (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).packet)
      [reg 3 (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp,
        field (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp 0 a.n,
        field (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp 1 a.n,
        field (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp 23 (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).matrix,
        field (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp 6 j.val,
        field (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp 2 (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).packet,
        field (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp 11 (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).work,
        SlideMemory.basis (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).matrix (lifted (rounds A j.val).out j)]
      [SlideMemory.basis (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).packet
        (reduceSuffix (lifted (rounds A j.val).out j) j.val)] (suffixFee a.n coreFee) := by
  let c := columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)
  have space := sz.1
  rw [BasisPacket.payload_length] at space
  have hi := w.above
  set fp := frameBase w a.n with hfp
  have fpEq : fp=w.ptr+BasisPacket.length a.n+1 := rfl
  have num := numericRoom fp a.n a.S
  have lim : LLL.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+14*a.n+12*(a.n*a.n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring
  have szl : SizePass.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+6*a.n+8*(a.n*a.n) := by
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ
      Gram.baseV Gram.baseS Gram.baseG
    ring
  have pg : 0<page a.n a.S := by unfold page pageFactor; positivity
  have pHi := c.above; have pEnd := c.packetEnd; have fEnd := c.frameEnd
  have eEnd := c.embedEnd; have cEnd := c.matrixEnd
  have cf : c.fp=fp := rfl
  have cw : c.work=workBase fp a.n := rfl
  have fpHi : 257<c.fp := by omega
  have pj := c.projectEnd; have rj := c.recordEnd; have zj := c.coeffEnd
  have matHigh : c.fp+96 ≤ c.matrix := by omega
  have productBuffer : SlideMemory.Buffer c.fp c.work c.matrix (2*(a.n*a.n)) :=
    ⟨⟨by omega,Or.inr matHigh⟩,cEnd⟩
  have inputBuffer : SlideMemory.Buffer c.fp c.work c.packet (2*(a.n*a.n)) :=
    ⟨⟨pHi,Or.inl pEnd⟩,by omega⟩
  have model : reduceSuffix (lifted (rounds A j.val).out j) j.val=(rounds A (j.val+1)).out := by
    rw [(rounds_next A j).1,round_out]
  have wideOut : ∀ i, bits (SlideWire.word (reduceSuffix (lifted (rounds A j.val).out j) j.val) i) ≤ (w.env 0).width := by
    rw [model]
    apply wordBits
    intro r c'
    have e := round_entry_bits h (by omega : j.val+1 ≤ a.n) r c'
    exact ⟨stdBelow sz e.1,stdBelow sz e.2⟩
  exact suffixFrameP w (lifted (rounds A j.val).out j) c.fp c.work c.matrix c.packet 23 6 j.val coreFee fpHi
    (by omega) productBuffer inputBuffer (by decide) (by decide) core (by rw [cw]; omega) wideIn wideOut

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
