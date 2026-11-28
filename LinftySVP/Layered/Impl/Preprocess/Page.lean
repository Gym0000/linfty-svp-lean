import LinftySVP.Layered.Impl.Preprocess.Layout

/-! Compute the spill-page size from the packet dimension and encoded input size. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit
open LinftySVP.Layered.Main.Impl.Gamma

private def seedMajor : Ops := [.add 21 5 12,.const 22 94]
private def scaleMajor : Ops := [.const 21 9444732965739290427392,.mul 21 21 23,.const 22 5]
private def countFactor : Ops :=
  [.const 24 4,.mul 24 24 5,.const 25 16,.add 24 24 25,.mul 24 24 23,
   .add 21 5 69,.add 21 21 12,.const 22 2048]
private def radix : Ops := [.add 24 24 25,.const 21 3,.add 22 5 10]
private def finishPage : Ops := [.mul 26 24 23]

private def computeMajor : Text :=
  .seq (block seedMajor) (.seq (Scalar.power 21 22 23)
  (.seq (block scaleMajor) (Scalar.power 21 22 23)))

private def finishFactor : Text :=
  .seq (block countFactor) (.seq (Scalar.power 21 22 25)
  (.seq (block radix) (.seq (Scalar.power 21 22 23) (block finishPage))))

def computePage : Text := .seq computeMajor finishFactor

theorem charge_le (w : Window) {B : ℕ} (width : B+1 ≤ (w.env 0).width) (L : ℕ) :
    Charge.unit w B L ≤ w.unit L := by
  have sq := Nat.pow_le_pow_left (width.trans (width_mono w L)) 2
  unfold Charge.unit Window.unit price
  rw [show ((w.env L).width+1)^2 = (w.env L).width^2 + 2*(w.env L).width + 1 by ring]
  omega

private theorem pow_run {w : Window} {m : Memory} {base exp : ℕ} {dst : Reg}
    (d21 : dst.val ≠ 21) (d22 : dst.val ≠ 22) (d9 : dst.val ≠ 9)
    (cap : 257 < w.hi) (hbase : 1 ≤ base) (be : base ≤ w.hi) (ee : exp ≤ w.hi)
    (he : base^exp ≤ w.hi) (b : m 21 = base) (e : m 22 = exp) (one : m 9 = 1) :
    ∃ u, Steps w (Scalar.power 21 22 dst) m u (5*exp+4) ∧
      SameOutside (Scalar.powerWrites 22 dst) m u ∧ u dst.val = ((base^exp : ℕ) : ℤ) := by
  let B := addressBits w.hi
  have bw : B+1 ≤ (w.env 0).width := by simp [B,Window.env]; omega
  have oneBit : 1 ≤ B := cast_bits_le (n := 1) (by omega : 1 ≤ w.hi)
  obtain ⟨u,steps,frame,o⟩ := Scalar.power_run
    (base := (21 : Reg)) (exp := (22 : Reg)) (dst := dst) (by decide) (Ne.symm d21) (Ne.symm d22)
    (by decide) d9 hbase (by omega) oneBit (by omega : B ≤ (w.env 0).width)
    (cast_bits_le be) (cast_bits_le ee) (cast_bits_le he) b e one
  exact ⟨u,steps.toSteps (charge_le w bw),frame,o⟩

private theorem short_bounds (x : ℕ) (hx : 2 ≤ x) :
    2048 ≤ x^2048 ∧ x ≤ x^2048 := by
  have big := (show 2048 ≤ (2:ℕ)^11 by decide).trans (Nat.pow_le_pow_left hx 11)
  exact ⟨big.trans (Nat.pow_le_pow_right (by omega) (by decide)),Nat.le_self_pow (by decide) _⟩

private theorem major_bounds (n : ℕ) :
    n+2 ≤ (n+2)^94 ∧ (n+2)^94 ≤ hMajor n ∧ 8*32^14 ≤ hMajor n ∧
      hMajor n ≤ (hMajor n)^5 ∧ (hMajor n)^5 ≤ (4*n+16)*(hMajor n)^5 ∧
      4*n+16 ≤ (4*n+16)*(hMajor n)^5 := by
  have f : 0 < (hMajor n)^5 := pow_pos (by (unfold hMajor; positivity)) _
  refine ⟨Nat.le_self_pow (by decide) _,?_,?_,Nat.le_self_pow (by decide) _,
    Nat.le_mul_of_pos_left _ (by omega),Nat.le_mul_of_pos_right _ f⟩
  · unfold hMajor
    exact Nat.le_mul_of_pos_left _ (by decide)
  · unfold hMajor
    exact Nat.le_mul_of_pos_right _ (by positivity)

private theorem page_parts (n S : ℕ) :
    (4*n+16)*(hMajor n)^5 ≤ pageFactor n S ∧ (n+S+2)^2048 ≤ pageFactor n S ∧
      pageFactor n S ≤ page n S ∧ 3^n ≤ page n S := by
  refine ⟨Nat.le_add_right ..,Nat.le_add_left ..,?_,?_⟩
  · unfold page
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · unfold page
    exact Nat.le_mul_of_pos_right _ (by (unfold pageFactor; positivity))

def pageRegs : Finset ℕ := {21,22,23,24,25,26,ctl}

private theorem block_writes (m : Memory) :
    writesIn pageRegs seedMajor m ∧ writesIn pageRegs scaleMajor m ∧ writesIn pageRegs countFactor m ∧
      writesIn pageRegs radix m ∧ writesIn pageRegs finishPage m := by
  simp [pageRegs,seedMajor,scaleMajor,countFactor,radix,finishPage,writesIn,Named.Op.lower,bank,Op.writeAddress]

private theorem major_word {w : Window} {m : Memory} {H : ℕ} (room : 257 < w.hi)
    (h : m 23 = H) (wH : addressBits H ≤ (w.env 0).width)
    (wc : bits (9444732965739290427392 : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock scaleMajor m
    Steps w (block scaleMajor) m u 3 ∧ SameOutside pageRegs m u ∧
      u 21 = ((9444732965739290427392*H : ℕ) : ℤ) ∧ u 22 = (5 : ℕ) := by
  have w5 : bits 5 ≤ (w.env 0).width := addrWord w (a := 5) (by omega)
  have safe : safeBlock w scaleMajor m := by
    simp [scaleMajor,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h,wc,wH,w5]
    omega
  refine ⟨Steps.block _ safe,evalBlock_frame (block_writes m).2.1,?_,?_⟩
  · simp [scaleMajor,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]
  · simp [scaleMajor,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private theorem factor_word {w : Window} {m : Memory} {n S M : ℕ} (room : 257 < w.hi)
    (dim : m 5 = n) (size : m 69 = S) (two : m 12 = 2) (major : m 23 = M)
    (wn : addressBits n ≤ (w.env 0).width) (ws : addressBits S ≤ (w.env 0).width)
    (wns : addressBits (n+S) ≤ (w.env 0).width) (wm : addressBits M ≤ (w.env 0).width)
    (w4n : addressBits (4*n) ≤ (w.env 0).width) (w4n16 : addressBits (4*n+16) ≤ (w.env 0).width)
    (wExp : bits 2048 ≤ (w.env 0).width) :
    let u := evalBlock countFactor m
    Steps w (block countFactor) m u 8 ∧ SameOutside pageRegs m u ∧
      u 24 = (((4*n+16)*M : ℕ) : ℤ) ∧ u 21 = ((n+S+2 : ℕ) : ℤ) ∧ u 22 = (2048 : ℕ) := by
  have w2 : bits 2 ≤ (w.env 0).width := addrWord w (a := 2) (by omega)
  have w4 : bits 4 ≤ (w.env 0).width := addrWord w (a := 4) (by omega)
  have w16 : bits 16 ≤ (w.env 0).width := addrWord w (a := 16) (by omega)
  have f4 : (4 : ℤ)*(n : ℤ) = ((4*n : ℕ) : ℤ) := (Int.natCast_mul ..).symm
  have f16 : ((4*n : ℕ) : ℤ)+16 = ((4*n+16 : ℕ) : ℤ) := by omega
  have aS : (n : ℤ)+(S : ℤ) = ((n+S : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have aS2 : ((n+S : ℕ) : ℤ)+2 = ((n+S+2 : ℕ) : ℤ) := by omega
  have safe : safeBlock w countFactor m := by
    simp [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,countFactor,safeBlock,safeOp,
      Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
      dim,size,two,major,f4,f16,aS,w2,w4,w16,wExp,wn,ws,wns,wm,w4n,w4n16] <;> omega
  refine ⟨Steps.block _ safe,evalBlock_frame (block_writes m).2.2.1,?_,?_,?_⟩
  · simp [countFactor,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,major]
  · simp [-Nat.cast_add,-Int.natCast_add,countFactor,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,dim,size,two,aS,aS2]
  · simp [countFactor,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private theorem major_run {n : ℕ} {w : Window} {m : Memory}
    (room : 257 < w.hi) (cap : (hMajor n)^5 ≤ w.hi)
    (dim : m 5 = n) (one : m 9 = 1) (two : m 12 = 2) :
    ∃ u, Steps w computeMajor m u 508 ∧ SameOutside pageRegs m u ∧
      u 23 = (((hMajor n)^5 : ℕ) : ℤ) := by
  let H := (n+2)^94
  have ⟨b1,b2,b3,b4,_,_⟩ := major_bounds n
  have bh := b2.trans (b4.trans cap)
  have bn : n+2 ≤ w.hi := b1.trans bh
  have hc := room
  have wn : addressBits n ≤ (w.env 0).width := addrWord w (a := n) (by omega)
  have wTwo : bits 2 ≤ (w.env 0).width := addrWord w (a := 2) (by omega)
  have wFive : bits 5 ≤ (w.env 0).width := addrWord w (a := 5) (by omega)
  have w94 : bits 94 ≤ (w.env 0).width := addrWord w (a := 94) (by omega)
  have wc : bits (9444732965739290427392 : ℤ) ≤ (w.env 0).width :=
    addrWord w (b3.trans (b4.trans cap))
  have a2 : (n : ℤ)+2 = ((n+2 : ℕ) : ℤ) := by omega
  let m₁ := evalBlock seedMajor m
  have safe₁ : safeBlock w seedMajor m := by
    simp [seedMajor,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
      operands,dim,wn,two,wTwo,w94] <;> omega
  have f₁ : SameOutside pageRegs m m₁ := evalBlock_frame (block_writes m).1
  have m₁b : m₁ 21 = ((n+2 : ℕ) : ℤ) := by
    simp [-Nat.cast_add,-Int.natCast_add,m₁,seedMajor,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,dim,two,a2]
  have m₁e : m₁ 22 = (94 : ℕ) := by
    change ((evalBlock ([.add 21 5 12] : Ops) m).update 22 94) 22 = (94 : ℤ)
    simp only [Finsupp.update_apply,ite_true]
  obtain ⟨m₂,run₂,f₂,h₂⟩ := pow_run (base := n+2) (exp := 94) (dst := 23) (by decide) (by decide) (by decide) hc
    (by omega) (by omega) (by omega) bh m₁b m₁e ((f₁ 9 (by decide)).trans one)
  have m₂h : m₂ 23 = (H : ℤ) := h₂
  let m₃ := evalBlock scaleMajor m₂
  obtain ⟨go₃,frame₃,val₃,m₃e⟩ := major_word hc m₂h (addrWord w bh) wc
  have f₃ := (f₁.trans (f₂.mono (by decide))).trans frame₃
  obtain ⟨m₄,run₄,f₄,h₄⟩ := pow_run (base := hMajor n) (exp := 5) (dst := 23) (by decide) (by decide) (by decide) hc
    (by have := b3; omega) (by omega) (by omega) cap val₃ m₃e ((f₃ 9 (by decide)).trans one)
  have f₄' := f₃.trans (f₄.mono (by decide : Scalar.powerWrites 22 23 ⊆ pageRegs))
  exact ⟨m₄,(Steps.block _ safe₁).seq (run₂.seq (go₃.seq run₄)),f₄',h₄⟩

private theorem radix_word {w : Window} {m : Memory} {F P n : ℕ}
    (room : 257 < w.hi) (f : m 24 = F) (p : m 25 = P) (dim : m 5 = n) (z : m 10 = 0)
    (wf : addressBits F ≤ (w.env 0).width) (wp : addressBits P ≤ (w.env 0).width)
    (wn : addressBits n ≤ (w.env 0).width) :
    let u := evalBlock radix m
    Steps w (block radix) m u 3 ∧ SameOutside pageRegs m u ∧
      u 24 = ((F+P : ℕ) : ℤ) ∧ u 21 = (3 : ℕ) ∧ u 22 = n := by
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have three : bits 3 ≤ (w.env 0).width := addrWord w (a := 3) (by omega)
  have safe : safeBlock w radix m := by
    simp [radix,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
      operands,Op.eval,Finsupp.update_apply,f,p,dim,z,wf,wp,wn,zero,three]
    omega
  refine ⟨Steps.block _ safe,evalBlock_frame (block_writes m).2.2.2.1,?_,?_,?_⟩
  all_goals simp [radix,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,f,p,dim,z]

private theorem final_word {w : Window} {m : Memory} {F E : ℕ} (room : 257 < w.hi)
    (f : m 24 = F) (e : m 23 = E)
    (wf : addressBits F ≤ (w.env 0).width) (we : addressBits E ≤ (w.env 0).width) :
    let u := evalBlock finishPage m
    Steps w (block finishPage) m u 1 ∧ SameOutside pageRegs m u ∧
      u 26 = ((F*E : ℕ) : ℤ) := by
  have safe : safeBlock w finishPage m := by
    simp [finishPage,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,f,e,wf,we]
    omega
  exact ⟨Steps.block _ safe,evalBlock_frame (block_writes m).2.2.2.2,
    by simp [finishPage,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,f,e]⟩

private theorem factor_run {n S : ℕ} {w : Window} {m : Memory}
    (hcap : page n S ≤ w.hi) (m₄h : m 23 = (((hMajor n)^5 : ℕ) : ℤ))
    (dim : m 5 = n) (size : m 69 = S) (one : m 9 = 1) (zero : m 10 = 0) (two : m 12 = 2) :
    ∃ u k, Steps w finishFactor m u k ∧ k ≤ 10400+5*n ∧
      SameOutside pageRegs m u ∧ u 26 = (page n S : ℤ) := by
  let F := (4*n+16)*(hMajor n)^5
  let P := (n+S+2)^2048
  let T := pageFactor n S
  have ⟨_,_,_,_,b5,b6⟩ := major_bounds n
  have ⟨b7,b8,b9,b10⟩ := page_parts n S
  have ⟨b11,b12⟩ := short_bounds (n+S+2) (by omega)
  have z := b9.trans hcap
  have pf := b8.trans z
  have lf := b7.trans z
  have h2048 := b11.trans pf
  have hc : 257 < w.hi := by omega
  have wp (q : ℕ) (hq : q ≤ w.hi) : addressBits q ≤ (w.env 0).width := addrWord w hq
  have wn := wp n (by omega)
  have wM5 := wp ((hMajor n)^5) (b5.trans lf)
  have wlt := wp (4*n+16) (b6.trans lf)
  have wmul := wp (4*n) (by have := b6.trans lf; omega)
  have w2048 : bits 2048 ≤ (w.env 0).width := wp 2048 h2048
  obtain ⟨go₅,f₅,m₅f,m₅b,m₅e⟩ :=
    factor_word hc dim size two m₄h wn (wp S (by omega)) (wp (n+S) (by omega)) wM5 wmul wlt w2048
  obtain ⟨m₆,run₆,f₆,h₆⟩ := pow_run (base := n+S+2) (exp := 2048) (dst := 25) (by decide) (by decide) (by decide) hc
    (by omega) (b12.trans pf) h2048 pf m₅b m₅e ((f₅ 9 (by decide)).trans one)
  have f₆' := f₅.trans (f₆.mono (by decide : Scalar.powerWrites 22 25 ⊆ pageRegs))
  have m₆d := (f₆' 5 (by decide)).trans dim
  have m₆z := (f₆' 10 (by decide)).trans zero
  have m₆f : m₆ 24 = (F : ℤ) := (f₆ 24 (by decide)).trans m₅f
  obtain ⟨go₇,fr₇,sum₇,m₇b,m₇e⟩ := radix_word hc m₆f h₆ m₆d m₆z (wp F lf) (wp P pf) wn
  have f₇ := f₆'.trans fr₇
  obtain ⟨m₈,run₈,f₈,h₈⟩ := pow_run (base := 3) (exp := n) (dst := 23) (by decide) (by decide) (by decide) hc
    (by decide) (by omega) (by omega) (b10.trans hcap) m₇b m₇e ((f₇ 9 (by decide)).trans one)
  have wE := wp (3^n) (b10.trans hcap)
  let u := evalBlock finishPage m₈
  obtain ⟨go₉,fr₉,eq₉⟩ := final_word hc ((f₈ 24 (by decide)).trans sum₇) h₈ (wp T z) wE
  have f₉ := (f₇.trans (f₈.mono (by decide))).trans fr₉
  refine ⟨u,_,go₅.seq (run₆.seq (go₇.seq (run₈.seq go₉))),?_,f₉,?_⟩
  · omega
  · have eq : T*3^n = page n S := Nat.mul_comm T (3^n)
    exact eq₉.trans (congrArg (fun k : ℕ => (k : ℤ)) eq)

theorem computePage_run {n S : ℕ} {w : Window} {m : Memory} (hcap : page n S ≤ w.hi)
    (dim : m 5 = n) (size : m 69 = S) (one : m 9 = 1) (zero : m 10 = 0) (two : m 12 = 2) :
    ∃ u k, Steps w computePage m u k ∧ k ≤ 11000+5*n ∧
      SameOutside pageRegs m u ∧ u 26 = (page n S : ℤ) := by
  have ⟨b1,b2,b3,_⟩ := page_parts n S
  have ⟨b4,_⟩ := short_bounds (n+S+2) (by omega)
  have ⟨_,_,_,_,major,_⟩ := major_bounds n
  have room : 257 < w.hi := by have := b4.trans (b2.trans (b3.trans hcap)); omega
  obtain ⟨v,pre,pf,major⟩ := major_run room (major.trans (b1.trans (b3.trans hcap))) dim one two
  obtain ⟨u,k,post,bound,frame,out⟩ := factor_run hcap major
    ((pf 5 (by decide)).trans dim) ((pf 69 (by decide)).trans size)
    ((pf 9 (by decide)).trans one) ((pf 10 (by decide)).trans zero) ((pf 12 (by decide)).trans two)
  exact ⟨u,_,pre.seq post,by omega,pf.trans frame,out⟩

end LinftySVP.Layered.Main.Impl.Preprocess
