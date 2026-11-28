import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightCopy
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedGram

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MV.Height
set_option linter.unusedSimpArgs false

/-- The exact six descriptors consumed by the save and restore blocks. -/
def heightPorts : Finset ℕ := {164,162,166,167,168,165}

def SavedWidths (X : ℕ) (a : Memory) := ∀ i ∈ heightPorts, bits (a i) ≤ X

private theorem saveRun {w : Window} {u : Memory} {X : ℕ} (space : 257 ≤ w.hi)
    (wide : X ≤ (w.env 0).width) (ports : SavedWidths X u) (lit : Literals u) :
    ∃ v, Steps w Height.save u v 7 := by
  let os : Ops := [mov 222 basis,mov 223 stride,mov 224 facets,mov 225 count,mov 226 arena,mov 227 target,mov 89 arena]
  have safe : safeBlock w os u := by
    have read (i) (h : i ∈ heightPorts) := (ports i h).trans wide
    have zeroW : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
    simp [os,mov,basis,stride,facets,count,arena,target,zero,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,lit.1,zeroW,read 164 (by decide),read 162 (by decide),
      read 166 (by decide),read 167 (by decide),read 168 (by decide),read 165 (by decide)] <;> omega
  exact ⟨_,Steps.block os safe⟩

theorem restoreRun {w : Window} {a u : Memory} {X : ℕ} (space : 257 ≤ w.hi)
    (wide : X ≤ (w.env 0).width) (ports : SavedWidths X a) (saved : Saved a u) (lit : Literals u) :
    ∃ v, Steps w Height.restore u v 6 := by
  let os : Ops := [mov basis 222,mov stride 223,mov facets 224,mov count 225,mov arena 226,mov target 227]
  have safe : safeBlock w os u := by
    have read (i) (h : i ∈ heightPorts) := (ports i h).trans wide
    have zeroW : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
    simp [os,mov,basis,stride,facets,count,arena,target,zero,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,lit.1,zeroW,saved.b,saved.s,saved.v,saved.n,saved.a,saved.t,
      read 164 (by decide),read 162 (by decide),read 166 (by decide),read 167 (by decide),read 168 (by decide),read 165 (by decide)] <;> omega
  exact ⟨_,Steps.block os safe⟩

private theorem headersRun {w : Window} {m d cp : ℕ} {u : Memory} (hc : 257<cp)
    (space : Gram.limit cp m d ≤ w.hi) (wide : (Gram.limit cp m d).size ≤ (w.env 0).width)
    (ptr : u arena.val=(cp:ℤ)) (row : u rows.val=(m:ℤ)) (col : u rank.val=(d:ℤ)) (lit : Literals u) :
    ∃ v, Steps w Height.headers u v 11 := by
  let os : Ops := [mov basis arena,.add stride rank rank,.const 163 0,.mul aux rows stride,
    .add 165 basis aux,.add 166 165 aux,.add 167 166 stride,.add aux rows rows,.add 168 167 aux,
    .add 169 168 two,.const 170 2]
  let T := Gram.limit cp m d
  have form : T=cp+4*(m*d)+2*d+2*m+4 := by
    simp [T,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; ring
  have rd (k : ℕ) (le : k≤T) : bits (k:ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans wide
  change u 168=_ at ptr
  change u 160=_ at row
  change u 161=_ at col
  have safe : safeBlock w os u := by
    simp [os,mov,basis,stride,rank,rows,aux,arena,zero,two,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,lit.1,lit.2.2,ptr,row,col]
    all_goals repeat' apply And.intro
    all_goals try simp only [← Int.natCast_mul, ← Int.natCast_add]
    all_goals first | exact rd 0 (by omega) | exact rd 2 (by omega) |
      apply rd; rw [form]; ring_nf; omega |
      apply (Nat.size_le_size _).trans wide; rw [←show Gram.limit cp m d = T by rfl,form]; ring_nf; omega | omega
  exact ⟨_,Steps.block os safe⟩

def heightFrontSteps (m d W : ℕ) :=
  7+(SlideMeasure.cost m (SlideMeasure.cost d 11)+(11+(Kern.gramSteps m d W+(3+0))))

/-- Height's entire physical prelude at the tight Gram layout limit. -/
theorem heightFrontRun {m d p s cp X : ℕ} (B : Mat m d) (v : Memory) (mat : BasisAt B p s v)
    (ptr : v arena.val=(cp : ℤ)) (hi : 257<cp) (sep : ∀ (i : Fin m) (j : Fin d), p+i.val*s+2*j.val+1<cp)
    (lit : Literals v) (ports : SavedWidths X v) (gW : (gramBudget cp B).width ≤ X)
    (w : Window) (room : Gram.limit cp m d ≤ w.hi) (wide : X ≤ (w.env 0).width) :
    ∃ out k, Steps w (seqs gramParts) v out k ∧ k ≤ heightFrontSteps m d (gramWords B) := by
  let T := Gram.limit cp m d
  have layout : 257≤T ∧ cp+2*(m*d)≤T ∧ m≤T ∧ d≤T := by
    dsimp [T,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have gw : gramAllowance m (gramWords B) + T.size ≤ X := gW
  have addrW : T.size≤X := by omega
  have gwX : gramWords B ≤ X := by unfold gramAllowance at gw; omega
  obtain ⟨a,save⟩ := saveRun (layout.1.trans room) wide ports lit
  obtain ⟨a',ref,va,_,next⟩ := save_path v lit
  obtain rfl : a=a' := ref.memory save
  have ma := mat.keepBank va (by decide) (by decide)
  have la := local_literals (va.mono (by decide : savedRegs⊆locals 228)) lit
  have strideW : s.size ≤ X := by
    have read := ports 162 (by decide)
    change bits (v stride.val) ≤ X at read
    rwa [mat.pitch] at read
  obtain ⟨b,k,copy,fee,ab,stored⟩ := heightCopyIn B hi sep layout.2.1 addrW ((Nat.size_le_size layout.2.2.1).trans addrW)
    ((Nat.size_le_size layout.2.2.2).trans addrW) strideW (fun i j => Kern.width_mono ((gram_widths B).basis i j) gwX)
    w ⟨room,wide⟩ a ⟨ma,next.trans ptr,la⟩
  have reg (r : R) (free : r.val∉copyRegs) := ab r.val (by have := r.isLt; simp [words,free]; omega)
  have lb : Literals b := ⟨(reg 44 (by decide)).trans la.1,(reg 45 (by decide)).trans la.2.1,(reg 46 (by decide)).trans la.2.2⟩
  have ar := (reg arena (by decide)).trans ((va _ (by decide)).trans ptr)
  have hr := (reg rows (by decide)).trans ma.height
  have hd := (reg rank (by decide)).trans ma.columns
  obtain ⟨c,hdr⟩ := headersRun hi room (addrW.trans wide) ar hr hd lb
  obtain ⟨c',sr,bc,stat⟩ := headers_path cp m d b ar hr hd lb
  obtain rfl : c=c' := sr.memory hdr
  have read (i : Fin m) (j : Fin d) := keepPair bc (by simp [headerWrites]; omega : cp+2*(i.val*d+j.val)∉headerWrites)
    (by simp [headerWrites]; omega : cp+2*(i.val*d+j.val)+1∉headerWrites) (stored i j)
  obtain ⟨e,j,gs,fc,_,_⟩ := gramIn cp B hi w ⟨room,gW.trans wide⟩ c ⟨stat,read⟩
  obtain ⟨out,boot⟩ := constantsSteps e (layout.1.trans room)
    ((Nat.size_le_size (by omega : 2≤T)).trans (addrW.trans wide))
  refine ⟨out,_,save.seq (copy.seq (hdr.seq (gs.seq (boot.seq (Steps.skip _ _))))),?_⟩
  change k≤SlideMeasure.cost m (SlideMeasure.cost d 11) at fee
  change j≤Kern.gramSteps m d (gramWords B) at fc
  unfold heightFrontSteps
  change 7+(k+(11+(j+(3+0))))≤_
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
