import LinftySVP.Layered.Impl.ReduceBasis.MVLayerPorts
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightResult

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

structure Data {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb : ℕ) (a : Memory) : Prop where
  matrixHigh : 257<p
  facetHigh : 257<vp
  tableHigh : 257<tb
  before : ∀ (i : Fin m) (j : Fin (r+1)), p+i.val*s+2*j.val+1<tb
  facetEnd : vp+V.length*r≤tb
  matrix : ∀ (i : Fin m) (j : Fin (r+1)), Rational.Pair a (p+i.val*s+2*j.val) (B i j)
  list : Packed a vp V

theorem Data.keep {m r B V p s vp tb a b R H} (data : @Data m r B V p s vp tb a) (fr : SameOutside (R∪H) a b)
    (bank : R⊆Face.bankArea) (upper : ∀ i∈H,tb ≤ i) : Data B V p s vp tb b := by
  have safe (i : ℕ) (hi : 257 < i) (lo : i<tb) : i∉R∪H :=
    Finset.notMem_union.mpr ⟨fun e => by have := bank e; simp [Face.bankArea] at this; omega,fun e => by have := upper _ e; omega⟩
  have high := data.matrixHigh
  exact ⟨high,data.facetHigh,data.tableHigh,data.before,data.facetEnd,
    fun i j => keepPair fr (safe _ (by omega) (by have := data.before i j; omega)) (safe _ (by omega) (data.before i j)) (data.matrix i j),
    data.list.keep fr (by intro i mem; obtain ⟨l,u⟩ := Finset.mem_Ico.mp mem; exact safe _ (data.facetHigh.trans_le l) (u.trans_le data.facetEnd))⟩

structure Base {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb : ℕ) (a : Memory) : Prop where
  data : Data B V p s vp tb a
  mat : BasisAt B p s a
  facets : a MV.facets.val=(vp : ℤ)
  count : a MV.count.val=(V.length : ℤ)
  literals : Literals a

structure Frame {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n : ℕ) (a : Memory) : Prop where
  base : Base B V p s vp tb a
  parent : a parentTable.val=(tb : ℤ)
  cap : a capacity.val=(n : ℤ)
  joinedPtr : a joined.val=(joinedAt tb (r+1) n : ℤ)
  targetPtr : a point.val=(pointAt tb (r+1) n : ℤ)
  child : a childArena.val=(scratch tb m (r+1) n : ℤ)
  width : a outerWidth.val=(C5.width B : ℤ)
  height : Rational.Pair a 202 (gsSq B (Fin.last r))
  slots : a MV.slots.val=(n : ℤ)
  table : a MV.table.val=(tb : ℤ)
  wb : a MV.wb.val=(C5.width B : ℤ)

def prepareRegs := addressRegs ∪ widthWrites ∪ {168,206} ∪ Height.writes ∪ {152,165,186,187}
def prepareHeap (tb m d n : ℕ) := Height.work (scratch tb m d n) m d

theorem prepare_path {m r B V p s vp tb a} (h : @Base m r B V p s vp tb a) (n : ℕ)
    (ptr : a arena.val=(tb : ℤ)) (num : a capacity.val=(n : ℤ)) :
    ∃ u, Physical prepare a u ∧ SameOutside (prepareRegs∪prepareHeap tb m (r+1) n) a u ∧
      Frame B V p s vp tb n u ∧ u Height.fuel.val=(C5.layerFuel B : ℤ) := by
  let d := r+1
  let cp := scratch tb m d n
  let H := prepareHeap tb m d n
  let D := prepareRegs∪H
  have lo : tb≤cp := by dsimp [cp,scratch]; omega
  have hc : 257<cp := h.data.tableHigh.trans_le lo
  have upper (i : ℕ) (hi : i∈H) := lo.trans (Finset.mem_Ico.mp hi).1
  have excludes (reg : R) : reg.val∉H := fun hi => by have := upper _ hi; have := reg.isLt; have := h.data.tableHigh; omega
  have widen {Q : Finset ℕ} (low : Q⊆prepareRegs) : Q⊆D := low.trans Finset.subset_union_left
  obtain ⟨b,address,ab,parent,join,pointB,child⟩ := addressPath m d tb n a ptr h.mat.height h.mat.columns num h.literals
  have litB := local_literals (ab.mono (show addressRegs⊆locals 214 by decide)) h.literals
  obtain ⟨c,width,bc,wB⟩ := basisWidth_path B p s b (h.mat.keepBank ab (by decide) (by decide)) litB
  let os : Ops := [mov outerWidth wb,mov arena childArena]
  let e := evalBlock os c
  obtain ⟨setup, ce⟩ := Physical.blockFrame os c {168,206}
  let R₁ := addressRegs ∪ widthWrites ∪ ({168,206} : Finset ℕ)
  have ae : SameOutside R₁ a e := ((ab.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
  have le := local_literals (ae.mono (by decide : R₁⊆locals 214)) h.literals
  have lc := local_literals (bc.mono (by decide : widthWrites⊆locals 153)) litB
  have childC : c 211=(cp : ℤ) := (bc _ (by decide)).trans child
  have widthC : c 152=(C5.width B : ℤ) := wB
  have heap : e arena.val=(cp : ℤ) := by
    simp [e,os,mov,outerWidth,wb,arena,childArena,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lc.1,childC]
  have wide : e 206=(C5.width B : ℤ) := by
    simp [e,os,mov,outerWidth,wb,arena,childArena,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lc.1,widthC]
  obtain ⟨f,calcH,ef,ret,lf,square,fuel⟩ := Height.path B p s cp e (h.mat.keepBank ae (by decide) (by decide)) heap hc
    (fun i j => (h.data.before i j).trans_le lo) le
  let endOps : Ops := [mov table parentTable,mov slots capacity,mov wb outerWidth,.const target 0]
  let u := evalBlock endOps f
  obtain ⟨last, fu⟩ := Physical.blockFrame endOps f {152,165,186,187}
  have af := (ae.mono (widen (by decide))).trans (ef.mono (Finset.union_subset_union (by decide : Height.writes⊆prepareRegs) (by rfl)))
  have au := af.trans (fu.mono (widen (by decide)))
  have orig := h.data.keep au (by decide) upper
  have free (q : R) (ok : q.val∉Height.writes) := ef _ (Finset.notMem_union.mpr ⟨ok,excludes q⟩)
  have pF : f 208=(tb : ℤ) := (free parentTable (by decide)).trans ((ce _ (by decide)).trans ((bc _ (by decide)).trans parent))
  have capF : f 207=(n : ℤ) := (free capacity (by decide)).trans ((ae _ (by decide)).trans num)
  have widthF : f 206=(C5.width B : ℤ) := (free outerWidth (by decide)).trans wide
  have finReg (q : R) (ok : q.val∉prepareRegs) := au q.val (Finset.notMem_union.mpr ⟨ok,excludes q⟩)
  have matU : BasisAt B p s u := ⟨(finReg rows (by decide)).trans h.mat.height,(finReg rank (by decide)).trans h.mat.columns,
    (fu _ (by decide)).trans (ret.basis.trans ((ae _ (by decide)).trans h.mat.first)),
    (fu _ (by decide)).trans (ret.stride.trans ((ae _ (by decide)).trans h.mat.pitch)),orig.matrixHigh,orig.matrix⟩
  have saved (q : R) (qf : q.val∉({152,165,186,187} : Finset ℕ)) (qe : q.val∉Height.writes) (qc : q.val∉({168,206} : Finset ℕ)) (qb : q.val∉widthWrites) :=
    (fu _ qf).trans ((free q qe).trans ((ce _ qc).trans (bc _ qb)))
  have baseU : Base B V p s vp tb u := ⟨orig,matU,(fu _ (by decide)).trans (ret.facets.trans ((ae _ (by decide)).trans h.facets)),
    (fu _ (by decide)).trans (ret.count.trans ((ae _ (by decide)).trans h.count)),local_literals (fu.mono (by decide : ({152,165,186,187} : Finset ℕ)⊆locals 188)) lf⟩
  refine ⟨_,address.seq (width.seq (setup.seq (calcH.seq (last.seq (Physical.skip _))))),au,⟨baseU,(fu _ (by decide)).trans pF,
    (fu _ (by decide)).trans capF,(saved joined (by decide) (by decide) (by decide) (by decide)).trans join,
    (saved point (by decide) (by decide) (by decide) (by decide)).trans pointB,
    (saved childArena (by decide) (by decide) (by decide) (by decide)).trans child,(fu _ (by decide)).trans widthF,
    keepPair fu (by decide) (by decide) square,?_,?_,?_⟩,(fu _ (by decide)).trans fuel⟩ <;>
    simp [u,endOps,table,slots,wb,target,parentTable,capacity,outerWidth,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,lf.1,pF,capF,widthF]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
