import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBasisMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightCaller
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankKernels

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem layerLayoutRun {w : Window} {v : Memory} (tb m d n T X : ℕ) (hi : 257<tb)
    (space : Layer.scratch tb m d n≤T) (aw : T.size≤X) (top : T≤w.hi) (wide : X≤(w.env 0).width)
    (base : v 168=(tb:ℤ)) (rows : v 160=(m:ℤ)) (dim : v 161=(d:ℤ))
    (cap : v 207=(n:ℤ)) (lit : Literals v) : ∃ u, Steps w Layer.layout v u 7 := by
  let ops : Ops := [mov Layer.parentTable arena,.add addr rank one,.mul addr Layer.capacity addr,
    .add Layer.joined Layer.parentTable addr,.add Layer.point Layer.joined rank,.add addr MV.rows MV.rows,.add Layer.childArena Layer.point addr]
  have total : tb+n*(d+1)+d+2*m≤T := space
  have nn : n≤n*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
  have rd (i : ℕ) (h : i≤T) : bits (i:ℤ)≤(w.env 0).width := (Nat.size_le_size h).trans (aw.trans wide)
  have ad (i : ℕ) (h : i≤T) : addressBits i≤(w.env 0).width := rd i h
  have ok : safeBlock w ops v := by
    simp [ops,mov,zero,one,arena,rank,MV.rows,addr,Layer.parentTable,Layer.capacity,Layer.joined,Layer.point,Layer.childArena,
      safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,Op.eval,base,rows,dim,cap,lit.1,lit.2.1]
    all_goals repeat' apply And.intro
    all_goals try simp only [← Int.natCast_mul,← Int.natCast_add,show (1:ℤ)=((1:ℕ):ℤ) from rfl]
    all_goals first | exact rd _ (by omega) | exact ad _ (by omega) | omega
  exact ⟨_,Steps.block ops ok⟩

noncomputable def prepareWords {m r} (C : Mat m (r+1)) :=
  max (basisMeterWords C) (max (heightWords C) (C5.width C).size)

noncomputable def prepareSteps {m r} (C : Mat m (r+1)) := 7+(basisMeterSteps C+(2+(heightSteps C+4)))

/-- Whole Layer.prepare at a caller-selected top. The returned target is
actually zero as written by selectOuter, also for an empty facet list. -/
theorem prepareIn {m r p s vp tb n T : ℕ} (C : Mat m (r+1)) (V : List (Coeff r))
    (hm : m≤T) (pitch : s≤T) (basis : p≤T) (facets : vp≤T) (count : V.length≤T)
    (gram : Gram.limit (Layer.scratch tb m (r+1) n) m (r+1)≤T) :
    let cp := Layer.scratch tb m (r+1) n
    FragmentIn Layer.prepare (Layer.prepareRegs ∪ Layer.prepareHeap tb m (r+1) n)
      (fun a => Layer.Base C V p s vp tb a ∧ a arena.val=(tb:ℤ) ∧ a Layer.capacity.val=(n:ℤ) ∧ bits (a target.val)≤T.size)
      (fun u => Layer.Frame C V p s vp tb n u ∧ u Height.fuel.val=(layerFuel C:ℤ) ∧ u target.val=0)
      ⟨prepareSteps C,T,prepareWords C+addressBits T⟩ := by
  intro cp
  rintro w fit v ⟨base,ptr,cap,targetW⟩
  let d := r+1
  let X := prepareWords C+addressBits T
  have wide : X≤(w.env 0).width := fit.2
  have aw : T.size≤X := Nat.le_add_left ..
  have kg : Gram.limit cp m d≤T := gram
  have cpT : cp≤T := (by dsimp [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega : cp≤Gram.limit cp m d).trans kg
  have tbCp : tb≤cp := by dsimp [cp,Layer.scratch]; omega
  have hi := base.data.tableHigh
  have bankRoom : 257≤w.hi := (by omega : 257≤T).trans fit.1
  have initW : basisMeterWords C≤X := (le_max_left ..).trans (Nat.le_add_right ..)
  have numW : heightWords C+T.size≤X := Nat.add_le_add_right ((le_max_left ..).trans (le_max_right ..)) _
  have wideB : (C5.width C).size≤X := ((le_max_right ..).trans (le_max_right ..)).trans (Nat.le_add_right ..)
  obtain ⟨b,addrRun⟩ := layerLayoutRun tb m d n T X hi cpT aw fit.1 wide ptr base.mat.height base.mat.columns cap base.literals
  obtain ⟨b',addrRef,vb,parent,_,_,child⟩ := Layer.addressPath m d tb n v ptr base.mat.height base.mat.columns cap base.literals
  obtain rfl : b=b' := addrRef.memory addrRun
  have mb := base.mat.keepBank vb (by decide) (by decide)
  have lb := local_literals (vb.mono (by decide : Layer.addressRegs⊆locals 214)) base.literals
  obtain ⟨c,j,meter,jFee,bc,value⟩ := basisMeterIn C (p:=p) (s:=s) (by omega : 257≤T) hm pitch
    (fun i j => by have := base.data.before i j; omega) aw initW w fit b ⟨mb,lb⟩
  let os : Ops := [mov Layer.outerWidth wb,mov arena Layer.childArena]
  let e := evalBlock os c
  have lc := local_literals (bc.mono (by decide : widthWrites⊆locals 153)) lb
  have area : c 211=(cp:ℤ) := (bc 211 (by decide)).trans child
  have wbV : c 152=(C5.width C:ℤ) := value
  have zW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have rd (i : ℕ) (h : i≤T) : addressBits i≤(w.env 0).width := (Nat.size_le_size h).trans (aw.trans wide)
  have setup : safeBlock w os c := by
    simp [os,Layer.outerWidth,Layer.childArena,wb,arena,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
      memoryAddresses,operands,Op.eval,Finsupp.update_apply,area,wbV,lc.1,zW,rd cp cpT,show addressBits (C5.width C)≤_ from wideB.trans wide] <;> omega
  have ce : SameOutside ({168,206}:Finset ℕ) c e := evalBlock_frame (by
    simp [os,Layer.outerWidth,arena,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let P := seqs [Layer.layout,basisWidth,block os]
  have first : Steps w P v e _ := addrRun.seq (meter.seq ((Steps.block os setup).seq (Steps.skip _ _)))
  obtain ⟨e',pref,mat,areaE,litE,ds,_,_⟩ := heightAtPrepare base ptr cap
  obtain rfl : e=e' := pref.memory first
  have desc : SavedWidths T.size e := fun h hh => (ds h hh).trans
    (max_le (max_le (Nat.size_le_size basis) (Nat.size_le_size pitch)) (max_le
      (max_le (Nat.size_le_size facets) (Nat.size_le_size count)) (max_le (Nat.size_le_size cpT) targetW)))
  have inner := heightIn (p:=p) (s:=s) C T.size (by omega : 257<cp) (fun i j => (base.data.before i j).trans_le tbCp)
  have need : (heightBudget C cp T.size).width≤X := by
    change heightWords C+max (Gram.limit cp m d).size T.size≤X
    rw [max_eq_right (Nat.size_le_size kg)]; exact numW
  obtain ⟨f,k,height,kFee,ef,lf,_,_⟩ := inner w ⟨kg.trans fit.1,need.trans wide⟩ e ⟨mat,areaE,litE,desc⟩
  have safe (i : MV.R) (fresh : i.val∉Height.writes) := ef i.val (Finset.notMem_union.mpr ⟨fresh,fun hit => by
    have low := (Finset.mem_Ico.mp hit).1; change cp ≤ i.val at low; have := i.isLt; omega⟩)
  have par : f 208=(tb:ℤ) := (safe Layer.parentTable (by decide)).trans ((ce 208 (by decide)).trans ((bc 208 (by decide)).trans parent))
  have ct : f 207=(n:ℤ) := (safe Layer.capacity (by decide)).trans ((ce 207 (by decide)).trans ((bc 207 (by decide)).trans ((vb 207 (by decide)).trans cap)))
  have outer : e 206=(C5.width C:ℤ) := by simp [e,os,Layer.outerWidth,Layer.childArena,wb,arena,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wbV,lc.1]
  have valueF : f 206=(C5.width C:ℤ) := (safe Layer.outerWidth (by decide)).trans outer
  let tail : Ops := [mov table Layer.parentTable,mov slots Layer.capacity,mov wb Layer.outerWidth,.const target 0]
  have nT : n≤T := by have lower := Nat.le_mul_of_pos_right n (by omega : 0<d+1); change tb+n*(d+1)+d+2*m≤T at cpT; omega
  have last : safeBlock w tail f := by
    simp [tail,mov,zero,table,slots,wb,target,Layer.parentTable,Layer.capacity,Layer.outerWidth,safeBlock,safeOp,
      Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,Finsupp.update_apply,par,ct,valueF,lf.1,zW,
      rd tb (by omega),rd n nT,show addressBits (C5.width C)≤_ from wideB.trans wide] <;> omega
  have final := (Steps.block tail last).seq (Steps.skip _ _)
  let u := evalBlock tail f
  have all : Steps w Layer.prepare v u _ := addrRun.seq (meter.seq ((Steps.block os setup).seq (height.seq final)))
  obtain ⟨u',ref,fr,out,fuel⟩ := Layer.prepare_path base n ptr cap
  obtain rfl : u=u' := ref.memory all
  refine ⟨u,_,all,?_,fr,out,fuel,?_⟩
  · change j≤basisMeterSteps C at jFee
    change k≤heightSteps C at kFee
    change 7+(j+(2+(k+(4+0))))≤7+(basisMeterSteps C+(2+(heightSteps C+4)))
    omega
  · simp [u,tail,target,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
