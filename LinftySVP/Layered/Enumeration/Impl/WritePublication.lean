import LinftySVP.Layered.Enumeration.Impl.WriteCoordinates

/-! The encoding stream redirects the eleven colliding addresses into a
shadow interval. The final straight-line code fills in those public cells,
including the compiler's control cell, and writes the length header. -/

namespace LinftySVP.Layered.Enumeration.Write

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open scoped LinftySVP.Layered.Enumeration.Write

def clearWrites (p : ℕ) : Finset ℕ := scanRegs ∪ Finset.Ico (p-12) p

private def prepareShadow : Ops := [.const 253 12,.sub 249 0 253,.const 251 0]
private def clearSlot (j : ℕ) : Ops := [.const 253 (j : ℤ),.add 253 249 253,.store 253 251]
private def clearSlots : List ℕ → Text
  | [] => .skip
  | j :: js => .seq (block (clearSlot j)) (clearSlots js)

def clearShadow : Text := .seq (block prepareShadow) (clearSlots (List.range' 1 11))

private theorem clearSlot_run {w : Window} {p len j : ℕ} {m : Memory}
    (place : Placement w p len) (hj : j ≤ 11)
    (base : m 249 = (p-12 : ℕ)) (zero : m 251 = 0) :
    let u := evalBlock (clearSlot j) m
    Steps w (block (clearSlot j)) m u 3 ∧
      SameOutside ({253,p-12+j} : Finset ℕ) m u ∧ u (p-12+j) = 0 := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have above := place.shadow_ge
  have top := place.top
  have w0 := place.small (show 0 ≤ 256 by decide)
  have wj := place.small (show j ≤ 256 by omega)
  have ws := addrWidth w (show p-12 ≤ w.hi by omega)
  have endAddr : p-12+j < w.hi := by omega
  generalize p-12 = a at *
  have wa : bits ((a : ℤ)+j) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact addrWidth w endAddr.le
  have safe : safeBlock w (clearSlot j) m := by unfold clearSlot; ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by unfold clearSlot; ewrite_eval),?_⟩
  unfold clearSlot
  ewrite_eval

private def cleared (p : ℕ) (js : List ℕ) : Finset ℕ :=
  insert 253 (js.map fun j => p-12+j).toFinset

private theorem clearSlots_run {w : Window} {p len : ℕ} (place : Placement w p len)
    (js : List ℕ) (bound : ∀ j ∈ js, j ≤ 11) (m : Memory)
    (base : m 249 = (p-12 : ℕ)) (zero : m 251 = 0) :
    ∃ u, Steps w (clearSlots js) m u (3*js.length) ∧ SameOutside (cleared p js) m u ∧
      u 249 = (p-12 : ℕ) ∧ ∀ j ∈ js, u (p-12+j) = 0 := by
  have above := place.shadow_ge
  induction js generalizing m with
  | nil => exact ⟨m,Steps.skip _ _,SameOutside.refl _ _,base,by simp⟩
  | cons j js ih =>
    obtain ⟨one,f,tagged⟩ := clearSlot_run place (bound j (by simp)) base zero
    let b := evalBlock (clearSlot j) m
    have bBase : b 249 = (p-12 : ℕ) := (f _ (by simp; omega)).trans base
    have bZero : b 251 = 0 := (f _ (by simp; omega)).trans zero
    obtain ⟨u,rest,g,endBase,filled⟩ := ih (fun j h => bound j (by simp [h])) b bBase bZero
    have widen : ({253,p-12+j} : Finset ℕ) ⊆ cleared p (j::js) := by
      simp [cleared,Finset.insert_subset_iff]
    have widenTail : cleared p js ⊆ cleared p (j::js) := by
      intro a ha
      simpa only [cleared,List.map_cons,List.toFinset_cons,Finset.mem_insert,or_assoc] using
        (show a = 253 ∨ a = p-12+j ∨ a ∈ (js.map fun t => p-12+t).toFinset from
          (Finset.mem_insert.mp ha).imp_right Or.inr)
    refine ⟨u,by simpa only [clearSlots,List.length_cons,Nat.mul_succ,Nat.add_comm 3] using one.seq rest,
      (f.mono widen).trans (g.mono widenTail),endBase,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · by_cases h : x ∈ js
      · exact filled x h
      · have outside : p-12+x ∉ cleared p js := by
          simp only [cleared,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or,not_exists,not_and]
          refine ⟨by omega,fun t ht eq => ?_⟩
          have : t = x := by omega
          exact h (this ▸ ht)
        exact (g _ outside).trans tagged
    · exact filled x ht

theorem clearShadow_run {w : Window} {p len : ℕ} {m : Memory}
    (place : Placement w p len) (ptr : m 0 = p) :
    ∃ u, Steps w clearShadow m u 36 ∧ SameOutside (clearWrites p) m u ∧
      u 249 = (p-12 : ℕ) ∧ ∀ j, 246 ≤ j → j ≤ 256 → u (p-12+(j-245)) = 0 := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have above := place.shadow_ge
  have wP := addrWidth w place.top
  have w12 := place.small (show 12 ≤ 256 by decide)
  have w0 := place.small (show 0 ≤ 256 by decide)
  have safe : safeBlock w prepareShadow m := by unfold prepareShadow; ewrite_eval
  let b := evalBlock prepareShadow m
  have frame : SameOutside scanRegs m b := evalBlock_frame
    (by simp [prepareShadow,writesIn,scanRegs,Named.Op.lower,Main.bank,Op.writeAddress,Finset.mem_Ico])
  have base : b 249 = (p-12 : ℕ) := by
    have e : (p : ℤ)-12 = (p-12 : ℕ) := by omega
    simpa [b,prepareShadow,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,ptr] using e
  have zero : b 251 = 0 := by dsimp [b,prepareShadow]; ewrite_eval
  have bound (j : ℕ) (hj : j ∈ List.range' 1 11) : j ≤ 11 := by
    simp only [List.mem_range'_1] at hj
    omega
  obtain ⟨u,run,f,endBase,tags⟩ := clearSlots_run place _ bound b base zero
  have widened : cleared p (List.range' 1 11) ⊆ clearWrites p := by
    intro a ha
    simp only [cleared,Finset.mem_insert,List.mem_toFinset,List.mem_map] at ha
    rcases ha with rfl|⟨j,hj,rfl⟩
    · exact Finset.mem_union_left _ (by decide)
    · apply Finset.mem_union_right
      have := bound j hj
      simp [Finset.mem_Ico]
      omega
  refine ⟨u, (Steps.block _ safe).seq run, (frame.mono Finset.subset_union_left).trans (f.mono widened),
    endBase, ?_⟩
  intro j h₁ h₂
  apply tags
  simp only [List.mem_range'_1]
  omega

/-- Values to place in the bank at the end. For a short buffer its unused
shadow slots still contain the initial zero. -/
def ShadowTags (p : ℕ) (bs : List Bool) (m : Memory) : Prop :=
  ∀ j, 246 ≤ j → j ≤ 256 →
    m (p-12+(j-245)) = (((bs[j-1]?.map tag).getD 0 : ℕ) : ℤ)

theorem shadowTags_of_segment {w : Window} {p : ℕ} {bs : List Bool} {m u : Memory}
    (place : Placement w p bs.length)
    (zero : ∀ j, 246 ≤ j → j ≤ 256 → m (p-12+(j-245)) = 0)
    (seg : Segment scanRegs p 1 bs m u) : ShadowTags p bs u := by
  intro j lo hi
  have shadow := place.shadow_ge
  have limit := place.end_le
  by_cases hj : j ≤ bs.length
  · have idx : j-1 < bs.length := by omega
    have e : 1+(j-1) = j := by omega
    simpa [e,stagedAddr,show ¬j ≤ 245 by omega,hi,idx] using seg.tagged (j-1) idx
  · rw [seg.frame,zero j lo hi]
    · simp [List.getElem?_eq_none (by omega : bs.length ≤ j-1)]
    · simp only [Finset.mem_union,scanRegs,Finset.mem_Ico,streamSlots,Finset.mem_image,
        not_or,not_exists,not_and]
      refine ⟨by omega,?_⟩
      intro t ht et
      unfold stagedAddr at et
      split at et <;> (try split at et) <;> omega

private def headerShadow : Ops :=
  [.sub 248 248 254,.store 249 248,.const 253 0,.add 0 249 253]
private def restoreControl : Ops :=
  [.const 252 11,.add 252 0 252,.load 252 252,.const 253 256,.store 253 252]
private def restoreSlot (r : Fin 256) : Ops :=
  [.const r (r.val-245 : ℕ),.add r 0 r,.load r r]
private def restoreSlots : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (block (restoreSlot r)) (restoreSlots rs)
private def restoreRegs : List (Fin 256) :=
  List.ofFn fun i : Fin 10 => ⟨246+i.val,by have := i.isLt; omega⟩

def publish : Text := .seq (block headerShadow)
  (.seq (block restoreControl) (.seq (restoreSlots restoreRegs) (block [.load 0 0])))

private def headerWrites (p : ℕ) : Finset ℕ := {0,248,253,p-12}
private def controlWrites : Finset ℕ := {252,253,ctl}

private theorem headerShadow_run {w : Window} {p len : ℕ} {m : Memory}
    (place : Placement w p len) (st : StreamAt p (len+1) m) :
    let u := evalBlock headerShadow m
    Steps w (block headerShadow) m u 4 ∧ SameOutside (headerWrites p) m u ∧
      u 0 = (p-12 : ℕ) ∧ u (p-12) = len := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have lim := place.end_le
  have top := place.top
  have shadow := place.shadow_ge
  have ci := st.cursor
  have sh := st.shadow
  have o := st.one
  have wc := addrWidth w (show len+1 ≤ w.hi by omega)
  have ws := addrWidth w (show p-12 ≤ w.hi by omega)
  have wl := addrWidth w (show len ≤ w.hi by omega)
  have w1 := place.small (show 1 ≤ 256 by decide)
  have w0 := place.small (show 0 ≤ 256 by decide)
  have lenEq : ((len+1 : ℕ) : ℤ)-1 = len := by omega
  have aCap : p-12 < w.hi := by omega
  unfold headerWrites
  generalize p-12 = a at *
  have neq : (249 : ℕ) ≠ a := by omega
  have safe : safeBlock w headerShadow m := by unfold headerShadow; ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by unfold headerShadow; ewrite_eval),?_,?_⟩
  all_goals unfold headerShadow; ewrite_eval

private theorem tagDefaultWidth {w : Window} {p len : ℕ} (place : Placement w p len)
    (bs : List Bool) (j : ℕ) : bits (((bs[j]?.map tag).getD 0 : ℕ) : ℤ) ≤ (w.env 0).width := by
  apply place.small
  cases bs[j]? with
  | none => decide
  | some b => cases b <;> decide

private theorem restoreControl_run {w : Window} {p len : ℕ} {m : Memory} {bs : List Bool}
    (place : Placement w p len) (base : m 0 = (p-12 : ℕ)) (sh : ShadowTags p bs m) :
    let u := evalBlock restoreControl m
    Steps w (block restoreControl) m u 5 ∧ SameOutside controlWrites m u ∧
      u ctl = (((bs[255]?.map tag).getD 0 : ℕ) : ℤ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have top := place.top
  have above := place.shadow_ge
  have cell := sh 256 (by decide) (by decide)
  change m (p-12+11) = (((bs[255]?.map tag).getD 0 : ℕ) : ℤ) at cell
  have ws := addrWidth w (show p-12 ≤ w.hi by omega)
  have aCap : p-12+11 < w.hi := by omega
  have w11 := place.small (show 11 ≤ 256 by decide)
  have w256 := place.small (show 256 ≤ 256 by decide)
  have wv := tagDefaultWidth place bs 255
  generalize p-12 = a at *
  have wa : bits ((a : ℤ)+11) ≤ (w.env 0).width := by
    exact_mod_cast addrWidth w aCap.le
  have eq : ((a : ℤ)+11).toNat = a+11 := by omega
  have neq : a ≠ 241 := by omega
  have safe : safeBlock w restoreControl m := by unfold restoreControl; ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by unfold restoreControl controlWrites; ewrite_eval),?_⟩
  change (evalBlock restoreControl m) 256 = _
  unfold restoreControl
  ewrite_eval

private theorem restoreSlot_run {w : Window} {p len : ℕ} {m : Memory} {bs : List Bool}
    (place : Placement w p len) (r : Fin 256) (hr : 246 ≤ r.val)
    (base : m 0 = (p-12 : ℕ)) (sh : ShadowTags p bs m) :
    let u := evalBlock (restoreSlot r) m
    Steps w (block (restoreSlot r)) m u 3 ∧ SameOutside {r.val} m u ∧
      u r.val = (((bs[r.val-1]?.map tag).getD 0 : ℕ) : ℤ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have top := place.top
  have above := place.shadow_ge
  have lt := r.isLt
  have cell := sh r.val hr (by omega)
  have ws := addrWidth w (show p-12 ≤ w.hi by omega)
  have aCap : p-12+(r.val-245) < w.hi := by omega
  have wi := place.small (show r.val-245 ≤ 256 by omega)
  have wv := tagDefaultWidth place bs (r.val-1)
  have nr : (0 : ℕ) ≠ r.val := by omega
  unfold restoreSlot
  generalize p-12 = a at *
  generalize r.val-245 = j at *
  have wa : bits ((a : ℤ)+j) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact addrWidth w aCap.le
  have addr : ((a : ℤ)+j).toNat = a+j := by omega
  have neq : a+j ≠ r.val := by omega
  let ops : Ops := [.const r (j : ℤ),.add r 0 r,.load r r]
  have safe : safeBlock w ops m := by dsimp [ops]; ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame
    (by simp [writesIn,Named.Op.lower,Main.bank,Op.writeAddress]),?_⟩
  ewrite_eval

private theorem restoreSlots_run {w : Window} {p len : ℕ} (place : Placement w p len)
    (rs : List (Fin 256)) (bound : ∀ r ∈ rs, 246 ≤ r.val) (m : Memory) (bs : List Bool)
    (base : m 0 = (p-12 : ℕ)) (sh : ShadowTags p bs m) :
    ∃ u, Steps w (restoreSlots rs) m u (3*rs.length) ∧
      SameOutside (rs.map Fin.val).toFinset m u ∧
      ∀ r ∈ rs, u r.val = (((bs[r.val-1]?.map tag).getD 0 : ℕ) : ℤ) := by
  have above := place.shadow_ge
  induction rs generalizing m with
  | nil => exact ⟨m,Steps.skip _ _,SameOutside.refl _ _,by simp⟩
  | cons r rs ih =>
    have hr := bound r (by simp)
    have lt := r.isLt
    obtain ⟨one,f,v⟩ := restoreSlot_run place r hr base sh
    have newBase := (f 0 (by simp; omega)).trans base
    have shadow : ShadowTags p bs (evalBlock (restoreSlot r) m) :=
      fun j jl jh => (f _ (by simp; omega)).trans (sh j jl jh)
    obtain ⟨u,rest,g,out⟩ := ih (fun r hr => bound r (by simp [hr])) _ newBase shadow
    refine ⟨u,by simpa only [restoreSlots,List.length_cons,Nat.mul_succ,Nat.add_comm 3] using one.seq rest,
      (f.mono (by simp)).trans (g.mono (by simp)),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · by_cases h : x ∈ rs
      · exact out x h
      · rw [g _ (by simpa [Fin.val_inj] using h)]
        exact v
    · exact out x ht

private theorem restoreRegs_mem (r : Fin 256) : r ∈ restoreRegs ↔ 246 ≤ r.val := by
  simp only [restoreRegs,List.mem_ofFn]
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · intro h
    refine ⟨⟨r.val-246,by have := r.isLt; omega⟩,Fin.ext ?_⟩
    change 246+(r.val-246) = r.val
    omega

private theorem restoreHead_run {w : Window} {p len : ℕ} {m : Memory}
    (place : Placement w p len) (base : m 0 = (p-12 : ℕ)) (head : m (p-12) = len) :
    let u := evalBlock [.load 0 0] m
    Steps w (block [.load 0 0]) m u 1 ∧ SameOutside ({0} : Finset ℕ) m u ∧ u 0 = len := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have above := place.shadow_ge
  have limit := place.end_le
  have top := place.top
  have wb := addrWidth w (show p-12 ≤ w.hi by omega)
  have wl := addrWidth w (show len ≤ w.hi by omega)
  have aCap : p-12 < w.hi := by omega
  generalize p-12 = a at *
  have safe : safeBlock w [.load 0 0] m := by ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [writesIn,Named.Op.lower,Main.bank,Op.writeAddress]),?_⟩
  ewrite_eval

private def finishWrites (p : ℕ) : Finset ℕ := insert 0 (insert (p-12) scanRegs)

theorem publish_run {w : Window} {p : ℕ} {bs : List Bool} {m : Memory}
    (place : Placement w p bs.length) (st : StreamAt p (bs.length+1) m)
    (sh : ShadowTags p bs m)
    (direct : ∀ j (hj : j < bs.length), 1+j ∉ scanRegs → m (1+j) = (tag bs[j] : ℕ)) :
    ∃ u, Steps w publish m u 40 ∧ SameOutside (writeCells p bs.length) m u ∧
      u 0 = bs.length ∧ ∀ i (hi : i < bs.length), u (1+i) = (tag bs[i] : ℕ) := by
  have above := place.shadow_ge
  have limit := place.end_le
  obtain ⟨head,fh,base,stored⟩ := headerShadow_run place st
  have sh₁ : ShadowTags p bs (evalBlock headerShadow m) :=
    fun j lo hi => (fh _ (by simp [headerWrites]; omega)).trans (sh j lo hi)
  obtain ⟨control,fc,outCtl⟩ := restoreControl_run place base sh₁
  have newBase := (fc 0 (by decide)).trans base
  have sh₂ : ShadowTags p bs _ :=
    fun j lo hi => (fc _ (by simp [controlWrites,show ctl = 256 from rfl]; omega)).trans (sh₁ j lo hi)
  obtain ⟨u,regs,fr,out⟩ :=
    restoreSlots_run place restoreRegs (fun r hr => (restoreRegs_mem r).mp hr) _ bs newBase sh₂
  have bankOnly : (restoreRegs.map Fin.val).toFinset ⊆ scanRegs := by
    intro a ha
    simp only [List.mem_toFinset,List.mem_map] at ha
    obtain ⟨r,hr,rfl⟩ := ha
    exact Finset.mem_Ico.mpr ⟨(restoreRegs_mem r).mp hr,r.isLt.trans (by decide)⟩
  have baseU := (fr 0 (fun h => by have := bankOnly h; simp [scanRegs] at this)).trans newBase
  have headU := (fr (p-12) (fun h => by
    have hh := Finset.mem_Ico.mp (bankOnly h)
    omega)).trans ((fc (p-12) (by simp [controlWrites,show ctl = 256 from rfl]; omega)).trans stored)
  obtain ⟨last,fl,len⟩ := restoreHead_run place baseU headU
  have finish : SameOutside (finishWrites p) m (evalBlock [.load 0 0] u) := by
    apply ((fh.mono ?_).trans (fc.mono ?_)).trans ((fr.mono ?_).trans (fl.mono ?_))
    · intro x hx
      simp [headerWrites] at hx
      simp [finishWrites,scanRegs,Finset.mem_Ico]
      omega
    · intro x hx
      simp [controlWrites,show ctl = 256 from rfl] at hx
      simp [finishWrites,scanRegs,Finset.mem_Ico]
      omega
    · intro x hx
      simp [finishWrites,bankOnly hx]
    · simp [finishWrites]
  have widen : finishWrites p ⊆ writeCells p bs.length := by
    intro x hx
    simp [finishWrites,writeCells,scanRegs,Finset.mem_Ico] at *
    omega
  refine ⟨_,head.seq (control.seq (regs.seq last)),finish.mono widen,len,?_⟩
  intro i hi
  have fromShadow (a : ℕ) (eq : a = 1+i)
      (read : (evalBlock [.load 0 0] u) a = (((bs[a-1]?.map tag).getD 0 : ℕ) : ℤ)) :
      (evalBlock [.load 0 0] u) (1+i) = (tag bs[i] : ℕ) := by
    simpa [eq,(by omega),hi] using read
  by_cases inBank : 1+i ∈ scanRegs
  · have hw := Finset.mem_Ico.mp inBank
    by_cases isCtl : 1+i = 256
    · apply fromShadow 256 isCtl.symm
      rw [fl 256 (by decide),fr _ (by
        intro h
        simp only [List.mem_toFinset,List.mem_map] at h
        obtain ⟨r,_,hr⟩ := h
        have := r.isLt
        omega)]
      exact outCtl
    · let r : Fin 256 := ⟨1+i,by omega⟩
      apply fromShadow r.val rfl
      rw [fl _ (by simp [r])]
      exact out r ((restoreRegs_mem r).mpr hw.1)
  · rw [finish _ (by simp [finishWrites,inBank]; omega)]
    exact direct i hi inBank

end LinftySVP.Layered.Enumeration.Write
