import LinftySVP.Layered.Enumeration.Impl.WriteMemory

/-! A bit is stored as soon as it is produced. The natural encoder consumes
the current magnitude by successive divisions by two. -/

namespace LinftySVP.Layered.Enumeration.Write

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit FasterSVP.GDD26

set_option maxRecDepth 4096

scoped macro "ewrite_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,Main.bank,Op.instruction,Op.writeAddress,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
    (repeat' apply And.intro) <;> first | assumption | omega | trivial | skip)

open scoped LinftySVP.Layered.Enumeration.Write

private def testLow : Ops := [.const 252 245,.sub 252 248 252]
private def testHigh : Ops := [.const 253 11,.sub 253 252 253]
private def publicAddress : Ops := [.const 253 0,.add 253 248 253]
private def shadowAddress : Ops := [.add 253 249 252]

private def selectHigh : Text := .seq (block testHigh)
  (.ifPos 253 (block publicAddress) (block shadowAddress))
private def selectAddress : Text := .seq (block testLow)
  (.ifPos 252 selectHigh (block publicAddress))
private def putTag : Ops := [.store 253 251,.add 248 248 254]

/-- Store the tag in register 251 and advance the logical output cursor. -/
def emit : Text := .seq selectAddress (block putTag)

private def selectRegs : Finset ℕ := {252,253,ctl}
def emitRegs : Finset ℕ := {248,252,253,ctl}
def encodeRegs : Finset ℕ := {248,250,251,252,253,ctl}

theorem encodeRegs_sub : encodeRegs ⊆ Finset.Ico 246 257 := by decide

theorem tag_width {w : Window} {p len : ℕ} (place : Placement w p len) (b : Bool) :
    bits (tag b : ℤ) ≤ (w.env 0).width := by
  apply place.small
  cases b <;> decide

theorem differenceWidth (w : Window) {a b : ℕ} (ha : a ≤ w.hi) (hb : b ≤ w.hi) :
    bits ((a : ℤ)-b) ≤ (w.env 0).width := by
  rcases le_total b a with h|h
  · rw [← Nat.cast_sub h]
    exact addrWidth w ((Nat.sub_le a b).trans ha)
  · rw [← neg_sub (b : ℤ) a,← Nat.cast_sub h]
    simpa [bits,FasterSVP.RAM.bits] using addrWidth w ((Nat.sub_le b a).trans hb)

private theorem publicAddress_run {w : Window} {p len i : ℕ} {m : Memory}
    (place : Placement w p len) (hi : i ≤ len) (st : StreamAt p i m) :
    let u := evalBlock publicAddress m
    Steps w (block publicAddress) m u 2 ∧ SameOutside selectRegs m u ∧ u 253 = i := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have ci := st.cursor
  have wi := addrWidth w (hi.trans ((Nat.le_succ len).trans (place.end_le.trans ((Nat.sub_le p 12).trans place.top))))
  have w0 := place.small (show 0 ≤ 256 by decide)
  have safe : safeBlock w publicAddress m := by unfold publicAddress; ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (d := selectRegs) (by simp [writesIn,publicAddress,selectRegs,
    Named.Op.lower,Main.bank,Op.writeAddress]),?_⟩
  unfold publicAddress
  ewrite_eval

private theorem shadowAddress_run {w : Window} {p len i : ℕ} {m : Memory}
    (place : Placement w p len) (lo : 245 < i) (hi : i ≤ 256)
    (st : StreamAt p i m) (test : m 252 = (i : ℤ)-245) :
    let u := evalBlock shadowAddress m
    Steps w (block shadowAddress) m u 1 ∧ SameOutside selectRegs m u ∧
      u 253 = (p-12+(i-245) : ℕ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have sh := st.shadow
  have ws := addrWidth w ((Nat.sub_le p 12).trans place.top)
  have wi := differenceWidth w (by omega : i ≤ w.hi) (by omega : 245 ≤ w.hi)
  have safe : safeBlock w shadowAddress m := by unfold shadowAddress; ewrite_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (d := selectRegs) (by simp [writesIn,shadowAddress,selectRegs,
    Named.Op.lower,Main.bank,Op.writeAddress]),?_⟩
  simp [shadowAddress,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,sh,test,
    Nat.cast_add,Nat.cast_sub lo.le]

private theorem selectHigh_run {w : Window} {p len i : ℕ} {m : Memory}
    (place : Placement w p len) (lo : 245 < i) (hi : i ≤ len) (st : StreamAt p i m)
    (test : m 252 = (i : ℤ)-245) :
    ∃ u k, Steps w selectHigh m u k ∧ k ≤ 6 ∧ SameOutside selectRegs m u ∧
      u 253 = stagedAddr p i := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have wi : i ≤ w.hi := hi.trans ((Nat.le_succ len).trans (place.end_le.trans ((Nat.sub_le p 12).trans place.top)))
  have wt := differenceWidth w wi (by omega : 245 ≤ w.hi)
  have w11 := place.small (show 11 ≤ 256 by decide)
  have safe : safeBlock w testHigh m := by unfold testHigh; ewrite_eval
  let a := evalBlock testHigh m
  have f : SameOutside selectRegs m a := evalBlock_frame (by simp [writesIn,testHigh,selectRegs,
    Named.Op.lower,Main.bank,Op.writeAddress])
  have test' : a 253 = (i : ℤ)-256 := by dsimp [a,testHigh]; ewrite_eval
  have wt' := test' ▸ differenceWidth w wi (by omega : 256 ≤ w.hi)
  have astate := st.keep f (by decide) (by decide) (by decide) (by decide)
  by_cases h : 256 < i
  · obtain ⟨run,frame,e⟩ := publicAddress_run place hi astate
    refine ⟨_,_,(Steps.block _ safe).seq (Steps.ifTrue (r := 253)
      (by change 0 < a 253; omega) place.ctl_lt wt' run),by decide,f.trans frame,?_⟩
    simpa [stagedAddr,not_le.mpr lo,not_le.mpr h] using e
  · have keptTest : a 252 = (i : ℤ)-245 := by dsimp [a,testHigh]; ewrite_eval
    obtain ⟨run,frame,e⟩ := shadowAddress_run place lo (by omega) astate keptTest
    refine ⟨_,_,(Steps.block _ safe).seq (Steps.ifFalse (r := 253)
      (by change ¬0 < a 253; omega) place.ctl_lt wt' run),by decide,
      (f.trans frame).update (by decide) 1,?_⟩
    simpa [Finsupp.update_apply,show ctl = 256 from rfl,stagedAddr,not_le.mpr lo,
      show i ≤ 256 by omega] using e

private theorem selectAddress_run {w : Window} {p len i : ℕ} {m : Memory}
    (place : Placement w p len) (hi : i ≤ len) (st : StreamAt p i m) :
    ∃ u k, Steps w selectAddress m u k ∧ k ≤ 9 ∧ SameOutside selectRegs m u ∧
      u 253 = stagedAddr p i := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have ci := st.cursor
  have wi : i ≤ w.hi := hi.trans ((Nat.le_succ len).trans (place.end_le.trans ((Nat.sub_le p 12).trans place.top)))
  have wI := addrWidth w wi
  have w245 := place.small (show 245 ≤ 256 by decide)
  have safe : safeBlock w testLow m := by unfold testLow; ewrite_eval
  let a := evalBlock testLow m
  have f : SameOutside selectRegs m a := evalBlock_frame (by simp [writesIn,testLow,selectRegs,
    Named.Op.lower,Main.bank,Op.writeAddress])
  have test : a 252 = (i : ℤ)-245 := by dsimp [a,testLow]; ewrite_eval
  have wt := test ▸ differenceWidth w wi (by omega : 245 ≤ w.hi)
  have astate := st.keep f (by decide) (by decide) (by decide) (by decide)
  by_cases h : 245 < i
  · obtain ⟨u,k,run,paid,frame,e⟩ := selectHigh_run place h hi astate test
    refine ⟨u,_,(Steps.block _ safe).seq (Steps.ifTrue (r := 252) (by change 0 < a 252; omega)
      place.ctl_lt wt run),?_,f.trans frame,e⟩
    change 2+(1+k) ≤ 9
    omega
  · obtain ⟨run,frame,e⟩ := publicAddress_run place hi astate
    refine ⟨_,_,(Steps.block _ safe).seq (Steps.ifFalse (r := 252) (by change ¬0 < a 252; omega)
      place.ctl_lt wt run),by decide,(f.trans frame).update (by decide) 1,?_⟩
    simpa [Finsupp.update_apply,show ctl = 256 from rfl,stagedAddr,show i ≤ 245 by omega] using e

theorem emit_run {w : Window} {p len i : ℕ} {m : Memory}
    (place : Placement w p len) (hi : i ≤ len) (st : StreamAt p i m)
    (b : Bool) (value : m 251 = (tag b : ℕ)) :
    ∃ u k, Steps w emit m u k ∧ k ≤ 11 ∧
      Segment emitRegs p i [b] m u ∧ StreamAt p (i+1) u := by
  obtain ⟨a,j,route,paid,frame,dst⟩ := selectAddress_run place hi st
  have ⟨ci,sh,o,t⟩ := st.keep frame (by decide) (by decide) (by decide) (by decide)
  have v := (frame 251 (by decide)).trans value
  let d := stagedAddr p i
  change a 253 = (d : ℤ) at dst
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have ld := (place.staged_lt hi).trans_le place.top
  have wd := addrWidth w ld.le
  have wI := addrWidth w (hi.trans ((Nat.le_succ len).trans (place.end_le.trans ((Nat.sub_le p 12).trans place.top))))
  have w1 := place.small (show 1 ≤ 256 by decide)
  have wv := tag_width place b
  have outBank := place.staged_not_bank (j := i)
  have ne (r : ℕ) (hr : r ∈ Finset.Ico 246 257) : r ≠ d := fun e => outBank (show d ∈ Finset.Ico 246 257 from e ▸ hr)
  have n248 := ne 248 (by decide)
  have n249 := ne 249 (by decide)
  have n254 := ne 254 (by decide)
  have n255 := ne 255 (by decide)
  have nD : d ≠ 248 := n248.symm
  have slot : streamSlots p i 1 = {d} := by
    ext x
    simp only [streamSlots,Finset.mem_image,Finset.mem_Ico,Finset.mem_singleton]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have : z = i := by omega
      simp [this,d]
    · rintro rfl
      exact ⟨i,by omega,rfl⟩
  have actual : writesIn (emitRegs ∪ {d}) putTag a := by unfold putTag emitRegs; ewrite_eval
  let u := evalBlock putTag a
  have f := (frame.mono (show selectRegs ⊆ emitRegs ∪ {d} from
    (show selectRegs ⊆ emitRegs by decide).trans Finset.subset_union_left)).trans (evalBlock_frame actual)
  refine ⟨u,_,route.seq (Steps.block _ (by (unfold putTag; ewrite_eval))),?_,⟨?_,?_⟩,?_⟩
  · change j+2 ≤ 11
    omega
  · simpa only [List.length_cons,List.length_nil,slot] using f
  · intro q hq
    have : q = 0 := by simpa using hq
    subst q
    change u d = (tag b : ℕ)
    dsimp [u,putTag]
    ewrite_eval
  · constructor <;> dsimp [u,putTag] <;> ewrite_eval

private def cont : Ops := [.const 251 2]
private def binaryDigit : Ops := [.emod 251 250 255,.add 251 251 254,.ediv 250 250 255]
private def endCode : Ops := [.const 251 1]
private def digitPair : Text := .seq (block cont) (.seq emit (.seq (block binaryDigit) emit))

/-- Consume register 250 and emit its public `encNat` representation. -/
def natural : Text := .seq (.whilePos 250 digitPair) (.seq (block endCode) emit)

private theorem literal_run {w : Window} {p len i : ℕ} {m : Memory}
    (place : Placement w p len) (iRoom : i ≤ len) (st : StreamAt p i m) (b : Bool) :
    ∃ u k, Steps w (.seq (block [.const 251 (tag b : ℕ)]) emit) m u k ∧ k ≤ 12 ∧
      Segment encodeRegs p i [b] m u ∧ StreamAt p (i+1) u ∧ u 250 = m 250 := by
  let ops : Ops := [.const 251 (tag b : ℕ)]
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have width := tag_width place b
  have safe : safeBlock w ops m := by dsimp [ops]; ewrite_eval
  let a := evalBlock ops m
  have f : SameOutside ({251} : Finset ℕ) m a := evalBlock_frame
    (by simp [ops,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  have v : a 251 = (tag b : ℕ) := by simp [a,ops,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply]
  obtain ⟨u,k,run,paid,seg,hs⟩ := emit_run place iRoom (st.keep f (by decide) (by decide) (by decide) (by decide)) b v
  have keepMag : u 250 = m 250 := by
    exact (segment_keep_bank place seg.frame (by decide) (by decide)).trans (f _ (by decide))
  exact ⟨u,_,(Steps.block _ safe).seq run,by change 1+k ≤ 12; omega,
    (seg.mono (by decide)).before (f.mono (by decide)),hs,keepMag⟩

private theorem binary_run {w : Window} {p len i v : ℕ} {m : Memory}
    (place : Placement w p len) (st : StreamAt p i m)
    (mag : m 250 = v) (width : bits (v : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock binaryDigit m
    Steps w (block binaryDigit) m u 3 ∧ SameOutside ({250,251} : Finset ℕ) m u ∧
      StreamAt p i u ∧ u 250 = (v/2 : ℕ) ∧ u 251 = (tag v.bodd : ℕ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have one := st.one
  have two := st.two
  have w1 := place.small (show 1 ≤ 256 by decide)
  have w2 := place.small (show 2 ≤ 256 by decide)
  have wmod : bits ((v : ℤ)%2) ≤ (w.env 0).width := by
    have h : bits ((v : ℤ)%2) = bits ((v%2 : ℕ) : ℤ) := by rw [Int.natCast_emod]; rfl
    rw [h]
    exact place.small (by omega)
  have tagEq : (v : ℤ)%2+1 = (tag v.bodd : ℕ) := by
    rw [← show ((v%2 : ℕ) : ℤ) = (v : ℤ)%2 by exact Int.natCast_emod v 2]
    rw [Nat.mod_two_of_bodd]
    cases v.bodd <;> rfl
  have safe : safeBlock w binaryDigit m := by unfold binaryDigit; ewrite_eval
  have frame : SameOutside ({250,251} : Finset ℕ) m (evalBlock binaryDigit m) :=
    evalBlock_frame (by simp [writesIn,binaryDigit,Named.Op.lower,Main.bank,Op.writeAddress])
  refine ⟨Steps.block _ safe,frame,st.keep frame (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  · unfold binaryDigit
    simp [evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,mag,two,Int.natCast_ediv]
  · unfold binaryDigit
    ewrite_eval

private theorem digitPair_run {w : Window} {p len i v : ℕ} {m : Memory}
    (place : Placement w p len) (room : i+2 ≤ len+1)
    (st : StreamAt p i m) (mag : m 250 = v) (width : bits (v : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w digitPair m u k ∧ k ≤ 26 ∧ Segment encodeRegs p i [true,v.bodd] m u ∧
      StreamAt p (i+2) u ∧ u 250 = (v/2 : ℕ) := by
  obtain ⟨a,j,first,paidA,f,sa,va⟩ := literal_run place (by omega : i ≤ len) st true
  obtain ⟨bit,frame,sb,vb,tagged⟩ := binary_run place sa (va.trans mag) width
  obtain ⟨u,k,last,paidB,g,su⟩ := emit_run place (by omega : i+1 ≤ len) sb v.bodd tagged
  have vg := segment_keep_bank place g.frame (show 250 ∈ Finset.Ico 246 257 by decide) (by decide)
  have pre := f.after place encodeRegs_sub (frame.mono (by decide))
  have out := pre.append place room encodeRegs_sub (g.mono (by decide))
  refine ⟨u,_,first.seq (bit.seq last),?_,out,su,vg.trans vb⟩
  change j+(3+k) ≤ 26
  omega

private abbrev digitPairs (v : ℕ) := v.bits.flatMap fun b => [true,b]

private theorem digitPairs_step (v : ℕ) (h : 0 < v) :
    digitPairs v = [true,v.bodd] ++ digitPairs (v/2) := by
  unfold digitPairs
  rw [Preprocessing.NatEncoding.bits_cons v h,Nat.mod_two_of_bodd]
  cases v.bodd <;> rfl

private theorem pairs_run {w : Window} {p len : ℕ} (place : Placement w p len) (v i : ℕ)
    (m : Memory) (room : i+(digitPairs v).length ≤ len+1) (st : StreamAt p i m)
    (mag : m 250 = v) (width : bits (v : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (.whilePos 250 digitPair) m u k ∧ k ≤ 15*(digitPairs v).length+3 ∧
      Segment encodeRegs p i (digitPairs v) m u ∧ StreamAt p (i+(digitPairs v).length) u := by
  induction v using Nat.strong_induction_on generalizing i m with
  | h v ih =>
    by_cases hz : v = 0
    · subst v
      have halt := Steps.whileDone (r := 250) (body := digitPair)
        (by change ¬0 < m 250; omega) place.ctl_lt (mag ▸ width)
      exact ⟨_,_,halt,by decide,Segment.empty _ _ _ ((SameOutside.refl encodeRegs m).update (a := ctl) (by decide) 1),
        by simpa using st.transfer⟩
    · have pos := Nat.pos_of_ne_zero hz
      have e := digitPairs_step v pos
      have size : (digitPairs v).length = 2+(digitPairs (v/2)).length := by
        rw [e,List.length_append]; rfl
      obtain ⟨a,j,first,paidA,f,sa,va⟩ := digitPair_run place (by omega) st mag width
      have f' := f.after place encodeRegs_sub ((SameOutside.refl encodeRegs a).update (a := ctl) (by decide) 1)
      let b := a.update ctl 1
      have vb : b 250 = (v/2 : ℕ) := by
        simpa [b,show ctl = 256 from rfl,Finsupp.update_apply] using va
      have decrease := Nat.div_lt_self pos (by decide : 1 < 2)
      have newWidth : bits ((v/2 : ℕ) : ℤ) ≤ (w.env 0).width := by
        change addressBits (v/2) ≤ _
        exact (cast_bits_le decrease.le).trans width
      obtain ⟨u,k,rest,paidB,g,su⟩ := ih (v/2) decrease (i+2) b (by omega) sa.transfer vb newWidth
      have path := Steps.whileMore (r := 250) (by change 0 < m 250; omega) place.ctl_lt
        (mag ▸ width) first rest
      refine ⟨u,_,path,?_,?_,?_⟩
      · change 1+j+2+k ≤ 15*(digitPairs v).length+3
        omega
      · rw [e]
        have fit : i+[true,v.bodd].length+(digitPairs (v/2)).length ≤ len+1 := by
          change i+2+(digitPairs (v/2)).length ≤ len+1
          omega
        exact f'.append place fit encodeRegs_sub g
      · rwa [size,← Nat.add_assoc]

theorem natural_run {w : Window} {p len i v : ℕ} {m : Memory}
    (place : Placement w p len) (room : i+(encNat v).length ≤ len+1)
    (st : StreamAt p i m) (mag : m 250 = v) (width : bits (v : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w natural m u k ∧ k ≤ 15*(encNat v).length ∧
      Segment encodeRegs p i (encNat v) m u ∧ StreamAt p (i+(encNat v).length) u := by
  have enc : encNat v = digitPairs v ++ [false] := rfl
  have size : (encNat v).length = (digitPairs v).length+1 := by
    rw [enc,List.length_append]; rfl
  obtain ⟨a,j,loop,paidA,f,sa⟩ := pairs_run place v i m (by omega) st mag width
  obtain ⟨u,k,tail,paidB,g,su,_⟩ := literal_run place (by omega) sa false
  refine ⟨u,_,loop.seq tail,?_,?_,?_⟩
  · change j+k ≤ 15*(encNat v).length
    omega
  · rw [enc]
    have fit : i+(digitPairs v).length+[false].length ≤ len+1 := by
      change i+(digitPairs v).length+1 ≤ len+1
      omega
    exact f.append place fit encodeRegs_sub g
  · rwa [size,← Nat.add_assoc]

end LinftySVP.Layered.Enumeration.Write
