import LinftySVP.Layered.Enumeration.Impl.WriteBits

/-! Traverse consecutive canonical word pairs. Each coordinate is read from
the original arena and emits its sign, numerator magnitude and denominator. -/

namespace LinftySVP.Layered.Enumeration.Write

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit FasterSVP.GDD26
open scoped LinftySVP.Layered.Enumeration.Write

def scanRegs : Finset ℕ := Finset.Ico 246 257

private def readSigned : Ops := [.load 250 246,.const 252 0,.sub 252 252 250]
private def makeNegative : Ops := [.const 251 0,.add 250 252 251,.const 251 2]
private def makeNonnegative : Ops := [.const 251 1]
private def signedMagnitude : Text :=
  .seq (block readSigned) (.ifPos 252 (block makeNegative) (block makeNonnegative))
private def readDenominator : Ops := [.add 246 246 254,.load 250 246]
private def nextCoordinate : Ops := [.add 246 246 254,.sub 247 247 254]
private def numerator : Text := .seq signedMagnitude (.seq emit natural)
private def coordinate : Text := .seq numerator (.seq (block readDenominator)
  (.seq natural (block nextCoordinate)))

def scan : Text := .whilePos 247 coordinate

private theorem signed_run {w : Window} {p len a : ℕ} {m : Memory} {z : ℤ}
    (place : Placement w p len) (pa : a < w.hi) (ptr : m 246 = a)
    (data : m a = z) (width : bits z ≤ (w.env 0).width) :
    ∃ u k, Steps w signedMagnitude m u k ∧ k ≤ 7 ∧
      SameOutside ({250,251,252,ctl} : Finset ℕ) m u ∧
      u 250 = z.natAbs ∧ u 251 = (tag (decide (z < 0)) : ℕ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have wa := addrWidth w pa.le
  have w0 := place.small (show 0 ≤ 256 by decide)
  have w1 := place.small (show 1 ≤ 256 by decide)
  have w2 := place.small (show 2 ≤ 256 by decide)
  have wn : bits (-z) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using width
  have safe : safeBlock w readSigned m := by unfold readSigned; ewrite_eval
  let b := evalBlock readSigned m
  have f : SameOutside ({250,251,252,ctl} : Finset ℕ) m b :=
    evalBlock_frame (by simp [readSigned,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  have bv : b 250 = z := by dsimp [b,readSigned]; ewrite_eval
  have test : b 252 = -z := by dsimp [b,readSigned]; ewrite_eval
  by_cases hz : z < 0
  · have value : (z.natAbs : ℤ) = -z := (Int.natCast_natAbs z).trans (abs_of_neg hz)
    have sb : safeBlock w makeNegative b := by unfold makeNegative; ewrite_eval
    have fs : SameOutside ({250,251,252,ctl} : Finset ℕ) b (evalBlock makeNegative b) :=
      evalBlock_frame (by simp [makeNegative,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
    refine ⟨_,_,(Steps.block _ safe).seq (Steps.ifTrue (r := 252) (by change 0 < b 252; omega)
      place.ctl_lt (test ▸ wn) (Steps.block _ sb)),by decide,f.trans fs,?_,?_⟩
    · change (evalBlock makeNegative b) 250 = (z.natAbs : ℤ)
      simp [makeNegative,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,test,value]
    · simp [makeNegative,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,tag,
        Main.Impl.Write.digit,hz]
  · have value : (z.natAbs : ℤ) = z := (Int.natCast_natAbs z).trans (abs_of_nonneg (by omega))
    have sb : safeBlock w makeNonnegative b := by unfold makeNonnegative; ewrite_eval
    have fs : SameOutside ({250,251,252,ctl} : Finset ℕ) b (evalBlock makeNonnegative b) :=
      evalBlock_frame (by simp [makeNonnegative,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
    refine ⟨_,_,(Steps.block _ safe).seq (Steps.ifFalse (r := 252) (by change ¬0 < b 252; omega)
      place.ctl_lt (test ▸ wn) (Steps.block _ sb)),by decide,(f.trans fs).update (by decide) 1,?_,?_⟩
    · change ((evalBlock makeNonnegative b).update ctl 1) 250 = (z.natAbs : ℤ)
      simp [makeNonnegative,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,
        show ctl = 256 from rfl,bv,value]
    · simp [makeNonnegative,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,
        show ctl = 256 from rfl,tag,Main.Impl.Write.digit,hz]

private theorem numerator_run {w : Window} {p len i a : ℕ} {m : Memory} {z : ℤ}
    (place : Placement w p len) (room : i+(encInt z).length ≤ len+1)
    (st : StreamAt p i m) (pa : a < w.hi) (ptr : m 246 = a)
    (data : m a = z) (width : bits z ≤ (w.env 0).width) :
    ∃ u k, Steps w numerator m u k ∧ k ≤ 18+15*(encNat z.natAbs).length ∧
      Segment encodeRegs p i (encInt z) m u ∧ StreamAt p (i+(encInt z).length) u := by
  have size : (encInt z).length = 1+(encNat z.natAbs).length := by simp [encInt,Nat.add_comm]
  obtain ⟨a,j,sign,paidA,f,mag,v⟩ := signed_run place pa ptr data width
  obtain ⟨b,k,first,paidB,g,sb⟩ := emit_run place (by omega) (st.keep f
    (by decide) (by decide) (by decide) (by decide)) (decide (z < 0)) v
  have same := segment_keep_bank place g.frame (show 250 ∈ Finset.Ico 246 257 by decide) (by decide)
  obtain ⟨u,l,last,paidC,h,su⟩ :=
    natural_run place (by omega) sb (same.trans mag) width
  have pre := (g.mono (show _ ⊆ encodeRegs by decide)).before (f.mono (by decide))
  refine ⟨u,_,sign.seq (first.seq last),?_,?_,?_⟩
  · change j+(k+l) ≤ _
    omega
  · have fit : i+[decide (z < 0)].length+(encNat z.natAbs).length ≤ len+1 := by
      change i+1+(encNat z.natAbs).length ≤ len+1
      omega
    exact pre.append place fit encodeRegs_sub h
  · rwa [size,← Nat.add_assoc]

private theorem denominator_load {w : Window} {p len i a : ℕ} {m : Memory} {d : ℕ}
    (place : Placement w p len) (st : StreamAt p i m) (pa : a+1 < w.hi) (ha : p ≤ a)
    (ptr : m 246 = a) (data : m (a+1) = d) (width : bits (d : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock readDenominator m
    Steps w (block readDenominator) m u 2 ∧ SameOutside ({246,250} : Finset ℕ) m u ∧
      StreamAt p i u ∧ u 250 = d ∧ u 246 = (a+1 : ℕ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have one := st.one
  have wa := addrWidth w (show a ≤ w.hi by omega)
  have w1 := place.small (show 1 ≤ 256 by decide)
  have wNext : bits ((a : ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast addrWidth w pa.le
  have addr : ((a : ℤ)+1).toNat = a+1 := by omega
  have noAlias : a ≠ 245 := by have := place.shadow_ge; omega
  have safe : safeBlock w readDenominator m := by unfold readDenominator; ewrite_eval
  have f : SameOutside ({246,250} : Finset ℕ) m (evalBlock readDenominator m) :=
    evalBlock_frame (by simp [readDenominator,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  refine ⟨Steps.block _ safe,f,st.keep f (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  all_goals unfold readDenominator; ewrite_eval

private theorem next_run {w : Window} {p len i a k : ℕ} {m : Memory}
    (place : Placement w p len) (st : StreamAt p i m) (pa : a+1 ≤ w.hi)
    (ptr : m 246 = a) (count : m 247 = (k+1 : ℕ))
    (width : bits ((k+1 : ℕ) : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock nextCoordinate m
    Steps w (block nextCoordinate) m u 2 ∧ SameOutside ({246,247} : Finset ℕ) m u ∧
      StreamAt p i u ∧ u 246 = (a+1 : ℕ) ∧ u 247 = k := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have one := st.one
  have wa := addrWidth w (show a ≤ w.hi by omega)
  have w1 := place.small (show 1 ≤ 256 by decide)
  have safe : safeBlock w nextCoordinate m := by unfold nextCoordinate; ewrite_eval
  have f : SameOutside ({246,247} : Finset ℕ) m (evalBlock nextCoordinate m) :=
    evalBlock_frame (by simp [nextCoordinate,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  refine ⟨Steps.block _ safe,f,st.keep f (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  all_goals unfold nextCoordinate; ewrite_eval

private theorem coordinate_run {w : Window} {p len i a k : ℕ} {m : Memory} (q : ℚ)
    (place : Placement w p len) (room : i+(encRat q).length ≤ len+1)
    (st : StreamAt p i m) (pa : a+2 ≤ w.hi) (ha : p ≤ a)
    (ptr : m 246 = a) (count : m 247 = (k+1 : ℕ))
    (num : m a = q.num) (den : m (a+1) = q.den)
    (wn : bits q.num ≤ (w.env 0).width) (wd : bits (q.den : ℤ) ≤ (w.env 0).width)
    (wc : bits ((k+1 : ℕ) : ℤ) ≤ (w.env 0).width) :
    ∃ u j, Steps w coordinate m u j ∧ j ≤ 22*(encRat q).length ∧
      Segment scanRegs p i (encRat q) m u ∧ StreamAt p (i+(encRat q).length) u ∧
      u 246 = (a+2 : ℕ) ∧ u 247 = k := by
  have eq := List.length_append (as := encInt q.num) (bs := encNat q.den)
  change (encRat q).length = _ at eq
  obtain ⟨b,j,first,paidA,f,sb⟩ :=
    numerator_run place (by omega) st (by omega) ptr num wn
  have ptrB := (segment_keep_bank place f.frame (show 246 ∈ Finset.Ico 246 257 by decide)
    (by decide)).trans ptr
  have countB := (segment_keep_bank place f.frame (show 247 ∈ Finset.Ico 246 257 by decide)
    (by decide)).trans count
  have denB := (segment_keep_arena place (by omega) f.frame (show p ≤ a+1 by omega)
    (by simp [encodeRegs,show ctl = 256 from rfl]; have := place.shadow_ge; omega)).trans den
  obtain ⟨read,fr,sc,mag,ptrC⟩ := denominator_load place sb (by omega) ha ptrB denB wd
  obtain ⟨d,l,last,paidB,g,sd⟩ := natural_run place (by omega) sc mag wd
  have ptrD := (segment_keep_bank place g.frame (show 246 ∈ Finset.Ico 246 257 by decide)
    (by decide)).trans ptrC
  have countD := (segment_keep_bank place g.frame (show 247 ∈ Finset.Ico 246 257 by decide)
    (by decide)).trans ((fr 247 (by decide)).trans countB)
  obtain ⟨advance,ff,su,retPtr,retCount⟩ := next_run place sd (by omega) ptrD countD wc
  have firstPart := (f.mono (E := scanRegs) encodeRegs_sub).after place (by rfl) (fr.mono (by decide))
  have both := firstPart.append place (by omega) (by rfl) (g.mono encodeRegs_sub)
  refine ⟨_,_,first.seq (read.seq (last.seq advance)),?_,
    both.after place (by rfl) (ff.mono (by decide)),?_,retPtr,retCount⟩
  · have size : (encInt q.num).length = 1+(encNat q.num.natAbs).length := by
      simp [encInt,Nat.add_comm]
    change j+(2+(l+2)) ≤ 22*(encRat q).length
    omega
  · rwa [eq,← Nat.add_assoc]

theorem scan_run {w : Window} {p len : ℕ} (place : Placement w p len)
    (qs : List ℚ) (i a : ℕ) (m : Memory)
    (room : i+(coordinateBits qs).length ≤ len+1) (pa : a+2*qs.length ≤ w.hi)
    (ha : p ≤ a) (st : StreamAt p i m) (ptr : m 246 = a) (count : m 247 = qs.length)
    (data : Reads m a (coordinateWords qs))
    (width : ∀ z ∈ coordinateWords qs, bits z ≤ (w.env 0).width) :
    ∃ u k, Steps w scan m u k ∧ k ≤ 25*(coordinateBits qs).length+3 ∧
      Segment scanRegs p i (coordinateBits qs) m u ∧ StreamAt p (i+(coordinateBits qs).length) u := by
  have wc := addrWidth w (show qs.length ≤ w.hi by omega)
  induction qs generalizing i a m with
  | nil =>
    have stop := Steps.whileDone (r := 247) (body := coordinate)
      (by change ¬0 < m 247; simpa using count.le) place.ctl_lt (count ▸ wc)
    exact ⟨_,_,stop,by decide,Segment.empty _ _ _ ((SameOutside.refl scanRegs m).update (a := ctl) (by decide) 1),
      by simpa using st.transfer⟩
  | cons q qs ih =>
    change Reads m a (q.num :: (q.den : ℤ) :: coordinateWords qs) at data
    change ∀ z ∈ q.num :: (q.den : ℤ) :: coordinateWords qs, _ at width
    have num : m a = q.num := by simpa using data 0 (by simp)
    change a+2*(qs.length+1) ≤ w.hi at pa
    change m 247 = ((qs.length+1 : ℕ) : ℤ) at count
    change bits ((qs.length+1 : ℕ) : ℤ) ≤ _ at wc
    have full : i+(encRat q).length+(coordinateBits qs).length ≤ len+1 := by
      simpa only [List.flatMap_cons,List.length_append,Nat.add_assoc] using room
    obtain ⟨b,j,first,paidA,f,sb,pb,cb⟩ := coordinate_run q place (by omega) st
      (by omega) ha ptr count num (data 1 (by simp)) (width _ (by simp)) (width _ (by simp)) wc
    let c := b.update ctl 1
    have frame := f.after place (by rfl) ((SameOutside.refl scanRegs b).update (a := ctl) (by decide) 1)
    have tail : Reads c (a+2) (coordinateWords qs) := by
      intro x hx
      rw [segment_keep_arena place (by omega) frame.frame (show p ≤ a+2+x by omega)]
      · have word := data (x+2) (by simp only [List.length_cons]; omega)
        change m (a+(x+2)) = (coordinateWords qs)[x] at word
        simpa [Nat.add_assoc,Nat.add_comm 2 x] using word
      · simp only [scanRegs,Finset.mem_Ico]
        have := place.shadow_ge
        omega
    have pc : c 246 = (a+2 : ℕ) := by simpa [c,show ctl = 256 from rfl,Finsupp.update_apply] using pb
    have cc : c 247 = qs.length := by simpa [c,show ctl = 256 from rfl,Finsupp.update_apply] using cb
    obtain ⟨u,l,rest,paidB,g,su⟩ := ih (i+(encRat q).length) (a+2) c (by omega)
      (by omega) (by omega) sb.transfer pc cc tail (fun z hz => width z (by simp [hz]))
      (addrWidth w (show qs.length ≤ w.hi by omega))
    have positive : 0 < m 247 := by omega
    have step := Steps.whileMore (r := 247) positive place.ctl_lt (count ▸ wc) first rest
    refine ⟨u,_,step,?_,frame.append place full (by rfl) g,?_⟩
    · have bit : 1 ≤ (encRat q).length := by simp [encRat,encInt]
      change 1+j+2+l ≤ 25*(encRat q ++ coordinateBits qs).length+3
      rw [List.length_append]
      omega
    · simpa only [List.flatMap_cons,List.length_append,Nat.add_assoc] using su

end LinftySVP.Layered.Enumeration.Write
