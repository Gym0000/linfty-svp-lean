import LinftySVP.Layered.Impl.ReduceBasis.Lovasz

/-! LLL's first strict failing adjacent pair, from a physical cache of
(j, old GS square, new GS square, cross dot product). No following slot
is read after a hit. In particular an equality never triggers a swap. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.BadPair
open Algorithm Structured Kit C5 Preprocessing FasterSVP.GDD26

structure Row (d : ℕ) where
  first : Fin d
  second : Fin d
  previous : ℚ
  current : ℚ
  cross : ℚ

private def Row.pick {d} (r : Row d) : Option (Fin d × Fin d) :=
  if r.current+r.cross^2/r.previous < (3/4)*r.previous then some (r.first,r.second) else none

def rows {m d} (B : Mat m d) := (List.finRange d).filterMap (fun j =>
  if h : 0<j.val then
    let i : Fin d := ⟨j.val-1,by omega⟩
    some (⟨i,j,gsSq B i,gsSq B j,col B j ⬝ᵥ rationalGS B i⟩ : Row d)
  else none)

theorem rows_length {m d} (A : Mat m d) : (rows A).length=d-1 := by
  cases d with
  | zero => rfl
  | succ d =>
    simp [rows,List.finRange_succ,List.filterMap_map]

private theorem choice_eq {m d} (B : Mat m d) : C5.badPair B = (rows B).findSome? Row.pick := by
  unfold C5.badPair rows
  generalize List.finRange d = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.forIn_cons,List.filterMap_cons]
    by_cases hj : 0 < j.val
    · let i : Fin d := ⟨j.val-1,by omega⟩
      by_cases fail : gsSq B j + (col B j ⬝ᵥ rationalGS B i)^2/gsSq B i < (3/4)*gsSq B i
      · dsimp only [i] at fail
        simp only [hj,dite_true,ite_true,gt_iff_lt,fail,List.findSome?_cons,Row.pick]
        rfl
      · dsimp only [i] at fail
        simp only [hj,dite_true,ite_true,gt_iff_lt,fail,ite_false,List.findSome?_cons,Row.pick]
        exact ih
    · simp only [hj,dite_false,ite_false]
      exact ih

structure CacheRow {d} (p : ℕ) (r : Row d) (m : Memory) : Prop where
  tag : m p=r.second.val
  previous : Rational.Pair m (p+1) r.previous
  current : Rational.Pair m (p+3) r.current
  cross : Rational.Pair m (p+5) r.cross

def Cached {d} : ℕ → List (Row d) → Memory → Prop
  | _, [], _ => True
  | p, r::rs, m => CacheRow p r m ∧ Cached (p+7) rs m

def Row.width {d} (r : Row d) (B : ℕ) := Rational.Width r.previous B ∧ Rational.Width r.current B ∧ Rational.Width r.cross B

private def setup : Ops := [.const 112 0,.const 115 1,.const 119 7,.add 117 110 112,.add 114 111 112]
private inductive Field | old | new | cross
private def Field.ptr : Field → Fin 256 | .old => 117 | .new | .cross => 118
private def Field.num : Field → Fin 256 | .old => 120 | .new => 122 | .cross => 124
private def Field.den : Field → Fin 256 | .old => 121 | .new => 123 | .cross => 125
private def Field.ops (f : Field) : Ops := [.add 118 f.ptr 115,.load f.num 118,.add 118 118 115,.load f.den 118]
private def Field.writes (f : Field) : Finset ℕ := {118,f.num.val,f.den.val}
private def readCode : Text := .seq (block Field.old.ops) (.seq (block Field.new.ops) (block Field.cross.ops))
private def hit : Ops := [.load 112 117,.const 114 0]
private def miss : Ops := [.add 117 117 119,.sub 114 114 115]
private def select : Text := .ifPos 133 (block hit) (block miss)
private def body : Text := .seq readCode (.seq Lovasz.code select)
def code : Text := .seq (block setup) (.whilePos 114 body)
def writes : Finset ℕ := insert ctl (Finset.Icc 112 136)

private structure Regs (m : Memory) (p n : ℕ) : Prop where
  pointer : m 117=p
  remaining : m 114=n
  one : m 115=1
  seven : m 119=7
  tag : m 112=0

private theorem startPath {w : Window} {m : Memory} {p n : ℕ}
    (ptr : m 110=p) (len : m 111=n) (above : 257<p) (room : p+7*n≤w.hi) :
    let t := evalBlock setup m
    Steps w (block setup) m t 5 ∧ SameOutside writes m t ∧ Regs t p n := by
  have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have nw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have zero : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have one : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have seven : bits (7:ℤ) ≤ (w.env 0).width := addressWidth (show 7≤w.hi by omega)
  have safe : safeBlock w setup m := by
    simp [setup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,ptr,len]; omega
  have touched : writesIn writes setup m := by simp [setup,writesIn,Op.writeAddress,Named.Op.lower,bank,writes]
  exact ⟨Steps.block _ safe,evalBlock_frame touched,by constructor <;>
    simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,len]⟩

private theorem cacheKeep {d} {m t : Memory} (keep : SameOutside writes m t)
    (rs : List (Row d)) (p : ℕ) (above : 257<p) (old : Cached p rs m) : Cached p rs t := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨⟨tag,⟨a,b⟩,⟨c,e⟩,⟨f,g⟩⟩,tail⟩ := old
    have same (i : ℕ) (hi : p ≤ i) := keep i (by simp [writes,show ctl=256 from rfl]; omega)
    exact ⟨⟨(same _ (by omega)).trans tag,⟨(same _ (by omega)).trans a,(same _ (by omega)).trans b⟩,
      ⟨(same _ (by omega)).trans c,(same _ (by omega)).trans e⟩,
      ⟨(same _ (by omega)).trans f,(same _ (by omega)).trans g⟩⟩,ih _ (by omega) tail⟩

private def readWrites : Finset ℕ := insert 118 (Finset.Icc 120 125)

private theorem fieldPath {w : Window} {m : Memory} (f : Field) (p : ℕ) (x : ℚ)
    (ptr : m f.ptr.val = p) (one : m 115=1) (stored : Rational.Pair m (p+1) x)
    (wx : Rational.Width x (w.env 0).width) (above : 257<p) (space : p+2<w.hi) :
    let t := evalBlock f.ops m
    Steps w (block f.ops) m t 4 ∧ SameOutside f.writes m t ∧
      t 118=(p+2 : ℕ) ∧ Rational.Pair t f.num.val x := by
  have pW : addressBits p≤(w.env 0).width := addressWidth (by omega)
  have ow : bits (1:ℤ)≤(w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have p1 : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using (addressWidth (w := w) (x := p+1) (by omega))
  have p2 : bits ((p : ℤ)+2) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_ofNat] using addressWidth space.le
  have a1 : ((p : ℤ)+1).toNat=p+1 := by omega
  have a2 : ((p : ℤ)+2).toNat=p+2 := by omega
  obtain ⟨num,den⟩ := stored
  change m (p+2)=(x.den : ℤ) at den
  have wn := wx.num
  have wd : addressBits x.den≤(w.env 0).width := wx.den
  have safe : safeBlock w f.ops m := by
    cases f <;> simp [Field.ptr] at ptr <;>
      simp (disch := omega) [Field.ops,Field.ptr,Field.num,Field.den,safeBlock,safeOp,Named.Op.lower,bank,
        Op.instruction,Op.eval,operands,memoryAddresses,Finsupp.update_apply,ite_eq_right,ptr,one,Int.add_assoc,
        a1,a2,num,den] <;> omega
  have touched : writesIn f.writes f.ops m := by
    cases f <;> simp [Field.writes,Field.ops,Field.num,Field.den,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,⟨?_,?_⟩⟩
  all_goals cases f <;> simp [Field.ptr] at ptr <;>
    simp (disch := omega) [Field.ops,Field.ptr,Field.num,Field.den,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ite_eq_right,ptr,one,Int.add_assoc,a1,a2,num,den]

private theorem pairKeep {D : Finset ℕ} {m t : Memory} {p : ℕ} {x : ℚ}
    (h : Rational.Pair m p x) (same : SameOutside D m t) (a : p ∉ D) (b : p+1 ∉ D) :
    Rational.Pair t p x := ⟨(same p a).trans h.num,(same _ b).trans h.den⟩

private theorem readPath {w : Window} {d p n B : ℕ} (r : Row d) {m : Memory}
    (regs : Regs m p n) (src : CacheRow p r m) (width : r.width B) (above : 257<p) (space : p+7≤w.hi)
    (wide : B≤(w.env 0).width) :
    ∃ t, Steps w readCode m t 12 ∧ SameOutside readWrites m t ∧
      Rational.Pair t 120 r.previous ∧ Rational.Pair t 122 r.current ∧ Rational.Pair t 124 r.cross := by
  have big {x : ℚ} (h : Rational.Width x B) : Rational.Width x (w.env 0).width := ⟨h.num.trans wide,h.den.trans wide⟩
  obtain ⟨a,f,ap,old⟩ := fieldPath (w := w) .old p _ regs.pointer regs.one src.previous (big width.1) above (by omega)
  have next := pairKeep src.current f (by simp [Field.writes,Field.num,Field.den]; omega)
    (by simp [Field.writes,Field.num,Field.den]; omega)
  obtain ⟨b,g,bp,cur⟩ := fieldPath (w := w) .new (p+2) _ ap ((f 115 (by decide)).trans regs.one)
    next (big width.2.1) (by omega) (by omega)
  have fg := f.union_trans g
  have last := pairKeep src.cross fg (by simp [Field.writes,Field.num,Field.den]; omega)
    (by simp [Field.writes,Field.num,Field.den]; omega)
  obtain ⟨c,k,_,cross⟩ := fieldPath (w := w) .cross (p+4) _ bp ((fg 115 (by decide)).trans regs.one)
    last (big width.2.2) (by omega) (by omega)
  exact ⟨_,a.seq (b.seq c),(fg.union_trans k).mono (by decide),
    pairKeep old (g.union_trans k) (by decide) (by decide),pairKeep cur k (by decide) (by decide),cross⟩

private def result {d} (o : Option (Fin d × Fin d)) : ℤ := ((o.map fun a => a.2.val).getD 0 : ℕ)

/-- The remainder of the list is arbitrary when a matching row is found. -/
private theorem scan {w : Window} {d B : ℕ} (rs : List (Row d)) (p : ℕ) (m : Memory) (h : Regs m p rs.length)
    (above : 257<p) (cap : p+7*rs.length≤w.hi) (dim : d≤w.hi) (stored : Cached p rs m)
    (valid : ∀ r ∈ rs, r.width B ∧ 0≤r.previous ∧ 0≤r.current) (wide : 5*B+5≤(w.env 0).width) :
    ∃ t k, Steps w (.whilePos 114 body) m t k ∧ k ≤ 37*rs.length+3 ∧ SameOutside writes m t ∧
      t 112=result (rs.findSome? Row.pick) := by
  have bankRoom : ctl<w.hi := by change 256 < _; omega
  have cw : bits (m 114)≤(w.env 0).width := h.remaining ▸ addressWidth (show rs.length≤w.hi by omega)
  have ctrl : ctl∈writes := Finset.mem_insert_self ..
  induction rs generalizing p m with
  | nil =>
    have off : ¬0 < m 114 := by rw [h.remaining]; simp
    exact ⟨_,_,Steps.whileDone off bankRoom cw,by simp,(SameOutside.refl _ m).update ctrl 1,
      by simpa [result,Finsupp.update_apply,show ctl=256 from rfl] using h.tag⟩
  | cons r rs ih =>
    have pos : 0 < m 114 := by rw [h.remaining]; simp
    have space : p+7≤w.hi := by simp only [List.length_cons,Nat.mul_succ] at cap; omega
    obtain ⟨width,prev,curr⟩ := valid r (by simp)
    obtain ⟨readState,read,rf,x,y,z⟩ := readPath r h stored.1 width above space (by omega)
    obtain ⟨sw,uw,tw⟩ := width
    obtain ⟨cmp,cf,test,testW⟩ := Lovasz.run _ _ _ B x y z sw uw tw bankRoom wide
    let v := evalBlock Lovasz.ops readState
    have before := rf.union_trans cf
    have frame := before.mono (show readWrites ∪ Lovasz.writes ⊆ writes by
      intro i hi; simp [readWrites,Lovasz.writes,writes] at *; omega)
    have kept (i : ℕ) (hi : i<118 ∨ i=119) : v i=m i :=
      before i (by simp [readWrites,Lovasz.writes]; omega)
    have pv : v 117=p := (kept 117 (by decide)).trans h.pointer
    have cn : v 114=(rs.length+1 : ℕ) := (kept 114 (by decide)).trans h.remaining
    have one : v 115=1 := (kept 115 (by decide)).trans h.one
    have rr : v 119=7 := (kept 119 (by decide)).trans h.seven
    have valAt : v p=r.second.val := (frame p (by simp [writes,show ctl=256 from rfl]; omega)).trans stored.1.tag
    have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
    have iw : addressBits r.second.val ≤ (w.env 0).width := addressWidth (r.second.isLt.le.trans dim)
    have nw : bits ((rs.length : ℤ)+1) ≤ (w.env 0).width := by
      simpa only [Nat.cast_add,Nat.cast_one] using (addressWidth (w := w) (x := rs.length+1) (by simp at cap; omega))
    have ow : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1≤w.hi by omega)
    have sev : bits (7:ℤ) ≤ (w.env 0).width := addressWidth (show 7≤w.hi by omega)
    have zw : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
    let condition := r.current+r.cross^2/r.previous < (3/4)*r.previous
    have iff : 0 < v 133 ↔ condition := test ▸ Lovasz.positive_iff _ _ _ prev curr
    by_cases fail : condition
    · have safe : safeBlock w hit v := by
        simp [hit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,pv,valAt]; omega
      have wr : writesIn writes hit v := by simp [hit,writesIn,Op.writeAddress,Named.Op.lower,bank,writes]
      have yes := Steps.ifTrue (r := (133 : Fin 256)) (b := block miss) (iff.mpr fail) bankRoom (testW.trans wide) (Steps.block _ safe)
      let back := (evalBlock hit v).update ctl 1
      have off : back 114=0 := by simp [back,hit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl]
      have stop := Steps.whileDone (r := (114 : Fin 256)) (body := body) (by rw [off]; decide : ¬0 < back 114)
        bankRoom (off ▸ zw)
      have path := Steps.whileMore (r := (114 : Fin 256)) pos bankRoom cw (read.seq (cmp.seq yes)) stop
      refine ⟨_,_,path,by simp only [List.length_cons,Nat.mul_succ]; change 38 ≤ _; omega,
        ((frame.trans (evalBlock_frame wr)).update ctrl 1).update ctrl 1,?_⟩
      change ((evalBlock hit v).update ctl 1 |>.update ctl 1) 112 = _
      simp [hit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
        pv,valAt,Row.pick,result,show r.current+r.cross^2/r.previous < (3/4)*r.previous from fail]
    · have safe : safeBlock w miss v := by
        simp [miss,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
          memoryAddresses,Finsupp.update_apply,pv,cn,one,rr]; omega
      have wr : writesIn writes miss v := by simp [miss,writesIn,Op.writeAddress,Named.Op.lower,bank,writes]
      have no := Steps.ifFalse (r := (133 : Fin 256)) (a := block hit) (fun h => fail (iff.mp h)) bankRoom
        (testW.trans wide) (Steps.block _ safe)
      let back := ((evalBlock miss v).update ctl 1).update ctl 1
      have beforeNext := (((frame.trans (evalBlock_frame wr)).update ctrl 1).update ctrl 1)
      have header : Regs back (p+7) rs.length := by
        have oldTag := (kept 112 (by decide)).trans h.tag
        constructor <;> simp [back,miss,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,pv,cn,one,rr,oldTag]
      have tail := cacheKeep beforeNext rs (p+7) (by omega) stored.2
      have cap' : p+7+7*rs.length≤w.hi := by simp only [List.length_cons,Nat.mul_succ] at cap; omega
      obtain ⟨t,k,rest,cost,kp,returned⟩ := ih (p+7) back header (by omega) cap' tail
        (fun a ha => valid a (by simp [ha])) (header.remaining ▸ addressWidth (show rs.length ≤ w.hi by omega))
      have path := Steps.whileMore (r := (114 : Fin 256)) pos bankRoom cw (read.seq (cmp.seq no)) rest
      refine ⟨t,_,path,?_,beforeNext.trans kp,?_⟩
      · change 1+(12+(17+(1+2+2)))+2+k ≤ 37*(rs.length+1)+3; omega
      · simpa [List.findSome?_cons,Row.pick,show ¬ r.current+r.cross^2/r.previous < (3/4)*r.previous from fail] using returned

/-- The returned tag is zero for no failure and otherwise the right index of
the exact adjacent pair selected by C5.badPair (its left index is one less). -/
theorem run {w : Window} {m : Memory} {n d B p : ℕ} (A : Mat n d)
    (base : m 110=p) (len : m 111=(rows A).length) (above : 257<p)
    (room : p+7*(rows A).length≤w.hi) (dim : d≤w.hi) (stored : Cached p (rows A) m)
    (width : ∀ r ∈ rows A, r.width B) (wide : 5*B+5≤(w.env 0).width) :
    ∃ t k, Steps w code m t k ∧ k ≤ 37*(rows A).length+8 ∧ SameOutside writes m t ∧
      t 112=(((C5.badPair A).map fun pair => pair.2.val).getD 0 : ℕ) := by
  obtain ⟨setupRun,f,ready⟩ := startPath base len above room
  have nn (i : Fin d) : 0 ≤ gsSq A i := by
    unfold gsSq normSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have valid (r) (hr : r ∈ rows A) : r.width B ∧ 0≤r.previous ∧ 0≤r.current := by
    refine ⟨width r hr,?_⟩
    obtain ⟨j,_,matchRow⟩ := List.mem_filterMap.mp hr
    dsimp only at matchRow
    split at matchRow
    · cases matchRow
      exact ⟨nn _,nn _⟩
    · contradiction
  obtain ⟨t,k,path,charge,keep,found⟩ := scan (rows A) p _ ready above room dim
    (cacheKeep f _ _ above stored) valid wide
  exact ⟨t,_,setupRun.seq path,by omega,f.trans keep,by simpa only [choice_eq,result] using found⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.BadPair
