import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortMerge
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel MV MV.Sort
open private MV.Sort.clamp_path from LinftySVP.Layered.Impl.ReduceBasis.MVSortPair
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem clampRun {win : Window} (reg start : R) (v : Memory) (i w size T X : ℕ) (h : v start.val=(i:ℤ))
    (width : v span.val=(w:ℤ)) (cap : v n.val=(size:ℤ)) (zero : v 44=0) (nr : reg.val≠n.val)
    (high : 49<reg.val) (sumFit : i+w≤T) (sizeFit : size≤T) (room : 257≤win.hi) (aw : T.size≤X)
    (wide : X≤(win.env 0).width) : ∃ b k, Steps win (seqs (clampParts reg start)) v b k := by
  let add : I := .add reg start span
  let a := (add.lower bank 0).eval v false
  have width211 : v 211=(w:ℤ) := width
  have safe : safeOp win v (add.lower bank 0) := by
    simp [add,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h,width211,reg.isLt.trans room,start.isLt.trans room,
      show addressBits i≤_ from word aw wide _ (by omega),show addressBits w≤_ from word aw wide _ (by omega),span] <;> omega
  have step := Steps.atom add (by simp [add,Named.Op.lower]) safe
  have va : SameOutside {reg.val} v a := by
    simpa [a,add,Named.Op.lower,bank,Op.eval] using (SameOutside.refl ({reg.val}:Finset ℕ) v).update (Finset.mem_singleton_self _) (v start.val+v span.val)
  have sum : a reg.val=((i+w:ℕ):ℤ) := by simp [a,add,Named.Op.lower,bank,Op.eval,h,width]
  have lim := (va n.val (by simp [Ne.symm nr])).trans cap
  obtain ⟨b,j,choose⟩ := ifLTCases n reg size (i+w) T X (op (mov reg n)) .skip lim sum sizeFit sumFit aw room wide (by
    intro _ b ab
    have bn := (ab n.val (by decide)).trans lim
    change b 206=_ at bn
    have bz : b 44=0 := (ab 44 (by decide)).trans ((va _ (by simp; omega)).trans zero)
    have ok : safeOp win b ((mov reg n).lower bank 0) := by
      simp [mov,MV.zero,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,bn,bz,reg.isLt.trans room,
        show addressBits size≤_ from word aw wide _ sizeFit,show bits (0:ℤ)≤_ from word aw wide 0 (Nat.zero_le _),n] <;> omega
    exact ⟨_,_,Steps.atom _ (by simp [mov,Named.Op.lower]) ok⟩) (by intro _ c _; exact ⟨_,_,Steps.skip _ _⟩)
  exact ⟨_,_,step.seq (choose.seq (Steps.skip _ _))⟩

theorem pairRun {win : Window} {p q n' T X W} (limits : Room p q n' T X W) (L R' : List Key) (w pos : ℕ) (v : Memory) (h : PairAt v p q n' w pos)
    (leftBuf : Buffer v (atRecord p pos) L) (rightBuf : Buffer v (atRecord p (pos+L.length)) R')
    (split : min (pos+w) n'=pos+L.length) (stop : min (pos+L.length+w) n'=pos+L.length+R'.length) (wn : w ≤ n')
    (keysL : KeysOK W X L) (keysR : KeysOK W X R') (top : T≤win.hi) (wide : X≤(win.env 0).width) :
    ∃ u k, Steps win pair v u k := by
  let lay := limits.layout
  let endAt := pos+L.length+R'.length
  have hi := lay.sourceHigh
  have roomEnd := limits.source
  have address := limits.address
  obtain ⟨nT,bankRoom⟩ : n'≤T ∧ 257≤win.hi := by omega
  have midN : pos+L.length≤n' := by have := Nat.min_le_right (pos+w) n'; omega
  let mid := pos+L.length
  obtain ⟨a,leftInit,va,middleVal⟩ := MV.Sort.clamp_path middle first v pos w n' h.first h.span h.n h.lit.1 (by decide) (by decide)
  have middleA : a middle.val=(mid : ℤ) := by simpa only [mid,split] using middleVal
  obtain ⟨b,rightInit,ab,lastVal⟩ := MV.Sort.clamp_path Sort.finish middle a mid w n' middleA ((va _ (by decide)).trans h.span)
    ((va _ (by decide)).trans h.n) ((va 44 (by decide)).trans h.lit.1) (by decide) (by decide)
  obtain ⟨aa,_,leftSt⟩ := clampRun middle first v pos w n' T X h.first h.span h.n h.lit.1 (by decide) (by decide) (by omega) nT bankRoom address wide
  have ee : aa=a := leftInit.memory leftSt
  subst aa
  obtain ⟨bb,_,rightSt⟩ := clampRun Sort.finish middle a mid w n' T X middleA ((va _ (by decide)).trans h.span)
    ((va _ (by decide)).trans h.n) ((va 44 (by decide)).trans h.lit.1) (by decide) (by decide) (by dsimp [mid]; omega) nT bankRoom address wide
  have ee : bb=b := rightInit.memory rightSt
  subst bb
  let os : Ops := [mov left first,mov right middle,mov cursor first,.sub countLeft Sort.finish first]
  let c := evalBlock os b
  have bc := evalBlock_frame (ops := os) (m := b) (d := ({215,218,219,220} : Finset ℕ)) (by
    simp [os,left,right,cursor,countLeft,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let A : Finset ℕ := {47,213,214,ctl}
  have vb : SameOutside A v b := (va.mono (by decide)).trans (ab.mono (by decide))
  let B := A ∪ ({215,218,219,220} : Finset ℕ)
  have vc : SameOutside B v c := (vb.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
  have f : b 212=(pos : ℤ) := (vb _ (by decide)).trans h.first
  have m : b 213=(mid : ℤ) := (ab _ (by decide)).trans middleA
  have e : b 214=(endAt : ℤ) := by
    change b 214=↑(min (mid+w) n') at lastVal; simpa only [mid,endAt,stop] using lastVal
  have zz := (vb 44 (by decide)).trans h.lit.1
  have values : c left.val=(pos : ℤ) ∧ c right.val=(mid : ℤ) ∧ c cursor.val=(pos : ℤ) ∧ c countLeft.val=((L.length+R'.length : ℕ) : ℤ) := by
    simp [c,os,mov,MV.zero,left,right,cursor,countLeft,first,middle,Sort.finish,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,zz,f,m,e,endAt]; ring
  have state : Sort.MergeAt c p q pos mid (pos+L.length) (mid+R'.length) pos (L.length+R'.length) :=
    ⟨(vc _ (by decide)).trans h.src,(vc _ (by decide)).trans h.dst,values.1,values.2.1,(bc _ (by decide)).trans m,
      (bc _ (by decide)).trans e,values.2.2.1,values.2.2.2,local_literals (vc.mono (by decide : B⊆locals 221)) h.lit⟩
  have keepBuf {i xs} (q : Buffer v (atRecord p i) xs) : Buffer c (atRecord p i) xs := q.keep vc (by
    intro a hit w; have lo := (Finset.mem_Ico.mp hit).1
    have u := (show B⊆Finset.Ico 10 257 by decide) w; simp at u; dsimp [atRecord] at lo; have := lay.sourceHigh; omega)
  have cap : endAt≤n' := by dsimp [endAt]; rw [← stop]; exact Nat.min_le_right _ _
  have initial : safeBlock win os b := by
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
      left,right,cursor,countLeft,first,middle,Sort.finish,mov,MV.zero,zz,f,m,e,
      show bits (0:ℤ)≤_ from word address wide 0 (Nat.zero_le _),show addressBits pos≤_ from word address wide _ (by omega),
      show addressBits mid≤_ from word address wide mid (midN.trans nT),
      show addressBits endAt≤_ from word address wide _ (by omega)] <;> omega
  obtain ⟨u0,km,merged⟩ := mergeRun limits L R' pos mid pos c (keepBuf leftBuf) (keepBuf rightBuf)
    (by omega) cap (by dsimp [endAt] at cap; omega) state keysL keysR top wide
  obtain ⟨u,merge,cu,out⟩ := merge_path lay L R' pos mid pos c (keepBuf leftBuf) (keepBuf rightBuf)
    (by omega) cap (by dsimp [endAt] at cap; omega) state
  let tail : Ops := [mov first Sort.finish,.sub merging n first]
  have eu : u0=u := merge.memory merged
  subst u0
  have reg (x : MV.R) (free : x.val∉mergeRegs) := cu x.val (by have := x.isLt; have := lay.destHigh; simp [atRecord,free]; omega)
  have nn : u 206=(n' : ℤ) := (reg n (by decide)).trans ((vc _ (by decide)).trans h.n)
  have en : u 214=(endAt : ℤ) := (reg Sort.finish (by decide)).trans ((bc _ (by decide)).trans e)
  have oz : u 44=0 := (reg 44 (by decide)).trans state.literals.1
  have finalBlock : safeBlock win tail u := by
    simp [tail,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
      first,Sort.finish,merging,n,mov,MV.zero,oz,nn,en,show bits (0:ℤ)≤_ from word address wide 0 (Nat.zero_le _),show addressBits endAt≤_ from word address wide _ (by omega),
      show addressBits n'≤_ from word address wide _ nT] <;> omega
  let tailParts : List Text := [block os,.whilePos countLeft mergeOne,block tail]
  have stages := (Steps.block os initial).seq (merged.seq ((Steps.block tail finalBlock).seq (Steps.skip _ _)))
  exact ⟨_,_,appendSteps (xs := clampParts middle first++clampParts Sort.finish middle) (ys := tailParts)
    (appendSteps (xs := clampParts middle first) (ys := clampParts Sort.finish middle) leftSt rightSt) stages⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
