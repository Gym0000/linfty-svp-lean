import LinftySVP.Layered.Impl.ReduceBasis.TopFillScalars

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern

theorem returnWordB {K} (l : Layout K) (h : Headers) (a : Grid K)
    {s : Store} (rest : Included (l.store h a) s) (src : Reg) (dst : Port) (z : ℤ)
    (known : s src.val=some z) (low : src.val≠130) {T X : ℕ} (hT : 257≤T) (wide : bits z≤X) :
    BPath T X (block (moveTo src dst)) s (l.store (Function.update h dst (some z)) a) 2 := by
  have ok : Ready (moveTo src dst) s := by
    simp [moveTo,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,word,Put,after,known,low]
  apply ofBlock ok (by omega)
  · have hi := src.isLt; have hd := dst.reg.isLt
    simp [BlockBd,moveTo,after,access,access.bin,word,Put,known,low]
    exact ⟨by omega,by simp [FasterSVP.RAM.bits],⟨by omega,by omega,by omega⟩,wide,by simp [FasterSVP.RAM.bits]⟩
  rw [l.setPort]
  have old := Included.add (s := l.store h a) 0 (l.publicStore h a 130 (by decide))
  have sub := old.trans (rest.put 130 0)
  simpa [Included,moveTo,outBlock,after,access,access.bin,Put,word,known,low] using sub.put dst.reg.val z

theorem readFieldB {T X K} {l : Layout K} {h : Headers} {a : Grid K} {e k}
    (E : Env T X l h) (v : AtCell l h e k) (low : Low e) (den : Bool) (dst : Port)
    (q : ℚ) (hq : a k=some q) (wq : Rational.Width q X) :
    let z := if den then (q.den:ℤ) else q.num
    BPath T X (readField e den dst) (l.store h a) (l.store (Function.update h dst (some z)) a) 10 := by
  intro z
  have sub := public_pair (l.publicStore h a) 10 q (by decide) (by decide)
  change BPath T X (.seq _ _) _ _ (8+2)
  apply (fetchB E v hq wq low).seq
  refine returnWordB l h a sub _ dst z ?_ ?_ E.hT ?_
  · cases den <;> simp [z,putPair,Put]
  · cases den <;> decide
  · cases den
    · exact wq.num
    · exact wq.den

theorem multiplyB {T X K} {l : Layout K} {h : Headers} {a : Grid K} {e k}
    (E : Env T X l h) (v : AtCell l h e k) (small : Low e) (den : Bool) (acc : Port) (x : ℤ) (q : ℚ)
    (hx : h acc=some x) (hq : a k=some q) (wx : bits x≤X) (wq : Rational.Width q X) :
    let y := if den then (q.den : ℤ) else q.num
    BPath T X (LLL.multiplyField e den acc) (l.store h a) (l.store (Function.update h acc (some (x*y))) a) 9 := by
  intro y
  let s := l.store h a
  let tmp := putPair s 10 q
  let op : Ops := [.mul acc.reg acc.reg (if den then 11 else 10)]
  have hi := acc.high
  have low : acc.reg.val≠10 ∧ acc.reg.val≠11 := by omega
  have ok : Ready op tmp := by
    cases den <;> simp [op,tmp,s,Ready,access,access.bin,Access.ready,Named.Op.lower,bank,putPair,Put,word,low,hx]
  have path : BPath T X (block op) tmp (l.store (Function.update h acc (some (x*y))) a) 1 := by
    apply ofBlock ok (by have := E.hT; omega)
    · have ht := E.hT; have ha := acc.reg.isLt
      cases den <;> simp [op,tmp,s,BlockBd,after,access,access.bin,putPair,Put,word,low,hx]
      · exact ⟨by omega,wx,wq.num⟩
      · exact ⟨by omega,wx,wq.den⟩
    rw [l.setPort]
    have incl := public_pair (l.publicStore h a) 10 q (by decide) (by decide)
    cases den <;> simpa [Included,op,tmp,putPair,s,outBlock,after,access,access.bin,word,y,low,hx,Put] using
      incl.put acc.reg.val (x*y)
  exact (fetchB E v hq wq small).seq path

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
