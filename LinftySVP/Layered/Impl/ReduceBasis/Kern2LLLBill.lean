import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support

/-! The LLL ledger update `LLL.billCode` (fee `64(w+2)^8` added to word 56,
peak word 57 raised to `w`) as a bounded path: every intermediate word lies
between `0` and the new ledger value. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

theorem nat_bits_le {X : ℕ} {z M : ℤ} (h0 : 0 ≤ z) (le : z ≤ M) (wM : bits M ≤ X) : bits z ≤ X := by
  change z.natAbs.size ≤ X
  change M.natAbs.size ≤ X at wM
  exact (Nat.size_le_size (by omega)).trans wM

/-- A register move (`moveTo`), bounded (as `Top.FillArray.returnWordB`). -/
theorem moveB {K} (l : Layout K) (h : Headers) (a : Grid K)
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

/-- A two-way comparison whose branches may change headers. -/
theorem compareT {T X : ℕ} {K} (l : Layout K) (h : Headers) (a : Grid K) (i j : Port) (x y : ℤ)
    (hx : h i=some x) (hy : h j=some y) {t f : Text} {u : Store} (hole : u ctl=none) (hT : 257 ≤ T)
    (wx : bits x ≤ X) (wy : bits y ≤ X) (wz : bits (y-x) ≤ X)
    (yes : x<y → TPath T X t (l.store h a) u) (no : ¬x<y → TPath T X f (l.store h a) u) :
    TPath T X (testLess i j t f) (l.store h a) u := by
  let ops : Ops := [.sub 130 j.reg i.reg]
  have ok : Ready ops (l.store h a) := by
    simp [ops,Ready,access,access.bin,Access.ready,Named.Op.lower,bank,word,hx,hy]
  have out : outBlock ops (l.store h a)=Put (l.store h a) 130 (y-x) := by
    simp [ops,outBlock,after,access,access.bin,word,hx,hy]
  have start : BPath T X (block ops) (l.store h a) (Put (l.store h a) 130 (y-x)) 1 := by
    refine ofBlock ok (by omega) ?_ (by rw [out]; exact fun _ _ h => h)
    simp [ops,BlockBd,access,access.bin,word,hx,hy]
    exact ⟨⟨by omega,by omega,by omega⟩,wy,wx⟩
  have inc := Included.add (y-x) (l.publicStore h a 130 (by decide))
  have branch : TPath T X (.ifPos 130 t f) (Put (l.store h a) 130 (y-x)) u :=
    TPath.cond 130 (y-x) (by simp [Put]) hole hT wz (fun on => (yes (by omega)).pre inc)
      (fun off => (no (by omega)).pre inc)
  exact (TPath.ofB start).seq branch

set_option maxHeartbeats 1000000 in
theorem billT {T X K} (l : Layout K) (h : Headers) (a : Grid K) (w old peak : ℕ)
    (width : h 60=some (w : ℤ)) (ops : h 56=some (old : ℤ)) (pk : h 57=some (peak : ℤ))
    (empty : h 61=none ∧ h 62=none) (hT : 257 ≤ T)
    (wF : bits ((old+arithmeticFee w : ℕ) : ℤ) ≤ X) (wpk : bits (peak : ℤ) ≤ X) (ww : bits (w : ℤ) ≤ X)
    (wd : bits ((w : ℤ)-peak) ≤ X) :
    TPath T X LLL.billCode (l.store h a)
      (l.store (Function.update (Function.update h 56 (some ((old+arithmeticFee w : ℕ) : ℤ))) 57
        (some ((max peak w : ℕ) : ℤ))) a) := by
  let fee := arithmeticFee w
  let h₁ := Function.update h (56 : Port) (some ((old+fee : ℕ) : ℤ))
  let out := Function.update h₁ 57 (some ((max peak w : ℕ) : ℤ))
  have ok : defined LLL.billOps h := by
    simp [LLL.billOps,defined,Arith.ready,Arith.val,Arith.dst,Arith.update,width,ops,Function.update_apply]
  have x1 : (1 : ℤ) ≤ (w : ℤ)+2 := by omega
  have p1 : (w : ℤ)+2 ≤ ((w : ℤ)+2)^2 := by nlinarith
  have p2 : ((w : ℤ)+2)^2 ≤ ((w : ℤ)+2)^4 := pow_le_pow_right₀ x1 (by norm_num)
  have p3 : ((w : ℤ)+2)^4 ≤ ((w : ℤ)+2)^8 := pow_le_pow_right₀ x1 (by norm_num)
  have p0 : (0 : ℤ) ≤ ((w : ℤ)+2)^8 := by positivity
  have o0 : (0 : ℤ) ≤ (old : ℤ) := by positivity
  have big : ((old+arithmeticFee w : ℕ) : ℤ)=(old : ℤ)+64*((w : ℤ)+2)^8 := by
    simp only [arithmeticFee]; push_cast; ring
  have bd : ArithBd X LLL.billOps h := by
    simp [LLL.billOps,ArithBd,Arith.update,Arith.val,Arith.dst,width,ops,Function.update_apply]
    (repeat' apply And.intro) <;> first
      | exact ww
      | exact (nat_bits_le (z := (old : ℤ)) o0 (by rw [big]; nlinarith [p0]) wF : bits (old : ℤ) ≤ X)
      | exact nat_bits_le (by positivity) (by rw [big]; nlinarith [p1,p2,p3,p0,o0]) wF
  have run := TPath.ofB (arithB l a hT LLL.billOps h ok bd)
  have add : TPath T X (ArrayKernel.arithmetic LLL.billOps) (l.store h a) (l.store h₁ a) := by
    apply run.weaken; apply headers_inc
    intro i z hz
    have pf : (fee : ℤ)=64*((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2)*
        ((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2) := by dsimp [fee,arithmeticFee]; push_cast; ring
    by_cases eq : i=56
    · subst i; simp [h₁] at hz
      simp [LLL.billOps,result,Arith.update,Arith.val,Arith.dst,width,ops,Function.update_apply,← hz,pf]
      ring
    · by_cases f : i=61 <;> by_cases g : i=62 <;>
        simp_all [h₁,LLL.billOps,result,Arith.update,Arith.val,Arith.dst,Function.update_apply]
  have oldPeak : h₁ 57=some (peak : ℤ) := by simp [h₁,pk]
  have wval : h₁ 60=some (w : ℤ) := by simp [h₁,width]
  have cmp : TPath T X LLL.peakCode (l.store h₁ a) (l.store out a) := by
    apply compareT l h₁ a 57 60 _ _ oldPeak wval (l.publicStore _ _ ctl (by simp [temps])) hT wpk ww wd
    · intro pos
      have le : peak≤w := by omega
      have mv := moveB l h₁ a (fun _ _ x => x) (Port.reg 60) 57 (w : ℤ) (by simp [wval])
        (by decide) hT ww
      have e : out=Function.update h₁ 57 (some (w : ℤ)) := by simp [out,max_eq_right le]
      rw [e]; exact TPath.ofB mv
    · intro neg
      have e : out=h₁ := by
        funext i; by_cases ei : i=57 <;> simp_all [out,h₁,max_eq_left (by omega)]
      rw [e]; exact TPath.skip _
  exact add.seq cmp

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
