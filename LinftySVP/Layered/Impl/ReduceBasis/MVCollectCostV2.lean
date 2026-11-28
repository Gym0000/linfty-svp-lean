import LinftySVP.Layered.Impl.ReduceBasis.MVVectorCopyCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVDoneVisitsPaidV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 12000

private theorem append_count {d} (p out : ℕ) (z : Coeff d) (L : List (Coeff d)) (v : Memory)
    (high : 257<p) (sep : p+1+d≤out) (src : CoeffAt v (p+1) z) (_prefixData : Packed v out L)
    (ptr : v 150=(p : ℤ)) (dest : v output.val=(out : ℤ)) (size : v length.val=(L.length : ℤ))
    (r : v rank.val=(d : ℤ)) (lit : Literals v) :
    Executed.count appendText v ≤ 9+11*d := by
  let k := out+L.length*d
  have hi : 257<k := by dsimp [k]; omega
  obtain ⟨a,b,_,head,write,tick,destA,ptrA,rankA,litA,_,_,_⟩ :=
    append_path_parts p out z L v high sep src _prefixData ptr dest size r lit
  have cost := copyZ_count 195 151 k (p+1) a hi (Or.inr (by omega)) (by decide) (by decide)
    destA ptrA rankA litA
  change Executed.count (.seq _ (.seq (copyZ 195 151) (.seq (op (inc length)) .skip))) v ≤ _
  rw [Executed.seq head (write.seq (tick.seq (Physical.skip _))),Executed.seq write (tick.seq (Physical.skip _)),
    Executed.seq tick (Physical.skip _),Executed.skip,
    Executed.block _ v (by simp [Named.Op.lower]),Executed.atom _ b (by simp [inc,Named.Op.lower])]
  change 3+(Executed.count (copyZ 195 151) a+(1+0))≤_
  omega

/-- Includes empty tags, the increasing index traversal and the copy of
every resident coefficient in its original parity-address order. -/
theorem collect_count {d} (A : Table d) (tb out : ℕ) (v : Memory) (tab : Slots.At A tb v)
    (sep : tb+A.size*(d+1)≤out) (tbReg : v table.val=(tb : ℤ)) (outReg : v output.val=(out : ℤ))
    (dim : v rank.val=(d : ℤ)) (n : v slots.val=(A.size : ℤ)) (lit : Literals v) :
    Executed.count collect v ≤ 6+(19+11*d)*A.size := by
  let D := collectRegs ∪ words out (A.size*d)
  let W := collectBodyRegs ∪ words out (A.size*d)
  let Inv (k : ℕ) (a : Memory) := SameOutside D v a ∧ a length.val=((emitted A k).length : ℤ) ∧ Packed a out (emitted A k)
  have oh : 257<out := by have := tab.above; omega
  have reg (r : R) (free : r.val∉collectRegs) : r.val∉D := by have := r.isLt; simp [D,words,free]; omega
  have ctr : cursors 148 149⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 148 149) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (fr.mono ctr),(fr _ (by decide)).trans h.2.1,h.2.2.keep fr (by
      intro i hi; have lo := (Finset.mem_Ico.mp hi).1; simp [cursors,show ctl=256 from rfl]; omega)⟩
  have each (i : Fin A.size) (a : Memory) (h : Inv i.val a) (ix : a 148=(i.val : ℤ))
      (_ : a 149=((A.size-i.val : ℕ) : ℤ)) (oneV : a 45=1) :
      ∃ b, Physical collectStep a b ∧ SameOutside W a b ∧ Inv (i.val+1) b ∧ Executed.count collectStep a≤14+11*d := by
    refine collect_step A tb out v tab sep tbReg outReg dim lit i a h ix oneV _ ?_ ?_
    · intro b c addr label off
      have ret := Physical.no (r := flag) (a := appendText) off (Physical.skip c)
      change Executed.count (.seq (Slots.entry 150 148) (.seq (op (.load flag 150))
        (.seq (.ifPos flag appendText .skip) .skip))) a≤_
      rw [Executed.seq addr (label.seq (ret.seq (Physical.skip _))),Executed.seq label (ret.seq (Physical.skip _)),
        Executed.seq ret (Physical.skip _),Executed.skip,Executed.no off (Physical.skip c),Executed.skip,
        Executed.atom _ b (by simp [Named.Op.lower])]
      change Executed.count (block _) a+_≤_
      rw [Executed.block _ a (by simp [Named.Op.lower])]
      change 7≤_
      omega
    · intro b c u k z addr label on highK endK vec listC ptrC outC lenC rankC litC add
      have appendCost := append_count k out z (emitted A i.val) c highK endK vec listC ptrC outC lenC rankC litC
      have arm := Physical.yes (r := flag) (b := (.skip : Text)) on add
      have tail := arm.seq (Physical.skip _)
      change Executed.count (.seq (Slots.entry 150 148) (.seq (op (.load flag 150))
        (.seq (.ifPos flag appendText .skip) .skip))) a≤_
      rw [Executed.seq addr (label.seq tail),Executed.seq label tail,Executed.seq arm (Physical.skip _),Executed.skip,
        Executed.yes on add,Executed.atom _ b (by simp [Named.Op.lower])]
      change Executed.count (block _) a+_≤_
      rw [Executed.block _ a (by simp [Named.Op.lower])]
      change 3+(1+(1+Executed.count appendText c+0))≤_
      omega
  let a := v.update 199 0
  have start : Physical (op (.const length 0)) v a := Physical.instruction _ _ (by simp [Named.Op.lower])
  have init : Inv 0 a := ⟨(SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) _,by simp [a,length,emitted],
    by intro i; exact Fin.elim0 i⟩
  have free (i : ℕ) (e : i=148 ∨ i=149 ∨ i=45) : i∉W := by
    rcases e with rfl|rfl|rfl <;> simp [W,collectBodyRegs,appendRegs,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
  have zero := (init.1 _ (reg MV.zero (by decide))).trans lit.1
  have one := (init.1 _ (reg MV.one (by decide))).trans lit.2.1
  obtain ⟨_,path,_,_,cost⟩ := Executed.times_const_path (i := 148) (k := 149) (len := slots) (t := collectStep) (14+11*d)
    (by decide) (by decide) (by decide) (by decide) (free 148 (by simp)) (free 149 (by simp)) (free 45 (by simp))
    stable each a init ((init.1 _ (reg slots (by decide))).trans n) zero one
  change Executed.count (seqs [op (.const length 0),times 148 149 slots collectStep]) v≤_
  rw [Executed.pair_count start path,Executed.atom _ v (by simp [Named.Op.lower])]
  calc _ ≤ 1+(5+(5+(14+11*d))*A.size) := by omega
       _ = _ := by ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
