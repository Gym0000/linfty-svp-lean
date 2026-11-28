import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedZeroMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)
set_option linter.unusedSimpArgs false

def zeroSteps (m : ℕ) := 60+5*m.size+10*m

theorem preparedInitSteps {w : Window} (v : Memory) (cap : 257≤w.hi) (wide : 2≤(w.env 0).width) :
    ∃ a b, Steps w MV.constants v a 3 ∧ Steps w initLedger a b 2 ∧
      SameOutside {44,45,46,216,217} v b ∧ Literals b ∧ Ledger b 0 0 := by
  obtain ⟨a,boot⟩ := constantsSteps v cap wide
  let ops : Ops := [.const ledger 0,.const peak 0]
  have set := Steps.block ops (w:=w) (m:=a) (by
    simp [ops,ledger,peak,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      show bits (0:ℤ)≤_ from Nat.zero_le _] <;> omega)
  obtain ⟨a',b',ref,done,frame,lit,cash⟩ := Face.init_path v
  obtain rfl : a=a' := ref.memory boot
  exact ⟨_,_,boot,done.memory set ▸ set,frame,lit,cash⟩

/-- The complete prepared program at zero rank, for arbitrary row count,
placement and memory completion. -/
theorem preparedZeroRun {m} (t : ℕ) (C : Mat m 0) (ht : 257<t) (w : Window)
    (fit : (⟨zeroSteps m,Rank.limit t m 0,zeroWords m+addressBits (Rank.limit t m 0)+2⟩ : Budget).fits w)
    (u : Memory) (seed : Represents (facts (Rank.seed t C)) u) :
    ∃ v k, Steps w Pick.prepared u v k ∧ k≤zeroSteps m := by
  let T := Rank.limit t m 0
  have below : t≤T := by
    simpa only [T,Rank.workAt,Rank.savedAt,Nat.mul_zero,Nat.add_zero] using (Rank.work_le_limit t m 0)
  have space : T ≤ w.hi := fit.1
  have cap : 257≤w.hi := by omega
  have avail : zeroWords m+addressBits T+2 ≤ (w.env 0).width := fit.2
  have words : zeroWords m ≤ (w.env 0).width := by omega
  have tW : t.size ≤ (w.env 0).width := (Nat.size_le_size below).trans (by change addressBits T ≤ _; omega)
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := (by unfold zeroWords at words; omega : 1≤(w.env 0).width)
  have twoW : bits (2:ℤ) ≤ (w.env 0).width := (by unfold zeroWords at words; omega : 2≤(w.env 0).width)
  obtain ⟨mat,ptr⟩ := Rank.seeded t ht C seed
  obtain ⟨a,b,boot,start,ub,lit,cash⟩ := preparedInitSteps u cap twoW
  have matB := mat.keepBank ub (by decide) (by decide)
  have ptrB := (ub _ (by decide)).trans ptr
  obtain ⟨c,rank⟩ := rankZeroRun t b cap (max_le oneW tW) matB.columns (by simpa [Rank.savedAt] using ptrB) lit cash.1
  obtain ⟨c',ref,_,_,_,_,_,matC,litC,_,num⟩ := Rank.body_path Filter.body_correct C matB lit ptrB 0 0 cash
  obtain rfl : c=c' := ref.memory rank
  obtain ⟨d,k,meter,cost⟩ := zeroMeterRun m c cap words matC.height matC.columns litC
  obtain ⟨d',mr,cd,_⟩ := basisWidth_path C t 0 c matC litC
  obtain rfl : d=d' := mr.memory meter
  have ld := local_literals (cd.mono (by decide : widthWrites⊆locals 153)) litC
  let e := d.update Pick.winner.val 0
  have reset : Steps w (op (.const Pick.winner 0)) d e 1 :=
    constStep Pick.winner 0 cap (Nat.zero_le _)
  have dv : d count.val=0 := (cd _ (by decide)).trans num
  obtain ⟨v,j,loop,fee,_⟩ := emptyTimesIn 148 149 count Pick.step (by decide) (by decide) (by decide) (by decide)
    w ⟨cap,oneW⟩ e (by simpa [e,Pick.winner,count,Finsupp.update_apply] using And.intro dv (And.intro ld.1 ld.2.1))
  have pick : Steps w Pick.body d v (1+(j+0)) := reset.seq (loop.seq (Steps.skip _ _))
  have all : Steps w Pick.prepared u v _ := boot.seq (start.seq
    ((rank.seq (meter.seq (pick.seq (Steps.skip _ _)))).seq (Steps.skip _ _)))
  refine ⟨v,_,all,?_⟩
  change j≤5 at fee
  change 3+(2+((20+(k+((1+(j+0))+0)))+0))≤60+5*m.size+10*m
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
