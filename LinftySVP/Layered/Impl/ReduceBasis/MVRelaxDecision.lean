import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxInspect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def decisionParts : List Text := [block [.const oldWidth 0,.const improve 1],
  ifLT key slots inspect (op (.const improve 0))]
def eligible {m d} (B : Mat m d) (t : Point m) (x : ℚ) (A : Table d) (j : ℕ) :=
  decide (j<A.size) && better B t x A[j]?.join

structure Decision {m d} (B : Mat m d) (t : Point m) (x : ℚ) (A : Table d) (base j : ℕ) (v : Memory) : Prop where
  cost : v oldWidth.val=(priorWidth A[j]?.join : ℤ)
  improves : v improve.val=if eligible B t x A j then 1 else 0
  location : j<A.size → v slot.val=(Slots.atIndex base d j : ℤ)

theorem Decision.keep {m d B t x A base j a b D} (h : @Decision m d B t x A base j a) (f : SameOutside D a b)
    (pw : oldWidth.val∉D) (sw : improve.val∉D) (rw : slot.val∉D) : Decision B t x A base j b :=
  ⟨(f _ pw).trans h.cost,(f _ sw).trans h.improves,fun hj => (f _ rw).trans (h.location hj)⟩

theorem decision_entry (a : Memory) {n j : ℕ} (sz : a slots.val=(n : ℤ)) (ix : a key.val=(j : ℤ)) :
    ∃ b c, Physical (block [.const oldWidth 0,.const improve 1]) a b ∧ Physical (op (.sub flag slots key)) b c ∧
      SameOutside {47,193,194} a c ∧ c flag.val=(n : ℤ)-j ∧ c 193=0 ∧ c 194=1 := by
  let os : Ops := [.const oldWidth 0,.const improve 1]
  let b := evalBlock os a
  have ab := evalBlock_frame (ops := os) (m := a) (d := ({193,194} : Finset ℕ)) (by
    simp [os,oldWidth,improve,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let compare : I := .sub flag slots key
  let c := (compare.lower bank 0).eval b false
  have go := Physical.instruction compare b (by simp [compare,Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let early : Finset ℕ := {47,193,194}
  have ac : SameOutside early a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have countB : b 187=(n : ℤ) := (ab _ (by decide)).trans sz
  have i : b 191=(j : ℤ) := (ab _ (by decide)).trans ix
  have guard : c flag.val=(n : ℤ)-j := by
    simp [c,compare,flag,slots,key,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,countB,i]
  have cw : c 193=0 := (bc _ (by decide)).trans (by simp [b,os,oldWidth,improve,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  have cb : c 194=1 := (bc _ (by decide)).trans (by simp [b,os,oldWidth,improve,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  exact ⟨b,c,Physical.blockRun os a (by simp [os,Named.Op.lower]),go,ac,guard,cw,cb⟩

theorem decision_path {m d B t p s tp a} (src : @Prices m d B t p s tp a) (base : ℕ)
    (A : Table d) (j : ℕ) (x : ℚ) (tab : Slots.At A base a) (ptr : a table.val=(base : ℤ))
    (sz : a slots.val=(A.size : ℤ)) (ix : a key.val=(j : ℤ)) (q0 : Rational.Pair a 188 x) :
    ∃ b, Physical (seqs decisionParts) a b ∧ SameOutside inspectWrites a b ∧ Decision B t x A base j b := by
  obtain ⟨b,c,init,go,ac,guard,cw,cb⟩ := decision_entry a sz ix
  by_cases inside : j<A.size
  · let k : Fin A.size := ⟨j,inside⟩
    obtain ⟨u,body,fr,whereAt,w,imp⟩ := inspect_path (src.keep ac (by decide) (by decide)) base A k x
      (tab.keep ac (by decide)) ((ac _ (by decide)).trans ptr) ((ac _ (by decide)).trans ix)
      (keepPair ac (by decide) (by decide) q0) cw cb
    have path := Physical.yes (r := flag) (b := op (.const improve 0)) (by (rw [guard]; omega)) body
    refine ⟨u,init.seq ((go.seq path).seq (Physical.skip _)),(ac.mono (by decide)).trans fr,?_,?_,fun _ => whereAt⟩
    · simpa [Array.getElem?_eq_getElem inside,oldWidth,k] using w
    · simpa [eligible,inside,Array.getElem?_eq_getElem inside,improve,k] using imp
  · let clear : I := .const improve 0
    let u := ((clear.lower bank 0).eval c false).update ctl 1
    have r := Physical.instruction clear c (by simp [clear,Named.Op.lower])
    have path := Physical.no (r := flag) (a := inspect) (by (rw [guard]; omega)) r
    have fr : SameOutside inspectWrites a u := ((ac.mono (by decide)).update (by decide : 194∈inspectWrites) 0).update (by decide) 1
    refine ⟨u,init.seq ((go.seq path).seq (Physical.skip _)),fr,?_,?_,fun h => False.elim (inside h)⟩
    · simp [u,clear,oldWidth,improve,priorWidth,Array.getElem?_eq_none (by omega : A.size≤j),
        Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,cw]
    · simp [u,clear,eligible,inside,improve,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
