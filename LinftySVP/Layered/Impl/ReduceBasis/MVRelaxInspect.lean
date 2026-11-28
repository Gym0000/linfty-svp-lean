import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxOld

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def priorWidth {d} (e : Option (Coeff d × Bool)) := (e.map (fun x => zwidth x.1)).getD 0
def better {m d} (B : Mat m d) (t : Point m) (x : ℚ) : Option (Coeff d × Bool) → Bool
  | none => true
  | some (w,_) => decide (x<C5.score B t w)

theorem inspect_entry {m d B t p s tp a} (src : @Prices m d B t p s tp a) (base : ℕ)
    (A : Table d) (j : Fin A.size) (tbl : Slots.At A base a) (ptr : a table.val=(base : ℤ))
    (ix : a key.val=(j.val : ℤ)) :
    let k := Slots.atIndex base d j.val
    ∃ b c, Physical (Slots.entry slot key) a b ∧ Physical (op (.load flag slot)) b c ∧
      SameOutside {47,48,192} a c ∧ c flag.val=Pop.tag A[j] ∧ c slot.val=(k : ℤ) ∧ 257<k := by
  intro k
  have high : 257<k := by dsimp [k,Slots.atIndex]; have := tbl.above; omega
  obtain ⟨b,loc,ab,pb⟩ := Slots.entry_path base d j.val a slot key (by decide) ptr src.matrix.columns ix src.literals.2.1
  let op' : I := .load flag slot
  let c := (op'.lower bank 0).eval b false
  have fetch := Physical.instruction op' b (by simp [op',Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let first : Finset ℕ := {47,48,192}
  have ac : SameOutside first a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have head := Pop.slot_tag (tbl.entries j)
  have addr : b 192=(k : ℤ) := pb
  have bk : b k=a k := ab _ (by simp [slot]; omega)
  have tag : c flag.val=Pop.tag A[j] := by
    simp [c,op',flag,slot,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addr,bk,k,head]
  have pc : c slot.val=(k : ℤ) := (bc _ (by decide)).trans pb
  exact ⟨b,c,loc,fetch,ac,tag,pc,high⟩

theorem inspect_path {m d B t p s tp a} (src : @Prices m d B t p s tp a) (base : ℕ)
    (A : Table d) (j : Fin A.size) (x : ℚ) (tbl : Slots.At A base a) (ptr : a table.val=(base : ℤ))
    (ix : a key.val=(j.val : ℤ)) (q0 : Rational.Pair a 188 x) (initW : a 193=0) (initB : a 194=1) :
    ∃ b, Physical inspect a b ∧ SameOutside inspectWrites a b ∧ b slot.val=(Slots.atIndex base d j.val : ℤ) ∧
      b 193=(priorWidth A[j] : ℤ) ∧ b 194=if better B t x A[j] then 1 else 0 := by
  let k := Slots.atIndex base d j.val
  let first : Finset ℕ := {47,48,192}
  obtain ⟨b,c,loc,fetch,ac,tag,pc,high⟩ := inspect_entry src base A j tbl ptr ix
  have stored := (tbl.keep ac (by decide)).entries j
  cases e : A[j] with
  | none =>
    have off : ¬0 < c flag.val := by norm_num [tag,e,Pop.tag]
    let D := insert ctl first
    have endF := (ac.mono (Finset.subset_insert ctl first)).update (Finset.mem_insert_self ..) 1
    have ret := Physical.no (r := flag) (a := seqs occupiedParts) off (Physical.skip c)
    refine ⟨_,loc.seq (fetch.seq (ret.seq (Physical.skip _))),endF.mono (by decide),?_,?_,?_⟩
    · simpa [Finsupp.update_apply,slot,show ctl=256 from rfl] using pc
    · simpa [priorWidth] using (endF _ (by decide : 193∉D)).trans initW
    · simpa [better] using (endF _ (by decide : 194∉D)).trans initB
  | some entry =>
    obtain ⟨w,b⟩ := entry
    rw [e] at stored
    have on : 0 < c flag.val := by cases b <;> norm_num [tag,e,Pop.tag]
    have v : CoeffAt c (k+1) w := Or.inr ⟨by omega,stored.2⟩
    obtain ⟨f,run,fr,out,decision⟩ := occupied_path (src.keep ac (by decide) (by decide)) w x k high pc v
      (keepPair ac (by decide) (by decide) q0) ((ac _ (by decide)).trans initB)
    have slotKeep : f slot.val=(k : ℤ) := by
      exact (fr _ (by decide)).trans pc
    refine ⟨f,loc.seq (fetch.seq ((Physical.yes (r := flag) (b := (.skip : Text)) on run).seq (Physical.skip _))),
      (ac.mono (by decide)).trans (fr.mono (by decide)),slotKeep,?_,?_⟩
    · simpa [priorWidth] using out
    · simpa [better] using decision

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
