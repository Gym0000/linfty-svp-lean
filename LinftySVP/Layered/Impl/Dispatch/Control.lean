import LinftySVP.Layered.Impl.Dispatch.Call
import LinftySVP.Layered.Impl.Merge.Signed

/-! The five frozen atoms compute the signed difference 2 - n. The compiler's
test and the large branch's final transfer are both accounted for. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Calls Compose

def testOps : Ops := [.const 5 1,.add 5 0 5,.load 5 5,.const 6 2,.sub 5 6 5]

def appendAtoms : Ops → Text → Text
  | [], tail => tail
  | op :: ops, tail => .seq (.atom op) (appendAtoms ops tail)

abbrev smallText (s : Image) := s.invoke .smallSolver (s.part .exactSmall)
abbrev largeText (s : Image) := s.invoke .largeSolver s.amplifiedText
abbrev branchText (s : Image) : Text := .ifPos 5 (smallText s) (largeText s)

theorem dispatch_eq (s : Image) (cutoff : s.cutoff.value = 2) :
    s.dispatchText = appendAtoms testOps (branchText s) := by
  unfold Image.dispatchText
  rw [s.cutoff.instruction,cutoff]
  rfl

private theorem test_path {w : Window} {m : Memory} {P n : ℕ}
    (above : 257 < P) (room : P+2 ≤ w.hi) (dim : n ≤ w.hi)
    (base : m 0 = P) (value : m (P+1) = n) :
    safeBlock w testOps m ∧ SameOutside {5,6} m (evalBlock testOps m) ∧
      (evalBlock testOps m) 5 = (2 : ℤ)-n := by
  let tr : List Merge.Signed.Line :=
    [.lit 5 1,.add 5 0 5 P 1,.load 5 5 (P+1) n,.lit 6 2,.sub 5 6 5 2 n]
  have ap : addressBits P ≤ (w.env 0).width := Merge.Rank.address_word w (i := P) (by omega)
  have an : addressBits n ≤ (w.env 0).width := Merge.Rank.address_word w dim
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (i := 1) (by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (i := 2) (by omega)
  have ok : Merge.Signed.valid w {5,6} tr m := by
    simp [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.dest,Merge.Signed.Line.put,
      Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,base,value,ap,an,one,two] <;> omega
  obtain ⟨safe,wr,ev⟩ := Merge.Signed.trace (by change 256 < w.hi; omega) ok
  change evalBlock testOps m = _ at ev
  refine ⟨safe,evalBlock_frame wr,?_⟩
  rw [ev]
  simp [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,
    Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply]

theorem test_ready {a : Input} {w : Window} {m : Memory} {F : HProp}
    (hs : holds (ready a w ∗ F) m) :
    let u := evalBlock testOps m
    safeBlock w testOps m ∧ holds (ready a w ∗ F) u ∧
      u 5 = (2 : ℤ)-a.n ∧ bits (u 5) ≤ (w.env 0).width ∧ ctl < w.hi := by
  obtain ⟨d,fit,data⟩ := holds_left hs
  have pk := packetData ⟨d,data⟩
  have above := w.above
  have room := pk.room
  have lge : 1+2*(a.n*a.n)+2*a.n ≤ (seeded a).length := Amplify.len_ge a
  obtain ⟨_,hn⟩ := Amplify.input_reads (packet_stored pk)
  obtain ⟨safe,fr,tag⟩ := test_path (w := w) above (by omega : w.ptr+2 ≤ w.hi) (by omega) pk.base hn
  let u := evalBlock testOps m
  have kept (x : ℕ) (h : x < 3 ∨ 257 ≤ x) : u x = m x :=
    fr x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have out : PacketData w (seeded a) u :=
    ⟨(kept 0 (by omega)).trans pk.base,(kept 1 (by omega)).trans pk.brkReg,
      (kept 2 (by omega)).trans pk.top,(kept 257 (by omega)).trans pk.brk,pk.room,
      (kept _ (by omega)).trans pk.head,fun i hi => (kept _ (by omega)).trans (pk.word i hi)⟩
  have sub : ({5,6} : Finset ℕ) ⊆ footprint w := by
    intro i hi
    apply Finset.mem_union_left _
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  refine ⟨safe,replaceSlice hs (fun _ h => packet_domain h.2)
    (fr.mono sub) ⟨fit,out.packet⟩,tag,?_,by change 256 < _; omega⟩
  rw [tag]
  exact (Nat.size_le_size (show ((2 : ℤ)-(a.n : ℤ)).natAbs ≤ w.hi by omega)).trans
    (Merge.Rank.address_word w le_rfl)

theorem prepend_sim {w : Window} {L : ℕ} {β : Type} {law : Comp β} {post : β → Memory → Prop}
    {tail : Text} (ops : Ops) (t : State) (live : t.halted = false) (safe : safeBlock w ops t.mem)
    (rest : ∀ u : State, u.mem = evalBlock ops t.mem → u.halted = false →
      Sim ctl (w.unit L) L (w.env L) (lowered tail) u law post) :
    Sim ctl (w.unit L) L (w.env L) (lowered (appendAtoms ops tail)) t (Comp.pay ops.length law) post := by
  induction ops generalizing t with
  | nil => simpa only [appendAtoms,List.length_nil,Amplify.pay_zero] using rest t rfl live
  | cons op ops ih =>
    have first := Run.ofSteps (L := L) (Steps.atom op safe.1 safe.2.1) t rfl live (c := 1) le_rfl ()
    have both := first.1.bind (f := fun _ => Comp.pay ops.length law) (b := lowered (appendAtoms ops tail))
      (fun _ u _ running _ hu => ih u running (hu.2.symm ▸ safe.2.2)
        (fun v hv hvLive => rest v (by rwa [hu.2] at hv) hvLive))
    simpa only [appendAtoms,lowered,Named.Stmt.lower,List.length_cons,Amplify.pay_bind,
      Comp.pure_bind,Comp.pay_pay,Nat.add_comm 1] using both

theorem prepend_stops {w : Window} {K : ℕ} {tail : Text}
    (ops : Ops) (t : State) (live : t.halted = false) (safe : safeBlock w ops t.mem)
    (rest : ∀ u : State, u.mem = evalBlock ops t.mem → u.halted = false →
      ∃ d, StopsWithin ctl (lowered tail) u d K) :
    ∃ d, StopsWithin ctl (lowered (appendAtoms ops tail)) t d (ops.length+K) := by
  induction ops generalizing t with
  | nil => simpa only [appendAtoms,List.length_nil,Nat.zero_add] using rest t rfl live
  | cons op ops ih =>
    have first := Run.ofSteps (L := 0) (Steps.atom op safe.1 safe.2.1) t rfl live (c := 1) le_rfl ()
    have both := seq_stops (b := lowered (appendAtoms ops tail)) first
      (fun _ u _ running hu => ih u running (hu.2.symm ▸ safe.2.2)
        (fun v hv hvLive => rest v (by rwa [hu.2] at hv) hvLive))
    simpa only [appendAtoms,lowered,Named.Stmt.lower,List.length_cons,Nat.add_left_comm 1,Nat.add_assoc] using both

theorem glue_budget (a : Input) :
    testOps.length+(3+invokeCost a) ≤ overhead a.n a.S := by
  let x := a.n+a.S+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have h1 : 1 ≤ x^7 := Nat.one_le_pow _ _ hx
  have p1 : x ≤ x^7 := Nat.le_self_pow (by decide) _
  have p2 : x^2 ≤ x^7 := Nat.pow_le_pow_right hx (by decide)
  have p7 : x^7 ≤ x^128 := Nat.pow_le_pow_right hx (by decide)
  have sn : a.n ≤ x := by dsimp [x]; omega
  have hn := sn.trans p1
  have hS := (show a.S ≤ x by dsimp [x]; omega).trans p1
  have hn2 : a.n*a.n ≤ x^7 := (by rw [pow_two]; exact Nat.mul_le_mul sn sn : a.n*a.n ≤ x^2).trans p2
  have size := seeded_size a
  change Amplify.len a+1 ≤ 8+2*a.n*a.n+2*a.n+2*(54*x^7+1) at size
  rw [Nat.mul_assoc 2 a.n a.n] at size
  change testOps.length+(3+invokeCost a) ≤ 10^60*x^128
  have fee : 10000*x^7 ≤ 10^60*x^128 := Nat.mul_le_mul (by decide) p7
  refine (Nat.le_trans ?_ fee)
  dsimp only [testOps,invokeCost,prepareCost,receiveCost,addressCost,enterOps,leaveOps]
  simp only [List.length_cons,List.length_nil]
  generalize x^7 = v at h1 hn hS hn2 size ⊢
  omega

theorem pay_mono {β : Type} {law : Comp β} {k j : ℕ} (le : k ≤ j) (v : β) (t : ℕ)
    (ht : (v,t) ∈ (Comp.pay k law).dist.support) :
    ∃ s, (v,s) ∈ (Comp.pay j law).dist.support ∧ t ≤ s := by
  simp only [Comp.pay,Comp.tick,Comp.bind,PMF.pure_bind,PMF.mem_support_map_iff] at ht ⊢
  obtain ⟨⟨v',t'⟩,hs,eq⟩ := ht
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨j+t',⟨(v',t'),hs,rfl⟩,by omega⟩

/-- The compiler's large-branch transfer writes only the owned control cell. -/
theorem candidate_ctl {a : Input} {w : Window} {v : Candidate a.B} {m : Memory} {F : HProp}
    (hs : holds (candidateRep w a v ∗ F) m) :
    holds (candidateRep w a v ∗ F) (m.update ctl 1) := by
  have above := w.above
  have d := packetData (holds_left hs)
  have kept (i : ℕ) (hi : i ≠ 256) : (m.update ctl 1) i = m i := by
    simp only [Finsupp.update_apply,Amplify.ctl_eq,ite_eq_right hi]
  have out : PacketData w (wordsV v.val) (m.update ctl 1) :=
    ⟨(kept 0 (by decide)).trans d.base,(kept 1 (by decide)).trans d.brkReg,
      (kept 2 (by decide)).trans d.top,(kept 257 (by decide)).trans d.brk,d.room,
      (kept _ (by omega)).trans d.head,fun i hi => (kept _ (by omega)).trans (d.word i hi)⟩
  exact replaceSlice hs (fun _ h => packet_domain h)
    ((SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide)) 1) out.packet

end LinftySVP.Layered.Main.Impl.Dispatch
