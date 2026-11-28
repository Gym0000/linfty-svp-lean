import LinftySVP.Layered.Impl.Merge.BodyText
import LinftySVP.Layered.Impl.Merge.SetupTable
import LinftySVP.Layered.Impl.Merge.Costs

/-! The complete first execution of the while body. The successful real
budget reply selects table construction. No list guard fires during setup. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.SetupPass
open Algorithm Structured Kit Model Schedule
open Machine (Reg)
open private SetupTable.inside from LinftySVP.Layered.Impl.Merge.SetupTable
open private Next.set_run from LinftySVP.Layered.Impl.Merge.Next
set_option maxRecDepth 20000

def balance (A : Instance) := Wcap A.n A.a.S-Costs.setupFee A

private theorem indexed (s : Image) (A : Instance) {red} (call : A.callable red) (sz : A.size)
    (m : Memory) (live : Bank.Live A m) (go : m 3 = 1) (first : m 65 = 1) :
    ∃ u j, Steps A.w (BodyText.visit s) m u j ∧
      j ≤ 15*A.C+(52*A.n+33)*A.ys.length+24+(A.n*(15*A.C+12)+6)+6 ∧
      SameOutside (SetupTable.writes A ∪ {3,ctl}) m u ∧ Bank.Live A u ∧ A.table u := by
  have high := A.w.above
  have reg : 256 < A.w.hi := by have := live.packet.room; omega
  have small : bits (1:ℤ) ≤ (A.w.env 0).width := Rank.address_word A.w (show 1 ≤ A.w.hi by omega)
  obtain ⟨z,k,run,kc,f,src,stored⟩ := SetupTable.build A call sz m live
  have clear := Next.set_run z 3 0 (Nat.zero_le _) reg
  let v := z.update 3 0
  have proc := BodyText.join run (clear.seq (Steps.skip A.w v))
  have yes := Steps.ifTrue (r := (65:Reg)) (b := Machine.chain [Machine.selectId,Machine.geometry,.ifPos 3 Machine.retention .skip])
    (m := m) (by change 0 < m 65; omega) reg (first ▸ small) proc
  have no := Steps.ifFalse (r := (3:Reg)) (a := BodyText.limit s) (m := v)
    (by change ¬ 0 < v 3; simp [v]) reg (by change bits (v 3) ≤ _; simp [v,show bits (0:ℤ)=0 from rfl]) (Steps.skip A.w v)
  have all := Steps.ifTrue (r := (3:Reg)) (b := .skip) (m := m) (by change 0 < m 3; omega)
    reg (go ▸ small) (yes.seq no)
  let u := v.update ctl 1
  have bank : SameOutside ({3,ctl}:Finset ℕ) z u :=
    ((SameOutside.refl _ z).update (by decide) _).update (by decide) _
  have keep {i : ℕ} (lo : i ≠ 3) (hi : i ≠ 256) := bank i (by simp [show ctl=256 from rfl,lo,hi])
  have pins := Bank.pins_keep src.pins bank (by decide)
  have packet := src.packet
  have pu : PacketData A.w A.req.payload u := ⟨(keep (by decide) (by decide)).trans packet.base,
    (keep (by decide) (by decide)).trans packet.brkReg,(keep (by decide) (by decide)).trans packet.top,
    (keep (by decide) (by decide)).trans packet.brk,packet.room,(keep (by omega) (by omega)).trans packet.head,
    fun i hi => (keep (by omega) (by omega)).trans (packet.word i hi)⟩
  have sizes : Bank.Widths A.w u := by
    intro r mem
    have apart : Disjoint (Machine.savedRegs.map Fin.val).toFinset ({3,ctl}:Finset ℕ) := by decide
    rw [bank _ (Finset.disjoint_left.mp apart (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,mem,rfl⟩)))]
    exact src.widths r mem
  have baseHi : 256 < A.base := by dsimp [Instance.base,Instance.b,Frame.start]; omega
  exact ⟨u,_,all,by omega,(f.mono Finset.subset_union_left).trans (bank.mono Finset.subset_union_right),
    ⟨pu,pins,sizes⟩,A.table_keep stored (fun i lo _ => keep (by omega) (by omega))⟩

private theorem approved (x f : ℕ) (ok : f ≤ x) : GuardBranches.live x f=1 ∧ Work.status x f=0 ∧ GuardBranches.balance x f=x-f := by
  simp [GuardBranches.live,Work.status,GuardBranches.balance,ok]

private theorem funded (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code)
    (A : Instance) {red} (call : A.callable red) (sz : A.size) (setup : Bool) (m : Memory)
    (live : Bank.Live A m) (mode : m 65=Work.flag setup) (budget fee : ℕ)
    (balance : m 44=(budget:ℤ)) (request : Work.requested A setup=fee) (enough : fee ≤ budget) (outCash : ℕ) (sub : budget-fee=outCash) (phase : ℤ) (tag : m 65=phase) :
    ∃ v i, Steps A.w (.seq Machine.query (BodyText.budget s)) m v i ∧ i ≤ 199 ∧ SameOutside (Work.writes A) m v ∧
      Bank.Live A v ∧ v 3=1 ∧ v 66=0 ∧ v 44=(outCash:ℤ) ∧ v 65=phase ∧
      ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 66 → v r.val=m r.val := by
  obtain ⟨v,i,pay,ic,f,p,go,bal,status,same⟩ := Work.steps s ad guard A call sz setup m live mode budget balance
  rw [request] at go bal status
  have eqs := approved budget fee enough
  exact ⟨_,_,pay,ic,f,p,go.trans eqs.1,status.trans eqs.2.1,bal.trans (congrArg (fun v : ℕ => (v:ℤ)) (eqs.2.2.trans sub)),
    (same 65 (by decide) (by decide) (by decide)).trans tag,same⟩

private theorem initial_fee (A : Instance) : Work.requested A true = Costs.setupFee A := by
  unfold Work.requested Costs.setupFee; exact ite_eq_left (rfl : true=true)

private theorem enough (A : Instance) (fit : A.req.listsFit) : Costs.setupFee A ≤ Wcap A.n A.a.S := by
  unfold Costs.setupFee
  exact @setupFee_le A.n A.a.S A.xs.length A.ys.length fit.1 fit.2

private theorem paid (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code)
    (A : Instance) {red} (call : A.callable red) (sz : A.size) (m : Memory)
    (state : NonemptyStart.Output A.a A.w A.d A.level A.xs A.ys m) :
    ∃ v i, Steps A.w (.seq Machine.query (BodyText.budget s)) m v i ∧ i ≤ 199 ∧ SameOutside (Work.writes A) m v ∧
      Bank.Live A v ∧ v 3=1 ∧ v 66=0 ∧ v 44=(balance A:ℤ) ∧ v 65=1 ∧
      ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 66 → v r.val=m r.val := by
  have fit := A.req.listsFit_of_domain red call.1
  exact funded s ad guard A call sz true m (Bank.start call sz state) state.phase (Wcap A.n A.a.S) (Costs.setupFee A)
    state.price.budget (initial_fee A) (enough A fit) (balance A) rfl 1 state.phase

theorem steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code)
    (A : Instance) {red} (call : A.callable red) (sz : A.size) (m : Memory)
    (state : NonemptyStart.Output A.a A.w A.d A.level A.xs A.ys m) :
    ∃ u k, Steps A.w (BodyText.body s) m u k ∧
      k+3 ≤ Costs.setupBound A+Costs.row A*(A.xs.length-(rest A A.xs).length+1) ∧
      SameOutside (footprint A.w) m u ∧ Cursor.SearchResult A [] A.xs [] (balance A) u := by
  have fit := A.req.listsFit_of_domain red call.1
  obtain ⟨v,i,pay,ic,f,paid,begin,clear,money,phase,same⟩ := paid s ad guard A call sz m state
  obtain ⟨z,j,build,jc,g,live,table⟩ := indexed s A call sz v paid begin phase
  have high := A.w.above
  have reg : 256 < A.w.hi := by have := live.packet.room; omega
  have bh : A.w.ptr ≤ A.b := by dsimp [Instance.b,Frame.start]; omega
  have bp : A.b+31 = A.base := rfl
  have low (a : ℕ) (small : a < 100) (n3 : a ≠ 3) : z a = v a := g a (by
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or,show ctl=256 from rfl]
    exact ⟨fun h => by have q := SetupTable.inside A _ h; simp only [Finset.mem_Icc] at q; omega,n3,by omega⟩)
  have z66 := (low 66 (by decide) (by decide)).trans clear
  have saved (r : Reg) (mem : r ∈ Machine.savedRegs) (r3 : r.val ≠ 3) (n44 : r.val ≠ 44) (n66 : r.val ≠ 66)
      (lo : r.val < 100) := (low _ lo r3).trans (same r mem n44 n66)
  obtain ⟨nx,_,five,mode,path⟩ := Next.setup_path z z66 (live.pins 12 (by decide))
    ((low 65 (by decide) (by decide)).trans phase) reg
  let t := (evalBlock Next.head z).update 65 0
  let D : Finset ℕ := {4,5,24,65}
  have Dsmall : D ⊆ StartBank.writes := by decide
  have pk := StartBank.packet live.packet (nx.mono Dsmall)
  have pn := Bank.pins_keep live.pins nx (by decide)
  have wds := Bank.widths_keep live.widths nx (by
    intro r hr hd
    have pin : (Machine.savedRegs.map Fin.val).toFinset ∩ D ⊆ {65} := by decide
    have r65 := Finset.mem_singleton.mp (pin (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),hd⟩))
    rw [r65,mode]; exact Nat.zero_le _)
  have empty := state.clear 63 (by decide)
  have c : Cursor.Carry A [] (balance A) t :=
    ⟨⟨pk,pn,wds⟩,Cursor.same_table nx Dsmall table,Buffer.empty A t,
      (nx 44 (by decide)).trans ((low 44 (by decide) (by decide)).trans money),
      (nx 63 (by decide)).trans ((saved 63 (by decide) (by decide) (by decide) (by decide) (by decide)).trans empty),
      mode,(nx 66 (by decide)).trans z66⟩
  have ptr := (nx 55 (by decide)).trans ((saved 55 (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.lists.left)
  have len := (nx 56 (by decide)).trans ((saved 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.lists.leftCount)
  obtain ⟨y,k,seek,kc,fy,future⟩ := Cursor.seek A [] A.xs [] (balance A) (by simp) call sz t c
    (by simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]; exact ptr) len five
  have run := Sequence.transport (BodyText.grouped s) (pay.seq (build.seq (path y k seek)))
  have cf := A.child_fit sz
  have wB := GuardRound.parent_subset A.b bh (A.split sz fit.2).2.2.2.2.1 cf.1 (cf.1.symm ▸ cf.2.2)
  have subBank : StartBank.writes ⊆ footprint A.w :=
    (by decide : StartBank.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  have fw : Work.writes A ⊆ footprint A.w := Finset.union_subset ((by decide : {25,ctl} ⊆ StartBank.writes).trans subBank)
    (Finset.union_subset wB ((by decide : GuardBranches.workWrites ⊆ Finset.range 258).trans Finset.subset_union_left))
  have blk : SetupTable.writes A ∪ {3,ctl} ⊆ footprint A.w := Finset.union_subset (SetupTable.footprint_fit A sz fit.2)
    ((by decide : {3,ctl} ⊆ Finset.range 258).trans Finset.subset_union_left)
  have all := (f.mono fw).trans ((g.mono blk).trans ((nx.mono (Dsmall.trans subBank)).trans
    (fy.mono ((by decide : insert 69 Seek.writes ⊆ StartBank.writes).trans subBank))))
  refine ⟨_,_,run,?_,all.update (by simp [footprint,show ctl=256 from rfl]) 1,Cursor.search_control future⟩
  change i+(j+(k+8))+3 ≤ _
  unfold Costs.setupBound Costs.row
  omega

end LinftySVP.Layered.Main.Impl.Merge.SetupPass
