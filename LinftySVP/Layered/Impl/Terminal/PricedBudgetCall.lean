import LinftySVP.Layered.Impl.Terminal.PricedChildren
import LinftySVP.Layered.Impl.Terminal.PendingBudget

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Budget
open Algorithm Structured Model Kit Termination Merge Compose
open private Budget.stable_cell Budget.stage_subset from LinftySVP.Layered.Impl.Terminal.BudgetInvoke

theorem priced_call (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (a : Input) (w : Window) (p : Request a .terminal) (sz : sized w a p.levels p.payload) {m : Memory}
    (left fee dst len : ℕ) (start : Wallet a w p dst len left m) (lw : left ≤ Wcap a.n a.S) (fw : fee ≤ Wcap a.n a.S) :
    let c := childWindow p w (Site.spill p)
    let sp := Frame.spill p w
    sp+3 < c.ptr-1 → c.ptr+4 ≤ w.hi → dst ≤ w.hi → len ≤ w.hi → m 7=c.ptr → m 9=left → m 10=fee →
    ∃ u k, Steps w (firstCall s) m u k ∧ k ≤ guardCost ∧ SameOutside (footprint w) m u ∧ ReturnState p w c dst len left fee m u := by
  intro c sp gap cap dr nr child balance cost
  have hi := w.above
  have before : w.ptr < sp := by dsimp [sp,Frame.spill]; omega
  have top : c.hi=w.hi := by simp [c,childWindow,Window.atOffset]
  have width : c.width=w.width := by simp only [c,childWindow,Window.atOffset]
  have cheap := (payload_fits_word a).trans (sz.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  have values := Merge.work_width a lw fw
  have lword := (values (left : ℤ) (by simp [Request.payload])).trans cheap
  have fword := (values (fee : ℤ) (by simp [Request.payload])).trans cheap
  obtain ⟨t,head,f,staged⟩ := prepare_path (w := w) (c := c) top (by omega) (by omega) (by omega)
    start.base start.breakReg start.top child balance cost lword fword
  have env : (c.env 0).width=(w.env 0).width := by simp [Window.env,top,width]
  have min : 10 ≤ (c.env 0).width := by
    rw [env]; have hd := sz.2
    have pos : 1 ≤ (a.n+a.S+payloadBits a+2)^6 := Nat.one_le_pow _ _ (by omega)
    change 100*(a.n+a.S+payloadBits a+2)^6 ≤ w.width at hd
    simp [Window.env]; omega
  obtain ⟨v,k,run,b,g,parent,br,vtop,tag,rest⟩ := guard_site s ad gd staged (by omega) (by omega) (by omega) top width min
    (env.symm ▸ lword) (env.symm ▸ fword)
  have preserved (j : ℕ) (lo : w.ptr ≤ j) (lt : j < c.ptr-1) : v j=m j :=
    (g j (by simp [footprint,Finset.mem_Ico]; omega)).trans (Budget.stable_cell f lo lt)
  have end_ : sp=w.ptr+p.payload.length+1 := rfl
  have old (j : ℕ) (hj : j ≤ 2) := preserved (sp+j) (by omega) (by omega)
  have info : ReturnInput w c p.payload.length dst len left fee v :=
    ⟨parent,(preserved _ le_rfl (by omega)).trans (Packet.head start.packet),(by change v sp=_; exact (old 0 (by decide)).trans start.child),
      (by change v (sp+1)=_; exact (old 1 (by decide)).trans start.incumbent),(by change v (sp+2)=_; exact (old 2 (by decide)).trans start.sizeReg),tag,rest⟩
  obtain ⟨u,j,receive,pay,h,dst',size',status,flag,rem⟩ := receive_path (w := w) info (by change sp+3 < c.ptr; omega) (by omega)
    (Rank.address_word w dr) (Rank.address_word w nr) lword
  change SameOutside (insert (sp+3) bankWrites) v u at h
  have keep (i : ℕ) (lo : w.ptr ≤ i) (ne : i≠sp+3) := h i (by simp [bankWrites,show ctl=256 by rfl,ne]; omega)
  have parentFrame : footprint c ⊆ footprint w := by
    intro i ci; simp only [footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at ci ⊢; omega
  have retFrame : insert (sp+3) bankWrites ⊆ footprint w := by
    intro i h; simp [bankWrites,show ctl=256 by rfl] at h; simp [footprint]; omega
  rw [firstCall,Image.invoke,own.prepareBudget,own.receiveBudget]
  refine ⟨u,_,head.seq (run.seq receive),by unfold guardCost; omega,
    ((f.mono (Budget.stage_subset (by omega) cap)).trans (g.mono parentFrame)).trans (h.mono retFrame),⟨?_,?_,rem,dst',size',status,flag,
      (h 0 (by simp [bankWrites,show ctl=256 by rfl])).trans parent,(h 1 (by simp [bankWrites,show ctl=256 by rfl])).trans br,
      (h 2 (by simp [bankWrites,show ctl=256 by rfl])).trans (vtop.trans (congrArg Nat.cast top))⟩⟩
  · intro i ix; have lb : w.ptr+i < sp := by simp only [List.length_cons] at ix; omega
    exact (keep _ (by omega) (by omega)).trans ((preserved _ (by omega) (by omega)).trans (start.packet i ix))
  · intro i a b ne; exact (keep i (by omega) ne).trans (preserved _ (by omega) b)

end LinftySVP.Layered.Main.Impl.Terminal.Budget
