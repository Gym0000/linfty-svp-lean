import LinftySVP.Layered.Impl.Terminal.FirstReportHalts

/-! The deterministic budget call and the first live report branch share the
same physical return as the C11 simulation. The C2 arm is skipped in phase 0. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose Directory
open private Termination.combine Termination.enlarge Termination.envelope from LinftySVP.Layered.Impl.Terminal.RawPath

private def flatDet : Text → Bool
  | .skip => true | .atom op => noCoin op
  | .seq a b | .ifPos _ a b => flatDet a && flatDet b
  | .whilePos .. => false

private theorem flat_run (t : Text) (h : flatDet t=true) (m : Memory) :
    ∃ u k, RawPath t m u k ∧ k ≤ (lowered t).size := by
  induction t generalizing m with
  | skip => exact ⟨_,_,.skip m,le_rfl⟩
  | atom op => exact ⟨_,_,.atom m op (by intro i; cases op <;> simp_all [flatDet,noCoin,Named.Op.lower]),le_rfl⟩
  | seq a b ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,k,x,xb⟩ := ih x m; obtain ⟨u,j,y,yb⟩ := jh y v
    exact ⟨u,_,x.seq y,Nat.add_le_add xb yb⟩
  | ifPos r a b ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    by_cases pos : 0 < m r.val
    · obtain ⟨v,k,p,bnd⟩ := ih x m
      exact ⟨v,_,.yes pos p,by change 1+k ≤ (lowered a).size+(lowered b).size+3; omega⟩
    · obtain ⟨v,k,p,bnd⟩ := jh y m
      exact ⟨_,_,.no pos p,by change 1+k+2 ≤ (lowered a).size+(lowered b).size+3; omega⟩
  | whilePos => contradiction

private theorem sim_post {w e : Window} {L k : ℕ} {st : State} {t : Text} {α : Type} {law : Comp α} {post : α → Memory → Prop}
    {u : Memory} (path : Steps e t st.mem u k) (sim : CallSim.SimAt w L t st law post) : ∃ v, post v u := by
  obtain ⟨joint,stop,_,hf,_,_⟩ := sim
  obtain ⟨d,s,h⟩ := Bounded.path st (by obtain ⟨_,p⟩ := stop; exact p.live) path le_rfl (P := fun m => m=u) rfl
  have eqn := StopsAt.unique (show StopsAt ctl (lowered t) st d from ⟨k,s⟩) stop
  obtain ⟨z,hz⟩ := joint.support_nonempty
  exact ⟨z.2,(h z.1 (eqn.symm ▸ (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩)) ▸ hf z hz⟩

def firstCall (s : Image) := s.invoke .reportBudget (s.part .guard)
def livePart (s : Image) := Image.whenLive (.seq (s.part .terminalReport) (Image.whenLive (s.invoke .reportUpdate (s.part .candidate))))

theorem budget_path (s : Image) (own : Installed s) (ad : Adapters.Installed s) (g : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (b : Candidate a.B) (hc : s.available r (.terminal d z xs ys b) w)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) (m : Memory)
    (ready : Layout.GuardReady a w d z xs ys b m) :
    ∃ (u : Memory) (k : ℕ) (env : Window), Steps env (firstCall s) m u k ∧ k ≤ (lowered budgetText).size ∧
      AfterFirst a w d z xs ys b u := by
  obtain ⟨u,k,raw,cap⟩ := flat_run budgetText (by decide) m
  obtain ⟨e,p⟩ := raw.realize
  have actual : Steps e (firstCall s) m u k := by rw [firstCall,budget_text s own ad g]; exact p
  let st : State := {pc := 0,mem := m,time := 0,peak := 0,halted := false}
  have owner : holds (CallSim.Owned w ∗ emp) st.mem := by rw [sep_emp]; exact ⟨footprint w,m,rfl⟩
  have h := Bootstrap.original_invoke s own r sm (Children.budget s ad g r sm) a w d z xs ys b hc size s.limit le_rfl st rfl emp owner ready
  obtain ⟨_,ret,flag,status,_⟩ := sim_post (st := st) actual h
  exact ⟨u,k,e,actual,cap,m,ready,ret,flag,status⟩

def BeforeNext (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (b : Candidate a.B)
    (u : Memory) : Prop :=
  let s := Frame.spill (.terminal (a := a) d z xs ys b) w
  let A := Layout.areas s a.n xs.length ys.length
  ∃ v, AfterFirst a w d z xs ys b v ∧ SameOutside (reportChanges s a.n xs.length ys.length) v u ∧
    u 3=0 ∧ u 25=0 ∧ sorted s A.records A.sortTemp A.masks a.n (xs.length+ys.length) d.gamma.p u

theorem live_part_path (s : Image) (own : Installed s) {a w r d z xs ys b m}
    (paid : AfterFirst a w d z xs ys b m) (hc : s.available r (.terminal d z xs ys b) w)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) :
    ∃ (u : Memory) (k : ℕ) (env : Window), Steps env (livePart s) m u k ∧ k ≤ directoryFuel a (xs.length+ys.length)+23 ∧
      BeforeNext a w d z xs ys b u := by
  obtain ⟨v,k,e,run,bnd,fr,zero,status,sort⟩ := paid_report paid hc.1.2.1 hc.1.2.2 size
  obtain ⟨_,he,_,we⟩ := Termination.combine w e
  have R := Termination.enlarge run he we
  let big := Termination.envelope (max w.hi e.hi) (max w.width e.width)
  have high : ctl < big.hi := by change 256 < max w.hi e.hi+258; omega
  let u := v.update ctl 1
  have upd := Steps.ifFalse (r := (3 : Fin 256)) (a := s.invoke .reportUpdate (s.part .candidate))
    (by change ¬0 < v 3; omega) high (by change bits (v 3) ≤ _; rw [zero]; exact Nat.zero_le _) (Steps.skip _ v)
  have active : m 3=1 := by obtain ⟨_,_,_,x,_⟩ := paid; exact x
  have pos : 0 < m 3 := by omega
  have wt : bits (m 3) ≤ (big.env 0).width := by rw [active]; exact Merge.Rank.address_word big (by change 1 ≤ big.hi; change 256 < big.hi at high; omega)
  rw [show livePart s=Image.whenLive (.seq terminalReport (Image.whenLive (s.invoke .reportUpdate (s.part .candidate)))) from by simp [livePart,own.report]]
  have packet := Steps.ifTrue (r := (3 : Fin 256)) (b := .skip) pos high wt (R.seq upd)
  refine ⟨u,_,_,packet,by omega,m,paid,fr.update (by simp [reportChanges]) 1,?_,?_,?_⟩
  · simpa [u,Finsupp.update_apply,show ctl=256 by rfl] using zero
  · simpa [u,Finsupp.update_apply,show ctl=256 by rfl] using status
  · let p := Request.terminal (a := a) d z xs ys b
    let h := Frame.spill p w
    let A := Layout.areas h a.n xs.length ys.length
    rcases sort with ⟨keys,mask,x,y,side,cs,cb,pairs,masks⟩
    have above := w.above
    have lo : 257 < h := by dsimp [h,Frame.spill]; omega
    obtain ⟨sa,sb,sc,_⟩ := buffer_bounds h a.n xs.length ys.length
    change h+44 ≤ A.records at sa
    change A.records+2*_=A.sortTemp at sb
    change A.sortTemp+2*_=A.masks at sc
    change Sort.Sides A.records A.sortTemp x y at side
    have high : 256<x := by rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have keep (i : ℕ) (h : 256 < i) : u i=v i := by simp [u,Finsupp.update_apply,show ctl=256 by rfl,show i≠256 by omega]
    exact ⟨keys,mask,x,y,side,(keep (h+14) (by omega)).trans cs,(keep (h+31) (by omega)).trans cb,
      pairs.keep (fun i hi _ => keep i (by omega)),fun i => (keep (A.masks+i.val) (by omega)).trans (masks i)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
