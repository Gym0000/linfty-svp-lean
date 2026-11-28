import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Tail

/-! The first pass pays for the directory and enters the ordinary scan.
The empty packet takes the loop's zero branch with its original incumbent. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination Moments
open Main.Impl.Terminal.Execution Main.Impl.Terminal.Termination.ScanPacket
open Directory Directory.ModelGroups Seek
open private Bootstrap.packed from LinftySVP.Layered.Impl.Terminal.OriginalBudget

def initialEvents (x : ScanPacket) :=
  (groupsOf x).flatMap (Events.forGroup x)

def initialFee (x : ScanPacket) := (1+x.left.length+x.right.length)*x.fee

theorem initialFee_total (x : ScanPacket) : initialFee x = (1+x.total)*x.fee := by
  simp only [initialFee,ScanPacket.total,Nat.add_assoc]

/-- The legacy start has run in the shortened window. -/
structure FirstReady (s : Image) (x : ScanPacket) (F : HProp) (J : Journal x.a.n) (m : Memory) : Prop where
  packet : PacketData x.w x.req.payload m
  regs : Start.Ready x.w x.a.n x.left.length x.right.length (wordsV x.original.val) m
  own : Owns x.w (frameOf s x F J) m

/-- On an empty scan the incumbent is still in the input packet. -/
structure LoopExit (s : Image) (x : ScanPacket) (F : HProp) (b : SearchResult x.a.B)
    (J : Journal x.a.n) (m : Memory) : Prop where
  inc : incumbent x.a b.best
  source : ∃ src, x.w.ptr+2 ≤ src ∧ src+(wordsV b.best.val).length ≤ x.w.hi ∧
    End.Input x.w src (wordsV b.best.val) (tag b) m
  own : Owns x.w (frameOf s x F J) m

private theorem first_positive {x : ScanPacket} (ne : Main.Impl.Terminal.Component.HasEntries x.left x.right) :
    1 < dataWords x.a.n x.left.length x.right.length := by
  have pos : 0 < x.left.length+x.right.length := by
    rcases ne with h|h <;> have := List.length_pos_iff.mpr h <;> omega
  have := Nat.le_mul_of_pos_right (2*x.a.n) pos
  have := x.a.valid.1
  unfold dataWords
  omega

private theorem first_affordable {s : Image} {L x} (c : Ctx s L x) :
    initialFee x ≤ Wcap x.a.n x.a.S := by
  have h := x.req.listsFit_of_domain s.base.image.reduction c.available.1.2.1
  exact Bootstrap.first_reservation x.a.n x.a.S x.left.length x.right.length h.1 h.2

private theorem priced_first_query {s : Image} {L x} (c : Ctx s L x)
    (F : HProp) (J : Journal x.a.n)
    (ne : Main.Impl.Terminal.Component.HasEntries x.left x.right) :
    PSim (s.prices.window x.a) L (lowered terminalQuery)
      (fun (_ : Unit) m => FirstReady s x F J m) (fun _ => Bootstrap.queryBound x.a x.original)
      (fun _ => 0) (fun _ _ u => Owns x.w (frameOf s x F J) u ∧
        Layout.GuardReady x.a x.w x.grid x.center x.left x.right x.original u) := by
  refine PSim.ofPath (Bootstrap.queryBound x.a x.original) fun _ m h => ?_
  obtain ⟨u,k,path,price,frame,ready⟩ := Bootstrap.initial_query h.packet
    c.available.1.2.1 c.sized c.available.1.2.2 (first_positive ne) h.regs.guard
  exact ⟨u,k,enlarge (by have := c.hiG; omega) c.wdG path,price,by simpa using price,
    h.own.step frame,ready⟩

private theorem priced_first_budget {s : Image} {L x} (c : Ctx s L x)
    (F : HProp) (J : Journal x.a.n) :
    PSim (s.prices.window x.a) L (lowered (budgetSearch s))
      (fun (_ : Unit) m => Owns x.w (frameOf s x F J) m ∧
        Layout.GuardReady x.a x.w x.grid x.center x.left x.right x.original m)
      (fun _ => guardCost) (fun _ => 0)
      (fun _ _ u => Owns x.w (frameOf s x F J) u ∧
        AfterFirst x.a x.w x.grid x.center x.left x.right x.original u) := by
  have paid := first_affordable c
  have room := x.budget_room c.sized
  have fit := c.fits
  have gap := fit.spill_limit
  have split := fit.split
  have copy := fit.copy
  have masks := fit.masks
  have low := fit.low
  have raw := budget_callP s c.budget (p := x.req) rfl c.available c.sized
    (by have := c.hiG; omega) c.wdG c.baseLimit (frameOf s x F J)
    (Wcap x.a.n x.a.S) (initialFee x) x.areas.incumbent (2*x.a.n) le_rfl paid
    room.2.1 room.1 (by have := fit.incumbent; omega) fit.width (ι := Unit)
    (fun _ m => Owns x.w (frameOf s x F J) m ∧
      Layout.GuardReady x.a x.w x.grid x.center x.left x.right x.original m) (by
        rintro _ m ⟨own,h⟩
        have child : x.c.ptr=x.s+page x.a.n x.a.S := by
          simp [ScanPacket.c,ScanPacket.s,req,Frame.spill,childWindow,Window.atOffset,Site.spill]
        have inc := h.arena ⟨(1,167),x.areas.incumbent⟩ (by simp [areas,ScanPacket.s,req,Layout.areaBindings])
        have len := h.wire ⟨(2,151),Layout.stride x.a.n⟩ (by simp [Layout.wireBindings])
        exact ⟨own,⟨h.packet.base,h.packet.brkReg,h.packet.top,Bootstrap.packed h.packet,
          child.symm ▸ h.prices.child,inc,len,h.prices.balance⟩,h.child,h.balance,h.amount⟩)
  refine raw.reindex fun _ m h => ⟨(),h,le_rfl,?_⟩
  rintro u ⟨own,ret⟩
  exact ⟨le_rfl,own,m,h.2,ret,
    by simpa [Budget.flag,paid] using ret.flagReg,
    by simpa [Budget.status,paid] using ret.statusReg⟩

private def firstReportBudget (x : ScanPacket) :=
  directoryFuel x.a x.total+23+21*groupSize x (groupsOf x)+102

private def FirstCursor (s : Image) (x : ScanPacket) (F : HProp) (J : Journal x.a.n)
    (u : Memory) : Prop :=
  ∃ (d : Catalog x) (mode : Execution.State x),
    (∀ i, (d.masks i).val = Occurrences.mask x i) ∧
    Head s x d F (initialEvents x) x.original (reserved x.a x.total) J mode u ∧
    21*groupSize x (groupsOf x)+mode.credit ≤ reservation x (groupsOf x) ∧
    (flatten x (groupsOf x)).length = x.total

private theorem priced_first_report {s : Image} {L x} (c : Ctx s L x)
    (F : HProp) (J : Journal x.a.n) (rows : J.rows.length+Wcap x.a.n x.a.S ≤ s.prices.slots x.a) :
    PSim (s.prices.window x.a) L (lowered (.seq (livePart s) terminalNext))
      (fun (_ : Unit) m => Owns x.w (frameOf s x F J) m ∧
        AfterFirst x.a x.w x.grid x.center x.left x.right x.original m)
      (fun _ => firstReportBudget x) (fun _ => 0) (fun _ _ u => FirstCursor s x F J u) := by
  refine PSim.ofPath (firstReportBudget x) fun _ m ⟨own,paid⟩ => ?_
  have dom := c.available.1.2.1
  have wide := c.available.1.2.2
  obtain ⟨mid,k,src,dst,dir,b₁,fr,off,ok,order⟩ :=
    Occurrences.model_report (auxImage s) (auxImage_installed s) x paid c.available c.sized
  obtain ⟨d,data,_,actual,mask,phase,first⟩ := Occurrences.model_wallet x paid c.fits dom fr off ok order
  obtain ⟨_,digits,j,pivot⟩ := Label.terminal_pivot dom.1
  have sorted : d.stream = flatten x (groupsOf x) := actual.trans (actual_groups x j pivot (digits j))
  obtain ⟨u,h,go,b₂,last,live,begins⟩ := checked_opening dom wide c.sized c.fits data phase first ok
  have tail : d.stream.drop 0 = flatten x (groupsOf x) := by simpa only [List.drop_zero] using sorted
  obtain ⟨mode,at_,events,price⟩ :=
    after_begins c.fits live (groupsOf x) (List.Sublist.refl _) tail (sorted ▸ begins)
  have bound : k+h ≤ firstReportBudget x := by
    rw [sorted,lookahead x (groupsOf x) (List.Sublist.refl _)] at b₂
    unfold firstReportBudget
    omega
  have same := (fr.mono (directory_area x c.fits)).trans (last.mono (navigation_area x c.fits))
  have step := enlarge (by have := c.hiG; omega) c.wdG ((steps_livePart (s := s) dir).seq go)
  exact ⟨u,k+h,step,bound,by simpa using bound,d,mode,mask,
    ⟨events,dom.2,live,at_,own.step same,
      (Nat.add_le_add_left (Nat.sub_le _ _) _).trans rows⟩,price,(sorted ▸ d.size)⟩

private theorem first_body {s : Image} {L x} (c : Ctx s L x)
    (F : HProp) (J : Journal x.a.n) (rows : J.rows.length+Wcap x.a.n x.a.S ≤ s.prices.slots x.a)
    (ne : Main.Impl.Terminal.Component.HasEntries x.left x.right) :
    PSim (s.prices.window x.a) L (lowered (loopBody s))
      (fun (_ : Unit) m => FirstReady s x F J m)
      (fun _ => Bootstrap.queryBound x.a x.original+guardCost+firstReportBudget x)
      (fun _ => 0) (fun _ _ u => FirstCursor s x F J u) := by
  have rest := PSim.seq (K := fun (_ : Unit) => guardCost+firstReportBudget x)
    (post := fun _ _ u => FirstCursor s x F J u)
    (priced_first_budget c F J) (priced_first_report c F J rows)
    (fun _ _ _ _ h => ⟨(),h,by rw [Nat.add_zero],fun _ hu => hu⟩)
  have body := PSim.seq (K := fun (_ : Unit) =>
    Bootstrap.queryBound x.a x.original+(guardCost+firstReportBudget x))
    (post := fun _ _ u => FirstCursor s x F J u)
    (priced_first_query c F J ne) rest
    (fun _ _ _ _ h => ⟨(),h,by rw [Nat.add_zero],fun _ hu => hu⟩)
  have charge := Nat.add_assoc (Bootstrap.queryBound x.a x.original) guardCost (firstReportBudget x)
  exact PSim.congr (fun pc => (congrArg (fun t => fragment Main.ctl t pc) (loopBody_lowered s)).symm)
    (congrArg Stmt.size (loopBody_lowered s)).symm
    (body.reindex fun _ _ h => ⟨(),h,charge.ge,fun _ hu => ⟨le_rfl,hu⟩⟩)

/-- Combine uniform fuel bounds over the finitely many directory choices. -/
private theorem psim_finite {w : Window} {L : ℕ} {t : Stmt} {D I : Type}
    [Finite D] {P : D → I → Memory → Prop} {K : I → ℕ} {Q : Memory → Prop}
    (all : ∀ d, PSim w L t (P d) K (fun _ => 0) (fun _ _ u => Q u)) :
    PSim w L t (fun di : D × I => P di.1 di.2) (fun di => K di.2)
      (fun _ => 0) (fun _ _ u => Q u) := by
  classical
  let := Fintype.ofFinite D
  choose fuel hf using all
  refine ⟨Finset.univ.sup fuel,fun ⟨d,i⟩ st hm hl => ?_⟩
  obtain ⟨sim,within⟩ := hf d i st hm hl
  exact ⟨sim,within.mono (Finset.le_sup (f := fuel) (Finset.mem_univ d))⟩

private theorem finite_catalog (x : ScanPacket) : Finite (Catalog x) := by
  let f (d : Catalog x) : (Fin x.total → Fin x.grid.gamma.p) × (Fin x.total → Fin (2^x.a.n)) ×
      ↥({x.areas.records,x.areas.sortTemp} : Finset ℕ) :=
    ⟨d.keys,d.masks,⟨d.src,by simpa using d.buffer⟩⟩
  refine Finite.of_injective f ?_
  rintro ⟨keys,masks,src,ok⟩ ⟨keys',masks',src',ok'⟩ hf
  have hk := congrArg Prod.fst hf
  have hm := congrArg (fun p => p.2.1) hf
  have hs := congrArg (fun p => p.2.2.val) hf
  change keys = keys' at hk
  change masks = masks' at hm
  change src = src' at hs
  subst keys' masks' src'
  rfl

private theorem exit_of_final {s : Image} {L x} (c : Ctx s L x)
    {F : HProp} {E : List (Events.Event x.a.n)} {b : Candidate x.a.B} {cash : ℕ}
    {J : Journal x.a.n} {u : Memory} (h : Final s x F E b cash J u) :
    LoopExit s x F (runBest x E cash b) (runJournal x E cash J) u := by
  have fit := c.fits
  have gap := fit.spill_limit
  have top := fit.parent
  have lo := fit.pre
  have head := fit.head
  have inc := fit.incumbent
  have split := fit.split
  refine ⟨h.1.1,⟨x.areas.incumbent,by omega,?_,h.1.2⟩,h.2⟩
  rw [vector_length]
  omega

private theorem first_loop_nonempty {s : Image} {L x} (c : Ctx s L x)
    (cov : Covers s.prices need) (F : HProp) (J : Journal x.a.n)
    (rows : J.rows.length+Wcap x.a.n x.a.S ≤ s.prices.slots x.a)
    (ne : Main.Impl.Terminal.Component.HasEntries x.left x.right) :
    PSim (s.prices.window x.a) L (lowered (.whilePos 4 (loopBody s)))
      (fun (_ : Unit) m => FirstReady s x F J m)
      (fun _ => initialFee x+runCost x (s.prices.callback.atInput x.a) (initialEvents x) (reserved x.a x.total))
      (fun _ => 0) (fun _ _ u => LoopExit s x F
        (runBest x (initialEvents x) (reserved x.a x.total) x.original)
        (runJournal x (initialEvents x) (reserved x.a x.total) J) u) := by
  let restCost := runCost x (s.prices.callback.atInput x.a) (initialEvents x) (reserved x.a x.total)
  let := finite_catalog x
  have rest := psim_finite (D := Catalog x)
    (I := Execution.State x)
    (P := fun d mode m => (∀ i, (d.masks i).val = Occurrences.mask x i) ∧
      Head s x d F (initialEvents x) x.original (reserved x.a x.total) J mode m)
    (K := fun mode => restCost+mode.credit+3)
    (Q := Final s x F (initialEvents x) x.original (reserved x.a x.total) J) (w := s.prices.window x.a)
    (L := L) (t := lowered (.whilePos 4 (loopBody s))) (by
      intro d
      by_cases masks : ∀ i, (d.masks i).val = Occurrences.mask x i
      · exact (tail_all c cov d masks F _ _ _ _).reindex fun mode m h =>
          ⟨mode,h.2,le_rfl,fun _ hu => ⟨le_rfl,hu⟩⟩
      · exact PSim.of_false fun _ _ h => masks h.1)
  have big := first_positive ne
  refine PSim.whileMore (r := (4 : Fin 256))
    (fun _ m h => by change 0 < m 4; rw [h.regs.guard]; omega) c.reg
    (fun _ m h => ?_) (first_body c F J rows ne) rest ?_
  · change bits (m 4) ≤ _
    rw [h.regs.guard]
    have room := h.packet.room
    change x.w.ptr+x.req.payload.length+1 ≤ x.w.hi at room
    rw [show x.req.payload.length = _ from payload_length x.grid x.center x.left x.right x.original] at room
    have hi := c.hiG
    exact Main.Impl.Merge.Rank.address_word _ (by omega)
  · rintro _ m u hm ⟨d,mode,masks,head,credit,count⟩
    have price := startup_price x count
    refine ⟨(d,mode),⟨masks,⟨head.events,head.inc,data_control c.fits head.live,
      state_control c.fits mode head.at_,
      head.own.step ((SameOutside.refl _ _).update (ctl_owned _) 1),head.rows⟩⟩,
      ?_,fun _ h => exit_of_final c h⟩
    change 3+(Bootstrap.queryBound x.a x.original+guardCost+firstReportBudget x)+
      (restCost+mode.credit+3) ≤ initialFee x+restCost+0
    rw [initialFee_total]
    unfold firstReportBudget
    omega

theorem initialEvents_empty {x : ScanPacket} (left : x.left = []) (right : x.right = []) :
    initialEvents x = [] := by
  have noIds : Search.Terminal.taggedIds (Directory.ModelGroups.L x) (Directory.ModelGroups.R x) = [] := by
    apply List.length_eq_zero_iff.mp
    simp [Search.Terminal.taggedIds,Directory.ModelGroups.L,Directory.ModelGroups.R]
    change x.left.length = 0 ∧ x.right.length = 0
    simp only [left,right,List.length_nil,and_self]
  unfold initialEvents groupsOf Search.Terminal.labelGroups Search.Terminal.groups
  rw [noIds]
  simp only [List.mergeSort_nil,Search.Terminal.runs,List.flatMap_nil]

private theorem first_loop_empty {s : Image} {L x} (c : Ctx s L x)
    (F : HProp) (J : Journal x.a.n) (left : x.left = []) (right : x.right = []) :
    PSim (s.prices.window x.a) L (lowered (.whilePos 4 (loopBody s)))
      (fun (_ : Unit) m => FirstReady s x F J m) (fun _ => initialFee x)
      (fun _ => 0) (fun _ _ u => LoopExit s x F ⟨x.original,none⟩ J u) := by
  have silent (m : Memory) (h : FirstReady s x F J m) : m 4 = 0 := by
    simpa [dataWords,left,right] using h.regs.guard
  refine PSim.whileDone (r := (4 : Fin 256))
    (fun _ m h => by change ¬0 < m 4; rw [silent m h]; decide) c.reg
    (fun _ m h => by change bits (m 4) ≤ _; rw [silent m h]; exact Nat.zero_le _)
    (fun _ _ _ => ?_) ?_
  · have reserve := reserve_small x.a.n x.a.S
    have rate : 1000 ≤ scanReserve x.a.n := by unfold scanReserve; omega
    have bound : x.fee ≤ initialFee x := by rw [initialFee_total]; exact Nat.le_mul_of_pos_left _ (by omega)
    change 16*scanReserve x.a.n ≤ x.fee at reserve
    omega
  · intro _ m h
    let src := Packet.bestPtr x.w x.a.n x.left.length x.right.length
    have lo := Packet.source_room x.w x.a.n x.left.length x.right.length
    have top := (Packet.read h.packet).room
    have fin : End.Input x.w src (wordsV x.original.val) 0 m :=
      ⟨h.regs.base,h.regs.breakReg,h.regs.top,h.regs.source,
        by rw [vector_length]; exact h.regs.count,h.regs.tag,h.regs.words⟩
    exact ⟨c.available.1.2.1.2,⟨src,lo,by rwa [vector_length],end_back fin (by have := x.w.above; omega)⟩,
      h.own.step ((SameOutside.refl _ _).update (ctl_owned _) 1)⟩

theorem first_loop {s : Image} {L x} (c : Ctx s L x)
    (cov : Covers s.prices need) (F : HProp) (J : Journal x.a.n)
    (rows : J.rows.length+Wcap x.a.n x.a.S ≤ s.prices.slots x.a) :
    PSim (s.prices.window x.a) L (lowered (.whilePos 4 (loopBody s)))
      (fun (_ : Unit) m => FirstReady s x F J m)
      (fun _ => initialFee x+runCost x (s.prices.callback.atInput x.a) (initialEvents x) (reserved x.a x.total))
      (fun _ => 0) (fun _ _ u => LoopExit s x F
        (runBest x (initialEvents x) (reserved x.a x.total) x.original)
        (runJournal x (initialEvents x) (reserved x.a x.total) J) u) := by
  by_cases ne : Main.Impl.Terminal.Component.HasEntries x.left x.right
  · exact first_loop_nonempty c cov F J rows ne
  have left : x.left = [] := Classical.byContradiction fun h => ne (Or.inl h)
  have right : x.right = [] := Classical.byContradiction fun h => ne (Or.inr h)
  refine (first_loop_empty c F J left right).reindex fun _ _ hm =>
    ⟨(),hm,Nat.le_add_right ..,fun _ hu => ⟨le_rfl,?_⟩⟩
  simpa only [initialEvents_empty left right,runBest,runJournal] using hu

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
