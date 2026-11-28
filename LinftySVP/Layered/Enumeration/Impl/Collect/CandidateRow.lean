import LinftySVP.Layered.Enumeration.Impl.Collect.Check
import LinftySVP.Layered.Enumeration.Impl.Collect.Keep
import LinftySVP.Layered.Enumeration.Impl.Collect.Journal
import LinftySVP.Layered.Impl.Basic.Fuel

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Basic Main.Impl.Compose
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

def seedPayload (p : Prices) (a : Input) : List ℤ := 0 :: (seeded a ++ p.handle a)

def updatePayload (p : Prices) (a : Input) (b : Candidate a.B) (x : Vec a.n) : List ℤ :=
  [1] ++ wordsB a.B ++ wordsV b.val ++ wordsV x ++ p.handle a

def updateReply (p : Prices) (a : Input) (b : Candidate a.B) (x : Vec a.n) : List ℤ :=
  wordsV (Main.Model.update b x).val ++ p.handle a

def candidateCells (p : Prices) (a : Input) (w : Window) :=
  footprint w ∪ p.logCells a

def SeedSteps (s : Image) : Prop :=
  ∀ (a : Input) (w : Window) (m : Memory),
    w.hi ≤ (rootWindow a).hi → sized w a 3 (seedPayload s.prices a) →
    PacketData w (seedPayload s.prices a) m →
    Path (s.prices.window a) (candidateCells s.prices a w) seedSet m
      (s.prices.callback.atInput a - 6)
      (fun u => PacketData w (s.prices.handle a) u ∧
        Stored u (s.prices.logBase a) (Small.journalWords a (Journal.seed a)))

def UpdateInput (p : Prices) (a : Input) (w : Window) (j : Journal a.n)
    (b : Candidate a.B) (x : Vec a.n) (F : HProp) : Memory → Prop :=
  holds ((localPre w a 5 (updatePayload p a b x) ∗ journalRep p a j) ∗ F)

def UpdateOutput (p : Prices) (a : Input) (w : Window) (j : Journal a.n)
    (x : Vec a.n) (F : HProp) (ys : List ℤ) : Memory → Prop :=
  holds ((packet w ys ∗ journalRep p a (j.push a.B x)) ∗ F)

def updateBody (s : Image) : Text :=
  .seq (s.invoke .coordinates (by decide) (s.part .coordinates)) (s.part .acceptSet)

def UpdateBodySimulation (s : Image) : Prop :=
  ∀ (a : Input) (w : Window) (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n),
    available s.prices s.base.image.reduction a w (.update j b x) →
    ∀ L, s.limit ≤ L → ∀ F,
      USim (s.prices.window a) L (lowered (updateBody s))
        (UpdateInput s.prices a w j b x F)
        (costed (2*s.prices.callback.atInput a-8) (updateReply s.prices a b x))
        (UpdateOutput s.prices a w j x F)

private theorem local_domain {w : Window} {a : Input} {depth : ℕ} {xs : List ℤ} {h : Heap}
    (pre : localPre w a depth xs h) : HasDomain h (footprint w) :=
  packet_domain pre.2

private theorem virgin_domain {p : Prices} {a : Input} {h : Heap}
    (vir : virgin p a h) : HasDomain h (p.logCells a) := by
  obtain ⟨u,rfl⟩ := vir; intro i; by_cases hi : i ∈ p.logCells a <;> simp [Heap.slice,hi]

private theorem ctrl_candidate (p : Prices) (a : Input) (w : Window) :
    ctl ∈ candidateCells p a w := Finset.mem_union_left _ (bankSubset w (by decide))

private theorem ctrl_keeps_packet {w xs m} (p : PacketData w xs m) :
    PacketData w xs (m.update ctl 1) :=
  packet_stable p (SameOutside.update_singleton _ _ _) (fun i h => by
    have := w.above; simp only [control_eq, Finset.mem_singleton]; omega)

private theorem ctrl_keeps_log {p : Prices} {a : Input} {m : Memory} {xs : List ℤ}
    (h : Stored m (p.logBase a) xs) : Stored (m.update ctl 1) (p.logBase a) xs := fun i hi => by
  have above : 256 < p.logBase a := by unfold Prices.logBase cap; omega
  simpa only [Finsupp.update_apply,if_neg (show p.logBase a+i ≠ ctl by rw [control_eq]; omega)] using h i hi

private theorem keep_frame {s : Image} {a : Input} {w : Window} {j : Journal a.n} {m u : Memory}
    (frame : SameOutside (footprint w) m u) (out : PacketData w (s.prices.handle a) u)
    {F : HProp} (pre : holds ((localPre w a 2 (2::s.prices.handle a) ∗ journalRep s.prices a j) ∗ F) m) :
    holds ((packet w (s.prices.handle a) ∗ journalRep s.prices a j) ∗ F) u := by
  rw [sep_assoc] at pre ⊢
  exact replaceSlice pre (fun _ h => local_domain h) frame out.packet

private def keepRealization (s : Image) (inst : collectCode.Installed s)
    (cover : Covers s.prices needCandidate) (a : Input) (w : Window) (j : Journal a.n)
    (ok : available s.prices s.base.image.reduction a w (.keep j)) :
    Realization s.candidateText (port s.prices s.base.image.reduction a w (.keep j))
      (s.prices.window a) (fun _ => s.prices.handle a) (fun _ => s.prices.callback.atInput a) where
  ceiling := 71
  paths m entry := by
    obtain ⟨_,h⟩ := entry
    change holds (localPre w a 2 (2::s.prices.handle a) ∗ journalRep s.prices a j) m at h
    have pk := packetData (holds_mono (fun _ h => h.2) (holds_left h))
    obtain ⟨u,run,frame,out⟩ := keep_path inst ok.1 pk
    exact ⟨u,71,run,le_rfl,fun _ _ hf =>
      ⟨keep_frame frame out hf,(by decide : 71 ≤ 10001).trans (candidateFee_min s.prices cover a)⟩⟩

private theorem seed_path (s : Image) (inst : collectCode.Installed s)
    (cover : Covers s.prices needCandidate) (core : SeedSteps s)
    {a : Input} {w : Window} {m : Memory} (hi : w.hi ≤ (rootWindow a).hi)
    (size : sized w a 3 (seedPayload s.prices a))
    (pk : PacketData w (seedPayload s.prices a) m) :
    Path (s.prices.window a) (candidateCells s.prices a w) s.candidateText m
      (s.prices.callback.atInput a)
      (fun u => PacketData w (s.prices.handle a) u ∧
        Stored u (s.prices.logBase a) (Small.journalWords a (.seed a))) := by
  have above := w.above; have room := pk.room; have high := globalHi s.prices a hi
  have ctrl : ctl < (s.prices.window a).hi := by rw [control_eq]; omega
  obtain ⟨t,mode,ft,dat,flag,_⟩ := mode_path (p := s.prices) (mode := 0) (by decide) hi pk
  obtain ⟨u,k,body,paid,fu,out,log⟩ := core a w t hi size dat
  have min := candidateFee_min s.prices cover a
  have run : Steps (s.prices.window a) s.candidateText m (u.update ctl 1) (3+(1+k+2)) := by
    unfold Image.candidateText; rw [inst.2.1]
    exact mode.seq (Steps.ifFalse (r := 5) (by simp [flag]) ctrl (flag ▸ (Nat.zero_le _ : bits 0 ≤ _)) body)
  exact ⟨_,_,run,by omega,((ft.mono ((bankSubset w).trans Finset.subset_union_left)).trans fu).update (ctrl_candidate ..) _,
    ctrl_keeps_packet out,ctrl_keeps_log log⟩

private def seedRealization (s : Image) (inst : collectCode.Installed s)
    (cover : Covers s.prices needCandidate) (R : ResourceBounds s.prices s.base)
    (core : SeedSteps s) (a : Input) (w : Window)
    (ok : available s.prices s.base.image.reduction a w .seed) :
    Realization s.candidateText (port s.prices s.base.image.reduction a w .seed)
      (s.prices.window a) (fun _ => s.prices.handle a) (fun _ => s.prices.callback.atInput a) where
  ceiling := s.prices.callback.atInput a
  paths m he := by
    obtain ⟨_,h⟩ := he
    change holds (localPre w a 3 (seedPayload s.prices a) ∗ virgin s.prices a) m at h
    obtain ⟨f,fit,pk⟩ := holds_left h
    obtain ⟨u,k,run,paid,frame,out,log⟩ := seed_path s inst cover core ok.1 fit (packetData ⟨f,pk⟩)
    refine ⟨u,k,run,paid,fun _ F hf => ⟨?_,paid⟩⟩
    change holds ((localPre w a 3 (seedPayload s.prices a) ∗ virgin s.prices a) ∗ F) m at hf
    apply replaceSlice hf (fun _ h => sep_domain (fun _ => local_domain) (fun _ => virgin_domain) h) frame
    exact slice_sep (logDisjoint ok.1) out.packet (seed_rep_of_words s R a log)

theorem update_rep_from_words (s : Image) (R : ResourceBounds s.prices s.base)
    {a : Input} {w : Window} {j : Journal a.n} {b : Candidate a.B} {x : Vec a.n}
    {m u : Memory} {F : HProp}
    (ok : available s.prices s.base.image.reduction a w (.update j b x))
    (input : UpdateInput s.prices a w j b x F m)
    (frame : SameOutside (candidateCells s.prices a w) m u)
    (out : PacketData w (updateReply s.prices a b x) u)
    (log : Stored u (s.prices.logBase a) (Small.journalWords a (j.push a.B x))) :
    UpdateOutput s.prices a w j x F (updateReply s.prices a b x) u := by
  obtain ⟨d,old⟩ := holds_right (holds_left input)
  exact replaceSlice input (fun _ hh => sep_domain (fun _ => local_domain) (fun _ => Small.journal_domain) hh) frame
    (slice_sep (logDisjoint ok.1) out.packet (push_rep_of_words R ok.2.2.1 old ok.2.2.2.2 log))

private theorem ctrl_keeps_output {p : Prices} {a : Input} {w : Window} {j : Journal a.n}
    {x : Vec a.n} {F : HProp} {ys : List ℤ} {m : Memory}
    (h : UpdateOutput p a w j x F ys m) :
    UpdateOutput p a w j x F ys (m.update ctl 1) := by
  change holds ((packet w ys ∗ journalRep p a (j.push a.B x)) ∗ F) m at h
  rw [sep_assoc] at h
  have post := replaceSlice h (fun _ => packet_domain)
    ((SameOutside.refl _ _).update (bankSubset w (by decide)) _)
    (ctrl_keeps_packet (packetData (holds_left h))).packet
  rwa [← sep_assoc] at post

private theorem updatePrefix_usim (s : Image) (cover : Covers s.prices needCandidate)
    (body : UpdateBodySimulation s) {a : Input} {w : Window}
    {j : Journal a.n} {b : Candidate a.B} {x : Vec a.n}
    (ok : available s.prices s.base.image.reduction a w (.update j b x))
    (L : ℕ) (hl : s.limit ≤ L) (F : HProp) :
    USim (s.prices.window a) L (lowered s.candidateText) (UpdateInput s.prices a w j b x F)
      (costed (2*s.prices.callback.atInput a) (updateReply s.prices a b x))
      (UpdateOutput s.prices a w j x F) := by
  let p := s.prices; let W := p.window a; let cb := p.callback.atInput a
  let input := UpdateInput p a w j b x F
  let mid := fun m => input m ∧ m 5 = 1 ∧ m 6 = 1
  let ready := fun m => input m ∧ m 5 = 0
  let reply := updateReply p a b x; let post := UpdateOutput p a w j x F
  let branch := (.ifPos 5 (s.part .keepSet) (updateBody s) : Text)
  have above := w.above; have fg := globalHi p a ok.1
  have wide : 257 < W.hi := (show 258 ≤ (rootWindow a).hi by change 258 ≤ cap a.n a.S; unfold cap; omega).trans (Image.windowBounds p a).1
  have ctrl : ctl < W.hi := by rw [control_eq]; omega
  have mode : USim W L (lowered (block modeOps)) input (costed 3 ()) (fun _ => mid) := by
    refine (USim.ofPath () fun m (h : input m) => ?_).imp (fun _ h => h) (fun _ _ _ h => h.2)
    change holds ((localPre w a 5 (updatePayload p a b x) ∗ journalRep p a j) ∗ F) m at h
    rw [sep_assoc] at h; obtain ⟨d,fit,pk⟩ := holds_left h
    obtain ⟨u,run,frame,pkt,h5,h6⟩ := mode_path (p := p) (mode := 1) (by decide) ok.1 (packetData ⟨d,pk⟩)
    have keep := replaceSlice h (fun _ h => local_domain h) (frame.mono (bankSubset w))
      (Q := localPre w a 5 (updatePayload p a b x)) ⟨fit,pkt.packet⟩
    rw [← sep_assoc] at keep
    exact ⟨u,3,run,le_rfl,keep,h5,h6⟩
  have sub : USim W L (lowered (.atom (.sub 5 5 6))) mid (costed 1 ()) (fun _ => ready) := by
    refine (USim.ofPath () fun m (h : mid m) => ?_).imp (fun _ h => h) (fun _ _ _ h => h.2)
    obtain ⟨h,r5,r6⟩ := h
    have safe : safeOp W m ((Named.Op.sub (5 : Fin 256) 5 6).lower bank 0) := by collect_eval [r5,r6]
    have path : Steps W (.atom (.sub 5 5 6)) m (m.update 5 0) 1 := by
      simpa [Named.Op.lower,regAddr,Op.eval,r5,r6] using
        Steps.atom (Named.Op.sub (5 : Fin 256) 5 6) (by intro d e; cases e) safe
    change holds ((localPre w a 5 (updatePayload p a b x) ∗ journalRep p a j) ∗ F) m at h
    rw [sep_assoc] at h; obtain ⟨d,fit,pk⟩ := holds_left h
    have old := packetData ⟨d,pk⟩
    have new := packet_stable old (SameOutside.update_singleton m 5 0) (fun i hi => by
      have := old.room; rcases hi with e | e | e | e | h <;> simp only [Finset.mem_singleton] <;> omega)
    have keep := replaceSlice h (fun _ h => local_domain h)
      ((SameOutside.refl _ _).update (bankSubset w (by decide)) _)
      (Q := localPre w a 5 (updatePayload p a b x)) ⟨fit,new.packet⟩
    rw [← sep_assoc] at keep
    exact ⟨_,1,path,le_rfl,keep,by simp⟩
  have inner := (body a w j b x ok L hl F).imp (Pre' := ready) (fun _ h => h.1) (fun _ _ _ h => h)
  have off := (USim.ifFalse (r := 5) (x := s.part .keepSet) (z := updateBody s)
    (fun m (h : ready m) => by change ¬0 < m 5; simp [h.2]) ctrl
    (fun m (h : ready m) => by change bits (m 5) ≤ _; rw [h.2]; exact Nat.zero_le _) inner).imp
      (fun _ h => h) (fun _ _ _ ⟨_,h,e⟩ => e ▸ ctrl_keeps_output h)
  have second' : USim W L (lowered (.seq (.atom (.sub 5 5 6)) branch)) mid _ post :=
    sub.bind (fun _ _ _ _ _ => rfl) (fun _ _ => off)
  have result := mode.bind (fun _ _ _ _ _ => rfl) (fun _ _ =>
    USim.ifTrue (r := 5) (z := s.part .seedSet)
      (fun m (h : mid m) => by change 0 < m 5; simp [h.2.1]) ctrl
      (fun m (h : mid m) => by change bits (m 5) ≤ _; rw [h.2.1]; exact addressWord W (n := 1) (by omega))
      second')
  have hcb : 10001 ≤ cb := candidateFee_min p cover a
  have model : (costed 3 ()).bind (fun _ => Comp.pay 1
      ((costed 1 ()).bind (fun _ => Comp.pay 3 (costed (2*cb-8) reply)))) =
      costed (2*cb) reply := by
    simp [costed,show (2*cb-8)+3+1+1+3 = 2*cb by omega,Nat.add_assoc]; congr 2 <;> omega
  rwa [model] at result

private def updateContract (s : Image) (cover : Covers s.prices needCandidate)
    (body : UpdateBodySimulation s) (a : Input) (w : Window)
    (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n)
    (ok : available s.prices s.base.image.reduction a w (.update j b x)) :
    ∃ B, Halts ctl (lowered s.candidateText)
      (port s.prices s.base.image.reduction a w (.update j b x)).entry B := by
  obtain ⟨B,run⟩ := updatePrefix_usim s cover body ok s.limit le_rfl emp
  refine ⟨B,fun st h live => ?_⟩
  obtain ⟨u,h⟩ := h
  cases u
  change holds (localPre w a 5 (updatePayload s.prices a b x) ∗ journalRep s.prices a j) st.mem at h
  exact (run st (by simpa only [UpdateInput,sep_emp] using h) live).2

private def updateCertificate (s : Image) (cover : Covers s.prices needCandidate)
    (body : UpdateBodySimulation s) (a : Input) (w : Window)
    (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n)
    (ok : available s.prices s.base.image.reduction a w (.update j b x)) :
    Certificate s.candidateText (port s.prices s.base.image.reduction a w (.update j b x)) :=
  let stop := updateContract s cover body a w j b x ok
  ⟨canon stop.choose_spec,stop.choose,fun _ _ => le_rfl⟩

private theorem updateRefines (s : Image) (cover : Covers s.prices needCandidate)
    (body : UpdateBodySimulation s) (a : Input) (w : Window)
    (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n)
    (ok : available s.prices s.base.image.reduction a w (.update j b x))
    (L : ℕ) (hl : s.limit ≤ L) :
    Contract (updateCertificate s cover body a w j b x ok) (s.prices.window a) L := by
  unfold updateCertificate
  exact Sim.toRefines (updateContract s cover body a w j b x ok).choose_spec
    (fun x _ h => ⟨x,h⟩) (fun y m h => packet_unique w y m (holds_left h))
    (fun x st F h live => ((updatePrefix_usim s cover body ok L hl F).choose_spec st h live).1)

def candidateRowOf (s : Image) (inst : collectCode.Installed s)
    (cover : Covers s.prices needCandidate) (R : ResourceBounds s.prices s.base)
    (seed : SeedSteps s) (update : UpdateBodySimulation s) : s.Row .candidateSet where
  certificate a w q ok := by
    cases q with
    | seed => exact (seedRealization s inst cover R seed a w ok).certificate
    | keep j => exact (keepRealization s inst cover a w j ok).certificate
    | update j b x => exact updateCertificate s cover update a w j b x ok
  refines a w q ok L hl := by
    cases q with
    | seed =>
      apply (seedRealization s inst cover R seed a w ok).contract L (fun _ => rfl)
      intro y m h
      exact packet_unique w y m (holds_left h)
    | keep j =>
      apply (keepRealization s inst cover a w j ok).contract L (fun _ => rfl)
      intro y m h
      exact packet_unique w y m (holds_left h)
    | update j b x => exact updateRefines s cover update a w j b x ok L hl

end LinftySVP.Layered.Enumeration.Impl.Collect
