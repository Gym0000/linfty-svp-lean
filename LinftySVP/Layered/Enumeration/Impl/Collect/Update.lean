import LinftySVP.Layered.Enumeration.Impl.Collect.CoordinateCall
import LinftySVP.Layered.Impl.Basic.Run

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

def prepareFee (a : Input) := 8*(1+2*(a.n*a.n)+2*a.n)+45
def acceptFee (a : Input) := 1000*(a.n+1)

def PrepareCore : Prop :=
  ∀ (p : Prices) (a : Input) (w : Window) (b : Candidate a.B) (x : Vec a.n) (m : Memory),
    w.hi ≤ (rootWindow a).hi → WordBound a (wordsV x) →
    sized w a 5 (updatePayload p a b x) → PacketData w (updatePayload p a b x) m →
    Path (p.window a) (footprint w) prepareCoordinates m (prepareFee a)
      (stagedCoordinateWords p a w b x)

def AcceptCore : Prop :=
  ∀ (s : Image), ResourceBounds s.prices s.base →
    ∀ (a : Input) (w : Window) (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n) (m : Memory),
      available s.prices s.base.image.reduction a w (.update j b x) →
      sized w a 5 (updatePayload s.prices a b x) →
      holds (journalRep s.prices a j) m → CoordinateResult s.prices a w b x m →
      Path (s.prices.window a) (candidateCells s.prices a w) acceptSet m (acceptFee a)
        (fun u => PacketData w (updateReply s.prices a b x) u ∧
          Stored u (s.prices.logBase a) (Small.journalWords a (j.push a.B x)))

private theorem updateFee_bound (p : Prices) (a : Input) (cover : Covers p needCandidate) :
    prepareFee a + enterOps + leaveOps + 10 + acceptFee a + 8 ≤ p.callback.atInput a := by
  have nd : a.n ≤ a.X := by unfold Input.X; omega
  have u : a.n ≤ a.X^2 := nd.trans (Nat.le_self_pow (by decide) _)
  have pr : a.n*a.n ≤ a.X^2 := by simpa only [pow_two] using Nat.mul_le_mul nd nd
  have cb : 10001*a.X^2 ≤ p.callback.atInput a := cover a
  have e : 1 ≤ a.X^2 := Nat.one_le_pow _ _ a.positive
  unfold prepareFee acceptFee enterOps leaveOps; omega

private theorem costed_le_usim {W : Window} {L : ℕ} {t : Text} {P : Memory → Prop}
    {α : Type} {Q : α → Memory → Prop} {a b : ℕ} {x : α}
    (h : USim W L (lowered t) P (costed a x) Q) (le : a ≤ b) :
    USim W L (lowered t) P (costed b x) Q :=
  h.weaken (fun _ h => h) (by rw [Model.costed_value,Model.costed_value]) (fun y k hk => by
    have pair : (y,k) = (x,a) := by simpa [costed] using hk
    cases pair; exact ⟨b,by simp [costed],le⟩) (fun _ _ _ h => h)

theorem updateBody_usim (s : Image) (inst : collectCode.Installed s)
    (covered : Covers s.prices needCandidate) (R : ResourceBounds s.prices s.base)
    (call : s.CallAt .coordinates) (prep : PrepareCore) (accept : AcceptCore)
    : UpdateBodySimulation s := by
  intro a w j b x ok L hl F
  let p := s.prices; let W := p.window a; let J := journalRep p a j
  let C := coordinateChild w (updatePayload p a b x)
  let P := UpdateInput p a w j b x F
  let staged := fun u => Owns w (J ∗ F) u ∧ stagedCoordinateWords p a w b x u
  let returned := fun y u => Owns w (J ∗ F) u ∧ Resumed w C .reportBudget (updatePayload p a b x) [] y u
  let accepted := fun u => Owns w (J ∗ F) u ∧ CoordinateResult p a w b x u
  let out := UpdateOutput p a w j x F; let reply := updateReply p a b x
  let coord := coordinateReply a x; let child := Image.call .coordinates (s.part .coordinates)
  have text : updateBody s = .seq (.seq prepareCoordinates (.seq child receiveCoordinates)) acceptSet := by
    change ((.seq (.seq (s.prepare .coordinates) (.seq child (s.receive .coordinates _))) (s.part .acceptSet)) : Text) = _
    rw [inst.2.2.2.2.1,inst.2.2.2.2.2,inst.2.2.1]; rfl
  rw [text]
  by_cases fit : sized w a 5 (updatePayload p a b x)
  · have prepSim : USim W L (lowered prepareCoordinates) P (costed (prepareFee a) ()) (fun _ => staged) := by
      refine (USim.ofPath () fun m (h : P m) => ?_).imp (fun _ h => h) (fun _ _ _ h => h.2)
      change holds ((localPre w a 5 (updatePayload p a b x) ∗ J) ∗ F) m at h
      rw [sep_assoc] at h
      have h' : holds (packet w (updatePayload p a b x) ∗ (J ∗ F)) m :=
        holds_mono (sep_mono (fun _ h => h.2) (fun _ h => h)) h
      obtain ⟨u,k,run,paid,frame,st⟩ := prep p a w b x m ok.1 ok.2.2.2.2 fit (packetData (holds_left h'))
      exact ⟨u,k,run,paid,(Owns.ofPacket h').step frame,st⟩
    have receiveSim (y : List ℤ) (hy : y ∈ (costed (coordinateCallFee p a) coord).value.support) :
        USim W L (lowered receiveCoordinates) (returned y) (costed 10 ()) (fun _ => accepted) := by
      have e : y = coord := (PMF.mem_support_pure_iff _ _).mp ((Model.costed_value ..) ▸ hy)
      subst y
      refine (USim.ofPath () fun m (h : returned coord m) => ?_).imp (fun _ h => h) (fun _ _ _ h => h.2)
      obtain ⟨u,run,frame,next⟩ := receiveCoordinateReturn b x ok.1 h.2
      exact ⟨u,10,run,le_rfl,h.1.step frame,next⟩
    have acceptSim : USim W L (lowered acceptSet) accepted (costed (acceptFee a) reply) out := by
      refine (USim.ofPath reply (out := out reply) fun m (h : accepted m) => ?_).imp (fun _ h => h) (fun _ _ _ h => h.1 ▸ h.2)
      have h' := h.1.fill (Q := localPre w a 5 (updatePayload p a b x)) ⟨fit,h.2.parent.packet⟩
      obtain ⟨u,k,run,paid,frame,result,words⟩ := accept s R a w j b x m ok fit (holds_left (holds_right h')) h.2
      rw [← sep_assoc] at h'
      exact ⟨u,k,run,paid,update_rep_from_words s R ok h' frame result words⟩
    have unique (y z : List ℤ) (m : Memory) (hy : returned y m) (hz : returned z m) : y = z :=
      (packet_unique C y _ ⟨footprint C,hy.2.packet.packet⟩).symm.trans
        (packet_unique C z _ ⟨footprint C,hz.2.packet.packet⟩)
    have complete := (prepSim.bind (fun _ _ _ _ _ => rfl) (fun _ _ =>
      (coordinateCall_usim s call j b x fit ok L hl F).bind unique receiveSim)).bind (fun _ _ _ _ _ => rfl) (fun _ _ => acceptSim)
    let fee := prepareFee a + coordinateCallFee p a + 10 + acceptFee a
    have bill : ((costed (prepareFee a) ()).bind (fun _ =>
        (costed (coordinateCallFee p a) coord).bind (fun _ => costed 10 ()))).bind
        (fun _ => costed (acceptFee a) reply) = costed fee reply := by simp [costed,fee,Nat.add_assoc]
    rw [bill] at complete
    have total := updateFee_bound p a covered
    exact costed_le_usim complete (by dsimp [p,fee,coordinateCallFee] at total ⊢; omega)
  · exact USim.of_false fun m hm => fit (holds_left (holds_left hm)).choose_spec.1

end LinftySVP.Layered.Enumeration.Impl.Collect
