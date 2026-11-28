import LinftySVP.Layered.Impl.Amplify.Start

/-! One round of C13 between two loop heads, with the actual call contracts. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls

/-! ### Counted laws -/

theorem bind_pay {β γ : Type} (c : Comp β) (k : ℕ) (f : β → Comp γ) :
    (c.bind fun x => Comp.pay k (f x)) = Comp.pay k (c.bind f) := by
  simp [Comp.pay,Comp.bind,Comp.tick,PMF.map_bind,PMF.map_comp,Function.comp_def,Nat.add_left_comm]

theorem pay_bind {β γ : Type} (k : ℕ) (c : Comp β) (f : β → Comp γ) :
    (Comp.pay k c).bind f = Comp.pay k (c.bind f) := Comp.bind_assoc ..

theorem pay_zero {β : Type} (c : Comp β) : Comp.pay 0 c = c := by
  cases c; simp [Comp.pay,Comp.tick,Comp.bind]; exact PMF.map_id _

/-- The basic law of one round. -/
abbrev basicLaw (r : Reduction) (a : Input) := mapC BasicResult.best (basic r a.B a.valid)

def roundCost (a : Input) := (8*len a+30)+13+(16*(a.n*a.n)+32*a.n+57)+13+overhead a.n a.S+(16*a.n+24)

def roundLaw (r : Reduction) (a : Input) (b : Candidate a.B) : Comp (Candidate a.B) :=
  Comp.pay (roundCost a) ((basicLaw r a).bind fun y => Comp.pure (update b y.val))

/-! ### The two calls at an empty spill -/

theorem spill_room (a : Input) : ([] : List ℤ).length+1 ≤ Site.spill (amp a)*page a.n a.S := by
  simp [Site.spill]; exact page_pos a

theorem amp_available (s : Image) (r : Reduction) (a : Input) (w : Window) : s.available r (amp a) w :=
  ⟨⟨trivial,trivial,fun _ hz => seeded_bits a hz⟩,by intro e; cases e⟩

/-- The frozen call contract of `.round` at the empty spill. -/
abbrev roundPort (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) (w : Window) : Protocol :=
  let q := protocol r sm a (child a w) (Request.basic : Request a .basic)
  ⟨Unit,q.Out,fun _ => staged w (child a w) (q.pre () ∗ parked (amp a) w (child a w) []),
    fun y => resumed .round w (child a w) (q.post y ∗ parked (amp a) w (child a w) []),q.decode,
    fun _ => (costed enterOps ()).bind fun _ => (q.model ()).bind fun y => costed leaveOps y⟩

theorem round_comp (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (h : s.CallAt r sm .round) {a : Input} {w : Window} (fr : Frame a w) {L : ℕ} (hL : s.limit ≤ L) :
    Nonempty (Component (s.call .round s.basicText) (roundPort r sm a w) w L) := by
  obtain ⟨_,comps⟩ := h a w (amp a) .basic (amp_available s r a w) fr.sz trivial trivial
    (fun _ hz => seeded_bits a hz) (by intro e; cases e) [] (spill_room a) L hL
  exact comps ()

/-- The frozen call contract of `.roundUpdate` at the empty spill. -/
abbrev updPort (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) (w : Window)
    (b : Candidate a.B) (v : Vec a.n) : Protocol :=
  let q : Request a .candidate := .update b v
  ⟨Unit,List ℤ,fun _ => staged w (child a w) (q.input (child a w) ∗ parked (amp a) w (child a w) []),
    fun y => resumed .roundUpdate w (child a w) (packet (child a w) y ∗ parked (amp a) w (child a w) []),
    readPacket (child a w),
    fun _ => (costed enterOps ()).bind fun _ => (mapC (fun b : Candidate a.B => wordsV b.val)
      (costed (overhead a.n a.S) (update b v))).bind fun y => costed leaveOps y⟩

theorem upd_width {a : Input} {b : Candidate a.B} {v : Vec a.n} (inc : incumbent a b)
    (wv : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) :
    (Request.update b v : Request a .candidate).widthOK := by
  have one : bits (1 : ℤ) ≤ payloadBits a :=
    (show bits (1 : ℤ) ≤ 1 from by decide).trans (by unfold payloadBits bootstrapBits; omega)
  intro z hz
  simp only [Request.payload,List.mem_append,List.mem_singleton] at hz
  rcases hz with ((rfl|hz)|hz)|hz
  · exact one
  · exact seeded_bits a (by rw [len_split]; exact List.mem_append_left _ hz)
  · exact incumbent_bits a b inc z hz
  · exact wv z hz

theorem upd_comp (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (h : s.CallAt r sm .roundUpdate) {a : Input} {w : Window} (fr : Frame a w) {L : ℕ} (hL : s.limit ≤ L)
    {b : Candidate a.B} {v : Vec a.n} (inc : incumbent a b) (wv : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) :
    Nonempty (Component (s.call .roundUpdate (s.part .candidate)) (updPort r sm a w b v) w L) := by
  obtain ⟨_,comps⟩ := h a w (amp a) (.update b v) (amp_available s r a w) fr.sz trivial inc
    (upd_width inc wv) (by intro e; cases e) [] (spill_room a) L hL
  exact comps ()

/-- After a returned packet: the facts used by the next owned text. -/
structure Back (a : Input) (w : Window) (j : ℕ) (b : Candidate a.B) (out : List ℤ) (u : Memory) : Prop where
  base : u 0 = w.ptr
  packet : PacketData (child a w) out (u.update 0 (child a w).ptr)
  input : Stored u w.ptr ((len a : ℤ)::seeded a)
  link : u ((child a w).ptr-1) = w.ptr
  slots : Slots a w j b u

theorem back_of {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} {b : Candidate a.B} {out : List ℤ}
    {m₀ u : Memory} (h : Returned (amp a) w (child a w) out m₀ u) (sl : Slots a w j b m₀) :
    Back a w j b out u :=
  ⟨h.base,h.child,h.input,h.link,slots_keep fr sl h.gap⟩

theorem round_model (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) (w : Window) (c : ℕ) :
    ((Comp.pay c (Comp.pure ())).bind fun _ => ((roundPort r sm a w).model ()).bind fun y =>
      Comp.pay 0 (Comp.pure y)) = Comp.pay (c+13) (basicLaw r a) := by
  simp only [roundPort,costed,pay_bind,pay_zero,Comp.bind_pure,Comp.pure_bind,enterOps,leaveOps]
  change Comp.pay c (Comp.pay 1 ((basicLaw r a).bind fun y => Comp.pay 12 (Comp.pure y))) = _
  rw [bind_pay,Comp.bind_pure,Comp.pay_pay,Comp.pay_pay]

theorem round_step (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    {a : Input} {w : Window} (fr : Frame a w) {L : ℕ}
    (comp : Component (s.call .round s.basicText) (roundPort r sm a w) w L)
    {F : HProp} {j : ℕ} {b : Candidate a.B} (t : State) (head : Head a w j b t.mem)
    (own' : holds (Owned w ∗ F) t.mem) (live : t.halted = false) :
    Run w L (lowered (s.invoke .round s.basicText)) t (Comp.pay (8*len a+30+13) (basicLaw r a))
      (fun y u => Back a w j b (wordsV y.val) u ∧ holds (Owned w ∗ F) u)
      (8*len a+30+(comp.certificate.ceiling+0)) := by
  obtain ⟨u₁,k₁,path,hk,frame,st⟩ := round_path fr head
  have e : lowered (s.invoke .round s.basicText) = Stmt.seq (lowered prepRound)
      (Stmt.seq (lowered (s.call .round s.basicText)) (lowered (.skip : Text))) := by
    unfold Image.invoke; rw [own.prepRound,own.recvRound]; rfl
  rw [e]
  have first := (Run.path (L := L) path t rfl live hk () (post := fun v => v = u₁) rfl).mono hk
  refine (Run.bind first (fun _ t₁ _ live₁ _ hp => ?_)).congr (round_model r sm a w _) (fun _ _ _ h => h)
  obtain ⟨_,e₁⟩ := hp
  have own₁ : holds (Owned w ∗ F) t₁.mem := by
    rw [e₁]; exact owned_keep_sub own' (stage_cells_sub fr) frame
  have sl₁ : Slots a w j b u₁ := slots_outside fr head.slots frame (fun x hx => stage_cells_gap hx)
  have sz := (Site.round.layout (amp a) (Request.basic : Request a .basic) w fr.sz trivial).2.2.2
  have hs := stage (amp a) (Request.basic : Request a .basic) w (child a w) u₁ (by rw [← e₁]; exact own₁)
    (Frame.gap_lt (a := a) (w := w)) (child_hi a w) sz st.base st.cptr st.zero st.link st.input st.packet
  rw [← e₁] at hs
  refine Run.bind (Run.ofComponent comp () t₁ _ hs live₁) (fun y t₂ _ live₂ _ hp₂ => ?_)
  refine (Run.skip (L := L) t₂ live₂ y).weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) ?_
  rintro y' u _ ⟨rfl,rfl⟩
  have ret := unstage (amp a) w (child a w) (Frame.gap_lt (a := a) (w := w)) (child_hi a w) fr.child_le hp₂
  exact ⟨back_of fr ret.1 (by rw [e₁]; exact sl₁),ret.2⟩

end LinftySVP.Layered.Main.Impl.Amplify

namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

/-- A uniform fuel for the update call, at every staged update request. -/
def UpdateFin (s : Image) (K : Input → ℕ) : Prop :=
  ∀ (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (t : State) (G : HProp),
    Frame a w → incumbent a b → (∀ z ∈ wordsV v, bits z ≤ payloadBits a) → t.halted = false →
    holds (staged w (child a w) ((Request.update b v : Request a .candidate).input (child a w) ∗
      parked (amp a) w (child a w) []) ∗ G) t.mem →
    ∃ law, StopsWithin Main.ctl (lowered (s.call .roundUpdate (s.part .candidate))) t law (K a)

theorem upd_port_model (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) (w : Window)
    (b : Candidate a.B) (v : Vec a.n) :
    (updPort r sm a w b v).model () = Comp.pay (13+overhead a.n a.S) (Comp.pure (wordsV (update b v).val)) := by
  simp only [updPort,costed,mapC,pay_bind,Comp.pure_bind,Comp.pay_pay,enterOps,leaveOps]
  generalize overhead a.n a.S = O
  rw [show 1+(O+12) = 13+O by omega]

theorem upd_model (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) (w : Window)
    (b : Candidate a.B) (v : Vec a.n) (c : ℕ) :
    ((Comp.pay c (Comp.pure ())).bind fun _ => ((updPort r sm a w b v).model ()).bind fun z =>
      Comp.pay 0 (Comp.pure z)) = Comp.pay (c+13+overhead a.n a.S) (Comp.pure (wordsV (update b v).val)) := by
  rw [upd_port_model]
  simp only [pay_bind,Comp.pure_bind,Comp.pay_pay,pay_zero]
  generalize overhead a.n a.S = O
  rw [show c+(13+O) = c+13+O by omega]

theorem upd_step (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    {a : Input} {w : Window} (fr : Frame a w) {L : ℕ} (hL : s.limit ≤ L)
    (callU : s.CallAt r sm .roundUpdate) {K : Input → ℕ} (fin : UpdateFin s K)
    {F : HProp} {j : ℕ} {b : Candidate a.B} (inc : incumbent a b) {v : Vec a.n}
    (wv : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) (t : State) (back : Back a w j b (wordsV v) t.mem)
    (own' : holds (Owned w ∗ F) t.mem) (live : t.halted = false) :
    Run w L (lowered (s.invoke .roundUpdate (s.part .candidate))) t
      (Comp.pay (16*(a.n*a.n)+32*a.n+57+13+overhead a.n a.S) (Comp.pure (wordsV (update b v).val)))
      (fun _ u => Back a w j b (wordsV (update b v).val) u ∧ holds (Owned w ∗ F) u)
      (16*(a.n*a.n)+32*a.n+57+(K a+0)) := by
  obtain ⟨comp⟩ := upd_comp s callU fr hL inc wv
  have wb : ∀ z ∈ wordsV b.val, bits z ≤ payloadBits a := incumbent_bits a b inc
  obtain ⟨u₁,k₁,path,hk,frame,st⟩ := upd_path fr wb wv back.base back.input back.slots back.link back.packet
  have e : lowered (s.invoke .roundUpdate (s.part .candidate)) = Stmt.seq (lowered prepUpdate)
      (Stmt.seq (lowered (s.call .roundUpdate (s.part .candidate))) (lowered (.skip : Text))) := by
    unfold Image.invoke; rw [own.prepUpdate,own.recvUpdate]; rfl
  rw [e]
  have first := (Run.path (L := L) path t rfl live hk () (post := fun v => v = u₁) rfl).mono hk
  refine (Run.bind first (fun _ t₁ _ live₁ _ hp => ?_)).congr (upd_model r sm a w b v _) (fun _ _ _ h => h)
  obtain ⟨_,e₁⟩ := hp
  have own₁ : holds (Owned w ∗ F) t₁.mem := by
    rw [e₁]; exact owned_keep_sub own' (stage_cells_sub fr) frame
  have sl₁ : Slots a w j b u₁ := slots_outside fr back.slots frame (fun x hx => stage_cells_gap hx)
  have sz := (Site.roundUpdate.layout (amp a) (Request.update b v : Request a .candidate) w fr.sz trivial).2.2.2
  have hs := stage (amp a) (Request.update b v : Request a .candidate) w (child a w) u₁
    (by rw [← e₁]; exact own₁) (Frame.gap_lt (a := a) (w := w)) (child_hi a w) sz st.base st.cptr st.zero
    st.link st.input st.packet
  rw [← e₁] at hs
  have stop := fin a w b v t₁ _ fr inc wv live₁ hs
  refine Run.bind (Run.ofComponentWith comp () t₁ _ hs live₁ stop) (fun z t₂ hz live₂ _ hp₂ => ?_)
  refine (Run.skip (L := L) t₂ live₂ z).weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) ?_
  rintro _ u _ ⟨-,rfl⟩
  have zeq : z = wordsV (update b v).val := by
    rw [upd_port_model,Comp.value_pay,Comp.value_pure,PMF.mem_support_pure_iff] at hz
    exact hz
  subst zeq
  have ret := unstage (amp a) w (child a w) (Frame.gap_lt (a := a) (w := w)) (child_hi a w) fr.child_le hp₂
  exact ⟨back_of fr ret.1 (by rw [e₁]; exact sl₁),ret.2⟩

end LinftySVP.Layered.Main.Impl.Amplify

namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

theorem next_step (s : Image) (own : Installed s) {a : Input} {w : Window} (fr : Frame a w) {L : ℕ}
    {F : HProp} {j : ℕ} (hj : j < R a) {b b' : Candidate a.B} (inc : incumbent a b') (t : State)
    (back : Back a w j b (wordsV b'.val) t.mem) (own' : holds (Owned w ∗ F) t.mem)
    (live : t.halted = false) :
    Run w L (lowered (s.part .roundNext)) t (Comp.pay (16*a.n+24) (Comp.pure b'))
      (fun b'' u => b'' = b' ∧ Head a w (j+1) b' u ∧ holds (Owned w ∗ F) u) (16*a.n+24) := by
  rw [own.next]
  obtain ⟨u,k,path,hk,frame,head⟩ := next_path fr hj inc back.base back.input back.slots back.packet
  have sub : Finset.Ico 3 257 ∪ gapCells (amp a) w (child a w) ⊆ footprint w := by
    have := Frame.gap_room (a := a) (w := w)
    have := fr.child_le
    intro x hx
    simp only [gapCells,gap_eq,gap,Finset.mem_union,Finset.mem_Ico] at hx
    simp only [footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range]; omega
  exact (Run.path (L := L) path t rfl live hk b' (post := fun v => Head a w (j+1) b' v ∧
    holds (Owned w ∗ F) v) ⟨head,owned_keep_sub own' sub frame⟩).mono hk

theorem basic_words {r : Reduction} {a : Input} {y : Candidate a.B} {c : ℕ}
    (hy : y ∈ (Comp.pay c (basicLaw r a)).value.support) : ∀ z ∈ wordsV y.val, bits z ≤ payloadBits a := by
  rw [Comp.value_pay,value_mapC] at hy
  obtain ⟨o,ho,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact basic_candidate_bits r a o ho

theorem body_model (r : Reduction) (a : Input) (b : Candidate a.B) :
    ((Comp.pay (8*len a+30+13) (basicLaw r a)).bind fun y =>
      (Comp.pay (16*(a.n*a.n)+32*a.n+57+13+overhead a.n a.S) (Comp.pure (wordsV (update b y.val).val))).bind
        fun _ => Comp.pay (16*a.n+24) (Comp.pure (update b y.val))) = roundLaw r a b := by
  simp only [roundLaw,roundCost,pay_bind,Comp.pure_bind,Comp.pay_pay,bind_pay]
  generalize overhead a.n a.S = O
  rw [show 16*a.n+24+(16*(a.n*a.n)+32*a.n+57+13+O)+(8*len a+30+13) =
    8*len a+30+13+(16*(a.n*a.n)+32*a.n+57)+13+O+(16*a.n+24) by omega]

theorem body_step (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    {a : Input} {w : Window} (fr : Frame a w) {L : ℕ} (hL : s.limit ≤ L)
    (comp : Component (s.call .round s.basicText) (roundPort r sm a w) w L)
    (callU : s.CallAt r sm .roundUpdate) {K : Input → ℕ} (fin : UpdateFin s K)
    {F : HProp} {j : ℕ} (hj : j < R a) {b : Candidate a.B} (inc : incumbent a b) (t : State)
    (head : Head a w j b t.mem) (own' : holds (Owned w ∗ F) t.mem) (live : t.halted = false) :
    Run w L (lowered (body s)) t (roundLaw r a b)
      (fun b' u => Head a w (j+1) b' u ∧ holds (Owned w ∗ F) u ∧ incumbent a b')
      ((8*len a+30+(comp.certificate.ceiling+0))+((16*(a.n*a.n)+32*a.n+57+(K a+0))+(16*a.n+24))) := by
  have e : lowered (body s) = Stmt.seq (lowered (s.invoke .round s.basicText))
      (Stmt.seq (lowered (s.invoke .roundUpdate (s.part .candidate))) (lowered (s.part .roundNext))) := rfl
  rw [e]
  refine (Run.bind (f := fun y : Candidate a.B =>
      (Comp.pay (16*(a.n*a.n)+32*a.n+57+13+overhead a.n a.S) (Comp.pure (wordsV (update b y.val).val))).bind
        fun _ => Comp.pay (16*a.n+24) (Comp.pure (update b y.val)))
    (round_step s own fr comp t head own' live) (fun y t₁ hy live₁ _ hp => ?_)).congr
    (body_model r a b) (fun _ _ _ h => h)
  obtain ⟨back₁,own₁⟩ := hp
  have inc' : incumbent a (update b y.val) := (update_norm b y.val).trans inc
  refine Run.bind (upd_step s own fr hL callU fin inc (basic_words hy) t₁ back₁ own₁ live₁)
    (fun z t₂ _ live₂ _ hp₂ => ?_)
  obtain ⟨back₂,own₂⟩ := hp₂
  refine (next_step s own fr hj inc' t₂ back₂ own₂ live₂).weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) ?_
  rintro _ u _ ⟨rfl,h,o⟩
  exact ⟨h,o,inc'⟩

end LinftySVP.Layered.Main.Impl.Amplify
