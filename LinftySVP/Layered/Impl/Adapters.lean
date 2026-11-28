import LinftySVP.Layered.Impl.AdaptersReadback

/-! The caller stages the child pointer in register 7 and zero in register 8.
On return, the word immediately below the child is the physical backlink.
Only the eight sites testing a signed result load the first payload word. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Adapters
open Algorithm Structured Model Kit

def enter (_ : Site) : Text := .atom (.add 0 7 8)

private def flagOps : Bool → Ops
  | false => [.const 3 1, .sub 4 0 3]
  | true => [.const 3 1, .sub 4 0 3, .add 5 0 3, .load 5 5, .add 3 5 3]

def leave (site : Site) : Text := .seq (block (flagOps site.testsTag)) (.atom (.load 0 4))

structure Installed (s : Image) : Prop where
  enter_eq : ∀ site, s.enter site = enter site
  leave_eq : ∀ site, s.leave site = leave site

private theorem address_width {w : Window} {p : ℕ} (h : p ≤ w.hi) :
    addressBits p ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

private def enterRun (site : Site) (w c : Window) (P : HProp) (cap : c.ptr < w.hi) :
    Realization (enter site) (enterPort w c P) w (fun _ => ()) (fun _ => enterOps) where
  ceiling := 1
  paths m he := by
    obtain ⟨_, hm⟩ := he
    change holds (staged w c P) m at hm
    have child := holds_read hm (fun _ h => h.1)
    have zero := holds_read hm (fun _ h => h.2.1)
    have above := c.above
    have safe : safeOp w m ((Named.Op.add (0 : Fin 256) 7 8).lower bank 0) := by
      change (∀ i ∈ [0,7,8], i < w.hi) ∧ ∀ z ∈ [m 7,m 8], bits z ≤ (w.env 0).width
      simp [child,zero,address_width cap.le,show bits 0 = 0 from rfl]; omega
    have step := Steps.atom (.add (0 : Fin 256) 7 8) (by intro d h; cases h) safe
    have path : Steps w (enter site) m (m.update 0 c.ptr) 1 := by
      simpa [enter,Named.Op.lower,bank,Op.eval,child,zero] using step
    refine ⟨_,1,path,le_rfl,?_⟩
    intro _ F hf
    exact ⟨holds_write hf (fun _ h => ⟨⟨_,h.2.2.1⟩,h.2.2.2⟩),le_rfl⟩

def enterComponent (site : Site) (w c : Window) (P : HProp) (cap : c.ptr < w.hi) (L : ℕ) :
    Component (enter site) (enterPort w c P) w L :=
  let run := enterRun site w c P cap
  ⟨run.certificate,run.contract L (fun _ => rfl) (fun _ _ _ => rfl)⟩

private def scratch : Finset ℕ := {3,4,5}
private def flag (test : Bool) (tag : ℤ) : ℤ := if test then tag+1 else 1

private theorem flag_path (test : Bool) (w c : Window) (m : Memory) (base : m 0 = c.ptr)
    (cap : c.ptr < w.hi)
    (checked : test = true → c.ptr+1 < w.hi ∧ bits (m (c.ptr+1)) ≤ (w.env 0).width) :
    let ops := flagOps test
    let u := evalBlock ops m
    Steps w (block ops) m u ops.length ∧ SameOutside scratch m u ∧
      u 4 = (c.ptr-1 : ℕ) ∧ u 3 = flag test (m (c.ptr+1)) := by
  have above := c.above
  have pw := address_width cap.le
  have one : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have next : ((c.ptr : ℤ)+1).toNat = c.ptr+1 := by omega
  have ne2 : c.ptr ≠ 2 := by omega
  have ne3 : c.ptr ≠ 3 := by omega
  have ne4 : c.ptr ≠ 4 := by omega
  have safe : safeBlock w (flagOps test) m := by
    cases test with
    | false =>
      simp [flagOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,base,pw,one]; omega
    | true =>
      obtain ⟨room,word⟩ := checked rfl
      have nextWidth : bits ((c.ptr : ℤ)+1) ≤ (w.env 0).width := by
        exact_mod_cast (address_width (w := w) room.le)
      simp [flagOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,base,pw,one,next,nextWidth,word,room,ne2,ne3,ne4]; omega
  have written : writesIn scratch (flagOps test) m := by
    cases test <;> simp [writesIn,flagOps,scratch,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame written,?_⟩
  cases test <;> simp [flag,flagOps,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,base,next,ne2,ne3,ne4] <;> exact (by omega)

private theorem load_parent {w c : Window} {u : Memory} (parent : w.ptr ≤ c.ptr)
    (cap : c.ptr < w.hi) (link : u 4 = (c.ptr-1 : ℕ)) (back : u (c.ptr-1) = w.ptr) :
    Steps w (.atom (.load 0 4)) u (u.update 0 w.ptr) 1 := by
  have above := c.above
  have safe : safeOp w u ((Named.Op.load (0 : Fin 256) 4).lower bank 0) := by
    change (∀ i ∈ [0,4,(u 4).toNat], i < w.hi) ∧ ∀ z ∈ [u 4,u (u 4).toNat], bits z ≤ _
    simp [link,back,address_width (w := w) (show c.ptr-1 ≤ w.hi by omega),
      address_width (parent.trans cap.le)]; omega
  simpa [Named.Op.lower,bank,Op.eval,link,back] using
    (Steps.atom (.load (0 : Fin 256) 4) (by intro d h; cases h) safe)

private theorem packet_keep {c : Window} {xs : List ℤ} {m u : Memory} (d : PacketData c xs m)
    (same : SameOutside scratch m u) : PacketData c xs u := by
  have above := c.above
  have high (a : ℕ) (ha : 5 < a) : u a = m a := same a (by simp [scratch]; omega)
  exact ⟨(same 0 (by decide)).trans d.base,(same 1 (by decide)).trans d.brkReg,
    (same 2 (by decide)).trans d.top,(high 257 (by decide)).trans d.brk,d.room,
    (high _ (by omega)).trans d.head,fun i hi => (high _ (by omega)).trans (d.word i hi)⟩

private theorem pre_iff {site w c q x F y h} :
    (leavePort site w c q x F).pre y h ↔
      (q.post y ∗ F) h ∧ (site.testsTag = true → TaggedReturn c q x y) := by
  cases ht : site.testsTag <;> simp [leavePort,ht,and_comm]

private theorem tag_read {c q x y m} (tagged : TaggedReturn c q x y) (hp : holds (q.post y) m) :
    c.ptr+1 < c.hi ∧ bits (m (c.ptr+1)) ≤ 3 := by
  obtain ⟨_,tag,tail,kind,repr⟩ := tagged
  have data := packetData (holds_mono repr hp)
  have head : m (c.ptr+1) = tag := data.word 0 (by simp)
  have room := data.room
  simp only [List.length_cons] at room
  refine ⟨by omega,head ▸ ?_⟩
  rcases kind with rfl | ⟨e,rfl⟩
  · decide
  · cases e <;> decide

/-- Facts on the owned subheap immediately before the final load. -/
private def Signalled (c : Window) (test : Bool) (tag : ℤ) (P : HProp) : HProp := fun h =>
  P h ∧ h 0 = some (c.ptr : ℤ) ∧ h 3 = some (flag test tag) ∧
    (test = true → h (c.ptr+1) = some tag)

private theorem signal_frame {c test tag P F} :
    Signalled c test tag P ∗ F ⊢ₕ Signalled c test tag (P ∗ F) := by
  rintro _ ⟨l,f,⟨h,ptr,live,word⟩,hf,apart,rfl⟩
  exact ⟨⟨l,f,h,hf,apart,rfl⟩,by simp [ptr],by simp [live],fun ht => by simp [word ht]⟩

private theorem restore {site : Site} {w c tag Q G u}
    (hs : holds (Signalled c site.testsTag tag Q ∗ G) u) :
    holds (resumed site w c Q ∗ G) (u.update 0 w.ptr) := by
  apply holds_write hs
  rintro l ⟨hq,base,live,word⟩
  refine ⟨⟨_,base⟩,⟨by simp,?_⟩,_,by simpa using live,?_⟩
  · rw [Function.update_idem,← base,Function.update_eq_self]
    exact hq
  · cases ht : site.testsTag with
    | false => simp [flag]
    | true =>
      simp [flag,(word ht)]

private theorem preserve_return {site w c} {q : Protocol} {x F} {y : q.Out} {G m u} (enc : ReturnEncoding c q)
    (hs : holds ((leavePort site w c q x F).pre y ∗ G) m) (same : SameOutside scratch m u)
    (live : u 3 = flag site.testsTag (m (c.ptr+1)))
    (room : site.testsTag = true → c.ptr+1 < c.hi) :
    holds (resumed site w c (q.post y ∗ F) ∗ G) (u.update 0 w.ptr) := by
  have plain : holds ((q.post y ∗ F) ∗ G) m :=
    holds_mono (sep_mono (fun _ h => (pre_iff.mp h).1) entails_refl) hs
  rw [enc.post y,sep_assoc] at plain
  have data := packet_keep (packetData (holds_left plain)) same
  have high := c.above
  have inside : scratch ⊆ footprint c := by
    intro i hi
    apply Finset.mem_union_left
    simp [scratch] at hi
    simp only [Finset.mem_range]; omega
  have marked : Signalled c site.testsTag (m (c.ptr+1)) (packet c (enc.words y))
      (Heap.slice (footprint c) u) := by
    refine ⟨data.packet,?_,?_,?_⟩
    · simp [Heap.slice,footprint,data.base]
    · simp [Heap.slice,footprint,live]
    · intro ht
      simp [Heap.slice,footprint,room ht,(same (c.ptr+1) (by simp [scratch]; omega))]
  have framed := replaceSlice plain (fun _ h => packet_domain h) (same.mono inside) marked
  rw [← sep_assoc] at framed
  rw [enc.post y]
  exact restore (holds_mono (sep_mono signal_frame entails_refl) framed)

private theorem resumed_decode {site w c q F y m} (enc : ReturnEncoding c q)
    (hm : holds (resumed site w c (q.post y ∗ F)) m) : q.decode m = y := by
  have hf : holds (resumed site w c (q.post y ∗ F) ∗ emp) m := by simpa using hm
  have child : holds (q.post y ∗ F) (m.update 0 c.ptr) := by
    simpa using holds_write hf (Q := q.post y ∗ F) (fun _ h => ⟨⟨_,h.1.1⟩,h.1.2⟩)
  rw [enc.post] at child
  have payload := packet_unique c _ _ (holds_left child)
  have above := c.above
  apply enc.decode
  simpa [readPacket,Finsupp.update_apply,show c.ptr ≠ 0 by omega] using payload

private def leaveRun (site : Site) (w c : Window) (q : Protocol) (x : q.In) (F : HProp)
    (enc : ReturnEncoding c q) (parent : w.ptr ≤ c.ptr) (cap : c.ptr < w.hi) (hi : c.hi ≤ w.hi)
    (backlink : ∀ m, holds F m → m (c.ptr-1) = w.ptr) :
    Realization (leave site) (leavePort site w c q x F) w id (fun _ => leaveOps) where
  ceiling := (flagOps site.testsTag).length+1
  paths m he := by
    obtain ⟨y,d,pre⟩ := he
    obtain ⟨pair,tags⟩ := pre_iff.mp pre
    have hf : holds (q.post y ∗ F) m := ⟨d,pair⟩
    have hp := holds_left hf
    have checked (ht : site.testsTag = true) := tag_read (tags ht) hp
    have back := backlink m (holds_right hf)
    rw [enc.post y] at hp
    have base := (packetData hp).base
    have above := c.above
    have three : 3 ≤ (w.env 0).width := address_width (w := w) (show 4 ≤ w.hi by omega)
    obtain ⟨run,same,link,live⟩ := flag_path site.testsTag w c m base cap (fun ht =>
      ⟨(checked ht).1.trans_le hi,(checked ht).2.trans three⟩)
    have saved := (same (c.ptr-1) (by simp [scratch]; omega)).trans back
    have last := load_parent parent cap link saved
    refine ⟨_,_,run.seq last,le_rfl,?_⟩
    intro y' G hs
    exact ⟨preserve_return enc hs same live (fun ht => (checked ht).1),
      by cases ht : site.testsTag <;> decide⟩

def leaveComponent (site : Site) (w c : Window) (q : Protocol) (x : q.In) (F : HProp)
    (enc : ReturnEncoding c q) (parent : w.ptr ≤ c.ptr) (cap : c.ptr < w.hi) (hi : c.hi ≤ w.hi)
    (backlink : ∀ m, holds F m → m (c.ptr-1) = w.ptr) (L : ℕ) :
    Component (leave site) (leavePort site w c q x F) w L :=
  let run := leaveRun site w c q x F enc parent cap hi backlink
  ⟨run.certificate,run.contract L (fun _ => rfl) (fun _ _ => resumed_decode enc)⟩

private theorem offset_bounds (w : Window) (len spill stride : ℕ) :
    w.ptr ≤ (w.atOffset len spill stride).ptr ∧ (w.atOffset len spill stride).hi ≤ w.hi := by
  change w.ptr ≤ w.ptr+len+1+spill*stride ∧ w.hi ≤ w.hi
  omega

private theorem sized_ptr {w : Window} {a levels xs} (h : sized w a levels xs) : w.ptr < w.hi :=
  (Nat.lt_succ_of_le (Nat.le_add_right w.ptr xs.length)).trans_le ((Nat.le_add_right ..).trans h.1)

theorem adaptersAt (s : Image) (installed : Installed s) (r : Reduction)
    (sm : SmallSolution s.cutoff.value) (site : Site) : s.Adapters r sm site := by
  intro a w p q _ _ mode _ _ _ c saved _ L _ fits x
  have bounds : w.ptr ≤ c.ptr ∧ c.hi ≤ w.hi := offset_bounds w p.payload.length (Site.spill p) (page a.n a.S)
  have cap := (sized_ptr fits).trans_le bounds.2
  rw [installed.enter_eq,installed.leave_eq]
  exact ⟨⟨enterComponent site w c _ cap L⟩,
    ⟨leaveComponent site w c _ x _ (returnEncoding r sm a c site q mode) bounds.1 cap bounds.2
      (fun _ hf => point_value (holds_right (holds_right hf))) L⟩⟩

/-- The complete field for the image constructed with these two site tables. -/
theorem adapters (s : Image) (installed : Installed s) :
    s.ForSpecs fun r sm => ∀ site, s.Adapters r sm site :=
  fun r sm _ _ site => adaptersAt s installed r sm site

end LinftySVP.Layered.Main.Impl.Adapters
