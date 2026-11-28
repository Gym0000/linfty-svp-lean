import LinftySVP.Layered.Enumeration.Program
import LinftySVP.Layered.Impl.Terminal.Packet

/-! Enumeration returns use the installed packet adapter with the journal in its
frame. Only the coordinate call tests a tag. The radix writer is a tail call. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model Main.Impl.Kit
open scoped Classical

private theorem storedChunk {α : Type} {m : Memory} {k : ℕ} (f : α → List ℤ)
    (len : ∀ x, (f x).length = k) (xs : List α) (b i : ℕ) (hi : i < xs.length)
    (stored : Main.Impl.Terminal.Packet.Stored m b (xs.flatMap f)) :
    Main.Impl.Terminal.Packet.Stored m (b+i*k) (f xs[i]) := by
  induction xs generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simpa using (Main.Impl.Terminal.Packet.left (xs := f x) stored)
    | succ i =>
      have rest := Main.Impl.Terminal.Packet.right (xs := f x) stored
      rw [len] at rest
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (b+k) i (by simpa using hi) rest

private theorem readVector_of_stored {m : Memory} {b n} (v : Vec n)
    (stored : Main.Impl.Terminal.Packet.Stored m b (wordsV v)) : readVector n b m = v := by
  have flat : (List.ofFn v).flatMap wordsQ = wordsV v := by
    simp [wordsV, List.flatMap_def, List.map_ofFn, Function.comp_def]
  funext i
  have pair := storedChunk wordsQ (k := 2) (fun _ => rfl) (List.ofFn v) b i.val
    (by simp) (flat.symm ▸ stored)
  have num := pair 0 (by simp [wordsQ])
  have den := pair 1 (by simp [wordsQ])
  simp [wordsQ] at num den
  simp [readVector, Nat.mul_comm 2 i.val, num, den, Rat.num_div_den]

/-- The decoder reads exactly the current epoch, including its first and last rows. -/
theorem readCollection_of_journal (p : Prices) (a : Input) (j : Journal a.n) (m : Memory)
    (hj : holds (journalRep p a j) m) : readCollection p a m = j.active := by
  obtain ⟨d, _, _, _, _, layout⟩ := hj
  have array := holds_left (show holds _ m from ⟨d, layout⟩)
  let header : List ℤ := [(j.first : ℤ), (j.rows.length : ℤ)] ++ wordsQ j.rho
  have stored : Main.Impl.Terminal.Packet.Stored m (p.logBase a) (header ++ j.rows.flatMap (recordWords a)) :=
    fun i hi => holds_read array (fun _ h => array_value h hi)
  have first := stored 0 (by simp [header,wordsQ])
  have used := stored 1 (by simp [header,wordsQ])
  have rows := Main.Impl.Terminal.Packet.right (xs := header) stored
  have base : header.length = 4 := by simp [header,wordsQ]
  rw [base] at rows
  have stride (v : Vec a.n) : (recordWords a v).length = 3*a.n := by
    simp [recordWords,Main.Impl.Terminal.vector_length]; omega
  have read (i : ℕ) (hi : i < j.rows.length) :
      readVector a.n (p.logBase a+4+i*(3*a.n)) m = j.rows[i] :=
    readVector_of_stored _ (Main.Impl.Terminal.Packet.left (xs := wordsV j.rows[i])
      (storedChunk (recordWords a) stride j.rows _ i hi rows))
  simp [header, wordsQ] at first used
  unfold readCollection Journal.active
  rw [first, used]
  simp only [Int.toNat_natCast]
  ext v
  simp only [List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    apply List.mem_iff_getElem.mpr
    exact ⟨i, by simpa using hi, List.getElem_drop.trans (read (j.first+i) (by omega)).symm⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    have bound : i < j.rows.length-j.first := by simpa using hi
    exact ⟨i,bound,(read (j.first+i) (by omega)).trans List.getElem_drop.symm⟩

private theorem readCollection_update_zero (p : Prices) (a : Input) (m : Memory) (z : ℤ) :
    readCollection p a (m.update 0 z) = readCollection p a m := by
  have pos : 0 < p.logBase a := by unfold Prices.logBase cap; omega
  have stable (b : ℕ) (hb : 0 < b) : readVector a.n b (m.update 0 z) = readVector a.n b m := by
    funext i
    simp [readVector,Finsupp.update_apply,hb.ne']
  have rows (i : ℕ) := stable (p.logBase a+4+i) (by omega)
  simp [readCollection,Finsupp.update_apply,pos.ne',rows]

private theorem readPacket_update_zero (c : Window) (m : Memory) (z : ℤ) :
    readPacket c (m.update 0 z) = readPacket c m := by
  have above := c.above
  simp [readPacket,Finsupp.update_apply,show c.ptr ≠ 0 by omega]

private def GoodTag (ws : List ℤ) : Prop :=
  ∃ tag tail, ws = tag :: tail ∧ (tag = 0 ∨ ∃ e : Stop, tag = -((e.ctorIdx+1 : ℕ) : ℤ))

private structure ReturnShape (site : Main.Site) (c : Window) (q : Protocol) where
  words : q.Out → List ℤ
  side : q.Out → HProp
  post_eq : ∀ y, q.post y = packet c (words y) ∗ side y
  decode : ∀ y m, holds (q.post y) (m.update 0 c.ptr) → q.decode m = y
  tested : site.testsTag = true → ∀ x y, y ∈ (q.model x).value.support → GoodTag (words y)
  side_head : site.testsTag = true → ∀ y h, side y h → h (c.ptr+1) = none

private def packetShape (c : Window) (entry side : HProp) (law : Comp (List ℤ)) :
    ReturnShape .round c (packetResult c entry side law) where
  words := id
  side := fun _ => side
  post_eq _ := rfl
  decode y m hy := (readPacket_update_zero c m c.ptr).symm.trans
    (packet_unique c y _ (holds_left hy))
  tested := by intro h; cases h
  side_head := by intro h; cases h

private theorem coordinateReply_tag (p : Prices) (a : Input) (z : Vec a.n) (y : List ℤ)
    (hy : y ∈ (costed (p.callback.atInput a) (coordinateReply a z)).value.support) : GoodTag y := by
  rw [costed_value,PMF.mem_support_pure_iff] at hy
  subst y
  by_cases h : z ∈ lattice a.B ∧ z ≠ 0
  · exact ⟨0,List.ofFn (coord a.B z),by simp [coordinateReply,h],Or.inl rfl⟩
  · exact ⟨-1,[],by simp [coordinateReply,h],Or.inr ⟨.prime,rfl⟩⟩

private def coordinatesShape (p : Prices) (r : Reduction) (a : Input)
    (c : Window) (z : Vec a.n) : ReturnShape .reportBudget c (port p r a c (.coordinates z)) where
  words := id
  side := fun _ => ⌜checkedKeys p a z⌝
  post_eq y := by
    funext h
    apply propext
    constructor
    · rintro ⟨hk,hp⟩
      exact ⟨h,fun _ => none,hp,⟨hk,rfl⟩,fun _ => Or.inr rfl,by simp⟩
    · rintro ⟨l,_,hp,⟨hk,rfl⟩,_,rfl⟩
      exact ⟨hk,by simpa using hp⟩
  decode y m hy := (readPacket_update_zero c m c.ptr).symm.trans
    (packet_unique c y _ (holds_mono (fun _ h => h.2) hy))
  tested _ _ y hy := coordinateReply_tag p a z y hy
  side_head _ _ _ h := congrFun h.2 _

private def setShape (p : Prices) (a : Input) (c : Window) (entry : HProp) (upper : ℕ)
    (law : Comp (Finset (Vec a.n))) : ReturnShape .round c (setPort p a c entry upper law) where
  words := fun _ => p.handle a
  side := collection p a upper
  post_eq _ := rfl
  decode y m hy := by
    obtain ⟨d,j,_,hact,hj⟩ := holds_right hy
    exact (readCollection_update_zero p a m c.ptr).symm.trans
      ((readCollection_of_journal p a j _ ⟨d,hj⟩).trans hact)
  tested := by intro h; cases h
  side_head := by intro h; cases h

private def returnShape (p : Prices) (r : Reduction) (a : Input) (c : Window)
    (site : Site) (interior : site ≠ .write) (req : Request a site.child) :
    ReturnShape site.flagSite c (port p r a c req) := by
  cases site <;> cases req <;> first
    | exact (interior rfl).elim
    | exact coordinatesShape ..
    | exact packetShape ..
    | exact setShape ..

private theorem exchange (P Q R : HProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by
  rw [sep_assoc, sep_comm Q R, ← sep_assoc]

/-- Reattach a disjoint side heap after restoring register zero. At a tested
site the side heap cannot supply the tag observed by the resumed parent. -/
private theorem resumed_frame {site w c P R}
    (head : site.testsTag = true → ∀ r, R r → r (c.ptr+1) = none) :
    resumed site w c P ∗ R ⊢ₕ resumed site w c (P ∗ R) := by
  rintro _ ⟨l,r,⟨⟨ptr,old⟩,flag,reg,live⟩,hr,apart,rfl⟩
  have r0 : r 0 = none := (apart 0).resolve_left (by simp [ptr])
  refine ⟨⟨by simp [ptr],Function.update l 0 (some (c.ptr : ℤ)),r,old,hr,?_,?_⟩,
    flag,by simp [reg],?_⟩
  · intro i
    by_cases eqn : i = 0
    · subst i; exact Or.inr r0
    · simpa [Function.update_of_ne eqn] using apart i
  · funext i
    by_cases eqn : i = 0 <;> simp [eqn,r0]
  · cases ht : site.testsTag with
    | false => simpa [ht] using live
    | true => simpa [ht,head ht r hr] using live

private def packetOnly (c : Window) (law : Comp (List ℤ)) : Protocol :=
  ⟨Unit,List ℤ,fun _ => emp,packet c,readPacket c,fun _ => law⟩

private theorem frame_pre {site c q} (sh : ReturnShape site c q) (w : Window) (x : q.In)
    (F : HProp) (y : q.Out) :
    let plain := packetOnly c (mapC sh.words (q.model x))
    (leavePort site w c q x F).pre y ⊢ₕ
      (leavePort site w c plain () F).pre (sh.words y) ∗ sh.side y := by
  intro plain h pre
  cases ht : site.testsTag with
  | false =>
    simp only [leavePort,ht] at pre ⊢
    rwa [sh.post_eq,exchange] at pre
  | true =>
    obtain ⟨tagged,pair⟩ := (show TaggedReturn c q x y ∧ (q.post y ∗ F) h by
      simpa only [leavePort,ht] using pre)
    obtain ⟨tag,tail,heq,kind⟩ := sh.tested ht x y tagged.1
    have good : TaggedReturn c plain () (sh.words y) := by
      refine ⟨?_,tag,tail,kind,?_⟩
      · exact (value_mapC .. ▸ (PMF.mem_support_map_iff ..).mpr ⟨y,tagged.1,rfl⟩)
      · change packet c (sh.words y) ⊢ₕ packet c (tag::tail)
        rw [heq]; exact entails_refl
    rw [sh.post_eq,exchange] at pair
    obtain ⟨l,r,hp,hs,apart,rfl⟩ := pair
    refine ⟨l,r,?_,hs,apart,rfl⟩
    simp only [leavePort,ht]
    exact ⟨good,hp⟩

/-- Apply the public packet adapter to the same child return with its side heap
as a frame. Strengthening its entry preserves its law, bound, time and prefixes. -/
private def leaveWithFrame {site c q} (sh : ReturnShape site c q) (w : Window) (x : q.In)
    (F : HProp) (parent : w.ptr ≤ c.ptr) (cap : c.ptr < w.hi) (hi : c.hi ≤ w.hi)
    (backlink : ∀ m, holds F m → m (c.ptr-1) = w.ptr) (L : ℕ) :
    Component (Main.Impl.Adapters.leave site) (leavePort site w c q x F) w L := by
  let plain := packetOnly c (mapC sh.words (q.model x))
  let enc : Main.Impl.Adapters.ReturnEncoding c plain := ⟨id,fun _ => rfl,fun _ _ eqn => eqn⟩
  let child := Main.Impl.Adapters.leaveComponent site w c plain () F enc parent cap hi backlink L
  let target := leavePort site w c q x F
  have sub (m : Memory) (he : target.entry m) : (leavePort site w c plain () F).entry m := by
    obtain ⟨y,hy⟩ := he
    exact ⟨sh.words y, holds_left (holds_mono (frame_pre sh w x F y) hy)⟩
  let cert := ofReturning target child.certificate.exec sub child.certificate.ceiling
    (fun s hs => child.certificate.bounded s (sub _ hs))
  refine ⟨cert,contractOfTriples cert w L id (fun _ => leaveOps) (fun _ => rfl) ?_ ?_⟩
  · intro y m hy
    change holds (resumed site w c (q.post y ∗ F)) m at hy
    have whole : holds (resumed site w c (q.post y ∗ F) ∗ emp) m := by simpa using hy
    have back : holds (q.post y ∗ F) (m.update 0 c.ptr) := by
      simpa using holds_write (Q := q.post y ∗ F) whole (fun _ h => ⟨⟨_,h.1.1⟩,h.1.2⟩)
    exact sh.decode y m (holds_left back)
  · intro (y : q.Out)
    let t := child.refines.tripleAt (sh.words y) (sh.words y) leaveOps
      (costed_value ..) (Comp.opsLe_pay_pure leaveOps (sh.words y))
    have post : resumed site w c (packet c (sh.words y) ∗ F) ∗ sh.side y ⊢ₕ
        resumed site w c (q.post y ∗ F) := by
      rw [sh.post_eq y, exchange _ (sh.side y) F]
      exact resumed_frame (fun ht => sh.side_head ht y)
    have step := (t.frame (sh.side y)).consequence (frame_pre sh w x F y) post le_rfl
    exact ⟨fun _ h => ⟨y,h⟩,step.post,step.time,step.prefix⟩

/-- Every interior enumeration call uses the installed enter/leave instructions. -/
theorem Image.returnAdapter (s : Image) (site : Site) (interior : site ≠ .write) : s.ReturnAdapter site := by
  intro a w c req _ _ room hi oldHi oldWidth parent saved gap L _ q x
  let F := Image.callFrame w c parent saved
  have backlink (m : Memory) (h : holds F m) := point_value (holds_right (holds_right h))
  let sh := returnShape s.prices s.base.image.reduction a c site interior req
  let run := leaveWithFrame sh w x F (by omega) (room.trans_le hi) hi backlink L
  have bounds := Image.windowBounds s.prices a
  exact ⟨Image.liftWindow _ run (oldHi.trans bounds.1) (oldWidth.trans bounds.2)⟩

end LinftySVP.Layered.Enumeration
