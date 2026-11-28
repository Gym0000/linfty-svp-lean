import LinftySVP.Layered.Impl.Terminal.OpeningHalts
import LinftySVP.Layered.Impl.Prime.Input

/-! Recover the original matrix and digit table in the same memory returned
by C11. The two parked binding tables survive the write to the balance. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Kit Model Prime.Prepare

def packetWords {a : Input} (p : Request a .terminal) := (p.payload.length : ℤ)::p.payload

structure Page (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (b : Candidate a.B) (m : Memory) : Prop where
  base : m 0 = w.ptr
  packet : Packet.Stored m w.ptr (packetWords (.terminal (a := a) d z xs ys b))
  wire : Layout.Parked (Frame.spill (.terminal (a := a) d z xs ys b) w)
    (Layout.wireBindings w a.n d.gamma.p xs.length ys.length) m
  arena : let s := Frame.spill (.terminal (a := a) d z xs ys b) w
          Layout.Parked s (Layout.areaBindings (Layout.areas s a.n xs.length ys.length)) m

private theorem slot_bounds (field : Layout.Binding) {w : Window} {n p l r : ℕ} {a : Layout.Areas}
    (mem : field ∈ Layout.wireBindings w n p l r ∨ field ∈ Layout.areaBindings a) :
    field.field.1 < Machine.fixedSlots ∧ field.field.1 ≠ 3 := by
  rcases mem with mem|mem <;>
    simp only [Layout.areaBindings,Layout.wireBindings,List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> decide

theorem page_after_first {a : Input} {w d z xs ys b m}
    (h : Termination.AfterFirst a w d z xs ys b m) (red : Reduction)
    (dom : (Request.terminal (a := a) d z xs ys b).domain red) : Page a w d z xs ys b m := by
  obtain ⟨before,ready,ret,_,_⟩ := h
  let p := Request.terminal (a := a) d z xs ys b
  let s := Frame.spill p w
  have ptr : (childWindow p w (Site.spill p)).ptr=s+page a.n a.S := by
    simp [p,s,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have caps := p.listsFit_of_domain red dom
  have gap := Machine.workspace_room a caps.1 caps.2
  have cells : Machine.fixedSlots+1 ≤ page a.n a.S := by unfold Machine.used at gap; omega
  have keep (e : Layout.Binding) (ok : e.field.1 < Machine.fixedSlots ∧ e.field.1 ≠ 3) :
      m (s+e.field.1) = before (s+e.field.1) := by
    apply ret.saved
    · exact Nat.le_add_right .. 
    · change s+e.field.1 < (childWindow p w (Site.spill p)).ptr-1
      rw [ptr]; omega
    · change s+e.field.1 ≠ s+3; omega
  exact ⟨ret.parent,ret.input,
    fun e he => (keep e (slot_bounds (a := Layout.areas s a.n xs.length ys.length) e (.inl he))).trans (ready.wire e he),
    fun e he => (keep e (slot_bounds (w := w) (n := a.n) (p := d.gamma.p) (l := xs.length)
      (r := ys.length) e (.inr he))).trans (ready.arena e he)⟩

theorem original_tables {a : Input} {w : Window} {d : GridData a.n} {z xs ys b m}
    (packed : Packet.Stored m w.ptr (packetWords (.terminal (a := a) d z xs ys b))) :
    Packet.Stored m (w.ptr+2) (pairs (entries a.B)) ∧
    ∀ i : Fin a.n, m (Layout.digits w a.n+i.val) = (d.gamma.u i : ℤ) := by
  let p := Request.terminal (a := a) d z xs ys b
  have payload : Packet.Stored m (w.ptr+1) p.payload := Packet.right (xs := [(p.payload.length : ℤ)]) packed
  have original : Packet.Stored m (w.ptr+1) (wordsB a.B ++ gridWords d) :=
    Packet.left (Packet.left (Packet.left (Packet.left payload)))
  have basis : wordsB a.B = (a.n : ℤ)::pairs (entries a.B) := by
    simp [wordsB,wordsV,entries,pairs,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_ofFn,Function.comp_def]
  have mat := Packet.left original
  rw [basis] at mat
  have data : Packet.Stored m (w.ptr+2) (pairs (entries a.B)) := Packet.right (xs := [(a.n : ℤ)]) mat
  have grid := Packet.right original
  rw [Layout.mat_length] at grid
  have gamma : Packet.Stored m (Layout.prime w a.n) (gammaWords d.gamma) := Packet.left (Packet.left grid)
  have tail := Packet.right (xs := [(d.gamma.p : ℤ)]) gamma
  have us : Packet.Stored m (Layout.digits w a.n) (List.ofFn fun i => (d.gamma.u i : ℤ)) := Packet.left tail
  exact ⟨data,fun i => by simpa using us i.val (by simp)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory
