import LinftySVP.Layered.Enumeration.Impl.Collect.Prepare
import LinftySVP.Layered.Enumeration.Impl.Collect.Receive
import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Call

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

def coordinateCallFee (p : Prices) (a : Input) :=
  enterOps+p.callback.atInput a+leaveOps

theorem coordinateReply_nonempty (a : Input) (x : Vec a.n) : coordinateReply a x ≠ [] := by
  by_cases h : x ∈ lattice a.B ∧ x ≠ 0 <;> simp [coordinateReply,h]

private theorem stripKeys {p : Prices} {a : Input} {w c : Window}
    {x : Vec a.n} {rs : List ℤ} {F : HProp} :
    resumed .reportBudget w c ((fun h => checkedKeys p a x ∧ packet c rs h) ∗ F) ⊢ₕ
      resumed .reportBudget w c (packet c rs ∗ F) := fun _ hs =>
  ⟨⟨hs.1.1,(sep_mono (fun _ h => h.2) (fun _ h => h)) _ hs.1.2⟩,hs.2⟩

theorem coordinateCall_usim (s : Image) (call : s.CallAt .coordinates)
    {a : Input} {w : Window} (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n)
    (fit : sized w a 5 (updatePayload s.prices a b x))
    (ok : available s.prices s.base.image.reduction a w (.update j b x))
    (L : ℕ) (hl : s.limit ≤ L) (F : HProp) :
    let p := s.prices
    let ps := updatePayload p a b x
    let c := coordinateChild w ps
    USim (p.window a) L (lowered (Image.call .coordinates (s.part .coordinates)))
      (fun u => Owns w (journalRep p a j ∗ F) u ∧ stagedCoordinateWords p a w b x u)
      (costed (coordinateCallFee p a) (coordinateReply a x))
      (fun y u => Owns w (journalRep p a j ∗ F) u ∧ Resumed w c .reportBudget ps [] y u) := by
  let p := s.prices; let ps := updatePayload p a b x
  let c := coordinateChild w ps; let xs := coordinatePayload a x
  let q := port p s.base.image.reduction a c (.coordinates x)
  let fee := coordinateCallFee p a
  let model := (costed enterOps ()).bind fun _ => (q.model ()).bind fun y => costed leaveOps y
  have modelEq : model = costed fee (coordinateReply a x) := by
    change ((costed enterOps ()).bind fun _ => (costed (p.callback.atInput a)
      (coordinateReply a x)).bind fun y => costed leaveOps y) = _
    simp [costed,fee,coordinateCallFee,Nat.add_assoc]
  have hc : sized c a 2 xs := coordinate_child_fits a x fit
  have room := hc.1
  have geo : Geometry w c ps 1 := ⟨rfl,rfl⟩
  obtain ⟨comp⟩ := call a w c (.coordinates x) trivial
    (coordinate_child_available s x ok.1 ok.2.1 ok.2.2.2.2) (by omega) le_rfl
    ok.1 ok.2.1 ps [] (by rfl) L hl ()
  change USim (p.window a) L (lowered (Image.call .coordinates (s.part .coordinates))) _ (costed fee _) _
  rw [← modelEq]
  refine USim.ofFramed comp () fun m ⟨own,base,child,zero,back,parent,packet⟩ => ?_
  let st : Staged w c ps [] xs m := ⟨base,child,zero,packet,parent,fun i h => by simp at h,back⟩
  refine ⟨Gap w c ps 0 m ∗ (journalRep p a j ∗ F), ?_, fun y hy u hu => ?_⟩
  · have ready := own.fill (staged_heap (X := q.pre ()) geo (saved := []) (by decide) st (fun _ hp => ⟨hc,hp⟩))
    rwa [sep_assoc] at ready
  · have val : y = coordinateReply a x := by
      change y ∈ model.value.support at hy; rw [modelEq] at hy
      exact (PMF.mem_support_pure_iff _ _).mp ((Model.costed_value fee (coordinateReply a x)) ▸ hy)
    exact resumed_raw (saved := []) geo (val ▸ coordinateReply_nonempty a x) (by decide)
      (holds_mono (sep_mono (stripKeys (p := p) (x := x)) (fun _ h => h)) hu)

structure CoordinateResult (p : Prices) (a : Input) (w : Window) (b : Candidate a.B)
    (x : Vec a.n) (m : Memory) : Prop where
  parent : PacketData w (updatePayload p a b x) m
  flag : m 3 = if x ∈ lattice a.B ∧ x ≠ 0 then 1 else 0
  coordinates : m 118 = (payloadEnd w (updatePayload p a b x)+3 : ℕ)
  words : x ∈ lattice a.B ∧ x ≠ 0 →
    Stored m (payloadEnd w (updatePayload p a b x)+3) (List.ofFn (coord a.B x))

theorem receiveCoordinateReturn {p : Prices} {a : Input} {w : Window}
    (b : Candidate a.B) (x : Vec a.n) {m : Memory} (hi : w.hi ≤ (rootWindow a).hi)
    (r : Resumed w (coordinateChild w (updatePayload p a b x)) .reportBudget
      (updatePayload p a b x) [] (coordinateReply a x) m) :
    ∃ u, Steps (p.window a) receiveCoordinates m u 10 ∧
      SameOutside (footprint w) m u ∧ CoordinateResult p a w b x u := by
  let parent := updatePayload p a b x; let ep := payloadEnd w parent; let c := coordinateChild w parent
  have wAbove := w.above; have cAbove := c.above
  have cAt : c.ptr = ep+1 := rfl; have cTop : c.hi = w.hi := rfl; have rb : ep = w.ptr+parent.length+1 := rfl
  have room : c.ptr+(coordinateReply a x).length+1 ≤ c.hi := r.packet.room
  have nz : 0 < (coordinateReply a x).length := List.length_pos_iff.mpr (coordinateReply_nonempty a x)
  have eq (i : ℕ) (h : i ≠ 0) : (m.update 0 c.ptr) i = m i := by simp only [Finsupp.update_apply,ite_eq_right h]
  have tag : m (ep+2) = (if x ∈ lattice a.B ∧ x ≠ 0 then 0 else -1) := by
    have v := r.packet.word 0 nz
    rw [Nat.add_zero,eq _ (by omega),cAt,show ep+1+1 = ep+2 by omega] at v
    rw [v,← Option.some.injEq,← List.getElem?_eq_getElem nz]; exact coordinateReply_tag a x
  obtain ⟨u,path,frame,pk,ptr,flag⟩ := receiveCoordinates_path x hi (by change ep+3 ≤ w.hi; omega) r.base
    ((eq 1 (by decide)).symm.trans r.packet.brkReg) ((eq 2 (by decide)).symm.trans r.packet.top)
    (Main.Impl.Terminal.Packet.head r.parent) (stored_right (xs := [(parent.length : ℤ)]) r.parent) tag
  refine ⟨u,path,frame.mono ((by decide : receiveWrites ⊆ Finset.range 258).trans (bankSubset w)),pk,flag,ptr,fun h i il => ?_⟩
  have il' : i+1 < (coordinateReply a x).length := by
    simp only [coordinateReply,ite_eq_left h,List.length_cons,List.length_ofFn] at il ⊢; omega
  have v := r.packet.word (i+1) il'
  rw [show c.ptr+1+(i+1) = ep+3+i by omega,eq _ (by omega)] at v
  change u (ep+3+i) = _
  rw [frame _ (by simp only [receiveWrites,Finset.mem_insert,Finset.mem_singleton]; omega)]
  simpa only [coordinateReply,ite_eq_left h,List.getElem_cons_succ] using v

end LinftySVP.Layered.Enumeration.Impl.Collect
