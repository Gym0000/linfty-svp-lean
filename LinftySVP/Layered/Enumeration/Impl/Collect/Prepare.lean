import LinftySVP.Layered.Enumeration.Impl.Collect.Parent
import LinftySVP.Layered.Enumeration.Impl.Collect.Copy

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

set_option linter.unusedSimpArgs false

def coordinateChild (w : Window) (parent : List ℤ) : Window :=
  ⟨payloadEnd w parent+1,w.hi,w.width,by have h := w.above; unfold payloadEnd; omega⟩

theorem coordinate_child_fits (a : Input) {w : Window} {parent : List ℤ} (x : Vec a.n)
    (fit : sized w a 5 parent) :
    sized (coordinateChild w parent) a 2 (coordinatePayload a x) := by
  have padding := packet_capacity a.n a.S
  have cap := fit.1
  have childLen : (coordinatePayload a x).length+2 ≤ page a.n a.S := by
    rw [coordinatePayload_length]
    unfold packetPadding bootstrapWords at padding
    omega
  exact ⟨by
    change (payloadEnd w parent+1)+(coordinatePayload a x).length+1+2*page a.n a.S ≤ w.hi
    unfold payloadEnd
    omega,fit.2⟩

theorem coordinate_child_available (s : Image) {a : Input} {w : Window} {parent : List ℤ} (x : Vec a.n)
    (hi : w.hi ≤ (rootWindow a).hi) (width : w.width ≤ (rootWindow a).width) (words : WordBound a (wordsV x)) :
    available s.prices s.base.image.reduction a (coordinateChild w parent) (.coordinates x) :=
  ⟨hi,width,words⟩

def updateBefore (a : Input) (b : Candidate a.B) : List ℤ := ([1] ++ wordsB a.B) ++ wordsV b.val

theorem updatePayload_eq (p : Prices) (a : Input) (b : Candidate a.B) (x : Vec a.n) :
    updatePayload p a b x = (updateBefore a b ++ wordsV x) ++ p.handle a := by
  simp [updatePayload,updateBefore,List.append_assoc]

theorem updatePayload_length (p : Prices) (a : Input) (b : Candidate a.B) (x : Vec a.n) :
    (updatePayload p a b x).length = 8+2*(a.n*a.n)+4*a.n := by
  simp only [updatePayload,List.length_append,List.length_cons,List.length_nil,basisLength,vectorLength,
    Amplify.handle_length]
  omega

structure UpdateWords (p : Prices) (a : Input) (w : Window) (b : Candidate a.B) (x : Vec a.n)
    (m : Memory) : Prop where
  basis : Stored m (w.ptr+2) (wordsB a.B)
  incumbent : Stored m (w.ptr+2+(wordsB a.B).length) (wordsV b.val)
  proposal : Stored m (w.ptr+2+(wordsB a.B).length+2*a.n) (wordsV x)
  handle : Stored m (payloadEnd w (updatePayload p a b x)-6) (p.handle a)

theorem update_readback {p : Prices} {a : Input} {w : Window} {b : Candidate a.B} {x : Vec a.n}
    {m : Memory} (h : PacketData w (updatePayload p a b x) m) : UpdateWords p a w b x m := by
  have all : Stored m (w.ptr+1) (updatePayload p a b x) := h.word
  have ht : Stored m (w.ptr+2) (wordsB a.B ++ (wordsV b.val ++ (wordsV x ++ p.handle a))) :=
    stored_right (xs := [1]) (by simpa [updatePayload,List.append_assoc] using all)
  have best := stored_right (xs := wordsB a.B) ht
  have prop := stored_right (xs := wordsV b.val) best
  rw [vectorLength] at prop
  have desc := stored_right (xs := wordsV x) prop
  rw [vectorLength] at desc
  have offset : payloadEnd w (updatePayload p a b x)-6 =
      w.ptr+2+(wordsB a.B).length+2*a.n+2*a.n := by
    simp only [payloadEnd,updatePayload_length,basisLength]
    omega
  exact ⟨stored_left ht,stored_left best,stored_left prop,offset.symm ▸ desc⟩

def stagedCoordinateWords (p : Prices) (a : Input) (w : Window) (b : Candidate a.B)
    (x : Vec a.n) (m : Memory) : Prop :=
  let parent := updatePayload p a b x
  let c := coordinateChild w parent
  m 0 = w.ptr ∧ m 7 = c.ptr ∧ m 8 = 0 ∧ m (c.ptr-1) = w.ptr ∧
  Stored m w.ptr ((parent.length : ℤ)::parent) ∧
  PacketData c (coordinatePayload a x) (m.update 0 c.ptr)

end LinftySVP.Layered.Enumeration.Impl.Collect
