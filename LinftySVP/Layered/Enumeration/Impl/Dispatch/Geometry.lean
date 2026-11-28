import LinftySVP.Layered.Enumeration.Impl.Dispatch.Receive
import LinftySVP.Layered.Enumeration.Impl.Amplify.Pack

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit

theorem root_child_sized (a : Input) (xs : List ℤ) (h : xs.length+1 ≤ page a.n a.S)
    (levels : ℕ) (lev : levels ≤ treeDepth a.n+26) :
    sized (seedChild a) a levels xs := by
  have pages := packet_capacity a.n a.S
  have pad : 7 ≤ page a.n a.S := by unfold packetPadding at pages; omega
  have fit := (seeded_sized a).1
  have extra := Nat.mul_le_mul_right (page a.n a.S) lev
  have ready : 2*page a.n a.S + ((treeDepth a.n+26)*page a.n a.S) ≤
      (treeDepth a.n+30)*page a.n a.S := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · change (rootWindow a).ptr+(seeded a).length+1+6+1+xs.length+1+levels*page a.n a.S ≤
      (rootWindow a).hi
    omega
  · exact le_rfl

theorem root_seed_room (p : Prices) (a : Input) :
    sized (seedChild a) a 3 ([0] ++ seeded a ++ p.handle a) := by
  apply root_child_sized
  · have hpacket := packet_capacity a.n a.S
    have hseed := seeded_size a
    simp only [packetPadding] at hpacket
    simp only [List.length_append,List.length_cons,List.length_nil,Amplify.handle_length]
    omega
  · omega

theorem root_large_room (p : Prices) (a : Input) :
    sized (seedChild a) a (treeDepth a.n+26) (seeded a ++ p.handle a) := by
  apply root_child_sized _ _ _ _ le_rfl
  have hpacket := packet_capacity a.n a.S
  have hseed := seeded_size a
  simp only [packetPadding] at hpacket
  simp only [List.length_append,Amplify.handle_length]
  omega

theorem root_small_room (p : Prices) (a : Input) :
    sized (seedChild a) a 3 (wordsB a.B ++ p.handle a) := by
  apply root_child_sized
  · exact (extra_handle_fits_pages p a (initial a.B a.valid) 0).2.1
  · omega

end LinftySVP.Layered.Enumeration.Impl.Dispatch
