import LinftySVP.Layered.Enumeration.Impl.Dispatch.Code
import LinftySVP.Layered.Enumeration.Impl.Amplify.Handle
import LinftySVP.Layered.Impl.Amplify.Start

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Merge
open Main.Impl.Amplify (regs_out size_le_page size_le_width)

def layoutScratch : Finset ℕ := Finset.Ico 3 257

structure ScanResult (a : Input) (m : Memory) : Prop where
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2
  three : m 15 = 3
  dimension : m 40 = a.n
  size : m 80 = a.S

theorem basis_in_packet {a : Input} {w : Window} {m : Memory}
    (pk : PacketData w (seeded a) m) :
    Main.Impl.Merge.Frame.Stored m (w.ptr+2) (Main.Impl.Merge.InputSize.words a) := by
  have source : Main.Impl.Terminal.Packet.Stored m (w.ptr+1) (seeded a) := pk.word
  rw [Main.Impl.Amplify.len_split a] at source
  have basis := Main.Impl.Terminal.Packet.left (xs := wordsB a.B) source
  rw [Main.Impl.Merge.InputSize.basis a] at basis
  exact Main.Impl.Terminal.Packet.right (xs := [a.n]) basis

private theorem sizes (a : Input) :
    a.n ≤ cap a.n a.S ∧ a.S ≤ cap a.n a.S ∧
      (rootWindow a).ptr+2+(Main.Impl.Merge.InputSize.words a).length ≤ (rootWindow a).hi := by
  have hsize := Preprocessing.Encoding.basis_dim_le_size a.B
  change a.n ≤ a.S at hsize
  have boot := seeded_size a
  have data := Main.Impl.Amplify.len_ge a
  change 1+2*(a.n*a.n)+2*a.n ≤ (seeded a).length at data
  rw [Main.Impl.Merge.InputSize.length]
  change a.n ≤ cap a.n a.S ∧ a.S ≤ cap a.n a.S ∧ 258+2+2*(a.n*a.n) ≤ cap a.n a.S
  unfold cap
  omega

/-- The matrix-size scanner reads the original wire words at the root.
Register 2 remains the local top, even though this path is billed globally. -/
theorem seed_scan (p : Prices) (a : Input) {m : Memory}
    (pk : PacketData (rootWindow a) (seeded a) m) :
    ∃ u k, Steps (p.window a) (.seq (block seedHead) Main.Impl.Merge.Machine.inputSizeCode) m u k ∧
      k ≤ 34*a.S+30 ∧ SameOutside layoutScratch m u ∧ ScanResult a u := by
  let W := p.window a
  let w := rootWindow a
  have hp := (Image.windowBounds p a).1
  have s := sizes a
  have nth : m (w.ptr+1) = a.n :=
    (pk.word 0 (Main.Impl.Amplify.len_pos a)).trans (Main.Impl.Amplify.seeded_head a)
  have room : w.ptr+2+(Main.Impl.Merge.InputSize.words a).length ≤ W.hi := s.2.2.trans hp
  have hsize : a.S ≤ W.hi := s.2.1.trans hp
  obtain ⟨head,frame,zero,one,two,three,dim⟩ :=
    Main.Impl.Amplify.start_head (w := W) w.above (by omega) (s.1.trans hp) pk.base nth
  let t := evalBlock seedHead m
  have fr : SameOutside layoutScratch m t := frame.mono (by decide)
  have data : Main.Impl.Merge.Frame.Stored t (W.ptr+2) (Main.Impl.Merge.InputSize.words a) := by
    intro i hi
    exact (regs_out fr (Or.inr (by change 257 ≤ 258+2+i; omega))).trans ((basis_in_packet pk) i hi)
  have base : t 0 = W.ptr := (fr 0 (by decide)).trans pk.base
  obtain ⟨u,k,scan,paid,scanned,sz⟩ := InputSize.steps (w := W) a t base dim zero one two three data room hsize
    (size_le_width a (Image.windowBounds p a).2)
  have full : Steps W (.seq (block seedHead) Main.Impl.Merge.Machine.inputSizeCode) m u (6+k) :=
    head.seq scan
  exact ⟨u,6+k,full,by omega,fr.trans (scanned.mono (by decide)),
    ⟨(scanned 12 (by decide)).trans zero,(scanned 13 (by decide)).trans one,
      (scanned 14 (by decide)).trans two,(scanned 15 (by decide)).trans three,
      (scanned 40 (by decide)).trans dim,sz⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Dispatch
