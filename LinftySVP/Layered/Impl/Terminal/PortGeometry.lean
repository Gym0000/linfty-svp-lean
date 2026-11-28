import LinftySVP.Layered.Impl.Terminal.HeavyGroupRows
import LinftySVP.Layered.Impl.Terminal.HeavyBuildRun
import LinftySVP.Layered.Impl.Terminal.GroupReservation
import LinftySVP.Layered.Impl.Terminal.ReportIteration

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Directory

structure ScanPacket where
  a : Input
  w : Window
  grid : GridData a.n
  center : Vec a.n
  left : List (Vec a.n)
  right : List (Vec a.n)
  original : Candidate a.B

namespace ScanPacket
def req (x : ScanPacket) := Request.terminal (a := x.a) x.grid x.center x.left x.right x.original
def s (x : ScanPacket) := Frame.spill x.req x.w
def c (x : ScanPacket) := childWindow x.req x.w (Site.spill x.req)
def total (x : ScanPacket) := x.left.length+x.right.length
def areas (x : ScanPacket) := Layout.areas x.s x.a.n x.left.length x.right.length
def fee (x : ScanPacket) := overhead x.a.n x.a.S
def leftBase (x : ScanPacket) := Packet.leftPtr x.w x.a.n+1
def rightBase (x : ScanPacket) := Packet.rightPtr x.w x.a.n x.left.length+1

structure Fits (x : ScanPacket) : Prop where
  low : 257 < x.s
  pre : x.w.ptr < x.s
  head : x.s+44=x.areas.template
  incumbent : x.areas.incumbent=x.areas.template+1+(wordsB x.a.B).length
  split : x.areas.incumbent+4*x.a.n=x.areas.records
  copy : x.areas.records+2*x.total=x.areas.sortTemp
  masks : x.areas.sortTemp+2*x.total=x.areas.masks
  counts : x.areas.masks+x.total=x.areas.counts
  links : x.areas.counts ≤ x.areas.links
  tableEnd : x.areas.links+3*((x.a.n+1)*2^x.a.n) ≤ x.c.ptr-1
  parent : x.c.ptr ≤ x.w.hi
  rowsL : x.leftBase+x.left.length*(2*x.a.n) ≤ x.w.hi
  rowsR : x.rightBase+x.right.length*(2*x.a.n) ≤ x.w.hi
  width : 2*x.a.n ≤ x.w.hi
  arena : x.s+Machine.used x.a.n x.left.length x.right.length ≤ x.w.hi

theorem fits (x : ScanPacket) {r : Reduction} (dom : x.req.domain r) (size : sized x.w x.a 8 x.req.payload) : Fits x := by
  have top := size.1
  change x.s+8*page x.a.n x.a.S ≤ x.w.hi at top
  have child : x.c.ptr=x.s+page x.a.n x.a.S := by simp [c,s,req,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have stored := Heavy.Builder.room_of_input dom size
  change x.s+Machine.used x.a.n x.left.length x.right.length < x.c.ptr ∧ _ at stored
  have above := x.w.above
  have pre : x.w.ptr < x.s := by dsimp [s,Frame.spill]; omega
  have tmp : x.s+44=x.areas.template := rfl
  have inc : x.areas.incumbent=x.areas.template+1+(wordsB x.a.B).length := by rw [Layout.mat_length]; rfl
  have recs : x.areas.incumbent+4*x.a.n=x.areas.records := by dsimp only [areas,Layout.areas,Layout.stride]; ring
  have mat : x.areas.matrices=x.areas.links+((x.a.n+1)*2^x.a.n)*3 := rfl
  have co : x.areas.cofactors=x.areas.matrices+(x.a.n*x.a.n)*3 := rfl
  have end_ : x.areas.cofactors+x.a.n=x.s+Machine.used x.a.n x.left.length x.right.length := Layout.areas_end ..
  have cc : x.areas.offsets=x.areas.counts+(x.a.n+1)*2^x.a.n := rfl
  have ids : x.areas.ids=x.areas.offsets+2^x.a.n := rfl
  have links : x.areas.links=x.areas.ids+x.right.length := rfl
  have chain : x.areas.counts ≤ x.areas.links := by rw [links,ids,cc]; exact Nat.le_trans (Nat.le_add_right ..) ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have stop : Packet.bestPtr x.w x.a.n x.left.length x.right.length + 2*x.a.n=x.s := by
    unfold s Frame.spill req; rw [payload_length]; unfold Packet.bestPtr Packet.rightPtr Packet.leftPtr fixedWords dataWords; ring
  have l : x.leftBase+x.left.length*(2*x.a.n)=Packet.rightPtr x.w x.a.n x.left.length := by unfold leftBase Packet.rightPtr; ring
  have r : x.rightBase+x.right.length*(2*x.a.n)=Packet.bestPtr x.w x.a.n x.left.length x.right.length := by unfold rightBase Packet.bestPtr; ring
  have lr : Packet.rightPtr x.w x.a.n x.left.length ≤ Packet.bestPtr x.w x.a.n x.left.length x.right.length := Nat.le_add_right ..
  exact ⟨by omega,pre,tmp,inc,recs,rfl,rfl,rfl,chain,by rw [Nat.mul_comm 3]; omega,by omega,by omega,by omega,by omega,stored.2⟩

end ScanPacket
end LinftySVP.Layered.Main.Impl.Terminal.Termination
