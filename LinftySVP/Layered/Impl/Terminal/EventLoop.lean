import LinftySVP.Layered.Impl.Terminal.ScanHandoff
import LinftySVP.Layered.Impl.Terminal.ExactRefusal

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Seek Moments

def modelEnd {x : ScanPacket} (mode : State x) (b : Candidate x.a.B) (cash clock : ℕ) :=
  mode.events.foldl (Events.advance x.fee) ((⟨b,none⟩,cash),clock)

def tag {n : ℕ} {B : RationalBasis n} (v : SearchResult B) : ℤ :=
  match v.stop with | none => 0 | some e => -((e.ctorIdx+1 : ℕ):ℤ)

def Returned (x : ScanPacket) (v : SearchResult x.a.B) (m : Memory) :=
  incumbent x.a v.best ∧ End.Input x.w x.areas.incumbent (wordsV v.best.val) (tag v) m

def Tail (s : Image) (x : ScanPacket) (mode : State x) (b : Candidate x.a.B) (cash clock : ℕ) (m : Memory) :=
  let fin := modelEnd mode b cash clock
  ∃ u t, Steps x.w (.whilePos 4 (firstBody s)) m u t ∧ SameOutside (footprint x.w) m u ∧
    Returned x fin.1.1 u ∧ t+clock ≤ fin.2+mode.credit+3

theorem returned_control {x : ScanPacket} {v : SearchResult x.a.B} {m : Memory} (fit : x.Fits)
    (end_ : Returned x v m) : Returned x v (m.update ctl 1) := by
  have low := fit.low; have gap := fit.spill_limit.1
  exact ⟨end_.1,end_back end_.2 (by omega)⟩

theorem ctl_owned (w : Window) : ctl ∈ footprint w := Finset.mem_union_left _ (by decide : ctl ∈ Finset.range 258)

theorem done_tail (s : Image) {x : ScanPacket} {d : Catalog x} {b : Candidate x.a.B} {cash clock : ℕ} {m : Memory}
    (fit : x.Fits) (v : incumbent x.a b) (ready : State.atMem d b m .done) : Tail s x .done b cash clock m := by
  have cap := fit.spill_limit; have top := fit.parent; have cut := fit.split; have lo := fit.low
  obtain ⟨off,output⟩ := ready
  have step := Steps.whileDone (r := (4 : Fin 256)) (body := firstBody s) (by change ¬0 < m 4; omega)
    (show ctl < x.w.hi by change 256 < x.w.hi; omega) (show bits (m 4) ≤ _ from off ▸ Nat.zero_le _)
  exact ⟨_,3,step,(SameOutside.refl _ _).update (ctl_owned _) 1,returned_control fit (show Returned x ⟨b,none⟩ m from ⟨v,output⟩),by change 3+clock ≤ clock+0+3; omega⟩

theorem join_live (s : Image) {x : ScanPacket} {b b' : Candidate x.a.B} {cash cash' clock clock' : ℕ} {m v : Memory}
    {mode next : State x} {t : ℕ} (fit : x.Fits) (start : m 4=1) (body : Steps x.w (firstBody s) m v t)
    (frame : SameOutside (footprint x.w) m v) (child : Tail s x next b' cash' clock' (v.update ctl 1))
    (agreement : modelEnd mode b cash clock=modelEnd next b' cash' clock')
    (price : t+3+clock+next.credit ≤ clock'+mode.credit) :
    Tail s x mode b cash clock m := by
  obtain ⟨u,k,path,f,stop,bnd⟩ := child
  have cap := fit.spill_limit; have top := fit.parent; have cut := fit.split; have lo := fit.low
  have cc : ctl < x.w.hi := by change 256 < x.w.hi; omega
  have w1 : bits (1 : ℤ) ≤ (x.w.env 0).width := Merge.Rank.address_word x.w (by change 256 < x.w.hi at cc; omega : 1 ≤ x.w.hi)
  have all := Steps.whileMore (r := (4 : Fin 256)) (by change 0 < m 4; omega) cc (show bits (m 4) ≤ _ from start ▸ w1) body path
  unfold Tail
  rw [agreement]
  exact ⟨u,_,all,(frame.update (ctl_owned _) 1).trans f,stop,by omega⟩

theorem join_refused (s : Image) {x : ScanPacket} {b : Candidate x.a.B} {cash clock charge t : ℕ} {m v : Memory}
    {mode : State x} (fit : x.Fits) (inc : incumbent x.a b) (start : m 4=1) (body : Steps x.w (firstBody s) m v t)
    (frame : SameOutside (footprint x.w) m v) (off : v 4=0) (result : End.Input x.w x.areas.incumbent (wordsV b.val) (-5) v)
    (agreement : modelEnd mode b cash clock=((⟨b,some .work⟩,0),clock+charge)) (price : t+3 ≤ charge+mode.credit) :
    Tail s x mode b cash clock m := by
  have cap := fit.spill_limit; have top := fit.parent; have cut := fit.split; have lo := fit.low
  have cc : ctl < x.w.hi := by change 256 < x.w.hi; omega
  let back := v.update ctl 1
  have zero : back 4=0 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,off]
  have end_ := Steps.whileDone (r := (4 : Fin 256)) (body := firstBody s) (by change ¬0 < back 4; omega) cc (show bits (back 4) ≤ _ from zero ▸ Nat.zero_le _)
  have one : bits (1 : ℤ) ≤ (x.w.env 0).width := Merge.Rank.address_word x.w (by change 256 < x.w.hi at cc; omega : 1 ≤ x.w.hi)
  have all := Steps.whileMore (r := (4 : Fin 256)) (by change 0 < m 4; omega) cc (show bits (m 4) ≤ _ from start ▸ one) body end_
  have endInfo : Returned x ⟨b,some .work⟩ v := ⟨inc,result⟩
  unfold Tail
  rw [agreement]
  exact ⟨_,_,all,(frame.update (ctl_owned _) 1).update (ctl_owned _) 1,returned_control fit (returned_control fit endInfo),by dsimp only; omega⟩

end LinftySVP.Layered.Main.Impl.Terminal.Execution
