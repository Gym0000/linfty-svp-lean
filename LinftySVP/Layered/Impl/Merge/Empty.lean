import LinftySVP.Layered.Impl.Merge.Ports
import LinftySVP.Layered.Impl.Merge.Words

/-! Complete frozen wire-to-wire contract on the empty-left and empty-right
branches. The actual outer while never enters a guard on these requests. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Empty
open Algorithm Structured Model Kit Moments Search.InternalWork
open scoped Classical

def leftIndex (n : ℕ) := n*n*4+n+9
def leftAddr (w : Window) (n : ℕ) := w.ptr+leftIndex n
def rightAddr (w : Window) (n len : ℕ) := leftAddr w n+1+n*2*len

private theorem vecLength {n} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
private theorem basisLength {n} (B : RationalBasis n) : (wordsB B).length = 1+2*n*n := by
  simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,vecLength,Nat.mul_comm,Nat.add_comm]

private def header (a : Input) (d : GridData a.n) (j : ℕ) :=
  wordsB a.B ++ gridWords d ++ [(j : ℤ)]

private theorem headerLength (a : Input) (d : GridData a.n) (j : ℕ) :
    (header a d j).length+1 = leftIndex a.n := by
  simp [header,leftIndex,gridWords,gammaWords,wordsQ,basisLength]
  ring

structure Layout (w : Window) (m : Memory) (n l r : ℕ) : Prop where
  base : m 0 = w.ptr
  breakReg : m 1 = 257
  top : m 2 = w.hi
  dimension : m (w.ptr+1) = n
  left : m (leftAddr w n) = l
  right : m (rightAddr w n l) = r
  room : rightAddr w n l+1+2*n*r ≤ w.hi
  positive : 1 ≤ n

theorem packet_layout {a : Input} {d : GridData a.n} {j xs ys w m}
    (data : PacketData w (Request.payload (Request.merge (a := a) d j xs ys)) m) :
    Layout w m a.n xs.length ys.length := by
  let H := header a d j
  let L := listWords xs
  let R := listWords ys
  change PacketData w (H ++ L ++ R) m at data
  have hH : H.length+1 = leftIndex a.n := headerLength a d j
  have hL : L.length = 1+2*a.n*xs.length := listWords_length xs
  have hR : R.length = 1+2*a.n*ys.length := listWords_length ys
  have total := data.room
  simp only [List.length_append,hL,hR] at total
  have left := data.word H.length (by simp only [List.length_append,hL,hR]; omega)
  have right := data.word (H.length+L.length) (by simp only [List.length_append,hL,hR]; omega)
  have posL : 0 < L.length := by omega
  have posR : 0 < R.length := by omega
  have Laddr : w.ptr+1+H.length = leftAddr w a.n := by unfold leftAddr; omega
  have Raddr : w.ptr+1+(H.length+L.length) = rightAddr w a.n xs.length := by
    unfold rightAddr leftAddr; rw [Nat.mul_comm a.n 2]; omega
  refine ⟨data.base,data.brkReg,data.top,?_,?_,?_,?_,a.valid.1⟩
  · simpa [H,header,wordsB] using data.word 0 (by simp only [List.length_append,hL,hR]; omega)
  · rw [← Laddr,left,List.getElem_append_left (by simp; omega),List.getElem_append_right le_rfl]
    simp [L,listWords]
  · rw [← Raddr,right,List.getElem_append_right (by simp)]
    simp [R,listWords]
  · rw [← Raddr]; omega

private def bankWrites : Finset ℕ := Finset.range 257

private theorem bankFrame (w : Window) : bankWrites ⊆ footprint w := by
  intro i hi
  exact Finset.mem_union_left _ (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (by decide)))

private theorem sameData {m u : Memory} (same : SameOutside bankWrites m u) {i : ℕ} (hi : 256 < i) :
    u i = m i := same _ (by simp [bankWrites]; omega)

structure Ready (w : Window) (m : Memory) : Prop where
  base : m 0 = w.ptr
  breakReg : m 1 = 257
  top : m 2 = w.hi
  one : m 13 = 1
  two : m 14 = 2

private def leftTrace (w : Window) (n l : ℕ) : List Words.Instruction :=
  [.lit 13 1,.lit 14 2,.add 81 0 13 w.ptr 1,.load 40 81 (w.ptr+1) n,
   .mul 82 40 40 n n,.lit 83 4,.mul 82 82 83 (n*n) 4,.add 82 82 40 (n*n*4) n,
   .lit 83 9,.add 82 82 83 (n*n*4+n) 9,.add 82 0 82 w.ptr (leftIndex n),
   .load 56 82 (leftAddr w n) l]

private def rightTrace (w : Window) (n l r : ℕ) : List Words.Instruction :=
  [.add 83 82 13 (leftAddr w n) 1,.mul 84 40 14 n 2,.mul 84 84 56 (n*2) l,
   .add 83 83 84 (leftAddr w n+1) (n*2*l),.load 58 83 (rightAddr w n l) r]

private def replyTrace (w : Window) : List Words.Instruction :=
  [.lit 4 0,.lit 5 1,.lit 3 0,.store 0 14 w.ptr 2,.add 81 0 13 w.ptr 1,
   .store 81 3 (w.ptr+1) 0,.add 81 81 13 (w.ptr+1) 1,.store 81 3 (w.ptr+2) 0,
   .add 81 81 13 (w.ptr+2) 1,.store 1 81 257 (w.ptr+3)]

local macro "check_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [leftTrace,rightTrace,replyTrace,Words.valid,
    Words.replay,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
    Words.Instruction.value,Finsupp.update_apply,bankWrites,footprint, *] <;>
    (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

private theorem probeLeft {w m n l r} (h : Layout w m n l r) :
    let u := evalBlock Machine.probeLeft m
    Steps w (block Machine.probeLeft) m u 12 ∧ SameOutside bankWrites m u ∧ Ready w u ∧
      u 40 = n ∧ u 56 = l ∧ u 82 = (leftAddr w n : ℕ) := by
  obtain ⟨base,brk,top,dim,left,right,room,pos⟩ := h
  have above := w.above
  have bounds : w.ptr+(n*n*4+n+9) < w.hi := by unfold rightAddr leftAddr leftIndex at room; omega
  have hi : 256 < leftAddr w n := by unfold leftAddr; omega
  have lo : leftAddr w n < w.hi := bounds
  have numL : l ≤ w.hi := by
    have le := Nat.le_mul_of_pos_left l (show 0 < n*2 by omega)
    unfold rightAddr at room; omega
  have idx : n*n*4+n+9 = leftIndex n := rfl
  have addr : w.ptr+leftIndex n = leftAddr w n := rfl
  have boundIx : leftIndex n ≤ w.hi := by unfold leftIndex; omega
  have ok : Words.valid w bankWrites (leftTrace w n l) m := by check_words
  obtain ⟨safe,writes,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.probeLeft m at safe
  change writesIn bankWrites Machine.probeLeft m at writes
  change evalBlock Machine.probeLeft m = Words.replay (leftTrace w n l) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_,?_,?_⟩
  all_goals rw [eqn]
  · constructor <;> check_words
  all_goals check_words

private theorem probeRight {w : Window} {u : Memory} {n l r : ℕ} (ready : Ready w u)
    (dn : u 40 = n) (ll : u 56 = l) (lp : u 82 = (leftAddr w n : ℕ))
    (rr : u (rightAddr w n l) = r) (room : rightAddr w n l+1+2*n*r ≤ w.hi) (pos : 1 ≤ n) :
    let v := evalBlock Machine.probeRight u
    Steps w (block Machine.probeRight) u v 5 ∧ SameOutside bankWrites u v ∧ Ready w v ∧ v 58 = r := by
  obtain ⟨base,brk,top,one,two⟩ := ready
  have above := w.above
  have highL : 256 < leftAddr w n := by unfold leftAddr; omega
  have highR : 256 < rightAddr w n l := by unfold rightAddr; omega
  have ls := Nat.le_mul_of_pos_left l (show 0 < n*2 by omega)
  have rs := Nat.le_mul_of_pos_left r (show 0 < 2*n by omega)
  have sq : 2*n ≤ leftAddr w n := by
    unfold leftAddr leftIndex
    have := Nat.mul_le_mul_left n pos
    simp only [Nat.mul_one] at this; omega
  have all : leftAddr w n+1+n*2*l < w.hi := by unfold rightAddr at room; omega
  have addr : leftAddr w n+1+n*2*l = rightAddr w n l := rfl
  have ok : Words.valid w bankWrites (rightTrace w n l r) u := by check_words
  obtain ⟨safe,writes,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.probeRight u at safe
  change writesIn bankWrites Machine.probeRight u at writes
  change evalBlock Machine.probeRight u = Words.replay (rightTrace w n l r) u at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_⟩
  all_goals rw [eqn]
  · constructor <;> check_words
  · check_words

private theorem publish {w m} (ready : Ready w m) (room : w.ptr+3 ≤ w.hi) :
    let z := evalBlock Machine.emptyReply m
    Steps w (block Machine.emptyReply) m z 10 ∧ SameOutside (footprint w) m z ∧
      PacketData w [0,0] z ∧ z 4 = 0 ∧ z 5 = 1 := by
  obtain ⟨base,brk,top,one,two⟩ := ready
  have above := w.above
  have ok : Words.valid w (footprint w) (replyTrace w) m := by check_words
  obtain ⟨safe,writes,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.emptyReply m at safe
  change writesIn (footprint w) Machine.emptyReply m at writes
  change evalBlock Machine.emptyReply m = Words.replay (replyTrace w) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_,?_⟩
  all_goals rw [eqn]
  · refine ⟨?_,?_,?_,?_,room,?_,?_⟩
    · check_words
    · check_words
    · check_words
    · check_words
    · check_words
    · intro i hi
      have lt : i < 2 := hi
      interval_cases i <;> check_words
  all_goals check_words

private def Published (w : Window) (m : Memory) :=
  PacketData w [0,0] m ∧ m 4 = 0 ∧ m 5 = 1

private theorem control_update {w m} (ok : Published w m) : Published w (m.update ctl 1) := by
  obtain ⟨d,off,on⟩ := ok
  have hi := w.above
  have read (i : ℕ) (ne : i ≠ 256) : (m.update ctl 1) i = m i := by
    simp [show ctl = 256 by rfl,Finsupp.update_apply,ne]
  exact ⟨⟨(read 0 (by decide)).trans d.base,(read 1 (by decide)).trans d.brkReg,
    (read 2 (by decide)).trans d.top,(read 257 (by decide)).trans d.brk,d.room,
    (read w.ptr (by omega)).trans d.head,fun i h => (read _ (by omega)).trans (d.word i h)⟩,
    (read 4 (by decide)).trans off,(read 5 (by decide)).trans on⟩

private theorem control_frame (w : Window) (m : Memory) :
    SameOutside (footprint w) m (m.update ctl 1) := by
  intro i hi
  have ne : i ≠ ctl := by intro eq; subst i; simp [footprint,show ctl = 256 by rfl] at hi
  simp [Finsupp.update_apply,ne]

private theorem emptyStart {w m n l r} (h : Layout w m n l r) (empty : l = 0 ∨ r = 0) :
    ∃ u k, Steps w mergeStart m u k ∧ k ≤ 31 ∧ SameOutside (footprint w) m u ∧ Published w u := by
  obtain ⟨f,frame,ready,dn,ll,lp⟩ := probeLeft h
  have hi := w.above
  have room := h.room
  have room' : w.ptr+3 ≤ w.hi := by unfold rightAddr leftAddr leftIndex at room; omega
  have reg : ctl < w.hi := by change 256 < _; omega
  have pos := h.positive
  have capL : l ≤ w.hi := by
    have h' := Nat.le_mul_of_pos_left l (show 0 < n*2 by omega)
    unfold rightAddr at room; omega
  have lw : bits ((evalBlock Machine.probeLeft m) 56) ≤ (w.env 0).width := ll ▸ Rank.address_word w capL
  by_cases zero : l = 0
  · obtain ⟨p,ps,data,off,on⟩ := publish ready room'
    have branch := Steps.ifFalse (a := .seq (block Machine.probeRight)
      (.ifPos Machine.Reg.rightCount Machine.startNonempty (block Machine.emptyReply)))
      (r := Machine.Reg.leftCount) (by change ¬0 < (evalBlock Machine.probeLeft m) 56; rw [ll,zero]; decide) reg lw p
    exact ⟨_,_,f.seq branch,by decide,(frame.mono (bankFrame w)).trans (ps.trans (control_frame w _)),
      control_update ⟨data,off,on⟩⟩
  have cell := (sameData frame (by (unfold rightAddr leftAddr; omega))).trans h.right
  obtain ⟨g,gf,rd,rr⟩ := probeRight ready dn ll lp cell room pos
  obtain ⟨p,ps,data,off,on⟩ := publish rd room'
  have val : _ = (0:ℤ) := rr.trans (congrArg Nat.cast (empty.resolve_left zero))
  have rwid : bits ((evalBlock Machine.probeRight (evalBlock Machine.probeLeft m)) 58) ≤
      (w.env 0).width := val ▸ Nat.zero_le _
  have no := Steps.ifFalse (a := Machine.startNonempty) (r := Machine.Reg.rightCount)
    (by change ¬0 < (evalBlock Machine.probeRight (evalBlock Machine.probeLeft m)) 58; rw [val]; decide) reg rwid p
  have yes := Steps.ifTrue (b := block Machine.emptyReply) (r := Machine.Reg.leftCount)
    (by change 0 < (evalBlock Machine.probeLeft m) 56; rw [ll]; omega) reg lw (g.seq no)
  exact ⟨_,_,f.seq yes,by decide,((frame.trans gf).mono (bankFrame w)).trans
    (ps.trans (control_frame w _)),control_update ⟨data,off,on⟩⟩

private theorem exitLoop {w u} (body : Text) (ok : Published w u) :
    Steps w (.seq (.whilePos 4 body) mergeEnd) u (u.update ctl 1) 4 := by
  have above := w.above
  have room := ok.1.room
  have reg : ctl < w.hi := by change 256 < _; omega
  have off : ¬0 < u 4 := by rw [ok.2.1]; decide
  have z : bits (u 4) ≤ (w.env 0).width := ok.2.1 ▸ Nat.zero_le _
  have leave := Steps.whileDone (r := (4 : Fin 256)) (body := body) off reg z
  have changed := control_update ok
  have on : 0 < (u.update ctl 1) 5 := by rw [changed.2.2]; decide
  have width : bits ((u.update ctl 1) 5) ≤ (w.env 0).width := by
    rw [changed.2.2]; exact Rank.address_word w (show 1 ≤ w.hi by omega)
  exact leave.seq (Steps.ifTrue (r := (5 : Fin 256)) on reg width (Steps.skip w _))

/-- A checked execution of the frozen installed text. The frame is preserved
through both compiler control transfers, and the returned packet is [0,0]. -/
theorem steps (s : Image) (own : Installed s) {w m n l r} (h : Layout w m n l r)
    (empty : l = 0 ∨ r = 0) :
    ∃ u k, Steps w (s.text .merge) m u k ∧ k ≤ 35 ∧ SameOutside (footprint w) m u ∧
      PacketData w [0,0] u := by
  rw [text_eq s own]
  obtain ⟨u,k,path,bound,same,ok⟩ := emptyStart h empty
  exact ⟨_,_,path.seq (exitLoop _ ok),by omega,same.trans (control_frame w _),(control_update ok).1⟩

private theorem empty_model {a : Input} (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n))
    (empty : xs = [] ∨ ys = []) (hl : xs.length ≤ Lcap a.n) (hr : ys.length ≤ Lcap a.n) :
    Model.merge a.S d j xs ys = costed (setupFee a.n a.S xs.length ys.length+3) (.ok []) := by
  have pairs : candidatePairIds (OccurrenceList.ofList xs) (OccurrenceList.ofList ys)
      (ternary (rationalWidth a.n d.ell (j+1))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p _
    rcases empty with rfl | rfl
    · exact Fin.elim0 p.1
    · exact Fin.elim0 p.2
  have enough := setupFee_le (S := a.S) hl hr
  unfold setupFee at enough ⊢
  simp only [Model.merge,reserved,guardWork_def,ite_eq_left enough,pairs,List.map_nil,mergeScan,
    mergeScanWith,List.reverse_nil,costed,Comp.pay_pay]

private def execution (s : Image) (own : Installed s) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n))
    (empty : xs = [] ∨ ys = []) :
    Realization (s.text .merge) (protocol r sm a w (.merge d j xs ys)) w
      (fun _ => [0,0]) (fun _ => setupFee a.n a.S xs.length ys.length+3) where
  ceiling := 35
  paths m entry := by
    obtain ⟨_,f,_,hp⟩ := entry
    have lengths : xs.length = 0 ∨ ys.length = 0 := by simpa using empty
    obtain ⟨u,k,p,kb,frame,out⟩ := steps s own
      (packet_layout (a := a) (d := d) (j := j) (xs := xs) (ys := ys) (packetData ⟨f,hp⟩)) lengths
    refine ⟨u,k,p,kb,?_⟩
    intro _ F rec
    refine ⟨replaceSlice rec (fun _ h => packet_domain h.2) frame out.packet,?_⟩
    have fee := guard_budget a
    change 2*(1+24+12)+1 < overhead a.n a.S at fee
    have paid : overhead a.n a.S ≤ setupFee a.n a.S xs.length ys.length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

/-- One actual certificate for an empty side, chosen before the placed limit. -/
def certificate (s : Image) (own : Installed s) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n))
    (empty : xs = [] ∨ ys = []) : Certificate (s.text .merge) (protocol r sm a w (.merge d j xs ys)) :=
  (execution s own r sm a w d j xs ys empty).certificate

theorem contract (s : Image) (own : Installed s) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n))
    (empty : xs = [] ∨ ys = []) (hc : s.available r (.merge d j xs ys) w) (L : ℕ) :
    Contract (certificate s own r sm a w d j xs ys empty) w L := by
  apply (execution s own r sm a w d j xs ys empty).contract L _ (packet_unique w)
  intro x
  have fit := (Request.merge d j xs ys : Request a .merge).listsFit_of_domain r hc.1.2.1
  change mapC (answerWords listWords) (Model.merge a.S d j xs ys) = costed (setupFee a.n a.S xs.length ys.length+3) ([0,0] : List ℤ)
  rw [empty_model _ _ _ _ empty fit.1 fit.2]
  simp [mapC,costed,Comp.pay,Comp.bind_assoc,answerWords,listWords]

end LinftySVP.Layered.Main.Impl.Merge.Empty
