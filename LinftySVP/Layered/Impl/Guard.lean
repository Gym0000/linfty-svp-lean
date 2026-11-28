import LinftySVP.Layered.Impl.Kit

/-! C11 reads either three-word request, computes its signed return tag,
replaces the length header, and moves the break to the first reclaimed cell. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Guard
open Algorithm Structured Model Kit

private def prepare : Ops := [.const 3 1,.add 4 0 3,.load 5 4,.add 6 4 3,.load 7 6,
  .add 8 6 3,.load 9 8,.sub 10 9 7]
private def less : Ops := [.const 11 5,.sub 12 5 3,.mul 12 12 11,.const 13 1]
private def enough : Ops := [.const 11 (-4),.mul 12 5 11,.const 13 2,.sub 13 13 5,
  .sub 14 7 9,.store 6 14]
private def finish : Ops := [.store 0 13,.store 4 12,.add 14 4 13,.store 1 14]

def code : Text := .seq (block prepare) (.seq (.ifPos 10 (block less) (block enough)) (block finish))

private def words (listMode : Bool) (left fee : ℕ) : List ℤ := [if listMode then 1 else 0,left,fee]
private def reply (listMode : Bool) (left fee : ℕ) : List ℤ :=
  if listMode then (if left < fee then [0] else [-4])
  else (if fee ≤ left then [0,(left-fee : ℕ)] else [-5])

private theorem difference_width (x y : ℕ) {W : ℕ} (xw : bits (x : ℤ) ≤ W) (yw : bits (y : ℤ) ≤ W) :
    bits ((x : ℤ)-y) ≤ W := by
  rcases le_total y x with h | h
  · rw [← Nat.cast_sub h]
    exact (cast_bits_le (Nat.sub_le x y)).trans xw
  · rw [← neg_sub (y : ℤ) x,← Nat.cast_sub h]
    change (-(↑(y-x) : ℤ)).natAbs.size ≤ W
    simpa [addressBits,FasterSVP.RAM.bitsN] using (show addressBits (y-x) ≤ W from (cast_bits_le (Nat.sub_le y x)).trans yw)

private structure ReadState (w : Window) (mode : ℤ) (x y : ℕ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  one : m 3 = 1
  first : m 4 = (w.ptr+1 : ℕ)
  tag : m 5 = mode
  second : m 6 = (w.ptr+2 : ℕ)
  left : m 7 = x
  fee : m 9 = y
  test : m 10 = (y : ℤ)-x

private structure ReplyState (w : Window) (xs : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  first : m 4 = (w.ptr+1 : ℕ)
  tag : m 12 = xs[0]?.getD 0
  len : m 13 = xs.length
  tail : ∀ i (hi : i+1 < xs.length), m (w.ptr+2+i) = xs[i+1]

set_option maxHeartbeats 1400000

private theorem toNat_offset (a b : ℕ) : ((a : ℤ)+b).toNat = a+b := by omega
private theorem bits_offset (a b : ℕ) : bits ((a : ℤ)+b) = addressBits (a+b) := by rw [← Nat.cast_add]; rfl

local macro "guard_simp" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [prepare,less,enough,finish,evalBlock,safeBlock,safeOp,writesIn,footprint,
    Named.Op.lower,bank,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    Nat.add_assoc,Int.add_assoc, *] <;>
  simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_right,ite_eq_left,toNat_offset,bits_offset,Int.toNat_natCast,Nat.add_assoc,
    Nat.cast_add, Nat.cast_one, Int.add_assoc, *] <;> try norm_num1 <;>
  (repeat' apply And.intro) <;> first | trivial | omega | skip)

private theorem read_request {w : Window} {x y : ℕ} {tag : ℤ} {m : Memory}
    (data : PacketData w [tag,x,y] m) (wt : bits tag ≤ (w.env 0).width)
    (wx : bits (x : ℤ) ≤ (w.env 0).width) (wy : bits (y : ℤ) ≤ (w.env 0).width) :
    safeBlock w prepare m ∧ writesIn (footprint w) prepare m ∧ ReadState w tag x y (evalBlock prepare m) := by
  have base := data.base; have brk := data.brkReg; have top := data.top
  have above := w.above
  have room : w.ptr+4 ≤ w.hi := data.room
  have first : m (w.ptr+1) = tag := by simpa using data.word 0 (by simp)
  have second : m (w.ptr+2) = x := data.word 1 (by simp)
  have third : m (w.ptr+3) = y := data.word 2 (by simp)
  have ptr (j : ℕ) (hj : j ≤ 3) : bits ((w.ptr+j : ℕ) : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (show w.ptr+j ≤ w.hi by omega)).trans (by simp [Window.env]; omega)
  have ptr2 : ((w.ptr : ℤ)+2).toNat = w.ptr+2 := by omega
  have ptr3 : ((w.ptr : ℤ)+3).toNat = w.ptr+3 := by omega
  have baseWidth : bits (w.ptr : ℤ) ≤ (w.env 0).width := by simpa using ptr 0 (by decide)
  have unitWidth : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have p1 := ptr 1 (by decide); have p2 := ptr 2 (by decide); have p3 := ptr 3 (by decide)
  refine ⟨?_,?_,?_⟩
  · guard_simp
  · guard_simp
  · constructor <;> guard_simp

private theorem publish_reply {w : Window} {xs : List ℤ} {m : Memory}
    (data : ReplyState w xs m) (n : 1 ≤ xs.length) (room : w.ptr+xs.length+1 ≤ w.hi)
    (word : bits (xs[0]?.getD 0) ≤ (w.env 0).width) :
    safeBlock w finish m ∧ writesIn (footprint w) finish m ∧ PacketData w xs (evalBlock finish m) := by
  have above := w.above
  obtain ⟨base,brk,top,first,tag,len,tail⟩ := data
  have addr (a : ℕ) (ha : a ≤ w.hi) : bits (a : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le ha).trans (by simp [Window.env]; omega)
  have bw := addr w.ptr (by omega); have pw := addr (w.ptr+1) (by omega)
  have lw := addr xs.length (by omega); have ew := addr (w.ptr+1+xs.length) (by omega)
  have kw : bits (257 : ℤ) ≤ (w.env 0).width := addr 257 (by omega)
  have pos : 0 < xs.length := n
  have headWord : bits xs[0] ≤ (w.env 0).width := by simpa [pos] using word
  have endEq : (w.ptr : ℤ)+(1+xs.length) = (w.ptr+xs.length+1 : ℕ) := by omega
  have endWord : bits ((w.ptr : ℤ)+(1+xs.length)) ≤ (w.env 0).width := endEq ▸ addr _ room
  have endWord' : bits ((w.ptr : ℤ)+(xs.length+1)) ≤ (w.env 0).width := by simpa [add_comm (1:ℤ)] using endWord
  refine ⟨?_,?_,?_⟩
  · guard_simp
  · guard_simp; simp
  · refine ⟨?_,?_,?_,?_,room,?_,?_⟩
    all_goals try (solve | guard_simp)
    intro i hi
    cases i with
    | zero => simp (config := {failIfUnchanged := false}) (disch := omega) [finish,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        base,brk,first,len,tag,ite_eq_right]
    | succ j => have step := tail j hi; guard_simp; convert step using 2; omega

local macro "arm_simp" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [less,enough,evalBlock,writesIn,footprint,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  (try simp (disch := omega) only [ite_eq_right, Nat.cast_sub (by omega), Int.toNat_natCast, *]) <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | skip)

private theorem select_reply (w : Window) (m : Memory) (mode : Bool) (x y : ℕ)
    (data : ReadState w (if mode then 1 else 0) x y m) (room : w.ptr+4 ≤ w.hi)
    (wx : bits (x : ℤ) ≤ (w.env 0).width) (wy : bits (y : ℤ) ≤ (w.env 0).width)
    (W : 10 ≤ (w.env 0).width) :
    ∃ u k, Steps w (.ifPos 10 (block less) (block enough)) m u k ∧ k ≤ 9 ∧
      SameOutside (footprint w) m u ∧ ReplyState w (reply mode x y) u := by
  have above := w.above
  have reg : ctl < w.hi := by change 256 < _; omega
  have ctlMem : ctl ∈ footprint w := Finset.mem_union_left _ (by decide)
  obtain ⟨base,brk,top,one,firstWord,tag,secondWord,left,fee,test⟩ := data
  have tw : bits (m 10) ≤ (w.env 0).width := test ▸ difference_width y x wy wx
  have p2 : bits ((w.ptr : ℤ)+2) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+2 = (w.ptr+2 : ℕ) by omega]
    exact (cast_bits_le (show w.ptr+2 ≤ w.hi by omega)).trans (by simp [Window.env]; omega)
  have ptr2 : ((w.ptr : ℤ)+2).toNat = w.ptr+2 := by omega
  have c0 : bits 0 ≤ (w.env 0).width := by change 0 ≤ _; omega
  have c1 : bits 1 ≤ (w.env 0).width := by change 1 ≤ _; omega
  have c2 : bits 2 ≤ (w.env 0).width := by change 2 ≤ _; omega
  have c5 : bits 5 ≤ (w.env 0).width := by change 3 ≤ _; omega
  have cm1 : bits (-1) ≤ (w.env 0).width := by change 1 ≤ _; omega
  have cm4 : bits (-4) ≤ (w.env 0).width := by change 3 ≤ _; omega
  by_cases lt : x < y
  · have pos : 0 < m 10 := by omega
    have safe : safeBlock w less m := by cases mode <;> arm_simp
    have written : writesIn (footprint w) less m := by arm_simp
    refine ⟨_,_,Steps.ifTrue (r := 10) pos reg tw (Steps.block _ safe),by decide,evalBlock_frame written,?_⟩
    cases mode <;> constructor <;> (try simp [reply,lt,Nat.not_le.mpr lt]) <;> arm_simp
  · have off : ¬0 < m 10 := by omega
    have d := difference_width x y wx wy
    have safe : safeBlock w enough m := by cases mode <;> arm_simp
    have written : writesIn (footprint w) enough m := by arm_simp
    refine ⟨_,_,Steps.ifFalse (r := 10) off reg tw (Steps.block _ safe),by decide,(evalBlock_frame written).update ctlMem 1,?_⟩
    cases mode <;> constructor <;> (try simp [reply,lt,Nat.le_of_not_gt lt,show ctl = 256 from rfl,Finsupp.update_apply]) <;> arm_simp

private theorem run (w : Window) (mode : Bool) (x y : ℕ) (m : Memory)
    (data : PacketData w (words mode x y) m) (wx : bits (x : ℤ) ≤ (w.env 0).width)
    (wy : bits (y : ℤ) ≤ (w.env 0).width) (W : 10 ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 24 ∧ SameOutside (footprint w) m u ∧ PacketData w (reply mode x y) u := by
  have tag : bits (if mode then (1:ℤ) else 0) ≤ (w.env 0).width := by cases mode <;> exact (by decide : _ ≤ 10).trans W
  obtain ⟨qs,qw,read⟩ := read_request data tag wx wy
  obtain ⟨r,k,rs,rk,rw,ret⟩ := select_reply w _ mode x y read data.room wx wy W
  have len : 1 ≤ (reply mode x y).length ∧ (reply mode x y).length ≤ 2 := by
    cases mode <;> simp [reply] <;> split <;> simp
  have small : bits ((reply mode x y)[0]?.getD 0) ≤ (w.env 0).width := by
    cases mode <;> simp only [reply,Bool.false_eq_true,ite_false,ite_true] <;> split <;>
      first | exact (by decide : bits 0 ≤ 10).trans W | exact (by decide : bits (-4) ≤ 10).trans W
  have room : w.ptr+4 ≤ w.hi := data.room
  obtain ⟨ps,pw,output⟩ := publish_reply ret len.1 (by omega) small
  exact ⟨_,_,(Steps.block _ qs).seq (rs.seq (Steps.block _ ps)),by change 8+(k+4) ≤ 24; omega,
    (evalBlock_frame qw).trans (rw.trans (evalBlock_frame pw)),output⟩

private def port (w : Window) (a : Input) (mode : Bool) (x y : ℕ) :=
  wire a w 1 (words mode x y) id (costed 24 (reply mode x y))

private def realize (a : Input) (w : Window) (mode : Bool) (x y : ℕ)
    (wx : bits (x : ℤ) ≤ payloadBits a) (wy : bits (y : ℤ) ≤ payloadBits a) :
    Realization code (port w a mode x y) w (fun _ => reply mode x y) (fun _ => 24) where
  ceiling := 24
  paths m he := by
    obtain ⟨_,d,sz,hp⟩ := he
    have width : stdWidth a ≤ w.width := sz.2
    have paid : payloadBits a ≤ (w.env 0).width := (payload_fits_word a).trans (width.trans (by simp [Window.env]; omega))
    have ten : 10 ≤ (w.env 0).width := by
      have big : 10 ≤ stdWidth a := by unfold stdWidth; have := Nat.one_le_pow 6 (a.n+a.S+payloadBits a+2) (by omega); omega
      exact big.trans (width.trans (by simp [Window.env]; omega))
    obtain ⟨u,k,exec,bound,same,out⟩ := run w mode x y m (packetData ⟨d,hp⟩) (wx.trans paid) (wy.trans paid) ten
    refine ⟨u,k,exec,bound,?_⟩
    intro _ F hs
    exact ⟨replaceSlice hs (fun _ h => packet_domain h.2) same out.packet,bound⟩

private theorem map_costed {α β} (f : α → β) (k : ℕ) (x : α) : mapC f (costed k x) = costed k (f x) := by
  simp [mapC,costed,Comp.pay,Comp.bind_assoc]

private theorem work_port {N} (r : Reduction) (sm : SmallSolution N) (a : Input) (w : Window) (x y : ℕ) :
    protocol r sm a w (.workCheck x y) = port w a false x y := by
  simp only [protocol,port,wireAt,wire,Request.levels,Request.payload,words,map_costed]
  simp only [guardWork_def,reply,Bool.false_eq_true,ite_false]
  split <;> rfl

private theorem list_port {N} (r : Reduction) (sm : SmallSolution N) (a : Input) (w : Window) (x : ℕ) :
    protocol r sm a w (.listCheck x) = port w a true x (Lcap a.n) := by
  simp only [protocol,port,wireAt,wire,Request.levels,Request.payload,words,map_costed]
  simp only [guardList,reply,ite_true]
  split <;> rfl

private theorem port_contract (a : Input) (w : Window) (mode : Bool) (x y : ℕ)
    (wx : bits (x : ℤ) ≤ payloadBits a) (wy : bits (y : ℤ) ≤ payloadBits a) (L : ℕ) :
    Contract (realize a w mode x y wx wy).certificate w L :=
  (realize a w mode x y wx wy).contract L (fun _ => map_costed id 24 _) (packet_unique w)

private def certified (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (q : Request a .guard) (hc : s.available r q w) :
    {c : Certificate code (protocol r sm a w q) // ∀ L, Contract c w L} := by
  have width := hc.1.2.2
  cases q with
  | workCheck x y =>
    have wx := width (x : ℤ) (by simp [Request.payload]); have wy := width (y : ℤ) (by simp [Request.payload])
    let run := realize a w false x y wx wy
    rw [work_port]
    exact ⟨run.certificate,fun L => port_contract _ _ _ _ _ wx wy L⟩
  | listCheck x =>
    have wx := width (x : ℤ) (by simp [Request.payload]); have wy := width (Lcap a.n : ℤ) (by simp [Request.payload])
    let run := realize a w true x (Lcap a.n) wx wy
    rw [list_port]
    exact ⟨run.certificate,fun L => port_contract _ _ _ _ _ wx wy L⟩

def localCertificate (s : Image) : CodeCert s .guard code :=
  fun r sm a w q hc => (certified s r sm a w q hc).1

def certificate (s : Image) (part : s.part .guard = code) : SlotCert s .guard := install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Guard
