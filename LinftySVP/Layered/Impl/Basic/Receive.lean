import LinftySVP.Layered.Impl.Basic.Prepare

/-! Reading a return back into the spill page. The child packet stays in
place; its words after the tag are copied to the log (overwritten or
appended) or to the incumbent, and register 3 is recomputed from the tag. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)
open Merge

/-- Addresses: spill page, child packet, return length and copy cursor. -/
def recvA : Ops := [.const 10 1,.load 11 0,.add 12 0 11,.add 12 12 10,.load 7 12,.add 13 7 10,
  .load 14 7,.sub 14 14 10,.add 16 13 10,.const 8 0,.add 18 14 8]
/-- The incumbent, the log and its length cell. -/
def recvB : Ops := [.const 21 5,.add 22 12 21,.add 23 0 10,.load 23 23,.add 23 23 23,.add 24 22 23,
  .const 25 3,.add 25 12 25,.load 26 25]
/-- The live flag: the returned tag plus one. -/
def flagOps : Ops := [.load 3 13,.add 3 3 10]

/-- Where the returned words go. -/
inductive Mode | over | append | best

def Mode.dst : Mode → Ops
  | .over => [.add 17 24 8]
  | .append => [.add 17 24 26]
  | .best => [.add 17 22 8]

def Mode.tail : Mode → Ops
  | .over => [.store 25 14]
  | .append => [.add 27 26 14,.store 25 27]
  | .best => []

def Mode.target (md : Mode) (sv n ll : ℕ) : ℕ := match md with
  | .over => sv+5+(n+n)
  | .append => sv+5+(n+n)+ll
  | .best => sv+5

def Mode.logOf (md : Mode) (log y : List ℤ) : List ℤ := match md with
  | .over => y.drop 1
  | .append => log ++ y.drop 1
  | .best => log

def Mode.bestOf (md : Mode) (bw y : List ℤ) : List ℤ := match md with
  | .best => y.drop 1
  | _ => bw

def recvCore (md : Mode) : Text :=
  .seq (block recvA) (.seq (block recvB) (.seq (block flagOps) (.seq (block md.dst) Leaf.Copy.code)))

def recvCode (md : Mode) : Text := .seq (recvCore md) (block md.tail)

def recvRegs : Finset ℕ := {3,7,8,10,11,12,13,14,16,17,18,21,22,23,24,25,26}

local macro "trace_valid" : tactic => `(tactic|
  ((repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

private theorem block_ra {w : Window} {m : Memory} {P l cp L : ℕ} (above : 257 < P)
    (lo : P+l+1 < cp) (room : cp+L+1 ≤ w.hi) (pos : 1 ≤ L) (base : m 0 = P) (head : m P = l)
    (child : m (P+l+1) = cp) (len : m cp = L) :
    let u := evalBlock recvA m
    Steps w (block recvA) m u 11 ∧ SameOutside ({7,8,10,11,12,13,14,16,18} : Finset ℕ) m u ∧
      u 7 = cp ∧ u 8 = 0 ∧ u 10 = 1 ∧ u 12 = (P+l+1 : ℕ) ∧ u 13 = (cp+1 : ℕ) ∧
      u 14 = (L-1 : ℕ) ∧ u 16 = (cp+2 : ℕ) ∧ u 18 = (L-1 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1,.load 11 0 P l,.add 12 0 11 P l,.add 12 12 10 (P+l) 1,.load 7 12 (P+l+1) cp,
     .add 13 7 10 cp 1,.load 14 7 cp L,.sub 14 14 10 L 1,.add 16 13 10 (cp+1) 1,.lit 8 0,
     .add 18 14 8 (L-1) 0]
  have ok : Words.valid w ({7,8,10,11,12,13,14,16,18} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,head,child,len] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock recvA m = _ at e
  refine ⟨Steps.block recvA safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply] <;> omega

private theorem block_rb {w : Window} {m : Memory} {P sv n ll : ℕ} (above : 257 < P)
    (lo : P+1 < sv) (room : sv+5+(n+n) ≤ w.hi) (llHi : ll ≤ w.hi) (base : m 0 = P)
    (one : m 10 = 1) (spill : m 12 = sv) (dim : m (P+1) = n) (s3 : m (sv+3) = ll) :
    let u := evalBlock recvB m
    Steps w (block recvB) m u 9 ∧ SameOutside ({21,22,23,24,25,26} : Finset ℕ) m u ∧
      u 22 = (sv+5 : ℕ) ∧ u 24 = (sv+5+(n+n) : ℕ) ∧ u 25 = (sv+3 : ℕ) ∧ u 26 = ll := by
  let tr : List Words.Instruction :=
    [.lit 21 5,.add 22 12 21 sv 5,.add 23 0 10 P 1,.load 23 23 (P+1) n,.add 23 23 23 n n,
     .add 24 22 23 (sv+5) (n+n),.lit 25 3,.add 25 12 25 sv 3,.load 26 25 (sv+3) ll]
  have ok : Words.valid w ({21,22,23,24,25,26} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,one,spill,dim,s3] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock recvB m = _ at e
  refine ⟨Steps.block recvB safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply]

private theorem flag_block {w : Window} {m : Memory} {cp : ℕ} {y0 : ℤ} (room : cp+1 < w.hi)
    (bank : 256 < w.hi) (cur : m 13 = (cp+1 : ℕ)) (one : m 10 = 1) (val : m (cp+1) = y0)
    (word : bits y0 ≤ (w.env 0).width) :
    let u := evalBlock flagOps m
    Steps w (block flagOps) m u 2 ∧ SameOutside ({3} : Finset ℕ) m u ∧ u 3 = y0+1 := by
  have oneW : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  let tr : List Signed.Line := [.load 3 13 (cp+1) y0,.add 3 3 10 y0 1]
  have ok : Signed.valid w ({3} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
       Finsupp.update_apply,cur,one,val,word,oneW] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Signed.trace bank ok
  change evalBlock flagOps m = _ at e
  refine ⟨Steps.block flagOps safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
    Layered.Refines.Arithmetic.eval]

private theorem one_block {w : Window} {m : Memory} {d a b : Fin 256} {x y : ℕ} (hd : d.val ≠ a.val)
    (bank : 256 < w.hi) (room : x+y ≤ w.hi) (ha : m a.val = x) (hb : m b.val = y) :
    let u := evalBlock [.add d a b] m
    Steps w (block [.add d a b]) m u 1 ∧ SameOutside ({d.val} : Finset ℕ) m u ∧
      u d.val = (x+y : ℕ) := by
  let tr : List Words.Instruction := [.add d a b x y]
  have ok : Words.valid w ({d.val} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,ha,hb] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock [.add d a b] m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value]

private theorem dst_block {w : Window} {m : Memory} (md : Mode) {sv n ll : ℕ} (bank : 256 < w.hi)
    (room : sv+5+(n+n)+ll ≤ w.hi) (zero : m 8 = 0) (best : m 22 = (sv+5 : ℕ))
    (logStart : m 24 = (sv+5+(n+n) : ℕ)) (cnt : m 26 = ll) :
    let u := evalBlock md.dst m
    Steps w (block md.dst) m u 1 ∧ SameOutside ({17} : Finset ℕ) m u ∧
      u 17 = (md.target sv n ll : ℕ) := by
  cases md
  · have h := one_block (w := w) (m := m) (d := 17) (a := 24) (b := 8) (x := sv+5+(n+n)) (y := 0)
      (by decide) bank (by omega) logStart zero
    simpa [Mode.dst,Mode.target] using h
  · have h := one_block (w := w) (m := m) (d := 17) (a := 24) (b := 26) (x := sv+5+(n+n)) (y := ll)
      (by decide) bank (by omega) logStart cnt
    simpa [Mode.dst,Mode.target] using h
  · have h := one_block (w := w) (m := m) (d := 17) (a := 22) (b := 8) (x := sv+5) (y := 0)
      (by decide) bank (by omega) best zero
    simpa [Mode.dst,Mode.target] using h

/-- The read-back before the length update, on plain numbers: the return
`z :: zs` sits at `cp`, the spill page at `P+l+1`. -/
theorem recv_core {w : Window} (md : Mode) {u : Memory} {P l cp n ll : ℕ} {z : ℤ} {zs : List ℤ}
    (above : 257 < P) (lpos : 1 ≤ l) (room : cp+zs.length+2 ≤ w.hi)
    (tgt : md.target (P+l+1) n ll+zs.length < cp)
    (logHi : P+l+1+5+(n+n)+ll ≤ w.hi)
    (base : u 0 = P) (head : u P = l) (child : u (P+l+1) = cp) (len : u cp = (zs.length+1 : ℕ))
    (dim : u (P+1) = n) (s3 : u (P+l+1+3) = ll) (pkt : Stored u (cp+1) (z :: zs))
    (words : ∀ x ∈ z :: zs, bits x ≤ (w.env 0).width) :
    ∃ v, Steps w (recvCore md) u v (27+8*zs.length) ∧
      SameOutside (recvRegs ∪ Leaf.Copy.writes (md.target (P+l+1) n ll) zs.length) u v ∧
      Stored v (md.target (P+l+1) n ll) zs ∧ v 3 = z+1 ∧ v 10 = 1 ∧ v 14 = zs.length ∧
      v 25 = (P+l+1+3 : ℕ) ∧ v 26 = ll := by
  have tlo : P+l+1+5 ≤ md.target (P+l+1) n ll := by cases md <;> simp only [Mode.target] <;> omega
  obtain ⟨tag,rest⟩ := stored_cons.mp pkt
  obtain ⟨sa,fa,a7,a8,a10,a12,a13,a14,a16,a18⟩ := block_ra (w := w) (m := u) (P := P) (l := l)
    (cp := cp) (L := zs.length+1) above (by omega) (by omega) (by omega) base head child len
  rw [Nat.add_sub_cancel] at a14 a18
  set ua := evalBlock recvA u
  have ka : ∀ i, i ∉ ({7,8,10,11,12,13,14,16,18} : Finset ℕ) → ua i = u i := fa
  obtain ⟨sb,fb,b22,b24,b25,b26⟩ := block_rb (w := w) (m := ua) (P := P) (sv := P+l+1) (n := n)
    (ll := ll) above (by omega) (by omega) (by omega) ((ka 0 (by decide)).trans base) a10 a12
    ((ka _ (by simp; omega)).trans dim) ((ka _ (by simp; omega)).trans s3)
  set ub := evalBlock recvB ua
  have kb : ∀ i, i ∉ ({21,22,23,24,25,26} : Finset ℕ) → ub i = ua i := fb
  obtain ⟨sf,ff,f3⟩ := flag_block (w := w) (m := ub) (cp := cp) (y0 := z) (by omega) (by omega)
    ((kb 13 (by decide)).trans a13) ((kb 10 (by decide)).trans a10)
    ((kb _ (by simp; omega)).trans ((ka _ (by simp; omega)).trans tag)) (words z List.mem_cons_self)
  set uf := evalBlock flagOps ub
  have kf : ∀ i, i ∉ ({3} : Finset ℕ) → uf i = ub i := ff
  obtain ⟨sd,fd,d17⟩ := dst_block (w := w) (m := uf) md (sv := P+l+1) (n := n) (ll := ll) (by omega)
    logHi ((kf 8 (by decide)).trans ((kb 8 (by decide)).trans a8)) ((kf 22 (by decide)).trans b22)
    ((kf 24 (by decide)).trans b24) ((kf 26 (by decide)).trans b26)
  set ud := evalBlock md.dst uf
  have kd : ∀ i, i ∉ ({17} : Finset ℕ) → ud i = uf i := fd
  have back : ∀ i, 257 < i → ud i = u i := fun i hi =>
    (kd i (by simp; omega)).trans ((kf i (by simp; omega)).trans ((kb i (by simp; omega)).trans
      (ka i (by simp; omega))))
  have cur : Leaf.Copy.Cursor ud (cp+2) (md.target (P+l+1) n ll) zs.length :=
    ⟨(kd 16 (by decide)).trans ((kf 16 (by decide)).trans ((kb 16 (by decide)).trans a16)),d17,
      (kd 18 (by decide)).trans ((kf 18 (by decide)).trans ((kb 18 (by decide)).trans a18))⟩
  have data : Stored ud (cp+2) zs := stored_keep (by simpa [Nat.add_assoc] using rest)
    (fun i lo _ => back i (by omega))
  obtain ⟨uc,sc,fc,stc⟩ := Leaf.Copy.path (w := w) (xs := zs) (m := ud) (src := cp+2)
    (dst := md.target (P+l+1) n ll) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    cur data (fun x hx => words x (List.mem_cons_of_mem _ hx))
  have kc : ∀ i, i ∉ Leaf.Copy.writes (md.target (P+l+1) n ll) zs.length → uc i = ud i := fc
  have reg : ∀ r, r ≤ 15 → uc r = ud r := fun r hr => kc r (Leaf.Copy.reg_outside
    (by simp [Leaf.Copy.bankWrites]; omega) (by omega))
  have reg' : ∀ r, 21 ≤ r → r ≤ 255 → uc r = ud r := fun r lo hi => kc r (Leaf.Copy.reg_outside
    (by simp [Leaf.Copy.bankWrites]; omega) (by omega))
  refine ⟨uc,?_,?_,stc,?_,?_,?_,?_,?_⟩
  · have h := sa.seq (sb.seq (sf.seq (sd.seq sc)))
    rwa [show 11+(9+(2+(1+(8*zs.length+4)))) = 27+8*zs.length by omega] at h
  · refine (fa.mono ?_).trans ((fb.mono ?_).trans ((ff.mono ?_).trans ((fd.mono ?_).trans
      (fc.mono Finset.subset_union_right)))) <;> intro i hi <;>
    simp only [recvRegs,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hi ⊢ <;> omega
  · rw [reg 3 (by omega),kd 3 (by decide)]; exact f3
  · rw [reg 10 (by omega),kd 10 (by decide),kf 10 (by decide),kb 10 (by decide)]; exact a10
  · rw [reg 14 (by omega),kd 14 (by decide),kf 14 (by decide),kb 14 (by decide)]; exact a14
  · rw [reg' 25 (by omega) (by omega),kd 25 (by decide),kf 25 (by decide)]
    exact b25.trans (by push_cast; ring)
  · rw [reg' 26 (by omega) (by omega),kd 26 (by decide),kf 26 (by decide)]; exact b26

/-- Log length after the read-back. -/
def Mode.newLen (md : Mode) (ll k : ℕ) : ℕ := match md with
  | .over => k
  | .append => ll+k
  | .best => ll

private theorem recv_tail {w : Window} (md : Mode) {m : Memory} {sv ll k : ℕ} (high : 257 < sv)
    (room : sv+3 < w.hi) (hi : ll+k ≤ w.hi) (h25 : m 25 = (sv+3 : ℕ)) (h26 : m 26 = ll)
    (h14 : m 14 = k) (old : m (sv+3) = ll) :
    ∃ u, Steps w (block md.tail) m u md.tail.length ∧ SameOutside ({27,sv+3} : Finset ℕ) m u ∧
      u (sv+3) = (md.newLen ll k : ℕ) := by
  cases md
  · let tr : List Words.Instruction := [.store 25 14 (sv+3) k]
    have ok : Words.valid w ({27,sv+3} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
         Words.Instruction.value,h25,h14] <;> trace_valid
    obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
    change evalBlock [.store 25 14] m = _ at e
    refine ⟨_,Steps.block _ safe,evalBlock_frame fr,?_⟩
    change (evalBlock [.store 25 14] m) (sv+3) = _
    rw [e]
    simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Mode.newLen]
  · let tr : List Words.Instruction := [.add 27 26 14 ll k,.store 25 27 (sv+3) (ll+k)]
    have ok : Words.valid w ({27,sv+3} : Finset ℕ) tr m := by
      simp (config := {failIfUnchanged := false}) (disch := omega)
        [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
         Words.Instruction.value,Finsupp.update_apply,h25,h26,h14] <;> trace_valid
    obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
    change evalBlock [.add 27 26 14,.store 25 27] m = _ at e
    refine ⟨_,Steps.block _ safe,evalBlock_frame fr,?_⟩
    change (evalBlock [.add 27 26 14,.store 25 27] m) (sv+3) = _
    rw [e]
    simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Mode.newLen]
  · exact ⟨m,Steps.skip w m,SameOutside.refl _ _,old⟩

theorem packet_view {c : Window} {y : List ℤ} {u : Memory} {p : ℕ} (hc : 257 < c.ptr)
    (h : PacketData c y (u.update 0 p)) :
    u 1 = 257 ∧ u 2 = c.hi ∧ u 257 = (c.ptr+y.length+1 : ℕ) ∧ c.ptr+y.length+1 ≤ c.hi ∧
      u c.ptr = y.length ∧ Stored u (c.ptr+1) y := by
  have upd : ∀ i, i ≠ 0 → (u.update 0 (p : ℤ)) i = u i := fun i hi => by
    rw [Finsupp.update_apply,if_neg hi]
  refine ⟨?_,?_,?_,h.room,?_,?_⟩
  · rw [← upd 1 (by omega)]; exact h.brkReg
  · rw [← upd 2 (by omega)]; exact h.top
  · rw [← upd 257 (by omega)]; exact h.brk
  · rw [← upd _ (by omega)]; exact h.head
  · intro i hi; rw [← upd _ (by omega)]; exact h.word i hi

theorem packet_of_view {c : Window} {y : List ℤ} {u : Memory} (hc : 257 < c.ptr)
    (h1 : u 1 = 257) (h2 : u 2 = c.hi) (h257 : u 257 = (c.ptr+y.length+1 : ℕ))
    (room : c.ptr+y.length+1 ≤ c.hi) (hd : u c.ptr = y.length) (st : Stored u (c.ptr+1) y) :
    PacketData c y (u.update 0 c.ptr) := by
  have upd : ∀ i, i ≠ 0 → (u.update 0 (c.ptr : ℤ)) i = u i := fun i hi => by
    rw [Finsupp.update_apply,if_neg hi]
  refine ⟨by rw [Finsupp.update_apply,if_pos rfl],?_,?_,?_,room,?_,?_⟩
  · rw [upd 1 (by omega)]; exact h1
  · rw [upd 2 (by omega)]; exact h2
  · rw [upd 257 (by omega)]; exact h257
  · rw [upd _ (by omega)]; exact hd
  · intro i hi; rw [upd _ (by omega)]; exact st i hi

theorem newLen_eq (md : Mode) (log : List ℤ) (z : ℤ) (zs : List ℤ) :
    (md.logOf log (z :: zs)).length = md.newLen log.length zs.length := by
  cases md <;> simp [Mode.logOf,Mode.newLen]

theorem recvWrites_cell {d k i : ℕ} (lo : 257 < i) (h : i < d ∨ d+k ≤ i) :
    i ∉ recvRegs ∪ Leaf.Copy.writes d k := by
  simp only [recvRegs,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico]
  omega

theorem recvWrites_reg {d k r : ℕ} (hr : r ≤ 2) (hd : 257 < d) :
    r ∉ recvRegs ∪ Leaf.Copy.writes d k := by
  simp only [recvRegs,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico]
  omega

/-- A whole read-back from a resumed memory: the new home, the child packet
in place and the live flag. -/
theorem recv_path {a : Input} {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (md : Mode) {site : Site} {rem : ℕ} {bw log y : List ℤ} {u : Memory}
    (bwLen : bw.length = 2*a.n) (ne : y ≠ []) (words : ∀ z ∈ y, bits z ≤ (w.env 0).width)
    (bestLen : md = .best → y.length = 1+2*a.n) (cap : log.length ≤ logCap a)
    (fits' : (savedWords a w (kid a w) rem (md.bestOf bw y) (md.logOf log y)).length+1 ≤
      page a.n a.S)
    (res : Resumed w (kid a w) site (seeded a) (savedWords a w (kid a w) rem bw log) y u) :
    ∃ v j, Steps w (recvCode md) u v j ∧ j ≤ 29+8*(y.length-1) ∧ SameOutside (footprint w) u v ∧
      Home a w (kid a w) rem (md.bestOf bw y) (md.logOf log y) v ∧
      PacketData (kid a w) y (v.update 0 (kid a w).ptr) ∧ v 3 = y.headI+1 := by
  obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_ne_nil ne
  have above := w.above
  have geo := kid_geometry a w
  have hl := seeded_length' a
  have pr := page_room a
  have big : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n+20)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  have cpv : (kid a w).ptr = w.ptr+(seeded a).length+1+page a.n a.S := geo.ptr
  obtain ⟨q,sq⟩ : ∃ q, a.n*a.n = q := ⟨_,rfl⟩
  rw [sq] at hl
  have lc : logCap a = 8+3*a.n+2*q+4*(a.n*Lcap a.n) := by unfold logCap; rw [sq]
  obtain ⟨p1,p2,p257,proom,phd,pst⟩ := packet_view (by omega) res.packet
  rw [geo.top] at p2 proom
  simp only [List.length_cons] at p257 proom phd
  obtain ⟨sv,hsv⟩ : ∃ sv, w.ptr+(seeded a).length+1 = sv := ⟨_,rfl⟩
  have hs := res.saved
  rw [hsv] at hs cpv
  obtain ⟨s0,s1,s2,s3,s4,sb,sl⟩ := saved_iff.mp hs
  have sd := seededAt res.parent
  rw [savedWords_length] at fits'
  have tgt : md.target sv a.n log.length+zs.length < (kid a w).ptr := by
    cases md <;> simp only [Mode.target,Mode.bestOf,Mode.logOf,List.length_append,
      List.length_drop,List.length_cons] at fits' ⊢
    · omega
    · omega
    · have := bestLen rfl; simp at this; omega
  have tlo : sv+5 ≤ md.target sv a.n log.length := by cases md <;> simp only [Mode.target] <;> omega
  obtain ⟨v,st,fr,stv,v3,v10,v14,v25,v26⟩ := recv_core (w := w) md (u := u) (P := w.ptr)
    (l := (seeded a).length) (cp := (kid a w).ptr) (n := a.n) (ll := log.length) (z := z) (zs := zs)
    above (by omega) (by omega) (by rw [hsv]; exact tgt) (by omega) res.base sd.head (hsv ▸ s0) phd
    sd.dim (hsv ▸ s3) pst words
  rw [hsv] at fr stv v25
  generalize hdst : md.target sv a.n log.length = dst at fr stv tgt tlo
  have kv : ∀ i, 257 < i → (i < dst ∨ dst+zs.length ≤ i) → v i = u i := fun i lo h =>
    fr i (recvWrites_cell lo h)
  have kr : ∀ r, r ≤ 2 → v r = u r := fun r hr => fr r (recvWrites_reg hr (by omega))
  obtain ⟨t,stt,ft,t3⟩ := recv_tail (w := w) md (m := v) (sv := sv) (ll := log.length) (k := zs.length)
    (by omega) (by omega) (by omega) v25 v26 v14 ((kv _ (by omega) (Or.inl (by omega))).trans s3)
  have kt : ∀ i, i ∉ ({27,sv+3} : Finset ℕ) → t i = v i := ft
  have back : ∀ i, 257 < i → i ≠ sv+3 → (i < dst ∨ dst+zs.length ≤ i) → t i = u i :=
    fun i lo ne h => (kt i (by simp; omega)).trans (kv i lo h)
  have tr : ∀ r, r ≤ 2 → t r = u r := fun r hr => (kt r (by simp; omega)).trans (kr r hr)
  refine ⟨t,_,st.seq stt,?_,?_,⟨(tr 0 (by omega)).trans res.base,(tr 1 (by omega)).trans p1,
    (tr 2 (by omega)).trans p2,?_,?_⟩,?_,?_⟩
  · have : md.tail.length ≤ 2 := by cases md <;> simp [Mode.tail]
    simp only [List.length_cons]; omega
  · refine (fr.mono ?_).trans (ft.mono ?_) <;> intro i hi <;>
    simp only [recvRegs,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_insert,Finset.mem_union,
      Finset.mem_singleton,Finset.mem_Ico] at hi <;>
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] <;> omega
  · exact stored_keep res.parent (fun i lo hi => back i (by omega) (by simp at hi; omega)
      (Or.inl (by simp at hi; omega)))
  · have keepLow : ∀ i, sv ≤ i → i < dst → i ≠ sv+3 → t i = u i := fun i lo hi ne =>
      back i (by omega) ne (Or.inl hi)
    rw [hsv]
    refine saved_iff.mpr ⟨(keepLow _ le_rfl (by omega) (by omega)).trans s0,
      (keepLow _ (by omega) (by omega) (by omega)).trans s1,
      (keepLow _ (by omega) (by omega) (by omega)).trans s2,?_,
      (keepLow _ (by omega) (by omega) (by omega)).trans s4,?_,?_⟩
    · rw [t3,newLen_eq]
    all_goals cases md <;> simp only [Mode.target] at hdst <;> subst hdst
    · change Stored t (sv+5) bw
      exact stored_keep sb (fun i lo hi => keepLow i (by omega) (by rw [bwLen] at hi; omega)
        (by omega))
    · change Stored t (sv+5) bw
      exact stored_keep sb (fun i lo hi => keepLow i (by omega) (by rw [bwLen] at hi; omega)
        (by omega))
    · change Stored t (sv+5) zs
      exact stored_keep stv (fun i lo hi => kt i (by simp; omega))
    · change Stored t (sv+5+bw.length) zs
      rw [show sv+5+bw.length = sv+5+(a.n+a.n) by rw [bwLen]; ring]
      exact stored_keep stv (fun i lo hi => kt i (by simp; omega))
    · change Stored t (sv+5+bw.length) (log ++ zs)
      refine stored_append.mpr ⟨stored_keep sl (fun i lo hi => back i (by omega) (by omega)
        (Or.inl (by rw [bwLen] at lo hi; omega))),?_⟩
      rw [show sv+5+bw.length+log.length = sv+5+(a.n+a.n)+log.length by rw [bwLen]; ring]
      exact stored_keep stv (fun i lo hi => kt i (by simp; omega))
    · change Stored t (sv+5+zs.length) log
      have hz := bestLen rfl
      simp only [List.length_cons] at hz
      rw [bwLen] at sl
      rw [show zs.length = 2*a.n by omega]
      exact stored_keep sl (fun i lo hi => back i (by omega) (by omega) (Or.inr (by omega)))
  · refine packet_of_view (by omega) ((tr 1 (by omega)).trans p1)
      (by rw [tr 2 (by omega),p2,geo.top]) ?_ (by rw [geo.top]; simpa using proom) ?_ ?_
    · have k257 : t 257 = u 257 := (kt 257 (by simp; omega)).trans (fr 257 (by
        simp only [recvRegs,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
          Finset.mem_singleton,Finset.mem_Ico]; omega))
      rw [k257,p257,List.length_cons]
    · rw [back _ (by omega) (by omega) (Or.inr (by omega)),phd,List.length_cons]
    · intro i hi
      rw [back _ (by omega) (by omega) (Or.inr (by omega))]
      exact pst i hi
  · rw [kt 3 (by simp; omega)]; exact v3

/-! ### The seven sites -/

def siteMode : Site → Mode
  | .firstTree | .secondTree => .append
  | .terminal => .best
  | _ => .over

/-- The caller-owned read-back text of a basic site. -/
def receiveText (site : Site) : Text := recvCode (siteMode site)

theorem siteMode_log {site : Site} (mine : site.parent = .basic) (log y : List ℤ) :
    (siteMode site).logOf log y = siteLog site log y := by
  cases site <;> simp only [Site.parent,reduceCtorEq] at mine <;> rfl

theorem siteMode_best {site : Site} (mine : site.parent = .basic) (bw y : List ℤ) :
    (siteMode site).bestOf bw y = siteBest site bw y := by
  cases site <;> simp only [Site.parent,reduceCtorEq] at mine <;> rfl

/-- Instructions of the longest read-back path. -/
def recvCost (a : Input) : ℕ := 29+8*(logCap a+2*a.n)

theorem receive_path {a : Input} {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (site : Site) (rem : ℕ) (bw log y : List ℤ) (u : Memory) (mine : site.parent = .basic)
    (bwLen : bw.length = 2*a.n) (ne : y ≠ []) (words : ∀ z ∈ y, bits z ≤ (w.env 0).width)
    (term : site = .terminal → y.length = 1+2*a.n) (cap : log.length ≤ logCap a)
    (cap' : (siteLog site log y).length ≤ logCap a)
    (fits' : (savedWords a w (kid a w) rem (siteBest site bw y) (siteLog site log y)).length+1 ≤
      page a.n a.S)
    (res : Resumed w (kid a w) site (seeded a) (savedWords a w (kid a w) rem bw log) y u) :
    ∃ u' j, Steps w (receiveText site) u u' j ∧ j ≤ recvCost a ∧ SameOutside (footprint w) u u' ∧
      Landed a w (kid a w) site rem bw log y u' := by
  have bestLen : siteMode site = .best → y.length = 1+2*a.n := by
    intro h
    apply term
    cases site <;> simp only [siteMode,reduceCtorEq] at h ⊢
  have short : y.length-1 ≤ logCap a+2*a.n := by
    by_cases ht : site = .terminal
    · have := term ht; omega
    · have drop : y.length-1 ≤ (siteLog site log y).length := by
        cases site <;> simp only [Site.parent,reduceCtorEq] at mine <;>
          simp [siteLog] at ht ⊢
      omega
  rw [← siteMode_log mine,← siteMode_best mine] at fits'
  obtain ⟨v,j,st,cost,same,home,pk,flag⟩ :=
    recv_path fit (siteMode site) bwLen ne words bestLen cap fits' res
  refine ⟨v,j,st,by unfold recvCost; omega,same,⟨?_,pk,flag⟩⟩
  rw [← siteMode_log mine,← siteMode_best mine]
  exact home

end LinftySVP.Layered.Main.Impl.Basic
