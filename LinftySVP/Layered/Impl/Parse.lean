import LinftySVP.Layered.Impl.Kit

/-! C0 reads the public tagged basis and produces the root matrix packet.
The input can occupy the register bank, including the compiler's control cell. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parse
open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private def bankCells : Finset ℕ := Finset.range 257

private def Path (w : Window) (d : Finset ℕ) (t : Text) (m : Memory) (K : ℕ)
    (Q : Memory → Prop) : Prop :=
  ∃ u k, Steps w t m u k ∧ k ≤ K ∧ SameOutside d m u ∧ Q u

private theorem Path.map {w d e t m K J P Q} (p : Path w d t m K P)
    (cells : d ⊆ e) (paid : K ≤ J) (post : ∀ u, P u → Q u) : Path w e t m J Q := by
  obtain ⟨u,k,steps,hk,same,hp⟩ := p
  exact ⟨u,k,steps,hk.trans paid,same.mono cells,post u hp⟩

private theorem Path.ofBlock {w d ops m K Q} (safe : safeBlock w ops m)
    (writes : writesIn d ops m) (paid : ops.length ≤ K) (post : Q (evalBlock ops m)) :
    Path w d (block ops) m K Q :=
  ⟨_,_,Steps.block ops safe,paid,evalBlock_frame writes,post⟩

private theorem whileNat {w d r body K} (owned : ctl ∈ d) (reg : ctl < w.hi)
    (I : ℕ → Memory → Prop)
    (guard : ∀ j m, I j m → m r.val = (j : ℤ))
    (word : ∀ j m, I j m → bits (m r.val) ≤ (w.env 0).width)
    (transfer : ∀ j m, I j m → I j (m.update ctl 1))
    (bodyRun : ∀ j m, I (j+1) m → Path w d body m K (I j)) :
    ∀ j m, I j m → Path w d (.whilePos r body) m (j*(K+3)+3) (I 0) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    refine ⟨_,3,Steps.whileDone (r := r) ?_ reg (word _ _ hm),by simp,
      (SameOutside.refl _ _).update owned _,transfer _ _ hm⟩
    rw [guard _ _ hm]
    omega
  | succ j ih =>
    intro m hm
    obtain ⟨u,k,steps,hk,same,hI⟩ := bodyRun j m hm
    obtain ⟨z,l,rest,hl,keep,hz⟩ := ih _ (transfer j u hI)
    refine ⟨z,1+k+2+l,Steps.whileMore (r := r) ?_ reg (word _ _ hm) steps rest,?_,
      (same.update owned _).trans keep,hz⟩
    · rw [guard _ _ hm]; positivity
    · rw [Nat.succ_mul]; omega

private theorem addrWord (w : Window) {n : ℕ} (hn : n ≤ w.hi) :
    bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le hn).trans (by simp [Window.env]; omega)

private theorem absWord {w : Window} {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B)
    (b : bits (B : ℤ) ≤ (w.env 0).width) : bits z ≤ (w.env 0).width :=
  (Nat.size_le_size h).trans b

private theorem bankSub {w : Window} (hi : 256 < w.hi) : bankCells ⊆ Finset.range w.hi := by
  intro i hi'
  simp only [bankCells,Finset.mem_range] at hi' ⊢
  omega

private theorem ctlInBank : ctl ∈ bankCells := by decide
private theorem ctl_eq : ctl = 256 := rfl
private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

/-- Interpret only the actual instructions of a straight-line block. -/
local macro "parse_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bankAddr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,bankCells,Finset.mem_range,Finset.mem_Ico,ctl_eq,← Nat.cast_add,
    ← Nat.cast_mul,Int.toNat_natCast, *] <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | skip)

local macro "direct_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bankAddr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,bankCells,Finset.mem_range,Finset.mem_Ico,ctl_eq,Int.toNat_natCast, *] <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | skip)

private def copyBase (S : ℕ) := 258+S
private def copiedCells (S : ℕ) := Finset.range 257 ∪ Finset.Ico (copyBase S+1) (copyBase S+max 256 S+1)

private theorem copyHi (a : Input) : copyBase a.S + max 256 a.S + 1 ≤ (rootWindow a).hi := by
  have b : a.S+2 ≤ (a.n+a.S+2)^2048 :=
    (show a.S+2 ≤ a.n+a.S+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have big : 258 ≤ (a.n+a.S+2)^2048 := by
    calc 258 ≤ (2:ℕ)^9 := by decide
         _ ≤ (a.n+a.S+2)^9 := Nat.pow_le_pow_left (by omega) _
         _ ≤ (a.n+a.S+2)^2048 := Nat.pow_le_pow_right (by omega) (by decide)
  have p : (a.n+a.S+2)^2048 ≤ page a.n a.S := by
    unfold page pageFactor
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have pp : page a.n a.S ≤ (treeDepth a.n+100)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  change copyBase a.S + max 256 a.S + 1 ≤ cap a.n a.S
  unfold copyBase cap
  omega

private theorem copiedSub {w : Window} {S : ℕ} (hi : copyBase S+max 256 S+1 ≤ w.hi) :
    copiedCells S ⊆ Finset.range w.hi := by
  intro i hs
  simp only [copiedCells,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at hs ⊢
  unfold copyBase at hi hs
  omega

private theorem rawRead {a : Input} {m : Memory} (h : holds (raw a) m) {i : ℕ}
    (hi : i < (rootWindow a).hi) : m i = loadBits (encodeBasis a.B) i := by
  change i < cap a.n a.S at hi
  exact holds_read h (fun _ hh => by rw [hh]; simp [Heap.slice,hi])

private theorem rawSmall {a : Input} {m : Memory} (h : holds (raw a) m) {i : ℕ}
    (lo : i ≠ 0) (hi : i < (rootWindow a).hi) : (m i).natAbs ≤ 2 := by
  rw [rawRead h hi]
  by_cases hlen : i ≤ a.S
  · let j : Fin a.S := ⟨i-1,by omega⟩
    have e : i = 1+j.val := by dsimp [j]; omega
    rw [e,loadBits_bit (encodeBasis a.B) j]
    split <;> decide
  · have out : i ∉ (loadBits (encodeBasis a.B)).support :=
      fun ha => hlen (Nat.lt_succ_iff.mp (Finset.mem_range.mp (loadBits_support_subset _ ha)))
    rw [Finsupp.notMem_support_iff.mp out]
    decide

private theorem headTag (a : Input) : loadBits (encodeBasis a.B) 1 = 2 := by
  have positive := a.valid.1
  have bits : a.n.bits ≠ [] := List.ne_nil_of_length_pos
    ((Preprocessing.NatEncoding.bits_length_pos _).mpr (by omega))
  obtain ⟨b,bs,h⟩ := List.exists_cons_of_ne_nil bits
  have input : encodeBasis a.B = true :: (b :: (Preprocessing.NatEncoding.pairs bs ++
      [false] ++ (encNat a.n ++ (List.ofFn (fun i => encVec (a.B i))).flatten))) := by
    simp [encodeBasis,encBasis,encMat,encNat,h,Preprocessing.NatEncoding.pairs,List.append_assoc]
  simpa [input] using loadBits_bit (encodeBasis a.B) ⟨0,(by (rw [input]; simp))⟩

/-- Cell 1 originally contains the known first marker of the positive row
dimension. Use it as the only writable direct register while saving the bank. -/
private def saveReg (r : Fin 256) : Ops :=
  [.const 1 (258+r.val : ℕ),.add 1 0 1,.store 1 r]

private def saveText : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (block (saveReg r)) (saveText rs)

private theorem save_one {w : Window} {S : ℕ} {m : Memory} (r : Fin 256) (hr : 2 ≤ r.val)
    (hi : copyBase S+max 256 S+1 ≤ w.hi) (head : m 0 = S)
    (word : bits (m r.val) ≤ (w.env 0).width) :
    let u := evalBlock (saveReg r) m
    Steps w (block (saveReg r)) m u 3 ∧
      SameOutside ({1,copyBase S+r.val} : Finset ℕ) m u ∧
      u (copyBase S+r.val) = m r.val := by
  have pointer : copyBase S+r.val < w.hi := by omega
  have r1 : r.val ≠ 1 := by omega
  have imm := addrWord w (show 258+r.val ≤ w.hi by unfold copyBase at hi; omega)
  have len := addrWord w (show S ≤ w.hi by unfold copyBase at hi; omega)
  have add : (S : ℤ) + (258+(r.val : ℤ)) = ((copyBase S : ℤ)+r.val) := by
    unfold copyBase; push_cast; ring
  have tn : ((S : ℤ) + (258+(r.val : ℤ))).toNat = copyBase S+r.val := by
    unfold copyBase; omega
  have wi : bits (258+(r.val : ℤ)) ≤ (w.env 0).width := by simpa using imm
  have wp : bits ((copyBase S : ℤ)+r.val) ≤ (w.env 0).width := by simpa using addrWord w pointer.le
  have signed : (S : ℤ) + (258+(r.val : ℤ)) < w.hi := by
    unfold copyBase at pointer; omega
  have safe : safeBlock w (saveReg r) m := by
    simp (disch := omega) [saveReg,safeBlock,safeOp,Named.Op.lower,bankAddr,Op.instruction,Op.eval,
      Finsupp.update_apply,memoryAddresses,operands,head,add,r1,wi,len,wp,signed,word]
    repeat' apply And.intro
    all_goals first | assumption | omega
  refine ⟨Steps.block _ safe,evalBlock_frame ?_,?_⟩
  · simp (disch := omega) [saveReg,writesIn,Named.Op.lower,bankAddr,Op.writeAddress,Op.eval,
      Finsupp.update_apply,head,tn]
  · have hh : copyBase S+r.val ≠ 1 := by unfold copyBase; omega
    simp (disch := omega) [saveReg,evalBlock,Named.Op.lower,bankAddr,Op.eval,
      Finsupp.update_apply,head,tn,hh,r1]

private theorem save_regs {w : Window} {S : ℕ} {m : Memory}
    (hi : copyBase S+max 256 S+1 ≤ w.hi) (head : m 0 = S)
    (regs : List (Fin 256)) (lower : ∀ r ∈ regs, 2 ≤ r.val)
    (word : ∀ r ∈ regs, bits (m r.val) ≤ (w.env 0).width) (distinct : regs.Nodup) :
    Path w ({1} ∪ (regs.map (fun i => copyBase S+i.val)).toFinset) (saveText regs) m (3*regs.length)
      (fun u => u 0 = S ∧
        (∀ r ∈ regs, u (copyBase S+r.val) = m r.val) ∧
        ∀ i, 2 ≤ i → i ≤ 256 → u i = m i) := by
  induction regs generalizing m with
  | nil =>
    exact ⟨m,0,Steps.skip _ _,by simp,SameOutside.refl _ _,head,by simp,fun _ _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨s,hstep,same,value⟩ :
        ∃ u, Steps w (block (saveReg r)) m u 3 ∧
          SameOutside ({1,copyBase S+r.val} : Finset ℕ) m u ∧
          u (copyBase S+r.val) = m r.val := ⟨_,save_one r (lower r (by simp)) hi head (word r (by simp))⟩
    have low (i : ℕ) (h : 2 ≤ i) (hq : i ≤ 256) : s i = m i :=
      same i (by simp [copyBase]; omega)
    have h0 : s 0 = S := (same 0 (by simp [copyBase]; omega)).trans head
    obtain ⟨u,k,rest,hk,frame,hhead,hvalues,hkeep⟩ := ih h0
      (fun i hi' => lower i (by simp [hi']))
      (fun i hi' => low i.val (lower i (by simp [hi'])) i.isLt.le ▸ word i (by simp [hi']))
      distinct.of_cons
    refine ⟨u,3+k,hstep.seq rest,by simp at hk ⊢; omega,?_,hhead,?_,?_⟩
    · refine (same.mono ?_).trans (frame.mono ?_)
      · intro i hi'
        simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,List.map_cons,
          List.toFinset_cons] at hi' ⊢
        tauto
      · intro i hi'
        simp_all
    · intro i hi'
      rcases List.mem_cons.mp hi' with rfl | his
      · rw [frame _ ?_,value]
        intro hh
        simp only [Finset.mem_union,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at hh
        obtain ⟨j,hj,he⟩ := hh.resolve_left (by simp [copyBase]; omega)
        exact (List.nodup_cons.mp distinct).1 ((Fin.ext (Nat.add_left_cancel he) : j = i) ▸ hj)
      · rw [hvalues i his,low _ (lower i (by simp [his])) i.isLt.le]
    · intro i hl hx
      rw [hkeep i hl hx,low i hl hx]

private def savedRegs := (List.finRange 256).drop 2

private theorem savedRegs_mem (r : Fin 256) : r ∈ savedRegs ↔ 2 ≤ r.val := by
  simp only [savedRegs,List.mem_drop_iff_getElem,List.getElem_finRange]
  constructor
  · rintro ⟨i,_,eq⟩
    have e : 2+i = r.val := congrArg Fin.val eq
    omega
  · intro h
    exact ⟨r.val-2,by simp; omega,Fin.ext (by change 2+(r.val-2) = r.val; omega)⟩

private theorem savedRegs_distinct : savedRegs.Nodup :=
  (List.drop_sublist _ _).nodup (List.nodup_finRange _)

private def setupCopy : Ops :=
  [.const 2 256,.load 2 2,.const 1 514,.add 1 0 1,.store 1 2,
   .const 1 259,.add 1 0 1,.const 2 2,.store 1 2,
   .const 20 257,.const 21 515,.add 21 0 21,.const 22 256,.sub 22 0 22,.const 23 1]

private def copyItem : Ops :=
  [.load 24 20,.store 21 24,.add 20 20 23,.add 21 21 23,.sub 22 22 23]

private def relocate : Text :=
  .seq (saveText savedRegs) (.seq (block setupCopy) (.whilePos 22 (block copyItem)))

private def copyFootprint (q k : ℕ) := bankCells ∪ Finset.Ico q (q+k)

private def copyRegs (p q : ℕ) (left : ℤ) (m : Memory) :=
  m 20 = p ∧ m 21 = q ∧ m 22 = left ∧ m 23 = 1

private theorem copyStep {w : Window} {m : Memory} {p q k : ℕ}
    (ready : copyRegs p q (k+1 : ℕ) m) (above : 257 ≤ p) (sep : p < q)
    (room : q+1 ≤ w.hi) (left : k+1 ≤ w.hi) (val : bits (m p) ≤ (w.env 0).width) :
    let u := evalBlock copyItem m
    Steps w (block copyItem) m u 5 ∧ SameOutside (copyFootprint q 1) m u ∧
      copyRegs (p+1) (q+1) k u ∧ u q = m p ∧ u 0 = m 0 := by
  obtain ⟨src,dst,c,one⟩ := ready
  have bh : 257 < w.hi := by omega
  have wp := addrWord w (show p ≤ w.hi by omega)
  have wq := addrWord w (show q ≤ w.hi by omega)
  have wk := addrWord w left
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (show 1 ≤ w.hi by omega)
  have a20 : 20 ≠ q := by omega
  have a21 : 21 ≠ q := by omega
  have a22 : 22 ≠ q := by omega
  have a23 : 23 ≠ q := by omega
  have a0 : 0 ≠ q := by omega
  have safe : safeBlock w copyItem m := by
    unfold copyItem
    parse_eval
  refine ⟨Steps.block _ safe, evalBlock_frame ?_,?_,?_,?_⟩
  · unfold copyItem copyFootprint
    parse_eval
  · unfold copyRegs copyItem
    parse_eval
  · unfold copyItem
    parse_eval
  · unfold copyItem
    parse_eval

private theorem copyLoop {w : Window} {m : Memory} {p q k : ℕ}
    (start : copyRegs p q k m) (above : 257 ≤ p) (sep : p+k ≤ q)
    (room : q+k ≤ w.hi) (word : ∀ i < k, bits (m (p+i)) ≤ (w.env 0).width) :
    Path w (copyFootprint q k) (.whilePos 22 (block copyItem)) m (8*k+3)
      (fun u => u 0 = m 0 ∧ ∀ i < k, u (q+i) = m (p+i)) := by
  induction k generalizing m p q with
  | zero =>
    have bh : 256 < w.hi := by omega
    obtain ⟨_,_,off,_⟩ := start
    have noWord : bits (m 22) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 22) (by simp [off]) bh noWord,
      by simp,(SameOutside.refl _ _).update (Finset.mem_union_left _ ctlInBank) _,
      by simp [Finsupp.update_apply,ctl_eq]⟩
  | succ k ih =>
    have bh : 256 < w.hi := by omega
    let u := evalBlock copyItem m
    have pos : 0 < m 22 := by rw [start.2.2.1]; positivity
    have wg := addrWord w (show k+1 ≤ w.hi by omega)
    rw [← start.2.2.1] at wg
    obtain ⟨body,frame,done,stored,head⟩ := copyStep (w := w) start above (by omega) (by omega)
      (by omega) (by simpa using word 0 (by omega))
    have next : copyRegs (p+1) (q+1) k (u.update ctl 1) := by
      obtain ⟨a,b,c,d⟩ := done
      simp [u,copyRegs,Finsupp.update_apply,ctl_eq,a,b,c,d]
    have localFrame := frame.update (Finset.mem_union_left _ ctlInBank) 1
    have values (i : ℕ) (hi : i < k) : (u.update ctl 1) (p+1+i) = m (p+1+i) :=
      localFrame _ (by simp [copyFootprint,bankCells]; omega)
    obtain ⟨z,j,loop,hj,keep,hz,hcopy⟩ := ih next (by omega) (by omega) (by omega)
      (fun i hi => by rw [values i hi, Nat.add_assoc]; exact word (1+i) (by omega))
    refine ⟨z,1+5+2+j,Steps.whileMore (r := 22) pos bh wg body loop,by omega,?_,?_,?_⟩
    · refine (localFrame.mono ?_).trans (keep.mono ?_)
      all_goals intro i hi; simp [copyFootprint,bankCells] at hi ⊢; omega
    · simpa [Finsupp.update_apply,ctl_eq, u] using hz.trans
        (show (u.update ctl 1) 0 = m 0 by simpa [Finsupp.update_apply,ctl_eq,u] using head)
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,Nat.add_zero,keep _ ?_,Finsupp.update_apply,ite_eq_right (by rw [ctl_eq]; omega : q ≠ ctl)]
        · exact stored
        · simp [copyFootprint,bankCells]; omega
      | succ i =>
        have e := hcopy i (by omega)
        rw [values i (by omega)] at e
        simpa [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm i 1,Nat.add_comm i 1] using e

private def setupCells (S : ℕ) := bankCells ∪ {copyBase S+1,copyBase S+256}

private theorem setup_copy {w : Window} {S : ℕ} {m : Memory}
    (hi : copyBase S+max 256 S+1 ≤ w.hi) (head : m 0 = S) (old : bits (m 256) ≤ (w.env 0).width) :
    Path w (setupCells S) (block setupCopy) m 15
      (fun u => u 0 = S ∧ copyRegs 257 (copyBase S+257) ((S : ℤ)-256) u ∧
        u (copyBase S+1) = 2 ∧ u (copyBase S+256) = m 256) := by
  have wide := hi
  unfold copyBase at wide
  have wk (k : ℕ) (hk : k ≤ 515) : bits (k : ℤ) ≤ (w.env 0).width :=
    addrWord w (by omega)
  have wl := addrWord w (show S ≤ w.hi by omega)
  have wd (k : ℕ) (h : k ≤ 257) : bits ((copyBase S : ℤ)+k) ≤ (w.env 0).width :=
    by rw [← Nat.cast_add]; exact addrWord w (by omega)
  have h1 : S+259 = copyBase S+1 := by unfold copyBase; omega
  have h256 : S+514 = copyBase S+256 := by unfold copyBase; omega
  have h257 : S+515 = copyBase S+257 := by unfold copyBase; omega
  have f1 : (S : ℤ)+259 = (copyBase S+1 : ℕ) := by exact_mod_cast h1
  have f256 : (S : ℤ)+514 = (copyBase S+256 : ℕ) := by exact_mod_cast h256
  have f257 : (S : ℤ)+515 = (copyBase S+257 : ℕ) := by exact_mod_cast h257
  have f1' : ((S : ℤ)+259).toNat = copyBase S+1 := by rw [f1,Int.toNat_natCast]
  have f256' : ((S : ℤ)+514).toNat = copyBase S+256 := by rw [f256,Int.toNat_natCast]
  have m1 : copyBase S+1 < w.hi := by omega
  have m256 : copyBase S+256 < w.hi := by omega
  have hbase : 258 ≤ copyBase S := by unfold copyBase; omega
  have w256 : bits 256 ≤ (w.env 0).width := wk 256 (by decide)
  have w514 : bits 514 ≤ (w.env 0).width := wk 514 (by decide)
  have w259 : bits 259 ≤ (w.env 0).width := wk 259 (by decide)
  have w515 : bits 515 ≤ (w.env 0).width := wk 515 (by decide)
  have w2 : bits 2 ≤ (w.env 0).width := wk 2 (by decide)
  have w1 : bits 1 ≤ (w.env 0).width := wk 1 (by decide)
  have wd256 : bits ((copyBase S : ℤ)+256) ≤ (w.env 0).width := wd 256 (by decide)
  have sq : bits ((S : ℤ)+514) ≤ (w.env 0).width := by
    rw [f256,Nat.cast_add]; exact wd 256 (by decide)
  have sr : bits ((S : ℤ)+259) ≤ (w.env 0).width := by
    rw [f1,Nat.cast_add]; exact wd 1 (by decide)
  apply Path.ofBlock (paid := by decide)
  · unfold setupCopy
    parse_eval
  · unfold setupCopy setupCells
    parse_eval
  · unfold setupCopy copyRegs
    parse_eval

private theorem tail_copy {w : Window} {S : ℕ} {m : Memory}
    (hi : copyBase S+max 256 S+1 ≤ w.hi)
    (start : copyRegs 257 (copyBase S+257) ((S : ℤ)-256) m)
    (word : ∀ i < S-256, bits (m (257+i)) ≤ (w.env 0).width) :
    Path w (copyFootprint (copyBase S+257) (S-256)) (.whilePos 22 (block copyItem)) m (8*(S-256)+3)
      (fun u => u 0 = m 0 ∧ ∀ i < S-256, u (copyBase S+257+i) = m (257+i)) := by
  have base : 258+S = copyBase S := rfl
  by_cases h : 256 ≤ S
  · have eq : (S:ℤ)-256 = ((S-256 : ℕ) : ℤ) := by omega
    rw [eq] at start
    exact copyLoop start le_rfl (by omega) (by omega) word
  · have bh : 256 < w.hi := by omega
    have off : ¬0 < m 22 := by have := start.2.2.1; omega
    have small : (m 22).natAbs ≤ 256 := by rw [start.2.2.1]; omega
    refine ⟨_,3,Steps.whileDone (r := 22) off bh (absWord small (addrWord w (by omega))),
      by omega,(SameOutside.refl _ _).update (Finset.mem_union_left _ ctlInBank) _,?_⟩
    refine ⟨by simp [Finsupp.update_apply,ctl_eq],?_⟩
    intro i hi'
    omega

open Implementation.PacketParsing (StreamAt tag pairs)

private theorem relocate_spec (a : Input) (m : Memory) (rawIn : holds (raw a) m) :
    Path (rootWindow a) (Finset.range (rootWindow a).hi) relocate m (800+8*a.S)
      (fun u => u 0 = a.S ∧ StreamAt u (copyBase a.S+1) (encodeBasis a.B)) := by
  let w := rootWindow a
  let S := a.S
  have hi : copyBase S+max 256 S+1 ≤ w.hi := copyHi a
  have base : copyBase S = 258+S := rfl
  have baseMin : 258 ≤ copyBase S := by rw [base]; omega
  have room0 : 0 < (rootWindow a).hi := by change 0 < w.hi; omega
  have header : m 0 = S := (rawRead rawIn room0).trans (loadBits_header _)
  have small (i : ℕ) (pos : i ≠ 0) (use : i < w.hi) : bits (m i) ≤ (w.env 0).width :=
    absWord (rawSmall rawIn pos use) (addrWord w (by omega : 2 ≤ w.hi))
  obtain ⟨s,k,first,hk,fs,sh,save,low⟩ := save_regs hi header savedRegs
    (fun r hr => (savedRegs_mem r).mp hr)
    (fun r hr => small r.val (by have := (savedRegs_mem r).mp hr; omega) (by have := r.isLt; omega))
    savedRegs_distinct
  have s256 : bits (s 256) ≤ (w.env 0).width := by rw [low 256 (by decide) (by decide)]; exact small 256 (by decide) (by omega)
  obtain ⟨u,l,setup,hl,fu,uh,regs,at1,at256⟩ := setup_copy hi sh s256
  have source (i : ℕ) (h : i < S-256) : u (257+i) = m (257+i) := by
    rw [fu _ (by simp [setupCells,bankCells,base]; omega),
      fs _ (by
        simp only [Finset.mem_union,Finset.mem_singleton,List.mem_toFinset,List.mem_map,not_or]
        refine ⟨by omega,?_⟩
        rintro ⟨r,_,eq⟩
        have := r.isLt
        omega)]
  obtain ⟨z,j,last,hj,fz,zh,bytes⟩ := tail_copy hi regs
    (fun i h => by rw [source i h]; exact small (257+i) (by omega) (by omega))
  have cs : copiedCells S ⊆ Finset.range w.hi := copiedSub hi
  have saveSub : ({1} ∪ (savedRegs.map (fun i => copyBase S+i.val)).toFinset) ⊆ copiedCells S := by
    intro i hi'
    simp only [Finset.mem_union,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at hi'
    rcases hi' with rfl | ⟨r,hr,rfl⟩
    · exact Finset.mem_union_left _ (by decide)
    · have l := (savedRegs_mem r).mp hr; have h := r.isLt
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr (by omega))
  have setupSub : setupCells S ⊆ copiedCells S := by
    intro i hi'
    simp only [setupCells,copiedCells,bankCells,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico,Finset.mem_range] at hi' ⊢
    omega
  have tailSub : copyFootprint (copyBase S+257) (S-256) ⊆ copiedCells S := by
    intro i hi'
    simp only [copyFootprint,copiedCells,bankCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at hi' ⊢
    omega
  have rsLen : savedRegs.length = 254 := by simp [savedRegs]
  refine ⟨z,k+(l+j),first.seq (setup.seq last),by omega,
    ((fs.mono saveSub).trans ((fu.mono setupSub).trans (fz.mono tailSub))).mono cs,
    zh.trans uh,?_⟩
  intro i
  have iS : i.val < S := i.isLt
  have addr : 1+i.val < (rootWindow a).hi := by change 1+i.val < w.hi; omega
  have old : m (1+i.val) = tag (encodeBasis a.B)[i] :=
    (rawRead rawIn addr).trans (loadBits_bit _ i)
  have target : copyBase S+1+i.val = copyBase S+(1+i.val) := Nat.add_assoc ..
  rw [target]
  apply Eq.trans _ old
  let d := 1+i.val
  change z (copyBase S+d) = m d
  by_cases tail : 257 ≤ d
  · have id : d-257 < S-256 := by dsimp [d]; omega
    have eq : 257+(d-257) = d := by omega
    have out := (bytes (d-257) id).trans (source (d-257) id)
    simpa only [Nat.add_assoc,eq] using out
  · rw [fz _ (by simp [copyFootprint,bankCells]; omega)]
    by_cases h : d = 1
    · have addr1 : 1 < (rootWindow a).hi := by change 1 < w.hi; omega
      rw [h,at1,rawRead rawIn addr1,headTag a]
    · by_cases hc : d = 256
      · rw [hc,at256,low 256 (by decide) (by decide)]
      · let r : Fin 256 := ⟨d,by omega⟩
        rw [fu _ (by simp [setupCells,bankCells]; omega)]
        exact save r ((savedRegs_mem r).mpr (by change 2 ≤ d; dsimp [d]; omega))

private theorem StreamAt.keep {m u : Memory} {p : ℕ} {bs : List Bool} {d : Finset ℕ}
    (read : StreamAt m p bs) (same : SameOutside d m u)
    (outside : ∀ i < bs.length, p+i ∉ d) : StreamAt u p bs := by
  intro i
  rw [same _ (outside i.val i.isLt)]
  exact read i

private def natCells : Finset ℕ := {1,2,3,7,8,256}

private theorem natSub : natCells ⊆ bankCells := by decide

private theorem wordTwo {w : Window} (hi : 256 < w.hi) : bits (2 : ℤ) ≤ (w.env 0).width :=
  addrWord w (n := 2) (by omega)

private theorem tag_bits (b : Bool) : (tag b).natAbs ≤ 2 := by cases b <;> decide

private def startNat : Ops := [.const 2 0,.const 7 1,.load 3 1,.sub 3 3 4]

private def nextBit : Ops :=
  [.add 1 1 4,.load 8 1,.sub 8 8 4,.mul 8 8 7,.add 2 2 8,.mul 7 7 5,
   .add 1 1 4,.load 3 1,.sub 3 3 4]

private def endNat : Ops := [.add 1 1 4]

private def takeNat : Text :=
  .seq (block startNat) (.seq (.whilePos 3 (block nextBit)) (block endNat))

private def marker (bs : List Bool) : Bool := !bs.isEmpty

private theorem markerStream {m : Memory} {p : ℕ} {bs tail : List Bool}
    (stream : StreamAt m p (pairs bs ++ false :: tail)) : m p = tag (marker bs) := by
  cases bs <;> exact stream.head

private def NatState (p acc exp : ℕ) (bs : List Bool) (m : Memory) : Prop :=
  m 1 = p ∧ m 2 = acc ∧ m 3 = tag (marker bs)-1 ∧
  m 4 = 1 ∧ m 5 = 2 ∧ m 7 = ((2^exp : ℕ) : ℤ)

private theorem init_nat {w : Window} {m : Memory} {p : ℕ} {bs tail : List Bool}
    (cur : m 1 = p) (one : m 4 = 1) (two : m 5 = 2) (lo : 257 ≤ p) (hi : p < w.hi)
    (stream : StreamAt m p (pairs bs ++ false :: tail)) :
    Path w natCells (block startNat) m 4 (NatState p 0 0 bs) := by
  have wp := addrWord w hi.le
  have h := markerStream stream
  have wt := absWord (tag_bits (marker bs)) (wordTwo (w := w) (by omega))
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := by exact Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have p2 : p ≠ 2 := by omega
  have p7 : p ≠ 7 := by omega
  apply Path.ofBlock (paid := by decide)
  · unfold startNat
    parse_eval
  · unfold startNat natCells
    parse_eval
  · unfold startNat NatState
    parse_eval

private def binaryDigit (b : Bool) : ℕ := if b then 1 else 0

private theorem tag_sub_one (b : Bool) : tag b - 1 = (binaryDigit b : ℤ) := by
  cases b <;> rfl

private theorem binaryDigit_le (b : Bool) : binaryDigit b ≤ 1 := by cases b <;> decide

private theorem expWord {w : Window} {x S : ℕ} (hx : x ≤ 2^S)
    (space : S+1 ≤ (w.env 0).width) : bits (x : ℤ) ≤ (w.env 0).width :=
  ((Nat.size_le_size hx).trans_eq Nat.size_pow).trans space

private theorem step_nat {w : Window} {m : Memory} {p a e T : ℕ} {b : Bool} {bs tail : List Bool}
    (input : NatState p a e (b::bs) m) (lo : 257 ≤ p) (hi : p+2 < w.hi)
    (space : T+1 ≤ (w.env 0).width) (eT : e ≤ T) (small : a < 2^e)
    (stream : StreamAt m p (pairs (b::bs) ++ false :: tail)) :
    Path w natCells (block nextBit) m 9 (NatState (p+2) (a+binaryDigit b*2^e) (e+1) bs) := by
  obtain ⟨cp,acc,g,one,two,power⟩ := input
  have digitRead : m (p+1) = tag b := stream.tail.head
  have markerRead : m (p+2) = tag (marker bs) := by
    simpa only [Nat.add_assoc] using markerStream stream.tail.tail
  have addr (i : ℕ) (h : i ≤ 2) : bits ((p : ℤ)+i) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]; exact addrWord w (by omega)
  have tag1 := absWord (tag_bits b) (wordTwo (w := w) (by omega))
  have tag2 := absWord (tag_bits (marker bs)) (wordTwo (w := w) (by omega))
  have twoW := wordTwo (w := w) (by omega)
  have oneW : bits (1 : ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have powB := Nat.pow_le_pow_right (by decide : 0 < 2) eT
  have powerW := expWord powB space
  have accW := expWord (small.le.trans powB) space
  have digitW := addrWord w ((binaryDigit_le b).trans (by omega))
  have mulW := expWord ((Nat.mul_le_mul_right (2^e) (binaryDigit_le b)).trans (by simpa using powB)) space
  have wp : bits (p : ℤ) ≤ (w.env 0).width := addrWord w (by omega)
  have p1 : bits ((p : ℤ)+1) ≤ (w.env 0).width := addr 1 (by decide)
  have p2 : bits ((p : ℤ)+2) ≤ (w.env 0).width := addr 2 (by decide)
  have p0 : p ≠ 0 := by omega
  have disjoint1 (j : ℕ) (hj : j ≤ 8) : p+1 ≠ j := by omega
  have disjoint2 (j : ℕ) (hj : j ≤ 8) : p+2 ≠ j := by omega
  have digitEq := tag_sub_one b
  have mulW' : bits ((binaryDigit b : ℤ)*((2^e : ℕ) : ℤ)) ≤ (w.env 0).width := by
    exact_mod_cast mulW
  have t1 : ((p : ℤ)+1).toNat = p+1 := by omega
  have t2 : ((p : ℤ)+1+1).toNat = p+2 := by omega
  have t2' : ((p : ℤ)+2).toNat = p+2 := by omega
  have t2'' : (2+(p : ℤ)).toNat = p+2 := by omega
  have x1 : (p : ℤ)+1+1 = (p : ℤ)+2 := by omega
  have p2' : bits (2+(p : ℤ)) ≤ (w.env 0).width := by simpa [add_comm] using p2
  apply Path.ofBlock (paid := by decide)
  · unfold nextBit
    parse_eval
  · unfold nextBit natCells
    parse_eval
  · unfold NatState nextBit
    have ne0 : p+2 ≠ 1 := disjoint2 1 (by decide)
    have ne1 : p+2 ≠ 2 := disjoint2 2 (by decide)
    have ne2 : p+2 ≠ 7 := disjoint2 7 (by decide)
    have ne3 : p+2 ≠ 8 := disjoint2 8 (by decide)
    have ne5 : p ≠ 5 := by omega
    have ne6 : p ≠ 6 := by omega
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,
      cp,acc,one,two,power,p0,t1,t2,t2',t2'',x1,ne0,ne1,ne2,ne3,ne5,ne6,digitRead,markerRead,digitEq]
    all_goals first | (rw [pow_succ]; ring) | ring

private theorem nat_loop {w : Window} {m : Memory} {p a e T : ℕ} {bs tail : List Bool}
    (state : NatState p a e bs m) (lo : 257 ≤ p)
    (hi : p+(pairs bs ++ false :: tail).length ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (hb : e+bs.length ≤ T) (small : a < 2^e)
    (stream : StreamAt m p (pairs bs ++ false :: tail)) :
    Path w natCells (.whilePos 3 (block nextBit)) m (12*bs.length+3)
      (fun u => u 1 = (p+2*bs.length : ℕ) ∧
        u 2 = (a+2^e*bitsToNat bs : ℕ)) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; simp at hi; omega
  induction bs generalizing m p a e with
  | nil =>
    have g0 : m 3 = 0 := by simpa [marker,tag] using state.2.2.1
    have gW : bits (m 3) ≤ (w.env 0).width := by rw [g0]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 3) (by simp [g0]) ctlHi gW,by simp,
      (SameOutside.refl _ _).update (by decide) _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.1,state.2.1,bitsToNat]
  | cons b bs ih =>
    have nextHi : p+2 < w.hi := by simp [pairs,Preprocessing.NatEncoding.pairs_length] at hi; omega
    obtain ⟨u,k,body,hk,frame,next⟩ := step_nat (w := w) state lo nextHi space (by simp at hb; omega) small stream
    have updated : NatState (p+2) (a+binaryDigit b*2^e) (e+1) bs (u.update ctl 1) := by
      obtain ⟨a,b,c,d,f,j⟩ := next
      simp [NatState,Finsupp.update_apply,ctl_eq,a,b,c,d,f,j]
    have small' : a+binaryDigit b*2^e < 2^(e+1) := by
      rw [pow_succ]
      have v := Nat.mul_le_mul_right (2^e) (binaryDigit_le b)
      omega
    have short : p+2+(pairs bs ++ false :: tail).length ≤ w.hi := by
      simp [pairs,Preprocessing.NatEncoding.pairs_length] at hi ⊢
      omega
    have left0 : StreamAt m (p+2) (pairs bs ++ false :: tail) := by
      change StreamAt m p (true::b::(pairs bs ++ false :: tail)) at stream
      simpa only [Nat.add_assoc] using stream.tail.tail
    have left : StreamAt (u.update ctl 1) (p+2) (pairs bs ++ false :: tail) :=
      StreamAt.keep left0 (frame.update (by decide) _) (by
        intro i _
        simp [natCells]
        omega)
    obtain ⟨z,l,rest,hl,keep,ptr,ans⟩ := ih updated (by omega) short (by simp at hb; omega) small' left
    have g1 : m 3 = 1 := by simpa [marker,tag] using state.2.2.1
    have gW : bits (m 3) ≤ (w.env 0).width := by
      rw [g1]
      exact addrWord w (n := 1) (by rw [ctl_eq] at ctlHi; omega)
    refine ⟨z,1+k+2+l,Steps.whileMore (r := 3) (by simp [g1]) ctlHi
      gW body rest,by simp; omega,
      (frame.update (by decide) _).trans keep,?_,?_⟩
    · rw [show p+2+2*bs.length = p+2*(bs.length+1) by omega] at ptr
      exact ptr
    · have num : a+binaryDigit b*2^e+2^(e+1)*bitsToNat bs = a+2^e*bitsToNat (b::bs) := by
        cases b <;> simp [binaryDigit,bitsToNat,pow_succ] <;> ring
      rwa [num] at ans

private theorem nat_field {w : Window} {m : Memory} {p v T : ℕ} {tail : List Bool}
    (cursor : m 1 = p) (one : m 4 = 1) (two : m 5 = 2) (lo : 257 ≤ p)
    (room : p+((encNat v) ++ tail).length ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (limit : v.bits.length ≤ T)
    (read : StreamAt m p (encNat v ++ tail)) :
    Path w natCells takeNat m (12*v.bits.length+8)
      (fun u => u 1 = (p+(encNat v).length : ℕ) ∧ u 2 = v) := by
  have read' : StreamAt m p (pairs v.bits ++ false :: tail) := by
    rw [Preprocessing.NatEncoding.encNat_eq,List.append_assoc] at read
    exact read
  have room' : p+(pairs v.bits ++ false :: tail).length ≤ w.hi := by
    rw [Preprocessing.NatEncoding.encNat_eq,List.append_assoc] at room
    exact room
  have hi : p < w.hi := by simp [Preprocessing.NatEncoding.encNat_length] at room; omega
  obtain ⟨u,k,start,hk,fs,state⟩ := init_nat (w := w) cursor one two lo hi read'
  have readU := StreamAt.keep read' fs (by intro i _; simp [natCells]; omega)
  obtain ⟨z,j,loop,hj,fl,cp,val⟩ := nat_loop state lo room' space (by simpa using limit) (by decide) readU
  have zn : z 2 = v := by simpa [bitsToNat_bits] using val
  have z4 : z 4 = 1 := ((fs.trans fl) 4 (by decide)).trans one
  let q := p+2*v.bits.length
  have qhi : q < w.hi := by dsimp [q]; simp [pairs] at room'; omega
  have qw := addrWord w qhi.le
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have ctlHi : 257 ≤ w.hi := by omega
  refine ⟨_,k+(j+1),start.seq (loop.seq (Steps.block _ (by (unfold endNat; parse_eval)))),by omega,
    fs.trans (fl.trans (evalBlock_frame (by (unfold endNat natCells; parse_eval)))),?_⟩
  dsimp only [endNat]
  constructor
  · simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,cp,z4,
      Preprocessing.NatEncoding.encNat_length,q]
    ring
  · simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,zn]

private def fracCells : Finset ℕ := insert 9 (insert 10 natCells)

private theorem natSubFrac : natCells ⊆ fracCells := by decide

private def readSign : Ops := [.load 10 1,.mul 10 10 5,.sub 10 6 10,.add 1 1 4]
private def saveNum : Ops := [.mul 9 2 10]

private def takeRat : Text := .seq (block readSign)
  (.seq takeNat (.seq (block saveNum) takeNat))

private def signValue (b : Bool) : ℤ := if b then -1 else 1

private theorem tag_sign (b : Bool) : 3-2*tag b = signValue b := by cases b <;> rfl

private theorem sign_num (z : ℤ) :
    (z.natAbs : ℤ)*signValue (decide (z<0)) = z := by
  by_cases h : z < 0
  · simpa [signValue,h] using (Int.eq_neg_natAbs_of_nonpos h.le).symm
  · simpa [signValue,h] using Int.natAbs_of_nonneg (le_of_not_gt h)

private theorem sign_field {w : Window} {m : Memory} {p : ℕ} {b : Bool} {tail : List Bool}
    (pc : m 1 = p) (one : m 4 = 1) (two : m 5 = 2) (three : m 6 = 3)
    (lo : 257 ≤ p) (hi : p < w.hi) (stream : StreamAt m p (b::tail)) :
    Path w fracCells (block readSign) m 4 (fun u => u 1 = (p+1 : ℕ) ∧ u 10 = signValue b) := by
  have source : m p = tag b := stream.head
  have pw := addrWord w hi.le
  have pw1 : bits ((p:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_one,← Nat.cast_add]; exact addrWord w hi
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have w2 : bits (2:ℤ) ≤ (w.env 0).width := addrWord w (n := 2) (by omega)
  have w3 : bits (3:ℤ) ≤ (w.env 0).width := addrWord w (n := 3) (by omega)
  have w4 : bits (4:ℤ) ≤ (w.env 0).width := addrWord w (n := 4) (by omega)
  apply Path.ofBlock (paid := by decide)
  · cases b <;> unfold readSign <;> simp [tag] at source <;> parse_eval
  · unfold readSign fracCells natCells
    parse_eval
  · unfold readSign
    parse_eval
    rw [mul_comm]; exact tag_sign b

private theorem rat_field {w : Window} {m : Memory} {p T : ℕ} (q : ℚ) (tail : List Bool)
    (pc : m 1 = p) (one : m 4 = 1) (two : m 5 = 2) (three : m 6 = 3)
    (lo : 257 ≤ p) (hi : p+(encRat q ++ tail).length ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (sz : (encRat q).length ≤ T)
    (stream : StreamAt m p (encRat q ++ tail)) :
    Path w fracCells takeRat m (21+12*(q.num.natAbs.bits.length+q.den.bits.length))
      (fun u => u 1 = (p+(encRat q).length : ℕ) ∧ u 9 = q.num ∧ u 2 = q.den) := by
  let b := decide (q.num < 0)
  let part := encNat q.num.natAbs
  let suffix := encNat q.den ++ tail
  have first : encRat q ++ tail = b :: (part ++ suffix) := by simp [encRat,encInt,b,part,suffix,List.append_assoc]
  have nNat : q.num.natAbs.bits.length ≤ T := by simp [encRat,encInt,Preprocessing.NatEncoding.encNat_length] at sz; omega
  have dNat : q.den.bits.length ≤ T := by simp [encRat,encInt,Preprocessing.NatEncoding.encNat_length] at sz; omega
  have hb : p < w.hi := by simp [first] at hi; omega
  rw [first] at stream hi
  obtain ⟨s,k,read,hk,fr,sc,sg⟩ := sign_field pc one two three lo hb stream
  have frame₄₅ {u v : Memory} (f : SameOutside fracCells u v) :
      v 4 = u 4 ∧ v 5 = u 5 := ⟨f 4 (by decide),f 5 (by decide)⟩
  have readNum : StreamAt s (p+1) (part++suffix) :=
    StreamAt.keep stream.tail fr (by intro i _; simp [fracCells,natCells]; omega)
  have hiNum : p+1+(part++suffix).length ≤ w.hi := by
    simp only [List.length_cons] at hi
    omega
  obtain ⟨u,j,num,hj,fnc,uc,un⟩ := nat_field (w := w) (T := T) sc
    ((frame₄₅ fr).1.trans one) ((frame₄₅ fr).2.trans two) (by omega) hiNum space nNat readNum
  have ug : u 10 = signValue b := (fnc 10 (by decide)).trans sg
  let dest := p+1+part.length
  have rema := StreamAt.suffix part suffix readNum
  have wn : bits (q.num.natAbs : ℤ) ≤ (w.env 0).width := by
    change q.num.natAbs.size ≤ _
    rw [← Nat.size_eq_bits_len]
    omega
  have wn' : bits |q.num| ≤ (w.env 0).width := by simpa using wn
  have wg : bits (signValue b) ≤ (w.env 0).width :=
    absWord (by cases b <;> decide : (signValue b).natAbs ≤ 2) (wordTwo (by omega))
  have rs : safeBlock w saveNum u := by unfold saveNum; parse_eval
  have fw : writesIn fracCells saveNum u := by unfold saveNum fracCells natCells; parse_eval
  let v := evalBlock saveNum u
  have vc : v 1 = dest := by
    simpa [v,saveNum,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,dest,part] using uc
  have signed : v 9 = q.num := by
    change (evalBlock saveNum u) 9 = q.num
    rw [show (evalBlock saveNum u) 9 = u 2*u 10 by
      simp [saveNum,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply],un,ug]
    exact sign_num _
  have fd := (fnc.mono natSubFrac).trans (evalBlock_frame fw)
  have remV : StreamAt v dest suffix :=
    StreamAt.keep rema fd (by intro i _; dsimp [dest]; simp [fracCells,natCells]; omega)
  obtain ⟨z,l,den,hl,fz,zc,zd⟩ := nat_field (w := w) (T := T) vc
    ((frame₄₅ fd).1.trans ((frame₄₅ fr).1.trans one)) ((frame₄₅ fd).2.trans ((frame₄₅ fr).2.trans two))
    (by dsimp [dest]; omega) (by simp [dest,suffix] at hiNum ⊢; omega) space dNat remV
  have cursor : z 1 = (p+(encRat q).length : ℕ) := by simpa [dest,part,encRat,encInt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using zc
  refine ⟨z,k+(j+(1+l)),read.seq (num.seq ((Steps.block _ rs).seq den)),by omega,
    fr.trans (fd.trans (fz.mono natSubFrac)),cursor,(fz 9 (by decide)).trans signed,zd⟩

open Implementation.MatrixParsing (matrixValues encoded)

private def fractionWords (qs : List ℚ) : List ℤ := qs.flatMap wordsQ

@[simp] private theorem fractionWords_length (qs : List ℚ) : (fractionWords qs).length = 2*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [fractionWords,wordsQ,ih]; omega

private theorem fractionWords_basis (a : Input) :
    wordsB a.B = (a.n : ℤ) :: fractionWords (matrixValues a.B) := by
  simp [wordsB,fractionWords,matrixValues,List.flatMap,List.map_flatten,
    List.flatten_flatten,List.map_ofFn,wordsV,Function.comp_def]

private theorem enc_rat_min (q : ℚ) : 3 ≤ (encRat q).length := by
  simp [encRat,encInt,Preprocessing.NatEncoding.encNat_length]
  omega

private theorem encoded_min (qs : List ℚ) : 3*qs.length ≤ (encoded qs).length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := enc_rat_min q
    rw [Implementation.MatrixParsing.encoded_cons,List.length_append,List.length_cons]
    omega

private theorem basis_min (a : Input) : 3*(a.n*a.n)+2 ≤ a.S := by
  have h := encoded_min (matrixValues a.B)
  rw [Implementation.MatrixParsing.matrixValues_length] at h
  change _ ≤ (encMat a.B).length
  rw [← Implementation.MatrixParsing.matrixValues_encoding]
  simp [Preprocessing.NatEncoding.encNat_length]
  omega

private def writePair : Ops :=
  [.store 16 9,.add 16 16 4,.store 16 2,.add 16 16 4,.sub 15 15 4]
private def readPair : Text := .seq takeRat (block writePair)
private def scanMatrix : Text := .whilePos 15 readPair

private def matrixRegs : Finset ℕ := fracCells ∪ {15,16}
private def matrixCells (q k : ℕ) : Finset ℕ := matrixRegs ∪ Finset.Ico q (q+2*k)

private theorem fracSubMatrix : fracCells ⊆ matrixRegs := Finset.subset_union_left
private theorem matrixSubBank : matrixRegs ⊆ bankCells := by decide
private theorem ctlInMatrix : ctl ∈ matrixRegs := by decide

private theorem indexNatAbs {w : Window} {z : ℤ} {T : ℕ}
    (h : z.natAbs.bits.length ≤ T) (space : T+1 ≤ (w.env 0).width) :
    bits z ≤ (w.env 0).width := by
  change z.natAbs.size ≤ _
  rw [← Nat.size_eq_bits_len]; omega

private theorem write_pair {w : Window} {m : Memory} {dst k : ℕ} (q : ℚ)
    (num : m 9 = q.num) (den : m 2 = q.den) (pointer : m 16 = dst)
    (count : m 15 = (k+1 : ℕ)) (one : m 4 = 1) (lo : 257 ≤ dst)
    (hi : dst+2 ≤ w.hi) (hcount : k+1 ≤ w.hi)
    (wn : bits q.num ≤ (w.env 0).width) (wd : bits (q.den : ℤ) ≤ (w.env 0).width) :
    Path w (matrixCells dst 1) (block writePair) m 5
      (fun u => u dst = q.num ∧ u (dst+1) = q.den ∧ u 15 = k ∧ u 16 = (dst+2 : ℕ) ∧ u 1 = m 1) := by
  have b : 257 < w.hi := by omega
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have wdst := addrWord w (show dst ≤ w.hi by omega)
  have wdst' : bits ((dst : ℤ)+1) ≤ (w.env 0).width :=
    by simpa using addrWord w (show dst+1 ≤ w.hi by omega)
  have wc := addrWord w hcount
  have t1 : ((dst : ℤ)+1).toNat = dst+1 := by omega
  have ds (i : ℕ) (h : i ≤ 16) : i ≠ dst := by omega
  have ds' (i : ℕ) (h : i ≤ 16) : i ≠ dst+1 := by omega
  have different : dst ≠ dst+1 := by omega
  apply Path.ofBlock (paid := by decide)
  · unfold writePair; parse_eval
  · unfold writePair matrixCells matrixRegs fracCells natCells; parse_eval
  · unfold writePair; parse_eval

private theorem matrix_item {w : Window} {m : Memory} {p dst k T : ℕ}
    (q : ℚ) (tail : List Bool) (pc : m 1 = p) (pointer : m 16 = dst) (count : m 15 = (k+1 : ℕ))
    (one : m 4 = 1) (two : m 5 = 2) (three : m 6 = 3) (lo : 257 ≤ dst)
    (splitAt : dst+2 ≤ p) (hi : p+(encRat q ++ tail).length ≤ w.hi) (hcount : k+1 ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (sz : (encRat q).length ≤ T)
    (stream : StreamAt m p (encRat q ++ tail)) :
    Path w (matrixCells dst 1) readPair m (26+12*(encRat q).length)
      (fun u => u dst = q.num ∧ u (dst+1) = q.den ∧ u 15 = k ∧ u 16 = (dst+2 : ℕ) ∧
        u 1 = (p+(encRat q).length : ℕ)) := by
  have qu : q.num.natAbs.bits.length+q.den.bits.length ≤ (encRat q).length := by
    simp [encRat,encInt,Preprocessing.NatEncoding.encNat_length]; omega
  have wn := indexNatAbs (z := q.num) (by omega) space
  have wd := indexNatAbs (z := (q.den : ℤ)) (by simpa using (show q.den.bits.length ≤ T by omega)) space
  obtain ⟨u,j,run,hj,f,uc,num,den⟩ := rat_field q tail pc one two three (by omega) hi space sz stream
  obtain ⟨z,l,out,hl,keep,hn,hd,ct,dt,zp⟩ := write_pair (w := w) q num den
    ((f 16 (by decide)).trans pointer) ((f 15 (by decide)).trans count)
    ((f 4 (by decide)).trans one) lo (by omega) hcount wn wd
  have sub : fracCells ⊆ matrixCells dst 1 := fracSubMatrix.trans Finset.subset_union_left
  exact ⟨z,j+l,run.seq out,by omega,(f.mono sub).trans keep,hn,hd,ct,dt,zp.trans uc⟩

private theorem matrix_loop {w : Window} {m : Memory} {p dst T : ℕ} (qs : List ℚ)
    (pc : m 1 = p) (pointer : m 16 = dst) (count : m 15 = qs.length)
    (one : m 4 = 1) (two : m 5 = 2) (three : m 6 = 3) (lo : 257 ≤ dst)
    (splitAt : dst+2*qs.length ≤ p) (hi : p+(encoded qs).length ≤ w.hi)
    (space : T+1 ≤ (w.env 0).width) (sz : (encoded qs).length ≤ T)
    (stream : StreamAt m p (encoded qs)) :
    Path w (matrixCells dst qs.length) scanMatrix m (30*qs.length+12*(encoded qs).length+3)
      (fun u => u 1 = (p+(encoded qs).length : ℕ) ∧
        ∀ i (h : i < (fractionWords qs).length), u (dst+i) = (fractionWords qs)[i]) := by
  have bh : ctl < w.hi := by rw [ctl_eq]; omega
  have ctl (dst k : ℕ) : Main.ctl ∈ matrixCells dst k := Finset.mem_union_left _ ctlInMatrix
  induction qs generalizing m p dst with
  | nil =>
    have g : m 15 = 0 := count
    have wg : bits (m 15) ≤ (w.env 0).width := by rw [g]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 15) (by simp [g]) bh wg,by decide,
      (SameOutside.refl _ _).update (ctl _ _) _,?_⟩
    simp [Implementation.MatrixParsing.encoded,Finsupp.update_apply,ctl_eq,pc,fractionWords]
  | cons q qs ih =>
    simp only [List.length_cons,Implementation.MatrixParsing.encoded_cons,List.length_append] at hi sz ⊢
    have c : m 15 = (qs.length+1 : ℕ) := count
    have wg : bits (m 15) ≤ (w.env 0).width := by rw [c]; exact addrWord w (by simp at splitAt; omega)
    have hi' : p+(encRat q ++ encoded qs).length ≤ w.hi := by simpa [Nat.add_assoc] using hi
    have src : StreamAt m p (encRat q ++ encoded qs) := stream
    obtain ⟨u,k,body,hk,f,un,ud,uc,up,uq⟩ := matrix_item q (encoded qs) pc pointer c one two three
      lo (by omega) hi' (by omega) space (by omega) src
    let v := u.update Main.ctl 1
    have keep := f.update (ctl dst 1) 1
    have consFrame (i : ℕ) (h : i ≤ 6) (h' : 4 ≤ i) : v i = m i :=
      keep _ (by simp [matrixCells,matrixRegs,fracCells,natCells]; omega)
    have v16 : v 16 = (dst+2 : ℕ) := by simp [v,Finsupp.update_apply,ctl_eq,up]
    have v15 : v 15 = qs.length := by simp [v,Finsupp.update_apply,ctl_eq,uc]
    have restStream' := StreamAt.keep (src.suffix (encRat q) (encoded qs)) keep (by
      intro i _
      simp [matrixCells,matrixRegs,fracCells,natCells]
      omega)
    obtain ⟨z,j,loop,hj,fr,cur,words⟩ := ih (by simp [v,Finsupp.update_apply,ctl_eq,uq]) v16 v15
      ((consFrame 4 (by decide) (by decide)).trans one) ((consFrame 5 (by decide) (by decide)).trans two)
      ((consFrame 6 (by decide) (by decide)).trans three) (by omega) (by omega)
      (by omega) (by omega) restStream'
    refine ⟨z,1+k+2+j,Steps.whileMore (r := 15) (by simp [c]) bh wg body loop,by omega,?_,?_,?_⟩
    · refine (keep.mono ?_).trans (fr.mono ?_)
      all_goals
        intro i hi'
        simp only [matrixCells,Finset.mem_union,Finset.mem_Ico] at hi' ⊢
        exact hi'.imp_right (by intro h; omega)
    · simpa [Nat.add_assoc] using cur
    · intro i hi'
      have past (a : ℕ) (le : dst ≤ a) (lt : a < dst+2) : z a = u a := by
        rw [fr a (by simp [matrixCells,matrixRegs,fracCells,natCells]; omega)]
        simp [v,Finsupp.update_apply,ctl_eq,show a ≠ 256 by omega]
      cases i with
      | zero => simpa [fractionWords,wordsQ,past dst le_rfl (by omega)] using un
      | succ i =>
        cases i with
        | zero => simpa [fractionWords,wordsQ,past (dst+1) (by omega) (by omega)] using ud
        | succ i =>
          have i' : i < (fractionWords qs).length := by simp [fractionWords,wordsQ] at hi' ⊢; omega
          simp only [fractionWords,List.flatMap_cons,wordsQ,List.cons_append,List.nil_append,
            List.getElem_cons_succ]
          change z (dst + (i+1+1)) = (fractionWords qs)[i]
          rw [show dst+(i+1+1) = dst+2+i by omega,words i i']

private def depthLeft (n j : ℕ) := 16*n^8*(n+1)*19^j
private def depthRight (n j : ℕ) := (n^3+1)*20^j

private theorem depthComparison {n : ℕ} (hn : 0 < n) (j : ℕ) :
    depthLeft n j ≤ depthRight n j ↔ depthTest n j := by
  have pos : (0 : ℚ) < (n : ℚ)^3 := by positivity
  have pow : (0 : ℚ) < (19 : ℚ)^j := by positivity
  have rr : (n:ℚ)^3 * ((1+1/(n:ℚ)^3) * (20:ℚ)^j) = ((n:ℚ)^3+1)*(20:ℚ)^j := by
    field_simp
  rw [depthTest,div_pow,← mul_div_assoc,le_div_iff₀ pow,← mul_le_mul_iff_right₀ pos,rr]
  have ll : (n:ℚ)^3 * (16*(n:ℚ)^5*((n:ℚ)+1)*19^j) = 16*(n:ℚ)^8*((n:ℚ)+1)*19^j := by ring
  rw [ll]
  unfold depthLeft depthRight
  exact_mod_cast (Iff.rfl : (16*n^8*(n+1)*19^j ≤ (n^3+1)*20^j) ↔ _)

private def depthExponent (n : ℕ) := 16+9*n+5*depthSearchBound n

private theorem depthWordSize (a : Input) : depthExponent a.n+1 ≤ ((rootWindow a).env 0).width := by
  let X := a.n+a.S+2
  have pos : 1 ≤ X := by dsimp [X]; omega
  have h₁ : a.n ≤ X^6 := (show a.n ≤ X by omega).trans (Nat.le_self_pow (by decide) _)
  have h₂ : depthSearchBound a.n ≤ 304*X^6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by (dsimp [X]; omega)) 6)
  have h₃ : 1 ≤ X^6 := Nat.one_le_pow _ _ pos
  have h₄ : X^6 ≤ X^256 := Nat.pow_le_pow_right pos (by decide)
  have bits : 2000*X^6 ≤ payloadBits a := by
    have h : 2000*X^6 ≤ 10^20*X^256 := Nat.mul_le_mul (by decide) h₄
    unfold payloadBits
    exact h.trans (Nat.le_add_left ..)
  have fit := payload_fits_word a
  have hw : stdWidth a ≤ ((rootWindow a).env 0).width := by simp [rootWindow,Window.env]; omega
  unfold depthExponent
  omega

private theorem depthValues (n j : ℕ) (hj : j ≤ depthSearchBound n) :
    depthLeft n j ≤ 2^depthExponent n ∧ depthRight n j ≤ 2^depthExponent n := by
  have bound (k : ℕ) : k ≤ 2^k := Nat.lt_two_pow_self.le
  have u : n^8 ≤ 2^(8*n) := by
    exact (Nat.pow_le_pow_left (bound n) 8).trans_eq (by rw [← pow_mul, Nat.mul_comm])
  have v : (n+1) ≤ 2^(n+1) := bound _
  have w : n^3+1 ≤ 2^(3*(n+1)+1) := by
    have n3 : (n+1)^3 ≤ 2^(3*(n+1)) := by
      exact (Nat.pow_le_pow_left v 3).trans_eq (by rw [← pow_mul, Nat.mul_comm])
    have a : n^3 ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    have b := Nat.one_le_pow (3*(n+1)) 2 (by decide)
    calc
      _ ≤ 2^(3*(n+1))+2^(3*(n+1)) := Nat.add_le_add (a.trans n3) b
      _ = 2^(3*(n+1)+1) := by rw [pow_succ,Nat.mul_comm _ 2,two_mul]
  have exp (k : ℕ) (hk : k ≤ 32) : k^j ≤ 2^(5*j) :=
    (Nat.pow_le_pow_left hk _).trans_eq (by rw [pow_mul]; rfl)
  constructor
  · unfold depthLeft
    calc
      _ ≤ 2^4 * 2^(8*n) * 2^(n+1) * 2^(5*j) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) u) v) (exp 19 (by decide))
      _ ≤ 2^depthExponent n := by
        simp only [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold depthExponent; omega)
  · unfold depthRight
    calc
      _ ≤ 2^(3*(n+1)+1)*2^(5*j) := Nat.mul_le_mul w (exp 20 (by decide))
      _ ≤ 2^depthExponent n := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold depthExponent; omega)

private theorem diffAbs (p q bound : ℕ) (hp : p ≤ bound) (hq : q ≤ bound) :
    ((p : ℤ)-q).natAbs ≤ bound := by omega

private def depthCells : Finset ℕ := Finset.Ico 25 33 ∪ {256}

private def depthBaseOps : Ops :=
  [.const 29 19,.const 30 20,.const 27 0,.mul 25 11 11,.mul 25 25 11,.add 26 25 4,
   .add 31 11 4,.const 32 16]

private def depthPowerOps : Ops := [.mul 25 25 25,.mul 25 25 11,.mul 25 25 11]

private def depthCompareOps : Ops :=
  [.mul 25 25 31,.mul 25 25 32,.sub 28 25 26]

private def startDepth : Text := .seq (block depthBaseOps) (.seq (block depthPowerOps) (block depthCompareOps))

private def depthStep : Ops :=
  [.mul 25 25 29,.mul 26 26 30,.add 27 27 4,.sub 28 25 26]

private def getDepth : Text := .seq startDepth (.whilePos 28 (block depthStep))

private def DepthState (n j : ℕ) (m : Memory) :=
  m 4 = 1 ∧ m 25 = depthLeft n j ∧ m 26 = depthRight n j ∧
  m 27 = j ∧ m 28 = (depthLeft n j : ℤ)-depthRight n j ∧ m 29 = 19 ∧ m 30 = 20

private def DepthBase (n : ℕ) (m : Memory) :=
  m 4 = 1 ∧ m 11 = n ∧ m 25 = (n^3 : ℕ) ∧ m 26 = (n^3+1 : ℕ) ∧
  m 27 = 0 ∧ m 29 = 19 ∧ m 30 = 20 ∧ m 31 = (n+1 : ℕ) ∧ m 32 = 16

private theorem base_depth {w : Window} {m : Memory} {n : ℕ}
    (dim : m 11 = n) (one : m 4 = 1)
    (hi : 256 < w.hi) (word : ∀ k ≤ 3, bits ((n^k : ℕ) : ℤ) ≤ (w.env 0).width) :
    Path w depthCells (block depthBaseOps) m 8 (DepthBase n) := by
  have wN : bits (n : ℤ) ≤ (w.env 0).width := by simpa using word 1 (by decide)
  have w2 : bits ((n:ℤ)*n) ≤ (w.env 0).width := by
    simpa [pow_two] using word 2 (by decide)
  have w3 : bits ((n:ℤ)*n*n) ≤ (w.env 0).width := by
    simpa [pow_succ, Nat.cast_pow] using word 3 (by decide)
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have w16 : bits (16:ℤ) ≤ (w.env 0).width := addrWord w (n := 16) (by omega)
  have w19 : bits (19:ℤ) ≤ (w.env 0).width := addrWord w (n := 19) (by omega)
  have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  apply Path.ofBlock (paid := by decide)
  · unfold depthBaseOps; direct_eval
  · unfold depthBaseOps depthCells; parse_eval
  · unfold depthBaseOps DepthBase
    simp [evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,dim,one]
    all_goals ring

private theorem powers_depth {w : Window} {m : Memory} {n : ℕ}
    (dim : m 11 = n) (cube : m 25 = (n^3 : ℕ))
    (hi : 256 < w.hi) (word : ∀ k ≤ 8, bits ((n^k : ℕ) : ℤ) ≤ (w.env 0).width) :
    Path w ({25}:Finset ℕ) (block depthPowerOps) m 3 (fun u => u 25 = (n^8 : ℕ)) := by
  have wN : bits (n : ℤ) ≤ (w.env 0).width := by simpa using word 1 (by decide)
  have w3 := word 3 (by decide)
  have w6 : bits ((n:ℤ)^3*(n:ℤ)^3) ≤ (w.env 0).width := by
    rw [← pow_add]; simpa using word 6 (by decide)
  have w7 : bits ((n:ℤ)^3*(n:ℤ)^3*n) ≤ (w.env 0).width := by
    rw [← pow_add, ← pow_succ]; simpa using word 7 (by decide)
  apply Path.ofBlock (paid := by decide)
  · unfold depthPowerOps; direct_eval
  · unfold depthPowerOps; direct_eval
  · simp [depthPowerOps,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,dim,cube]
    ring

private theorem compare_depth {w : Window} {m : Memory} {n : ℕ}
    (one : m 4 = 1) (base : m 25 = (n^8 : ℕ)) (right : m 26 = (n^3+1 : ℕ))
    (idx : m 27 = 0) (c19 : m 29 = 19) (c20 : m 30 = 20) (plus : m 31 = (n+1 : ℕ))
    (c16 : m 32 = 16) (hi : 256 < w.hi)
    (wp : bits ((n^8 : ℕ) : ℤ) ≤ (w.env 0).width)
    (wn : bits ((n+1 : ℕ) : ℤ) ≤ (w.env 0).width)
    (wx : bits ((n^8*(n+1) : ℕ) : ℤ) ≤ (w.env 0).width)
    (wy : bits ((n^3+1 : ℕ) : ℤ) ≤ (w.env 0).width)
    (wz : bits (depthLeft n 0 : ℤ) ≤ (w.env 0).width) :
    Path w depthCells (block depthCompareOps) m 3 (DepthState n 0) := by
  have w16 : bits (16:ℤ) ≤ (w.env 0).width := addrWord w (n := 16) (by omega)
  have wLeft : bits ((n:ℤ)^8*(n+1)*16) ≤ (w.env 0).width := by
    convert wz using 2
    simp [depthLeft]
    ring
  have wProd : bits ((n:ℤ)^8*(n+1)) ≤ (w.env 0).width := by exact_mod_cast wx
  have wPlus : bits ((n:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast wn
  have wRight : bits ((n:ℤ)^3+1) ≤ (w.env 0).width := by exact_mod_cast wy
  apply Path.ofBlock (paid := by decide)
  · unfold depthCompareOps; direct_eval
  · unfold depthCompareOps depthCells; parse_eval
  · simp [depthCompareOps,DepthState,depthLeft,depthRight,evalBlock,Named.Op.lower,bankAddr,Op.eval,
      Finsupp.update_apply,one,base,right,idx,c19,c20,plus,c16]
    all_goals ring

private theorem start_depth {w : Window} {m : Memory} {n : ℕ}
    (h : 0 < n) (dim : m 11 = n) (one : m 4 = 1)
    (hi : 256 < w.hi) (space : depthExponent n+1 ≤ (w.env 0).width) :
    Path w depthCells startDepth m 14 (DepthState n 0) := by
  obtain ⟨left,right⟩ := depthValues n 0 (Nat.zero_le _)
  have left0 : n^8*(n+1) ≤ depthLeft n 0 := by
    simp only [depthLeft,pow_zero,Nat.mul_one]
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have wX (x : ℕ) (hx : x ≤ n^8*(n+1)) : bits (x : ℤ) ≤ (w.env 0).width :=
    expWord (hx.trans (left0.trans left)) space
  have wN (k : ℕ) (hk : k ≤ 8) : bits ((n^k : ℕ) : ℤ) ≤ (w.env 0).width :=
    wX _ ((Nat.pow_le_pow_right h hk).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨u,k,first,hk,fu,res⟩ := base_depth dim one hi (fun j hj => wN j (by omega))
  obtain ⟨u4,u11,u25,u26,u27,u29,u30,u31,u32⟩ := res
  obtain ⟨z,j,pows,hj,fz,pow⟩ := powers_depth u11 u25 hi wN
  have keep (i : ℕ) (hne : i ≠ 25) : z i = u i := fz i (by simpa using hne)
  have cmp := compare_depth ((keep 4 (by decide)).trans u4) pow ((keep 26 (by decide)).trans u26)
    ((keep 27 (by decide)).trans u27) ((keep 29 (by decide)).trans u29) ((keep 30 (by decide)).trans u30)
    ((keep 31 (by decide)).trans u31) ((keep 32 (by decide)).trans u32)
    hi (wN 8 le_rfl) (wX _ (Nat.le_mul_of_pos_left _ (by positivity))) (wX _ le_rfl)
    (expWord (by simpa [depthRight] using right) space) (expWord left space)
  obtain ⟨v,i,check,hi',fv,endState⟩ := cmp
  exact ⟨v,k+(j+i),first.seq (pows.seq check),by omega,
    fu.trans ((fz.mono (by decide : ({25}:Finset ℕ) ⊆ depthCells)).trans fv),endState⟩

private theorem step_depth {w : Window} {m : Memory} {n j : ℕ}
    (state : DepthState n j m) (hj : j+1 ≤ depthSearchBound n) (hi : 256 < w.hi)
    (space : depthExponent n+1 ≤ (w.env 0).width) :
    Path w depthCells (block depthStep) m 4 (DepthState n (j+1)) := by
  obtain ⟨one,left,right,count,test,c19,c20⟩ := state
  obtain ⟨x,y⟩ := depthValues n j (by omega)
  obtain ⟨x',y'⟩ := depthValues n (j+1) hj
  have e19 : depthLeft n j*19 = depthLeft n (j+1) := by unfold depthLeft; rw [pow_succ]; ring
  have e20 : depthRight n j*20 = depthRight n (j+1) := by unfold depthRight; rw [pow_succ]; ring
  have ee19 : (depthLeft n j : ℤ)*19 = (depthLeft n (j+1) : ℕ) := by exact_mod_cast e19
  have ee20 : (depthRight n j : ℤ)*20 = (depthRight n (j+1) : ℕ) := by exact_mod_cast e20
  have wx := expWord x space
  have wy := expWord y space
  have ww : bits ((depthLeft n j : ℤ)*19) ≤ (w.env 0).width := by rw [ee19]; exact expWord x' space
  have ww' : bits ((depthRight n j : ℤ)*20) ≤ (w.env 0).width := by rw [ee20]; exact expWord y' space
  have wn : bits (j : ℤ) ≤ (w.env 0).width :=
    expWord (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold depthExponent; omega))) space
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have w19 : bits 19 ≤ (w.env 0).width := addrWord w (n := 19) (by omega)
  apply Path.ofBlock (paid := by decide)
  · unfold depthStep; parse_eval
    all_goals first | exact expWord x' space | exact expWord y' space
  · unfold depthStep depthCells; parse_eval
  · unfold depthStep DepthState; parse_eval

private theorem depth_loop {w : Window} {m : Memory} {n j k : ℕ} (hn : 0 < n)
    (state : DepthState n j m) (left : j+k = computedDepth n)
    (hi : ctl < w.hi) (space : depthExponent n+1 ≤ (w.env 0).width) :
    Path w depthCells (.whilePos 28 (block depthStep)) m (7*k+3)
      (fun u => u 27 = computedDepth n) := by
  have maxK := computedDepth_le_searchBound n
  have owned : ctl ∈ depthCells := by decide
  induction k generalizing j m with
  | zero =>
    have atEnd : j = computedDepth n := by omega
    have yes : depthTest n j := by
      subst j
      exact Nat.find_spec (show ∃ i, depthTest n i from ⟨_,depthTest_searchBound n⟩)
    have eq := state.2.2.2.2.1
    have compare := (depthComparison hn j).mpr yes
    have off : ¬ 0 < m 28 := by omega
    obtain ⟨l,r⟩ := depthValues n j (by omega)
    have width := eq ▸ absWord (diffAbs _ _ _ l r) (expWord le_rfl space)
    refine ⟨_,3,Steps.whileDone (r := 28) off hi width,by simp,
      (SameOutside.refl _ _).update owned _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.2.2.2.1,atEnd]
  | succ k ih =>
    have nxt : j+1 ≤ depthSearchBound n := by omega
    have eq := state.2.2.2.2.1
    have no : ¬ depthTest n j := by
      intro h
      have min : computedDepth n ≤ j :=
        Nat.find_min' (show ∃ i, depthTest n i from ⟨_,depthTest_searchBound n⟩) h
      omega
    have compare := (depthComparison hn j).not.mpr no
    have pos : 0 < m 28 := by omega
    obtain ⟨l,r⟩ := depthValues n j (by omega)
    have width := eq ▸ absWord (diffAbs _ _ _ l r) (expWord le_rfl space)
    have hi' : 256 < w.hi := hi
    obtain ⟨u,k',step,hk,fs,post⟩ := step_depth state nxt hi' space
    have pt : DepthState n (j+1) (u.update ctl 1) := by
      obtain ⟨one,a,b,i,c,d,e⟩ := post
      simp [DepthState,Finsupp.update_apply,ctl_eq,one,a,b,i,c,d,e]
    obtain ⟨z,l',loop,hl,fr,hz⟩ := ih pt (by omega)
    exact ⟨z,1+k'+2+l',Steps.whileMore (r := 28) pos hi width step loop,by omega,
      (fs.update owned _).trans fr,hz⟩

private theorem depth_spec (a : Input) {m : Memory} (dim : m 11 = a.n) (one : m 4 = 1) :
    Path (rootWindow a) depthCells getDepth m (7*computedDepth a.n+17)
      (fun u => u 27 = treeDepth a.n) := by
  have hi : ctl < (rootWindow a).hi := by rw [ctl_eq]; have := copyHi a; omega
  have hn : 0 < a.n := a.valid.1
  obtain ⟨u,j,init,hj,frame,st⟩ := start_depth hn dim one hi (depthWordSize a)
  obtain ⟨z,k,loop,hk,fr,out⟩ := depth_loop hn st (Nat.zero_add _) hi (depthWordSize a)
  exact ⟨z,j+k,init.seq loop,by omega,frame.trans fr,(treeDepth_eq a.n).symm ▸ out⟩

/- The window is implicit on the public input. Compute its exact high address
from the parsed dimension and original stream length before publishing it. -/
private def reg (i : ℕ) : Fin 256 := ⟨i%256,Nat.mod_lt _ (by decide)⟩

private theorem regVal {i : ℕ} (h : i < 256) : (reg i).val = i := Nat.mod_eq_of_lt h

private def calcCells (r : ℕ) : Finset ℕ := Finset.Ico r 256 ∪ {256}

private theorem calcSub {r s : ℕ} (h : r ≤ s) : calcCells s ⊆ calcCells r := by
  intro a ha
  simp only [calcCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at ha ⊢
  omega

private theorem calcBank (r : ℕ) : calcCells r ⊆ bankCells := by
  intro a ha
  simp only [calcCells,bankCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,Finset.mem_range] at ha ⊢
  omega

private def powCells (r : ℕ) : Finset ℕ := {r+1,r+2,256}

private def startPow (r : ℕ) : Ops := [.const (reg (r+2)) 1]
private def morePow (r : ℕ) : Ops :=
  [.mul (reg (r+2)) (reg (r+2)) (reg r),.sub (reg (r+1)) (reg (r+1)) 4]
private def endPow (r : ℕ) : Ops := [.sub (reg r) (reg (r+2)) (reg (r+1))]

private def powerText (r : ℕ) : Text := .seq (block (startPow r))
  (.seq (.whilePos (reg (r+1)) (block (morePow r))) (block (endPow r)))

private def PowState (r a b left : ℕ) (m : Memory) :=
  left ≤ b ∧ m r = a ∧ m (r+1) = left ∧ m (r+2) = (a^(b-left) : ℕ) ∧ m 4 = 1

private theorem power_more {w : Window} {m : Memory} {r a b j : ℕ}
    (lo : 64 ≤ r) (hi : r+2 < 256) (top : 256 < w.hi) (nz : 0 < a)
    (wa : a ≤ w.hi) (wb : b ≤ w.hi) (out : a^b ≤ w.hi) (st : PowState r a b (j+1) m) :
    Path w (powCells r) (block (morePow r)) m 2 (PowState r a b j) := by
  obtain ⟨left,ar,jr,pr,one⟩ := st
  have hr := regVal (show r < 256 by omega)
  have hr1 := regVal (show r+1 < 256 by omega)
  have hr2 := regVal hi
  have r4 : 4 ≠ r+2 := by omega
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have wj := addrWord w (show j+1 ≤ w.hi by omega)
  have wp := addrWord w ((Nat.pow_le_pow_right nz (Nat.sub_le b (j+1))).trans out)
  have wa' := addrWord w wa
  have advance : a^(b-(j+1))*a = a^(b-j) := by rw [← pow_succ, show b-(j+1)+1 = b-j by omega]
  have advance' : (a:ℤ)^(b-(j+1))*a = (a:ℤ)^(b-j) := by exact_mod_cast advance
  apply Path.ofBlock (paid := by simp [morePow])
  · unfold morePow; parse_eval
  · unfold morePow powCells; parse_eval
  · unfold morePow PowState; parse_eval

private theorem power_spec {w : Window} {m : Memory} {r a b : ℕ}
    (lo : 64 ≤ r) (hi : r+2 < 256) (top : 256 < w.hi)
    (ar : m r = a) (br : m (r+1) = b) (one : m 4 = 1)
    (nz : 0 < a) (wa : a ≤ w.hi) (wb : b ≤ w.hi) (out : a^b ≤ w.hi) :
    Path w (calcCells r) (powerText r) m (5*b+5) (fun u => u r = (a^b : ℕ)) := by
  have hr := regVal (show r < 256 by omega)
  have hr1 := regVal (show r+1 < 256 by omega)
  have hr2 := regVal hi
  have owned : ctl ∈ powCells r := by simp [powCells,ctl_eq]
  have w1 : bits 1 ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have start : Path w (powCells r) (block (startPow r)) m 1 (PowState r a b b) := by
    apply Path.ofBlock (paid := by simp [startPow])
    · unfold startPow; parse_eval
    · unfold startPow powCells; parse_eval
    · unfold startPow PowState; parse_eval
  obtain ⟨u,j,hj,js,fu,ini⟩ := start
  have atNext (k : ℕ) (s : Memory) (h : PowState r a b k s) : s (reg (r+1)).val = (k : ℤ) := by
    rw [hr1]
    exact h.2.2.1
  have word (k : ℕ) (s : Memory) (h : PowState r a b k s) : bits (s (reg (r+1)).val) ≤ (w.env 0).width := by
    rw [atNext _ _ h]
    exact addrWord w (h.1.trans wb)
  have carry (k : ℕ) (s : Memory) (h : PowState r a b k s) : PowState r a b k (s.update ctl 1) := by
    obtain ⟨le,aa,bb,cc,dd⟩ := h
    have e0 : r ≠ 256 := by omega
    have e1 : r+1 ≠ 256 := by omega
    have e2 : r+2 ≠ 256 := by omega
    simp [PowState,Finsupp.update_apply,ctl_eq,le,aa,bb,cc,dd,e0,e1,e2]
  obtain ⟨z,k,loop,hk,fz,post⟩ := whileNat owned top (PowState r a b) atNext word carry
    (fun _ _ h => power_more lo hi top nz wa wb out h) _ _ ini
  have zp : z (r+2) = (a^b : ℕ) := by simpa using post.2.2.2.1
  have zero : z (r+1) = 0 := post.2.2.1
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have wp := addrWord w out
  have safe : safeBlock w (endPow r) z := by unfold endPow; parse_eval
  have wr : writesIn (calcCells r) (endPow r) z := by unfold endPow calcCells; parse_eval
  have sub : powCells r ⊆ calcCells r := by
    intro a h
    simp only [powCells,calcCells,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_Ico] at h ⊢
    omega
  refine ⟨_,j+(k+1),hj.seq (loop.seq (Steps.block _ safe)),by omega,
    ((fu.trans fz).mono sub).trans (evalBlock_frame wr),?_⟩
  unfold endPow
  parse_eval

private inductive Field
  | length | dimension | depth

private def Field.addr : Field → ℕ
  | .length => 0 | .dimension => 11 | .depth => 27

private structure Values where
  length : ℕ
  dimension : ℕ
  depth : ℕ

private def Values.get (v : Values) : Field → ℕ
  | .length => v.length | .dimension => v.dimension | .depth => v.depth

private def Valuation (v : Values) (m : Memory) : Prop :=
  (∀ f : Field, m f.addr = v.get f) ∧ m 4 = 1

private theorem Valuation.keep {v m u r} (data : Valuation v m)
    (same : SameOutside (calcCells r) m u) (lo : 64 ≤ r) : Valuation v u := by
  refine ⟨fun f => (same _ ?_).trans (data.1 f),(same 4 ?_).trans data.2⟩
  · cases f <;> simp [Field.addr,calcCells] <;> omega
  · simp [calcCells]; omega

private inductive Expr
  | lit (n : ℕ)
  | read (f : Field)
  | plus (x y : Expr)
  | times (x y : Expr)
  | pow (x y : Expr)

private def Expr.value (v : Values) : Expr → ℕ
  | .lit n => n
  | .read f => v.get f
  | .plus x y => x.value v+y.value v
  | .times x y => x.value v*y.value v
  | .pow x y => x.value v^y.value v

private def Expr.positive (v : Values) : Expr → Prop
  | .lit _ | .read _ => True
  | .plus x y => x.positive v ∧ y.positive v
  | .times x y => x.positive v ∧ y.positive v ∧ 0 < x.value v ∧ 0 < y.value v
  | .pow x y => x.positive v ∧ y.positive v ∧ 2 ≤ x.value v ∧ 0 < y.value v

private def Expr.depth : Expr → ℕ
  | .lit _ | .read _ => 1
  | .plus x y | .times x y => max x.depth (y.depth+1)
  | .pow x y => max 3 (max x.depth (y.depth+1))

private def Expr.bill (v : Values) : Expr → ℕ
  | .lit _ => 1
  | .read _ => 2
  | .plus x y | .times x y => x.bill v+y.bill v+1
  | .pow x y => x.bill v+y.bill v+(5*y.value v+5)

private def litOps (r n : ℕ) : Ops := [.const (reg r) n]
private def readOps (r : ℕ) (f : Field) : Ops :=
  [.const (reg r) 0,.add (reg r) (reg r) (reg f.addr)]
private def combine (r : ℕ) (mul : Bool) : Ops :=
  [if mul then .mul (reg r) (reg r) (reg (r+1)) else .add (reg r) (reg r) (reg (r+1))]

private def Expr.text (r : ℕ) : Expr → Text
  | .lit n => block (litOps r n)
  | .read f => block (readOps r f)
  | .plus x y => .seq (x.text r) (.seq (y.text (r+1)) (block (combine r false)))
  | .times x y => .seq (x.text r) (.seq (y.text (r+1)) (block (combine r true)))
  | .pow x y => .seq (x.text r) (.seq (y.text (r+1)) (powerText r))

private theorem literal_spec {w : Window} {m : Memory} {r n : ℕ}
    (hi : r < 256) (top : 256 < w.hi) (lim : n ≤ w.hi) :
    Path w (calcCells r) (block (litOps r n)) m 1 (fun u => u r = n) := by
  have hr := regVal hi
  have wn := addrWord w lim
  apply Path.ofBlock (paid := by simp [litOps])
  · unfold litOps; parse_eval
  · unfold litOps calcCells; parse_eval
  · unfold litOps; parse_eval

private theorem read_spec {w : Window} {m : Memory} {r : ℕ} {v : Values}
    (f : Field) (lo : 64 ≤ r) (hi : r < 256) (top : 256 < w.hi)
    (lim : v.get f ≤ w.hi) (data : Valuation v m) :
    Path w (calcCells r) (block (readOps r f)) m 2 (fun u => u r = v.get f) := by
  have hr := regVal hi
  have hf := regVal (show f.addr < 256 by cases f <;> decide)
  have atR := data.1 f
  have lf : f.addr < r := by cases f <;> simp [Field.addr] <;> omega
  have ne : f.addr ≠ r := Nat.ne_of_lt lf
  have wn := addrWord w lim
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.ofBlock (paid := by simp [readOps])
  · unfold readOps; parse_eval
  · unfold readOps calcCells; parse_eval
  · unfold readOps; parse_eval

private theorem combine_spec {w : Window} {m : Memory} {r a b : ℕ} (mul : Bool)
    (hi : r+1 < 256) (top : 256 < w.hi)
    (ar : m r = a) (br : m (r+1) = b) (wa : a ≤ w.hi) (wb : b ≤ w.hi) :
    Path w (calcCells r) (block (combine r mul)) m 1 (fun u => u r = (if mul then a*b else a+b : ℕ)) := by
  have hr := regVal (show r < 256 by omega)
  have hr1 := regVal hi
  have aw := addrWord w wa
  have bw := addrWord w wb
  cases mul <;> apply Path.ofBlock (paid := by simp [combine])
  all_goals
    unfold combine
    try unfold calcCells
  all_goals direct_eval

private theorem binary_path {w : Window} {m : Memory} {r a b K J T : ℕ} {v : Values}
    {c d e : Text} {Q : Memory → Prop}
    (lo : 64 ≤ r) (hi : r < 256) (data : Valuation v m)
    (f : Path w (calcCells r) c m K (fun u => u r = a))
    (g : ∀ u, Valuation v u → Path w (calcCells (r+1)) d u J (fun z => z (r+1) = b))
    (h : ∀ z, Valuation v z → z r = a → z (r+1) = b → Path w (calcCells r) e z T Q) :
    Path w (calcCells r) (.seq c (.seq d e)) m (K+(J+T)) Q := by
  obtain ⟨u,k,first,hk,fu,ua⟩ := f
  have ud := data.keep fu lo
  obtain ⟨z,j,second,hj,fz,zb⟩ := g u ud
  have za : z r = a := (fz r (by simp [calcCells]; omega)).trans ua
  obtain ⟨y,l,third,hl,fy,out⟩ := h z (ud.keep fz (by omega)) za zb
  exact ⟨y,k+(j+l),first.seq (second.seq third),by omega,fu.trans ((fz.mono (calcSub (by omega))).trans fy),out⟩

private theorem Expr.depth_pos (e : Expr) : 0 < e.depth := by cases e <;> simp [Expr.depth]

private theorem Expr.run {w : Window} {v : Values} (e : Expr)
    (top : 256 < w.hi) (pos : e.positive v) (upper : e.value v ≤ w.hi)
    {r : ℕ} {m : Memory} (lo : 64 ≤ r) (hi : r+e.depth ≤ 256) (data : Valuation v m) :
    Path w (calcCells r) (e.text r) m (e.bill v) (fun u => u r = e.value v) := by
  induction e generalizing r m with
  | lit n => exact literal_spec (by simp [Expr.depth] at hi; omega) top upper
  | read f => exact read_spec f lo (by simp [Expr.depth] at hi; omega) top upper data
  | plus x y ix iy =>
    have xp : x.value v ≤ w.hi := (Nat.le_add_right ..).trans upper
    have yp : y.value v ≤ w.hi := (Nat.le_add_left ..).trans upper
    have ra : r+x.depth ≤ 256 := by simp only [Expr.depth] at hi; omega
    have rb : r+1+y.depth ≤ 256 := by simp only [Expr.depth] at hi; omega
    have hr : r+1 < 256 := by have := y.depth_pos; omega
    simp only [Expr.text,Expr.bill,Expr.value,Nat.add_assoc]
    exact binary_path lo (by omega) data (ix pos.1 xp lo ra data)
      (fun _ h => iy pos.2 yp (by omega) rb h)
      (fun _ _ ua ub => combine_spec false hr top ua ub xp yp)
  | times x y ix iy =>
    obtain ⟨px,py,ax,ay⟩ := pos
    have xp : x.value v ≤ w.hi := (Nat.le_mul_of_pos_right _ ay).trans upper
    have yp : y.value v ≤ w.hi := (Nat.le_mul_of_pos_left _ ax).trans upper
    have ra : r+x.depth ≤ 256 := by simp only [Expr.depth] at hi; omega
    have rb : r+1+y.depth ≤ 256 := by simp only [Expr.depth] at hi; omega
    have hr : r+1 < 256 := by have := y.depth_pos; omega
    simp only [Expr.text,Expr.bill,Expr.value,Nat.add_assoc]
    exact binary_path lo (by omega) data (ix px xp lo ra data)
      (fun _ h => iy py yp (by omega) rb h)
      (fun _ _ ua ub => combine_spec true hr top ua ub xp yp)
  | pow x y ix iy =>
    obtain ⟨px,py,ax,ay⟩ := pos
    have xp : x.value v ≤ w.hi := (Nat.le_self_pow (by omega) _).trans upper
    have yp : y.value v ≤ w.hi :=
      Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left ax _).trans upper)
    have ra : r+x.depth ≤ 256 := by simp only [Expr.depth] at hi; omega
    have rb : r+1+y.depth ≤ 256 := by simp only [Expr.depth] at hi; omega
    have hr : r+2 < 256 := by simp only [Expr.depth] at hi; omega
    simp only [Expr.text,Expr.bill,Expr.value,Nat.add_assoc]
    exact binary_path lo (by omega) data (ix px xp lo ra data)
      (fun _ h => iy py yp (by omega) rb h)
      (fun _ h ua ub => power_spec lo hr top ua ub h.2 (by omega) xp yp upper)

private def capExpression : Expr :=
  let n := Expr.read .dimension
  let S := Expr.read .length
  let d := Expr.read .depth
  let x := Expr.plus n S
  let scales := Expr.plus (.times (.lit 54) (.pow (.plus x (.lit 1)) (.lit 7))) (.lit 1)
  let boot := Expr.plus (.plus (.plus (.lit 8) (.times (.times (.lit 2) n) n))
    (.times (.lit 2) n)) (.times (.lit 2) scales)
  let major := Expr.times (.lit (8*32^14)) (.pow (.plus n (.lit 2)) (.lit 94))
  let factor := Expr.plus (.times (.plus (.times (.lit 4) n) (.lit 16)) (.pow major (.lit 5)))
    (.pow (.plus x (.lit 2)) (.lit 2048))
  let pg := Expr.times (.pow (.lit 3) n) factor
  .plus (.plus (.plus (.lit 258) S) boot) (.times (.plus d (.lit 100)) pg)

private theorem capExpression_value (a : Input) :
    capExpression.value ⟨a.S,a.n,treeDepth a.n⟩ = (rootWindow a).hi := rfl

private theorem capExpression_positive (a : Input) :
    capExpression.positive ⟨a.S,a.n,treeDepth a.n⟩ := by
  have n : 0 < a.n := a.valid.1
  simp only [capExpression,Expr.positive,Expr.value,Values.get]
  repeat' first | apply And.intro | exact True.intro | decide | positivity | omega
  exact (by decide : 2 ≤ 8*32^14).trans (Nat.le_mul_of_pos_right _ (by positivity))

private def getCapacity : Text := capExpression.text 64

private theorem capacity_spec (a : Input) {m : Memory}
    (data : Valuation ⟨a.S,a.n,treeDepth a.n⟩ m) :
    Path (rootWindow a) (calcCells 64) getCapacity m (12000+5*a.n)
      (fun u => u 64 = (rootWindow a).hi) := by
  have hi : 256 < (rootWindow a).hi := by have h := copyHi a; unfold copyBase at h; omega
  have run := capExpression.run hi (capExpression_positive a) (capExpression_value a).le
    (by decide : 64 ≤ 64) (by decide : 64+capExpression.depth ≤ 256) data
  apply run.map (by rfl) ?_ (fun _ h => h.trans (congrArg Nat.cast (capExpression_value a)))
  simp [capExpression,Expr.bill,Expr.value,Values.get]
  omega

private def startDims : Ops := [.const 4 1,.const 5 2,.const 6 3,.const 1 259,.add 1 0 1]
private def saveRows : Ops := [.const 3 0,.add 11 2 3]
private def checkDims : Ops :=
  [.sub 13 11 2,.mul 13 13 13,.mul 15 11 11,.const 16 260]

private def dimensions : Text := .seq (block startDims) (.seq takeNat
  (.seq (block saveRows) (.seq takeNat (block checkDims))))

private def basisPayload (a : Input) := encoded (matrixValues a.B)
private def basisCursor (a : Input) := copyBase a.S+1+2*(encNat a.n).length

private theorem publicFields (a : Input) :
    encodeBasis a.B = encNat a.n ++ (encNat a.n ++ basisPayload a) := by
  change encMat a.B = _
  rw [← Implementation.MatrixParsing.matrixValues_encoding]
  exact List.append_assoc ..

private theorem basisSpace (a : Input) : a.S+1 ≤ ((rootWindow a).env 0).width := by
  have b : a.S ≤ bootstrapBits a.n a.S := by unfold bootstrapBits; omega
  have p : bootstrapBits a.n a.S ≤ payloadBits a := by unfold payloadBits; omega
  have h := b.trans (p.trans (payload_fits_word a))
  change a.S+1 ≤ stdWidth a + addressBits (max (cap a.n a.S) 0) + 2
  omega

private theorem init_dims {w : Window} {S : ℕ} {m : Memory}
    (room : copyBase S+max 256 S+1 ≤ w.hi) (h : m 0 = S) :
    Path w bankCells (block startDims) m 5
      (fun u => u 0 = S ∧ u 1 = (copyBase S+1 : ℕ) ∧ u 4 = 1 ∧ u 5 = 2 ∧ u 6 = 3) := by
  have heap := room
  unfold copyBase at heap
  have wi : bits (259:ℤ) ≤ (w.env 0).width := addrWord w (n := 259) (by omega)
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := addrWord w (n := 1) (by omega)
  have w2 : bits (2:ℤ) ≤ (w.env 0).width := addrWord w (n := 2) (by omega)
  have w3 : bits (3:ℤ) ≤ (w.env 0).width := addrWord w (n := 3) (by omega)
  have ws := addrWord w (show S ≤ w.hi by omega)
  apply Path.ofBlock (paid := by decide)
  · unfold startDims; direct_eval
  · unfold startDims; direct_eval
  · simp [startDims,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,copyBase,h]
    omega

private theorem save_rows {w : Window} {m : Memory} {n : ℕ}
    (row : m 2 = n) (room : 256 < w.hi) (hn : n ≤ w.hi) :
    Path w ({3,11} : Finset ℕ) (block saveRows) m 2 (fun u => u 11 = n) := by
  have wn := addrWord w hn
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.ofBlock (paid := by decide)
  · unfold saveRows; parse_eval
  · unfold saveRows; parse_eval
  · unfold saveRows; parse_eval

private theorem check_dims {w : Window} {m : Memory} {n : ℕ}
    (row : m 11 = n) (col : m 2 = n) (room : 260 ≤ w.hi) (hn : n ≤ w.hi) :
    Path w ({13,15,16} : Finset ℕ) (block checkDims) m 4
      (fun u => u 13 = 0 ∧ u 15 = (n*n : ℕ) ∧ u 16 = 260) := by
  have wn := addrWord w hn
  have b260 : bits 260 ≤ (w.env 0).width := addrWord w room
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.ofBlock (paid := by decide)
  · unfold checkDims; direct_eval
  · unfold checkDims; direct_eval
  · unfold checkDims; direct_eval

private def DimsState (a : Input) (m : Memory) :=
  m 0 = a.S ∧ m 1 = basisCursor a ∧ m 4 = 1 ∧ m 5 = 2 ∧ m 6 = 3 ∧
  m 11 = a.n ∧ m 13 = 0 ∧ m 15 = (a.n*a.n : ℕ) ∧ m 16 = 260 ∧
  StreamAt m (basisCursor a) (basisPayload a)

private theorem dims_spec (a : Input) {m : Memory}
    (header : m 0 = a.S) (read : StreamAt m (copyBase a.S+1) (encodeBasis a.B)) :
    Path (rootWindow a) bankCells dimensions m (12*a.S+32) (DimsState a) := by
  let w := rootWindow a
  let p := copyBase a.S+1
  let len := (encNat a.n).length
  let tail := basisPayload a
  have fmt : encodeBasis a.B = encNat a.n ++ (encNat a.n ++ tail) := publicFields a
  have total : a.S = len+len+tail.length := by change (encodeBasis a.B).length = _; rw [fmt]; simp [Nat.add_assoc,len]
  have base : 259 ≤ p := by dsimp [p,copyBase]; omega
  have copyRoom : copyBase a.S+max 256 a.S+1 ≤ w.hi := copyHi a
  have hroom : p+a.S ≤ w.hi := by dsimp [p]; omega
  have large : 260 ≤ w.hi := by
    have hb : 258 ≤ copyBase a.S := by unfold copyBase; omega
    omega
  have nRoom : a.n ≤ w.hi := by
    have positive := a.valid.1
    have nonsmall := Nat.le_mul_of_pos_right a.n (by omega : 0 < a.n)
    have sized := basis_min a
    omega
  have nh : a.n.bits.length ≤ a.S := by
    have f : len = 2*a.n.bits.length+1 := Preprocessing.NatEncoding.encNat_length _
    omega
  have runBound : 24*a.n.bits.length ≤ 12*a.S := by
    have f : len = 2*a.n.bits.length+1 := Preprocessing.NatEncoding.encNat_length _
    omega
  change StreamAt m p _ at read
  rw [fmt] at read
  obtain ⟨s,k,setup,hk,fr,s0,s1,s4,s5,s6⟩ := init_dims copyRoom header
  have r1 := StreamAt.keep read fr (by intro i _; simp [bankCells]; omega)
  have hi1 : p+(encNat a.n ++ (encNat a.n ++ tail)).length ≤ w.hi := by simp only [List.length_append]; change p+(len+(len+tail.length)) ≤ _; omega
  obtain ⟨u,j,row,hj,fu,up,ur⟩ := nat_field s1 s4 s5 (by omega) hi1 (basisSpace a) nh r1
  obtain ⟨t,l,saver,hl,ft,tr⟩ := save_rows ur (by omega) nRoom
  have t1 := (ft 1 (by decide)).trans up
  have f2 := (fu.mono natSub).trans (ft.mono (show ({3,11}:Finset ℕ) ⊆ bankCells by decide))
  have t4 := ((fu 4 (by decide)).trans s4)
  have t5 := ((fu 5 (by decide)).trans s5)
  have r2 := StreamAt.keep (r1.suffix (encNat a.n) (encNat a.n ++ tail)) f2
    (by intro i _; simp [bankCells]; omega)
  have hi2 : p+len+(encNat a.n ++ tail).length ≤ w.hi := by simp only [List.length_append]; change p+len+(len+tail.length) ≤ _; omega
  obtain ⟨v,i,col,hi,fv,vp,vc⟩ := nat_field t1
    ((ft 4 (by decide)).trans t4) ((ft 5 (by decide)).trans t5)
    (by omega) hi2 (basisSpace a) nh r2
  have vr := (fv 11 (by decide)).trans tr
  obtain ⟨z,h,check,hh,fz,equal,count,dst⟩ := check_dims vr vc large nRoom
  have bankFrame : SameOutside bankCells m z :=
    fr.trans (f2.trans ((fv.mono natSub).trans (fz.mono (show ({13,15,16}:Finset ℕ) ⊆ bankCells by decide))))
  have forAddr (r : ℕ) (p1 : r ∉ natCells) (p2 : r ∉ ({3,11}:Finset ℕ)) (p3 : r ∉ ({13,15,16}:Finset ℕ)) :
      z r = s r := (fz r p3).trans ((fv r p1).trans ((ft r p2).trans (fu r p1)))
  have rp : p+len+len = basisCursor a := by simp [p,basisCursor,len]; omega
  have src : StreamAt m (basisCursor a) tail := by
    rw [← rp]
    exact (read.suffix (encNat a.n) _).suffix (encNat a.n) tail
  refine ⟨z,k+(j+(l+(i+h))),setup.seq (row.seq (saver.seq (col.seq check))),by omega,
    bankFrame,?_,?_,?_,?_,?_,(fz 11 (by decide)).trans vr,equal,count,dst,?_⟩
  · exact (forAddr 0 (by decide) (by decide) (by decide)).trans s0
  · rw [fz 1 (by decide),← rp]
    exact vp
  · exact (forAddr 4 (by decide) (by decide) (by decide)).trans s4
  · exact (forAddr 5 (by decide) (by decide) (by decide)).trans s5
  · exact (forAddr 6 (by decide) (by decide) (by decide)).trans s6
  · exact StreamAt.keep src bankFrame (by intro i _; rw [← rp]; simp [bankCells]; omega)

private def packetSizeOps : Ops := [.mul 18 11 11,.add 18 18 18,.add 18 18 4]

private def packetHeadOps : Ops :=
  [.const 0 258,.store 0 18,.add 19 0 4,.store 19 11,
   .add 19 19 18,.const 1 257,.store 1 19,.const 2 0,.add 2 64 2]

private def finishPacket : Text := .seq (block packetSizeOps) (block packetHeadOps)

private def parsedText : Text := .seq scanMatrix (.seq getDepth (.seq getCapacity finishPacket))

/-- The first two decoded fields must describe a positive square matrix. -/
def code : Text := .seq relocate (.seq dimensions
  (.ifPos 13 .skip (.ifPos 11 parsedText .skip)))

private theorem rootRoom (a : Input) : 260+2*(a.n*a.n) ≤ (rootWindow a).hi := by
  have h := copyHi a
  have s := basis_min a
  unfold copyBase at h
  omega

private theorem rootFootprint (a : Input) : footprint (rootWindow a) = Finset.range (rootWindow a).hi := by
  have room := rootRoom a
  ext i
  simp only [footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range]
  change (i < 258 ∨ 258 ≤ i ∧ i < (rootWindow a).hi) ↔ i < (rootWindow a).hi
  omega

private theorem size_packet {w : Window} {m : Memory} {n : ℕ}
    (hi : 260+2*(n*n) ≤ w.hi) (positive : 0 < n)
    (one : m 4 = 1) (dim : m 11 = n) :
    Path w ({18}:Finset ℕ) (block packetSizeOps) m 3
      (fun u => u 18 = (2*(n*n)+1 : ℕ)) := by
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ positive
  have ww (k : ℕ) (hk : k ≤ w.hi) : bits (k : ℤ) ≤ (w.env 0).width := addrWord w hk
  have w1 : bits 1 ≤ (w.env 0).width := ww 1 (by omega)
  have wn := ww n (by omega)
  have wp : bits ((n:ℤ)*n) ≤ (w.env 0).width := by exact_mod_cast ww (n*n) (by omega)
  have wb : bits ((n:ℤ)*n+(n:ℤ)*n) ≤ (w.env 0).width := by
    exact_mod_cast ww (n*n+n*n) (by omega)
  apply Path.ofBlock (paid := by decide)
  · unfold packetSizeOps; direct_eval
  · unfold packetSizeOps; direct_eval
  · simp [packetSizeOps,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,one,dim]
    ring

private def HeadData (w : Window) (n k : ℕ) (m : Memory) : Prop :=
  m 0 = 258 ∧ m 1 = 257 ∧ m 2 = w.hi ∧ m 257 = (259+k : ℕ) ∧ m 258 = k ∧ m 259 = n

private theorem packet_header {w : Window} {m : Memory} {n k : ℕ}
    (room : 259+k ≤ w.hi) (dimRoom : n ≤ w.hi) (nonempty : 0 < k)
    (one : m 4 = 1) (dim : m 11 = n) (len : m 18 = k) (capWord : m 64 = w.hi) :
    Path w (Finset.range 260) (block packetHeadOps) m 9 (HeadData w n k) := by
  have ww (i : ℕ) (hi : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width := addrWord w hi
  have w1 : bits 1 ≤ (w.env 0).width := ww 1 (by omega)
  have w0 : bits 0 ≤ (w.env 0).width := ww 0 (by omega)
  have w257 : bits 257 ≤ (w.env 0).width := ww 257 (by omega)
  have w258 : bits 258 ≤ (w.env 0).width := ww 258 (by omega)
  have w259 : bits 259 ≤ (w.env 0).width := ww 259 (by omega)
  have wd := ww n dimRoom
  have wh := ww w.hi le_rfl
  have wl := ww k (by omega)
  have wb : bits (259+(k:ℤ)) ≤ (w.env 0).width := by exact_mod_cast ww (259+k) room
  apply Path.ofBlock (paid := by decide)
  · unfold packetHeadOps; direct_eval
  · unfold packetHeadOps; direct_eval
  · simp [packetHeadOps,HeadData,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,
      one,dim,len,capWord]

private theorem publish_packet (a : Input) (m : Memory)
    (one : m 4 = 1) (dim : m 11 = a.n) (capWord : m 64 = (rootWindow a).hi)
    (matrix : ∀ i (hi : i < (fractionWords (matrixValues a.B)).length),
      m (260+i) = (fractionWords (matrixValues a.B))[i]) :
    Path (rootWindow a) (Finset.range (rootWindow a).hi) finishPacket m 12
      (PacketData (rootWindow a) (wordsB a.B)) := by
  let w := rootWindow a
  let n := a.n
  let xs := fractionWords (matrixValues a.B)
  have positive : 0 < n := a.valid.1
  have nRoom : n ≤ w.hi := by
    have h : 260+2*(n*n) ≤ w.hi := rootRoom a
    have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ positive
    omega
  have len : (wordsB a.B).length = 2*(n*n)+1 := by
    rw [fractionWords_basis, List.length_cons, fractionWords_length, Implementation.MatrixParsing.matrixValues_length]
  have top : 259+(wordsB a.B).length ≤ w.hi := by
    have h : 260+2*(n*n) ≤ w.hi := rootRoom a
    omega
  obtain ⟨u,k,calcSize,hk,fu,lookup⟩ := size_packet (rootRoom a) positive one dim
  have a4 := (fu 4 (by decide)).trans one
  have a11 := (fu 11 (by decide)).trans dim
  have a64 := (fu 64 (by decide)).trans capWord
  have a18 : u 18 = (wordsB a.B).length := by rw [len]; exact lookup
  obtain ⟨z,j,put,hj,fz,h0,h1,h2,hbr,hlen,hn⟩ := packet_header top nRoom (by omega) a4 a11 a18 a64
  have sub : Finset.range 260 ⊆ Finset.range w.hi := Finset.range_mono (by omega)
  have frame := (fu.mono (show ({18}:Finset ℕ) ⊆ Finset.range 260 by decide)).trans fz
  have broad := frame.mono sub
  have breakAddr : w.ptr+(wordsB a.B).length+1 = 259+(wordsB a.B).length := by
    change 258+(wordsB a.B).length+1 = _
    omega
  refine ⟨z,k+j,calcSize.seq put,by omega,broad,?_⟩
  refine ⟨h0,h1,h2,?_,?_,hlen,?_⟩
  · rw [breakAddr]; exact hbr
  · rw [breakAddr]; exact top
  · rw [fractionWords_basis]
    intro i hi
    cases i with
    | zero => exact hn
    | succ i =>
      rw [List.getElem_cons_succ]
      have e : w.ptr+1+(i+1) = 260+i := by change 258+1+(i+1) = _; omega
      rw [e,frame _ (by simp)]
      exact matrix i (by simpa using hi)

private theorem bankPacket (a : Input) {m : Memory}
    (inData : DimsState a m) :
    Path (rootWindow a) (Finset.range (rootWindow a).hi) parsedText m
      (30*(a.n*a.n)+12*a.S+7*computedDepth a.n+12032+5*a.n)
      (PacketData (rootWindow a) (wordsB a.B)) := by
  let w := rootWindow a
  let q := 260
  let p := basisCursor a
  let qs := matrixValues a.B
  have length : qs.length = a.n*a.n := Implementation.MatrixParsing.matrixValues_length _
  have readWidth : (encoded qs).length ≤ a.S := by
    have e := congrArg List.length (publicFields a)
    simp only [List.length_append] at e
    change a.S = (encNat a.n).length+((encNat a.n).length+(encoded qs).length) at e
    omega
  have sourceRoom : p+(encoded qs).length ≤ w.hi := by
    have e := congrArg List.length (publicFields a)
    simp only [List.length_append] at e
    change a.S = _ at e
    have h : copyBase a.S+max 256 a.S+1 ≤ w.hi := copyHi a
    change p+(encoded qs).length ≤ _
    dsimp [basisCursor,p,basisPayload,qs]
    unfold basisPayload at e
    omega
  have sep : q+2*qs.length ≤ p := by
    have h := basis_min a
    rw [length]
    dsimp [q,p,basisCursor,copyBase]
    omega
  obtain ⟨s0,s1,s4,s5,s6,s11,_,s15,s16,src⟩ := inData
  obtain ⟨u,k,scan,hk,f,cur,words⟩ := matrix_loop qs s1 s16 (length.symm ▸ s15)
    s4 s5 s6 (by decide : 257 ≤ q) sep sourceRoom (basisSpace a) readWidth src
  have u0 : u 0 = a.S := (f 0 (by simp [matrixCells,matrixRegs,fracCells,natCells,q])).trans s0
  have u4 : u 4 = 1 := (f 4 (by simp [matrixCells,matrixRegs,fracCells,natCells,q])).trans s4
  have u11 : u 11 = a.n := (f 11 (by simp [matrixCells,matrixRegs,fracCells,natCells,q])).trans s11
  obtain ⟨v,i,depth,hi,fv,vd⟩ := depth_spec a u11 u4
  have values : Valuation ⟨a.S,a.n,treeDepth a.n⟩ v :=
    ⟨fun f => by cases f <;> simp [Field.addr,Values.get,fv 0 (by decide),fv 11 (by decide),u0,u11,vd],
      (fv 4 (by decide)).trans u4⟩
  obtain ⟨z,j,runCalc,hj,fr,top⟩ := capacity_spec a values
  have z11 := (values.keep fr (by decide)).1 Field.dimension
  have word (i : ℕ) (l : i < (fractionWords qs).length) :
      z (260+i) = (fractionWords qs)[i] := by
    rw [fr _ (by simp [calcCells]; omega),fv _ (by simp [depthCells]; omega)]
    exact words i l
  obtain ⟨t,l,pub,hl,ft,packet⟩ := publish_packet a z (values.keep fr (by decide)).2 z11 top word
  rw [length] at hk
  have topRoom : q+2*qs.length ≤ w.hi := by rw [length]; exact rootRoom a
  have bh : 256 < w.hi := by dsimp [q] at topRoom; omega
  have frameScan : matrixCells q qs.length ⊆ Finset.range w.hi := by
    intro i h
    simp only [matrixCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at h ⊢
    exact h.elim (fun h => Finset.mem_range.mp (bankSub bh (matrixSubBank h))) (by omega)
  have frameDepth : depthCells ⊆ bankCells := by decide
  exact ⟨t,k+(i+(j+l)),scan.seq (depth.seq (runCalc.seq pub)),by omega,
    (f.mono frameScan).trans ((fv.mono (frameDepth.trans (bankSub bh))).trans
      ((fr.mono ((calcBank _).trans (bankSub bh))).trans ft)),packet⟩

private def parseBound (a : Input) : ℕ :=
  13000+32*a.S+30*(a.n*a.n)+7*computedDepth a.n+5*a.n

private theorem packet_transfer {a : Input} {m : Memory}
    (p : PacketData (rootWindow a) (wordsB a.B) m) :
    PacketData (rootWindow a) (wordsB a.B) (m.update ctl 1) := by
  obtain ⟨x,y,z,b,r,h,vals⟩ := p
  refine ⟨?_,?_,?_,?_,r,?_,?_⟩
  all_goals try (solve | simpa only [Finsupp.update_apply,ctl_eq,Nat.reduceEqDiff,ite_false] using x |
    simpa only [Finsupp.update_apply,ctl_eq,Nat.reduceEqDiff,ite_false] using y |
    simpa only [Finsupp.update_apply,ctl_eq,Nat.reduceEqDiff,ite_false] using z |
    simpa only [Finsupp.update_apply,ctl_eq,Nat.reduceEqDiff,ite_false] using b)
  · change (m.update ctl 1) 258 = _
    change m 258 = _ at h
    simpa only [Finsupp.update_apply,ctl_eq,Nat.reduceEqDiff,ite_false] using h
  intro i hi
  have old := vals i hi
  change m (258+1+i) = _ at old
  simpa [Finsupp.update_apply,ctl_eq,rootWindow,show 258+1+i ≠ 256 by omega] using old

private theorem execute (a : Input) (m : Memory) (hm : holds (raw a) m) :
    Path (rootWindow a) (Finset.range (rootWindow a).hi) code m (parseBound a)
      (PacketData (rootWindow a) (wordsB a.B)) := by
  let w := rootWindow a
  obtain ⟨u,k,reloc,hk,fu,head,stream⟩ := relocate_spec a m hm
  obtain ⟨v,j,dims,hj,fv,data⟩ := dims_spec a head stream
  obtain ⟨z,l,program,hl,fz,out⟩ := bankPacket a data
  have dim : v 11 = a.n := data.2.2.2.2.2.1
  have equal : v 13 = 0 := data.2.2.2.2.2.2.1
  have pos : 0 < v 11 := by rw [dim]; exact_mod_cast a.valid.1
  have off : ¬ 0 < v 13 := by simp [equal]
  have root : 260+2*(a.n*a.n) ≤ w.hi := rootRoom a
  have room : ctl < w.hi := by rw [ctl_eq]; omega
  have nd : bits (v 11) ≤ (w.env 0).width := by
    rw [dim]
    apply addrWord w
    have h := basis_min a
    have hi := copyHi a
    have n := Nat.le_mul_of_pos_right a.n (show 0 < a.n from a.valid.1)
    change a.n ≤ (rootWindow a).hi
    unfold copyBase at hi
    omega
  have wd : bits (v 13) ≤ (w.env 0).width := by rw [equal]; exact Nat.zero_le _
  have used := Steps.ifFalse (r := 13) (a := .skip) off room wd
    (Steps.ifTrue (r := 11) (b := .skip) pos room nd program)
  have capCells : ctl ∈ Finset.range w.hi := Finset.mem_range.mpr room
  refine ⟨_,k+(j+(1+(1+l)+2)),reloc.seq (dims.seq used),?_,
    fu.trans ((fv.mono (bankSub room)).trans (fz.update capCells _)),packet_transfer out⟩
  unfold parseBound
  omega

private theorem parse_paid (a : Input) : parseBound a ≤ overhead a.n a.S := by
  let X := a.n+a.S+1
  have pos : 1 ≤ X := by dsimp [X]; omega
  have x : X ≤ X^6 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ X^6 := Nat.one_le_pow _ _ pos
  have min := basis_min a
  have n : a.n ≤ X := by dsimp [X]; omega
  have s : a.S ≤ X := by dsimp [X]; omega
  have d : computedDepth a.n ≤ 304*X^6 := (computedDepth_le_searchBound _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [X]; omega) _))
  have enough : parseBound a ≤ 20000*X^6 := by unfold parseBound; omega
  change parseBound a ≤ 10^60*X^128
  exact enough.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide)))

private def parsePort (a : Input) : Protocol := fixed (raw a) (packet (rootWindow a) (wordsB a.B))
  (mapC (fun _ => ()) (Model.parse a.n (encodeBasis a.B)))

private def realization (a : Input) :
    Realization code (parsePort a) (rootWindow a) (fun _ => ()) (fun _ => overhead a.n a.S) where
  ceiling := parseBound a
  paths m entry := by
    obtain ⟨_,hm⟩ := entry
    obtain ⟨u,k,run,bound,same,output⟩ := execute a m hm
    refine ⟨u,k,run,bound,?_⟩
    intro x F hframe
    cases x
    change holds (raw a ∗ F) m at hframe
    refine ⟨replaceSlice hframe ?_ same ?_,bound.trans (parse_paid a)⟩
    · intro h hh i
      rw [hh]
      change _ ↔ i ∈ Finset.range (cap a.n a.S)
      by_cases hi : i ∈ Finset.range (cap a.n a.S) <;> simp [Heap.slice,hi]
    · change packet (rootWindow a) (wordsB a.B) _
      simpa only [rootFootprint] using output.packet

private theorem parse_model (a : Input) (x : (parsePort a).In) :
    (parsePort a).model x = costed (overhead a.n a.S) () := by
  change mapC (fun _ => ()) (Model.parse a.n (encodeBasis a.B)) = _
  let result := ((parseMatrix a.n (encodeBasis a.B)).map wordsB).getD []
  change mapC (fun _ => ()) (costed (overhead a.n a.S) result) = _
  simp [mapC,costed,Comp.pay,Comp.bind_assoc]

private def certified (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (q : Request a .parse) (hc : s.available r q w) :
    {c : Certificate code (protocol r sm a w q) // ∀ L, Contract c w L} := by
  cases q
  have root : w = rootWindow a := hc.1.1
  subst w
  exact ⟨(realization a).certificate,fun L => (realization a).contract L (parse_model a) (by
    intro y m _
    cases y
    rfl)⟩

def localCertificate (s : Image) : CodeCert s .parse code :=
  fun r sm a w q hc => (certified s r sm a w q hc).1

def certificate (s : Image) (part : s.part .parse = code) : SlotCert s .parse :=
  install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Parse
