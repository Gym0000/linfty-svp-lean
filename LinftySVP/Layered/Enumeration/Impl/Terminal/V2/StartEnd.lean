import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.First

/-! The six descriptor cells are transferred to the top of the packet
window for the scan and returned in the final packet. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Terminal.Termination Main.Impl.Terminal.Execution
open Main.Impl.Terminal.Packet (Stored)
open Main.Impl.Merge
open private array_slice array_domain slice_domain sep_domain from LinftySVP.Layered.Impl.Basic.Call

set_option maxRecDepth 16000

def virtualWindow (w : Window) : Window := ⟨w.ptr,w.hi-6,w.width,w.above⟩

private theorem page_pos (a : Input) : 0 < page a.n a.S := by
  unfold page pageFactor
  positivity

theorem virtual_sized {p : Prices} {a : Input} {w : Window} {xs : List ℤ}
    (h : sized w a 10 (xs ++ p.handle a)) : sized (virtualWindow w) a 8 xs := by
  have room : w.ptr+(xs.length+6)+1+10*page a.n a.S ≤ w.hi := by
    simpa only [List.length_append,show (p.handle a).length = 6 from rfl] using h.1
  refine ⟨?_,h.2⟩
  change w.ptr+xs.length+1+8*page a.n a.S ≤ w.hi-6
  omega

private theorem window_split {w : Window} (h : w.ptr ≤ (virtualWindow w).hi) :
    footprint w = footprint (virtualWindow w) ∪ cellRange (virtualWindow w).hi 6 ∧
      Disjoint (footprint (virtualWindow w)) (cellRange (virtualWindow w).hi 6) := by
  have above := w.above
  change w.ptr ≤ w.hi-6 at h
  constructor
  · ext i
    simp only [footprint,cellRange,virtualWindow,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  · apply Finset.disjoint_left.mpr
    intro i
    simp only [footprint,cellRange,virtualWindow,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega

private theorem put_stash {p : Prices} {a : Input} {w : Window} {J F : HProp} {m : Memory}
    (h : w.ptr ≤ (virtualWindow w).hi) (own : Owns w (J ∗ F) m)
    (data : Stored m (virtualWindow w).hi (p.handle a)) :
    Owns (virtualWindow w) (J ∗ (IsArray (virtualWindow w).hi (p.handle a) ∗ F)) m := by
  obtain ⟨shape,disj⟩ := window_split h
  have split : (Dom (virtualWindow w) ∗ IsArray (virtualWindow w).hi (p.handle a))
      (Heap.slice (footprint w) m) := by
    rw [shape]
    exact slice_sep disj (slice_domain _ _) (array_slice data)
  have h := own.fill split
  rwa [sep_assoc,sep_swap (IsArray _ _) J F] at h

private theorem take_stash {p : Prices} {a : Input} {w : Window} {J F : HProp} {m : Memory}
    (h : w.ptr ≤ (virtualWindow w).hi)
    (own : Owns (virtualWindow w) (J ∗ (IsArray (virtualWindow w).hi (p.handle a) ∗ F)) m) :
    Owns w (J ∗ F) m := by
  obtain ⟨shape,_⟩ := window_split h
  rw [Owns,← sep_swap (IsArray _ _) J F,← sep_assoc] at own
  exact holds_mono (sep_mono (fun l hl => by
    show HasDomain l (footprint w)
    rw [shape]
    exact sep_domain (fun _ h => h) (fun _ h => array_domain h) hl) (fun _ h => h)) own

private theorem packet_keep {w : Window} {xs : List ℤ} {m u : Memory}
    (data : PacketData w xs m)
    (keep : ∀ i, i ≤ 2 ∨ i = 257 ∨ w.ptr ≤ i ∧ i < w.ptr+xs.length+1 → u i = m i) :
    PacketData w xs u :=
  ⟨(keep 0 (by omega)).trans data.base,(keep 1 (by omega)).trans data.brkReg,
    (keep 2 (by omega)).trans data.top,(keep 257 (by omega)).trans data.brk,data.room,
    (keep w.ptr (by omega)).trans data.head,
    fun i hi => (keep _ (by omega)).trans (data.word i hi)⟩

private theorem stash_base_path {G w : Window} {m : Memory} (hiG : w.hi ≤ G.hi)
    (lo : 257 < (virtualWindow w).hi) (top : m 2 = w.hi) :
    let u := evalBlock stashBase m
    Steps G (block stashBase) m u 3 ∧ SameOutside ({229,230,231} : Finset ℕ) m u ∧
      u 231 = ((virtualWindow w).hi : ℤ) ∧ u 229 = 1 := by
  change 257 < w.hi-6 at lo
  let ls : List Words.Instruction := [.lit 229 1,.lit 230 6,.sub 231 2 230 w.hi 6]
  have valid : Words.valid G ({229,230,231} : Finset ℕ) ls m := by
    simp [ls,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,top]
    omega
  obtain ⟨safe,writes,eqn⟩ := Words.trace (by change 256 < G.hi; omega) valid
  change evalBlock stashBase m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_⟩ <;> rw [eqn] <;>
    simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,virtualWindow]

private theorem shrink_path {G w : Window} {m : Memory} {xs hs : List ℤ}
    (hiG : w.hi ≤ G.hi) (hlen : hs.length = 6) (pk : PacketData w (xs ++ hs) m) :
    let u := evalBlock shrinkOps m
    Steps G (block shrinkOps) m u 8 ∧ SameOutside ({2,228,230,w.ptr,257} : Finset ℕ) m u ∧
      PacketData (virtualWindow w) xs u := by
  have above := w.above
  let len := xs.length
  let brk := w.ptr+len+7
  have room : brk ≤ w.hi := by
    simpa only [List.length_append,hlen,Nat.add_assoc,brk,len] using pk.room
  have head : m w.ptr = ((len+6 : ℕ) : ℤ) := by
    simpa only [List.length_append,hlen] using pk.head
  have breakAt : m 257 = (brk : ℤ) := by
    simpa only [List.length_append,hlen,Nat.add_assoc,brk,len] using pk.brk
  let ls : List Words.Instruction :=
    [.lit 230 6,.sub 2 2 230 w.hi 6,.load 228 0 w.ptr (len+6),.sub 228 228 230 (len+6) 6,
     .store 0 228 w.ptr len,.load 228 1 257 brk,.sub 228 228 230 brk 6,.store 1 228 257 (brk-6)]
  have neq : w.ptr ≠ 228 ∧ w.ptr ≠ 230 ∧ w.ptr ≠ 2 ∧ w.ptr ≠ 257 := by omega
  have valid : Words.valid G ({2,228,230,w.ptr,257} : Finset ℕ) ls m := by
    simp [ls,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,neq,pk.base,pk.brkReg,pk.top,head,breakAt]
    dsimp only [brk]
    omega
  obtain ⟨sf,wr,eqn⟩ := Words.trace (by change 256 < G.hi; dsimp only [brk] at room; omega) valid
  change evalBlock shrinkOps m = _ at eqn
  let u := evalBlock shrinkOps m
  have frame : SameOutside ({2,228,230,w.ptr,257} : Finset ℕ) m u := evalBlock_frame wr
  have top : u 2 = ((virtualWindow w).hi : ℤ) := by
    rw [show u = _ from eqn]
    simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,virtualWindow,show (2 : ℕ) ≠ w.ptr by omega]
  have hd : u w.ptr = len := by
    rw [show u = _ from eqn]
    simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,neq]
  have bk : u 257 = ((w.ptr+len+1 : ℕ) : ℤ) := by
    rw [show u = _ from eqn]
    simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,brk]
  refine ⟨Steps.block _ sf,frame,⟨(frame 0 (by simp; omega)).trans pk.base,
    (frame 1 (by simp; omega)).trans pk.brkReg,top,bk,?_,hd,?_⟩⟩
  · change w.ptr+len+1 ≤ w.hi-6
    dsimp only [brk] at room
    omega
  · intro i hi
    exact (frame _ (by simp [virtualWindow]; omega)).trans
      ((pk.word i (by simp only [List.length_append]; omega)).trans (List.getElem_append_left hi))

private theorem start_path (s : Image) (x : ScanPacket) (w : Window) (virtual : x.w = virtualWindow w)
    (hiG : w.hi ≤ (s.prices.window x.a).hi) (wdG : x.w.width ≤ (s.prices.window x.a).width)
    (sz : sized w x.a 10 (x.req.payload ++ s.prices.handle x.a)) {m : Memory}
    (pk : PacketData w (x.req.payload ++ s.prices.handle x.a) m) (F : HProp) (J : Journal x.a.n)
    (own : Owns w (journalRep s.prices x.a J ∗ F) m) :
    ∃ u, Steps (s.prices.window x.a) terminalStart m u 56 ∧ FirstReady s x F J u := by
  have above := w.above
  have hlen : (s.prices.handle x.a).length = 6 := rfl
  have page := page_pos x.a
  have room := sz.1
  change w.ptr+(x.req.payload ++ s.prices.handle x.a).length+1+10*Main.page x.a.n x.a.S ≤ w.hi at room
  rw [List.length_append,hlen] at room
  have hiInner : (virtualWindow w).hi+6 = w.hi := by change w.hi-6+6 = _; omega
  have samePtr : x.w.ptr = w.ptr := (congrArg Window.ptr virtual).trans rfl
  have innerLe : x.w.hi ≤ (s.prices.window x.a).hi := by
    rw [virtual]
    omega
  have gap : w.ptr+x.req.payload.length+7 ≤ (virtualWindow w).hi := by change _ ≤ w.hi-6; omega
  have lo : 257 < (virtualWindow w).hi := by omega
  have data : Stored m (w.ptr+x.req.payload.length+1) (s.prices.handle x.a) := by
    simpa only [Nat.add_assoc,Nat.add_comm 1] using Packet.right pk.word
  have header : m w.ptr = ((x.req.payload.length+6 : ℕ) : ℤ) := by
    simpa only [List.length_append,hlen] using pk.head
  obtain ⟨t,tPath,tFrame,saved⟩ := save_handle_path (by omega : 257 < w.ptr) (by omega) pk.base header data
  obtain ⟨bPath,bFrame,bPtr,bOne⟩ := stash_base_path hiG lo ((tFrame 2 (by decide)).trans pk.top)
  let b := evalBlock stashBase t
  have regs : Stored b 232 (s.prices.handle x.a) := fun i hi =>
    (bFrame _ (by have : i < 6 := hi; simp; omega)).trans (saved i hi)
  obtain ⟨v,vPath,vFrame,stored⟩ := write_handle_path lo (hiInner ▸ hiG) bPtr bOne regs
  have bef := (tFrame.union_trans bFrame).union_trans vFrame
  have vpacket := packet_keep pk fun i hi => bef i (by
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,not_or]
    rw [List.length_append,hlen] at hi
    omega)
  obtain ⟨sPath,sFrame,small⟩ := shrink_path hiG hlen vpacket
  let mid := evalBlock shrinkOps v
  have packet : PacketData x.w x.req.payload mid := virtual.symm ▸ small
  obtain ⟨start,zFrame,ready⟩ := Start.path (Packet.read packet)
  let after := evalBlock Main.Impl.Terminal.startOps mid
  have zpacket := packet_keep packet fun i h => zFrame i (by
    simp only [Start.bankWrites,Finset.mem_Ico]
    omega)
  have savedFrame : SameOutside (footprint w) m v := bef.mono (by
    intro i hi
    simp only [footprint,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico,Finset.mem_range] at hi ⊢
    omega)
  have headerFrame : SameOutside (footprint w) v mid := sFrame.mono (by
    intro i hi
    simp only [footprint,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico,Finset.mem_range] at hi ⊢
    omega)
  have bankFrame : SameOutside (footprint w) mid after :=
    zFrame.mono ((by decide : Start.bankWrites ⊆ Finset.range 258).trans Finset.subset_union_left)
  have stash : Stored after (virtualWindow w).hi (s.prices.handle x.a) := fun i h => by
    have high : 257 < (virtualWindow w).hi+i := by omega
    exact (zFrame _ (by simp [Start.bankWrites]; omega)).trans
      ((sFrame _ (by simp; omega)).trans (stored i h))
  have own' := put_stash (by omega : w.ptr ≤ (virtualWindow w).hi)
    (((own.step savedFrame).step headerFrame).step bankFrame) stash
  rw [← virtual] at own'
  have step := enlarge innerLe wdG start
  exact ⟨after,tPath.seq (bPath.seq (vPath.seq (sPath.seq (step.seq (Steps.skip _ after))))),zpacket,ready,own'⟩

theorem start_run {s : Image} {L : ℕ} {x : ScanPacket} {w : Window}
    (virtual : x.w = virtualWindow w) (hiG : w.hi ≤ (s.prices.window x.a).hi)
    (wdG : x.w.width ≤ (s.prices.window x.a).width) (F : HProp) (J : Journal x.a.n) :
    PSim (s.prices.window x.a) L (lowered terminalStart)
      (fun (_ : Unit) m => holds ((localPre w x.a 10 (x.req.payload ++ s.prices.handle x.a) ∗
        journalRep s.prices x.a J) ∗ F) m)
      (fun _ => 56) (fun _ => 0) (fun _ _ u => FirstReady s x F J u) := by
  refine PSim.ofPath 56 fun _ m h => ?_
  rw [sep_assoc] at h
  obtain ⟨d,sz,p⟩ := holds_left h
  have own : Owns w (journalRep s.prices x.a J ∗ F) m :=
    Owns.ofPacket (holds_mono (sep_mono (fun _ q => q.2) (fun _ q => q)) h)
  obtain ⟨u,run,ready⟩ := start_path s x w virtual hiG wdG sz (packetData ⟨d,p⟩) F J own
  exact ⟨u,56,run,le_rfl,by decide,ready⟩

private theorem grow_path {G w : Window} {m : Memory} (hiG : w.hi ≤ G.hi)
    (lo : 257 < w.hi) (top : m 2 = (w.hi-6 : ℕ)) :
    let u := evalBlock growOps m
    Steps G (block growOps) m u 2 ∧ SameOutside ({2,230} : Finset ℕ) m u ∧ u 2 = w.hi := by
  let ls : List Words.Instruction := [.lit 230 6,.add 2 2 230 (w.hi-6) 6]
  have valid : Words.valid G ({2,230} : Finset ℕ) ls m := by
    simp [ls,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,top]
    omega
  obtain ⟨safe,writes,eqn⟩ := Words.trace (by change 256 < G.hi; omega) valid
  change evalBlock growOps m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_⟩
  rw [eqn]
  simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
    Finsupp.update_apply, Nat.sub_add_cancel (by omega : 6 ≤ w.hi)]

def finishCost (a : Input) := 16*a.n+49

private theorem finish_path (s : Image) (x : ScanPacket) (w : Window) (virtual : x.w = virtualWindow w)
    (hiG : w.hi ≤ (s.prices.window x.a).hi) (wdG : x.w.width ≤ (s.prices.window x.a).width)
    (width : stdWidth x.a ≤ x.w.width) (F : HProp) (J : Journal x.a.n)
    (b : SearchResult x.a.B) {m : Memory} (h : LoopExit s x F b J m) :
    ∃ u, Steps (s.prices.window x.a) terminalEnd m u (finishCost x.a) ∧
      holds ((packet w (encoding b ++ s.prices.handle x.a) ∗ journalRep s.prices x.a J) ∗ F) u := by
  obtain ⟨src,lo,room,input⟩ := h.source
  have above := x.w.above
  have wptr : x.w.ptr = w.ptr := (congrArg Window.ptr virtual).trans (show (virtualWindow w).ptr = w.ptr by rfl)
  have wtop : x.w.hi = w.hi-6 := congrArg Window.hi virtual
  have wide : payloadBits x.a ≤ (x.w.env 0).width := (payload_fits_word x.a).trans
    (width.trans (by simp [Window.env]; omega))
  have tagW : bits (tag b) ≤ (x.w.env 0).width :=
    (tag_word b).trans (Main.Impl.Merge.Rank.address_word _ (by omega : 15 ≤ x.w.hi))
  have words : ∀ z ∈ wordsV b.best.val, bits z ≤ (x.w.env 0).width :=
    fun z mem => (incumbent_bits x.a b.best h.inc z mem).trans wide
  obtain ⟨t,first,stable,pk⟩ := end_path input lo room words tagW
  have tOwn := h.own.step stable
  have plen : (s.prices.handle x.a).length = 6 := rfl
  have htop : x.w.hi+6 = w.hi := by omega
  obtain ⟨v,fetch,fetchFr,regs⟩ := fetch_path (p := s.prices) (by omega) (htop ▸ hiG)
    pk.top (stored_of_array tOwn)
  have vpk := packet_keep pk fun i hi => fetchFr i (by simp only [Finset.mem_Ico]; omega)
  have cap : x.w.ptr+(encoding b).length+7 ≤ w.hi := by
    have localRoom : x.w.ptr+(encoding b).length+1 ≤ x.w.hi := pk.room
    omega
  obtain ⟨y,append,appendFr,header,brk,stored⟩ :=
    append_handle_path (p := s.prices) (a := x.a) (0 : Fin 256) (by decide)
      above (cap.trans hiG) vpk.base vpk.brkReg vpk.head vpk.brk vpk.word regs
  have keep (i : ℕ) (hi : i ≤ 2) : y i = v i := appendFr i (by
    simp only [appendWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
    omega)
  obtain ⟨grow,growFr,top⟩ := grow_path hiG (by omega) (by
    rw [keep 2 (by decide),vpk.top,wtop])
  let u := evalBlock growOps y
  have base : u 0 = w.ptr := by rw [growFr 0 (by decide), keep 0 (by decide),vpk.base,wptr]
  have replyRoom : w.ptr+(encoding b ++ s.prices.handle x.a).length+1 ≤ w.hi := by
    rw [List.length_append,plen]
    omega
  have breakEq : x.w.ptr+(encoding b).length+7 = w.ptr+(encoding b ++ s.prices.handle x.a).length+1 := by
    rw [List.length_append,plen,wptr]
    omega
  have headEq : (encoding b).length+6 = (encoding b ++ s.prices.handle x.a).length := by
    rw [List.length_append,plen]
  have endData : PacketData w (encoding b ++ s.prices.handle x.a) u := by
    refine ⟨base,(growFr 1 (by decide)).trans ((keep 1 (by decide)).trans vpk.brkReg),
      top,(growFr 257 (by decide)).trans (brk.trans (congrArg Int.ofNat breakEq)),replyRoom,?_,?_⟩
    · rw [← wptr,growFr _ (by simp; omega),header,headEq]
    · intro i hi
      rw [growFr _ (by simp; omega),← wptr]
      exact stored i hi
  have fullOwn : Owns w (journalRep s.prices x.a J ∗ F) t := by
    unfold frameOf at tOwn
    rw [virtual] at tOwn
    exact take_stash (by rw [← virtual,← wptr]; omega) tOwn
  have same : SameOutside (footprint w) t u := by
    refine ((fetchFr.union_trans appendFr).union_trans growFr).mono ?_
    intro i hi
    simp only [appendWrites,footprint,wptr,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico,Finset.mem_range] at hi ⊢
    omega
  have path := (enlarge (by omega) wdG first).seq (fetch.seq (append.seq (grow.seq (Steps.skip _ _))))
  have exactCost : 8*(wordsV b.best.val).length+12+(15+(20+(2+0))) = finishCost x.a := by
    rw [vector_length,finishCost]
    omega
  refine ⟨u,exactCost ▸ path,?_⟩
  rw [sep_assoc]
  exact (fullOwn.step same).fill endData.packet

theorem finish_run {s : Image} {L : ℕ} {x : ScanPacket} {w : Window}
    (virtual : x.w = virtualWindow w) (hiG : w.hi ≤ (s.prices.window x.a).hi)
    (wdG : x.w.width ≤ (s.prices.window x.a).width) (width : stdWidth x.a ≤ x.w.width)
    (F : HProp) (J : Journal x.a.n) (b : SearchResult x.a.B) :
    PSim (s.prices.window x.a) L (lowered terminalEnd)
      (fun (_ : Unit) m => LoopExit s x F b J m) (fun _ => finishCost x.a)
      (fun _ => 0) (fun _ _ u => holds ((packet w (encoding b ++ s.prices.handle x.a) ∗
        journalRep s.prices x.a J) ∗ F) u) := by
  refine PSim.ofPath (finishCost x.a) fun _ m h => ?_
  obtain ⟨u,run,post⟩ := finish_path s x w virtual hiG wdG width F J b h
  exact ⟨u,_,run,le_rfl,Nat.add_zero _ ▸ le_rfl,post⟩

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
