import LinftySVP.Layered.Impl.Gamma.SuccessFee
import LinftySVP.Layered.Impl.Gamma.MatrixWords

/-! The physical Gamma continuation, using the rank returned by this draw. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma.Success
open Algorithm Structured Model Kit

def rankOps : Ops := [.add 7 239 10]
def code : Text := .seq (block rankOps) (.seq basisCode Publish.code)
def branch : Text := .ifPos 239 code (block timeoutOps)

private theorem row_width {w : Window} (a : Input) (p : ℕ)
    (fits : stdWidth a ≤ w.width) (primeWidth : p.size ≤ payloadBits a) :
    rowBits a p*(a.n+3)+1 ≤ (w.env 0).width := by
  let t := Preparation.scale a
  have pos : 10 ≤ t := Preparation.scale_ge a
  have bw : rowBits a p ≤ t := by unfold rowBits t Preparation.scale; omega
  have dw : a.n+3 ≤ 2*t := by unfold t Preparation.scale; omega
  have le := Nat.mul_le_mul bw dw
  have sq : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  rw [show t*(2*t) = 2*t^2 by ring] at le
  have cap := Preparation.width_fits a fits
  change 4*t^2 ≤ (w.env 0).width at cap
  omega

theorem row_safe (a : Input) (d : Column.Data a.n) [NeZero d.p] {w : Window}
    (input : d.basis = a.B) (digit : ∀ i, d.u i < d.p) (coeff : d.coeff.natAbs ≤ d.p)
    (width : stdWidth a ≤ w.width) (primeWidth : d.p.size ≤ payloadBits a) (i : Fin a.n) :
    Row.Widths (d.row i) w (rowBound a d.p) := by
  let b := rowBits a d.p
  have hp : d.p ≤ 2^b :=
    (Nat.size_le.mp (by unfold b rowBits; omega : d.p.size ≤ b)).le
  have hn : a.n ≤ 2^b := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold b rowBits; omega))
  have val (j : Fin a.n) : (d.row i).entry j.val = a.B i j := by
    change (if h : j.val < a.n then d.basis i ⟨j.val,h⟩ else 0) = _
    rw [dite_eq_left j.isLt, input]
  have word (j : Fin a.n) {z : ℤ} (hz : z ∈ wordsQ (a.B i j)) : z.natAbs ≤ 2^b :=
    (Nat.size_le.mp ((MatrixWords.entryBits a.B i j hz).trans
      (by change a.S ≤ b; unfold b rowBits; omega))).le
  have ready : Row.InputBounds (d.row i) b := by
    refine ⟨NeZero.pos d.p,hp,hn,coeff.trans hp,?_,?_,?_⟩
    · intro j hj
      let t : Fin a.n := ⟨j,hj⟩
      have eq : (d.row i).digit j = d.u t := dite_eq_left hj
      rw [eq]
      exact (digit t).le.trans hp
    · intro j hj
      let t : Fin a.n := ⟨j,hj⟩
      change ((d.row i).entry t.val).num.natAbs ≤ _
      rw [val]
      exact word t (by simp [wordsQ])
    · intro j hj
      let t : Fin a.n := ⟨j,hj⟩
      change ((d.row i).entry t.val).den ≤ _
      rw [val]
      simpa only [Int.natAbs_natCast] using word t (z := ((a.B i t).den : ℤ)) (by simp [wordsQ])
  exact Row.widths_of_input ready (row_width a d.p width primeWidth)

private theorem rank_run {w : Window} {m : Memory} {z : ℤ}
    (room : 256 < w.hi) (zero : m 10 = 0) (tag : m 239 = z)
    (word : bits z ≤ (w.env 0).width) :
    let u := evalBlock rankOps m
    Steps w (block rankOps) m u 1 ∧ SameOutside {7} m u ∧ u 7 = z := by
  have zw : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w rankOps m := by
    simp [rankOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
      memoryAddresses,operands,zero,tag,word,zw]
    omega
  have touched : writesIn {7} rankOps m := by
    simp [rankOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block rankOps safe,evalBlock_frame touched,by
    simp [rankOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,tag]⟩

private theorem writes_bound {a : Input} {w : Window} {d : Column.Data a.n}
    (addr : d.addr = w.ptr+2) (space : Column.Room d w) (_lo : w.ptr ≤ d.digits) :
    basisWrites d ⊆ footprint w := by
  intro i hi
  have high := space.last
  have disjoint := space.disjoint
  rw [addr] at disjoint
  simp [basisWrites,Digits.writes,Pivot.writes,Pivot.scanWrites,ReduceBasis.Bezout.writes,
    Column.writes,Column.initWrites,Row.writes,Row.scanWrites,Arithmetic.normalizationWrites,
    addr,footprint,show ctl = 256 from rfl] at hi ⊢
  omega

private theorem basis_keep {a : Input} {w : Window} {d : Column.Data a.n} {m u : Memory}
    (addr : d.addr = w.ptr+2) (lo : w.ptr+2 ≤ d.digits)
    (same : SameOutside (basisWrites d) m u) {i : ℕ}
    (hi : i ≤ 10 ∨ i = 15 ∨ i = w.ptr+1) : u i = m i := by
  apply same
  have above := w.above
  simp [basisWrites,Digits.writes,Pivot.writes,Pivot.scanWrites,ReduceBasis.Bezout.writes,
    Column.writes,Column.initWrites,Row.writes,Row.scanWrites,Arithmetic.normalizationWrites,
    addr,show ctl = 256 from rfl]
  omega

private theorem publish_ready {a : Input} {w : Window} {d : Column.Data a.n} {m u : Memory}
    (first : Preparation.Ready a w d.p m) (addr : d.addr = w.ptr+2)
    (digits : d.digits = scratchStart w a.n) (space : Column.Room d w)
    (same : SameOutside (basisWrites d) m u)
    (mat : ∀ i j : Fin a.n,
      u (d.slot i.val j.val) = (gammaBasis a.B d.p d.u i j).num ∧
        u (d.slot i.val j.val+1) = ((gammaBasis a.B d.p d.u i j).den : ℤ))
    (vec : ∀ i : Fin a.n, u (d.digits+i.val) = (d.u i : ℤ)) :
    let g : Model.Gamma a.n := ⟨d.p,d.u,gammaBasis a.B d.p d.u⟩
    Publish.Input w u d.digits g.p (digitWords g) (wordsB g.basis) := by
  let g : Model.Gamma a.n := ⟨d.p,d.u,gammaBasis a.B d.p d.u⟩
  have lo : w.ptr+2 ≤ d.digits := addr ▸ Nat.le_trans (Nat.le_add_right ..) space.disjoint
  have keep {i : ℕ} (h : i ≤ 10 ∨ i = 15 ∨ i = w.ptr+1) := basis_keep addr lo same h
  have original := (MatrixWords.stored (w.ptr+1) a.B).mp (MatrixWords.original first.packet)
  have encoded : MatrixWords.Stored u (w.ptr+1) (wordsB g.basis) :=
    (MatrixWords.stored (w.ptr+1) g.basis).mpr ⟨(keep (Or.inr (Or.inr rfl))).trans original.1,
      fun i j => by simpa [MatrixWords.slot,Column.Data.slot,addr,Nat.add_assoc] using mat i j⟩
  have dlen : (digitWords g).length = a.n := by simp [digitWords]
  have llen : (inputWords a.B d.p).length = (wordsB g.basis).length+1 := by
    rw [input_length,MatrixWords.length]
    omega
  refine ⟨(keep (Or.inl (by decide))).trans first.packet.base,
    (keep (Or.inl (by decide))).trans first.packet.brkReg,
    (keep (Or.inl (by decide))).trans first.packet.top,
    (keep (Or.inl (by decide))).trans first.radix,
    (keep (Or.inl (by decide))).trans first.one,
    (keep (Or.inl (by decide))).trans first.zero,
    ?_,?_,?_,encoded,?_⟩
  · rw [dlen]
    exact (keep (i := 5) (Or.inl (by decide))).trans first.dim
  · rw [← llen]
    exact (keep (i := 8) (Or.inl (by decide))).trans first.len
  · rw [digits]
    exact (keep (i := 15) (Or.inr (Or.inl rfl))).trans first.digitPtr
  · intro i hi
    simpa [digitWords,g] using vec ⟨i,(dlen ▸ hi)⟩

private theorem pivot_exists {n p : ℕ} [NeZero p] (x : Fin (p^n-1)) :
    ∃ j, pivot (digits n p (x.val+1)) = some j := by
  cases ht : pivot (digits n p (x.val+1)) with
  | some j => exact ⟨j,rfl⟩
  | none =>
    exfalso
    apply digits_ne_zero x
    funext i
    simpa using List.find?_eq_none.mp ht i (by simp)

private def data (a : Input) (w : Window) (p rank : ℕ) (j : Fin a.n) : Column.Data a.n :=
  let u := digits a.n p rank
  ⟨a.B,u,j,w.ptr+2,scratchStart w a.n,p,Nat.gcdA (u j) p⟩

def result (a : Input) (p rank : ℕ) : Model.Gamma a.n :=
  let u := digits a.n p rank
  ⟨p,u,gammaBasis a.B p u⟩

private theorem matrix_input {a : Input} {w : Window} {p rank : ℕ} {j : Fin a.n} {m : Memory}
    (ready : Preparation.Ready a w p m) (sample : m 7 = rank) :
    BasisEntry (data a w p rank j) w rank m := by
  have slots := (MatrixWords.stored (w.ptr+1) a.B).mp (MatrixWords.original ready.packet)
  exact ⟨ready.packet.base,ready.dim,ready.radix,sample,ready.one,ready.zero,ready.digitPtr,
    fun i l => (slots.2 i l).1,fun i l => (slots.2 i l).2⟩

theorem result_room {a : Input} {w : Window} {p rank : ℕ} {j : Fin a.n}
    (space : scratchStart w a.n+a.n ≤ w.hi) : Column.Room (data a w p rank j) w := by
  have above := w.above
  refine ⟨?_,?_,space⟩
  · dsimp [data]; omega
  · dsimp [data,scratchStart]; omega

private def fromData (a : Input) (d : Column.Data a.n) : Model.Gamma a.n :=
  ⟨d.p,d.u,gammaBasis a.B d.p d.u⟩

private theorem finish_count (a : Input) (p cost : ℕ)
    (steps : cost ≤ a.n*(17*a.n+58+30*(rowBound a p).size)+45+30*p.size) :
    cost+(8*(1+2*a.n*a.n)+8*a.n+26)+2 ≤ fuel a p := by
  unfold fuel
  rw [show 16*a.n*a.n = 8*(2*a.n*a.n) by ring]
  omega

private theorem matrix_paths (bound : GammaWordsBound) {a : Input} {w : Window}
    (d : Column.Data a.n) [NeZero d.p] {rank : ℕ} {ell : ℚ} {m : Memory}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell d.p)
    (basisEq : d.basis = a.B) (vector : d.u = digits a.n d.p rank) (addr : d.addr = w.ptr+2)
    (digitsAddr : d.digits = scratchStart w a.n)
    (pivot : Model.pivot d.u = some d.pivot) (coeff : d.coeff = Nat.gcdA (d.u d.pivot) d.p)
    (supported : Except.ok (fromData a d) ∈ (Model.gamma a.B d.p).value.support)
    (fits : stdWidth a ≤ w.width) (pWidth : d.p.size ≤ payloadBits a)
    (room : Column.Room d w) (ready : Preparation.Ready a w d.p m)
    (rankWord : addressBits rank ≤ (w.env 0).width) (original : BasisEntry d w rank m) :
    ∃ u k, Steps w (.seq basisCode Publish.code) m u k ∧ k+2 ≤ fuel a d.p ∧
      SameOutside (footprint w) m u ∧ PacketData w (answerWords gammaWords (.ok (fromData a d))) u := by
  let g := fromData a d
  have wp : d.p.size ≤ (w.env 0).width := pWidth.trans
    ((payload_fits_word a).trans (fits.trans (by
      change w.width ≤ w.width+_+2
      omega)))
  have narrow (i : Fin a.n) : d.u i < d.p := by
    rw [vector]
    exact Nat.mod_lt _ (NeZero.pos _)
  obtain ⟨y,k,basis,steps,same,mat,vec⟩ := basis_run (K := rowBound a d.p) a d basisEq vector pivot coeff he hp
    supported bound original room addr wp rankWord (fun h i => row_safe a d basisEq narrow h fits pWidth i) fits
  have packetIn : Publish.Input w y d.digits d.p (digitWords g) (wordsB g.basis) :=
    publish_ready ready addr digitsAddr room same mat vec
  have len : (digitWords g).length = a.n := by simp [digitWords]
  have shift : w.ptr+3+(digitWords g).length+(wordsB g.basis).length ≤ d.digits := by
    rw [len,MatrixWords.length,digitsAddr]
    exact le_rfl
  have last : d.digits+(digitWords g).length ≤ w.hi := by rw [len]; exact room.last
  have reach : GammaAt a ell g := ⟨d.p,hp,supported⟩
  obtain ⟨u,path,frame,out⟩ := publish_success a bound he reach fits packetIn shift last
  have lo : w.ptr ≤ d.digits := by rw [digitsAddr]; unfold scratchStart; omega
  refine ⟨u,_,basis.seq path,?_,(same.mono (writes_bound addr room lo)).trans frame,out⟩
  simpa only [len,MatrixWords.length] using finish_count a d.p k steps

private theorem selected_data {a : Input} {w : Window} {p rank : ℕ}
    {j : Fin a.n} {m : Memory} (pivot : Model.pivot (digits a.n p rank) = some j)
    (space : scratchStart w a.n+a.n ≤ w.hi) (ready : Preparation.Ready a w p m)
    (rankCell : m 7 = rank) :
    ∃ d : Column.Data a.n, d.p = p ∧
      d.basis = a.B ∧ d.u = digits a.n p rank ∧
      d.addr = w.ptr+2 ∧ d.digits = scratchStart w a.n ∧
      Model.pivot d.u = some d.pivot ∧ d.coeff = Nat.gcdA (d.u d.pivot) d.p ∧
      fromData a d = result a p rank ∧ Column.Room d w ∧ BasisEntry d w rank m := by
  refine ⟨data a w p rank j,rfl,rfl,rfl,rfl,rfl,pivot,rfl,rfl,result_room space,?_⟩
  exact matrix_input ready rankCell

private theorem output_paths (bound : GammaWordsBound) {a : Input} {w : Window} {p rank : ℕ}
    [NeZero p] {j : Fin a.n} {ell : ℚ} {m : Memory}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p)
    (pivot : Model.pivot (digits a.n p rank) = some j)
    (supported : Except.ok (result a p rank) ∈ (Model.gamma a.B p).value.support)
    (fits : stdWidth a ≤ w.width) (pWidth : p.size ≤ payloadBits a)
    (space : scratchStart w a.n+a.n ≤ w.hi) (ready : Preparation.Ready a w p m)
    (rankWord : addressBits rank ≤ (w.env 0).width) (rankCell : m 7 = rank) :
    ∃ u k, Steps w (.seq basisCode Publish.code) m u k ∧ k+2 ≤ fuel a p ∧
      SameOutside (footprint w) m u ∧ PacketData w (answerWords gammaWords (.ok (result a p rank))) u := by
  obtain ⟨d,hpEq,hB,hU,hAddr,hDigits,hPivot,hCoeff,hResult,hRoom,hEntry⟩ :=
    selected_data pivot space ready rankCell
  subst p
  rw [← hResult] at supported ⊢
  exact matrix_paths bound d he hp hB hU hAddr hDigits hPivot hCoeff supported fits pWidth
    hRoom ready rankWord hEntry

private theorem save_rank {a : Input} {w : Window} {p rank : ℕ} {m : Memory}
    (start : Preparation.Ready a w p m) (value : m 239 = rank)
    (rankWidth : addressBits rank ≤ (w.env 0).width) :
    ∃ u, Steps w (block rankOps) m u 1 ∧ SameOutside (footprint w) m u ∧
      Preparation.Ready a w p u ∧ u 7 = rank := by
  have above := w.above
  have word : bits (rank : ℤ) ≤ (w.env 0).width := rankWidth
  obtain ⟨run,frame,saved⟩ := rank_run (by (have := start.packet.room; omega)) start.zero value word
  have own : ({7} : Finset ℕ) ⊆ Preparation.workBank := by decide
  have head := Preparation.packet_keep start.packet (frame.mono own)
  refine ⟨_,run,frame.mono (own.trans (Preparation.workBank_owned w)),?_,saved⟩
  exact ⟨head,(frame 5 (by decide)).trans start.dim,(frame 6 (by decide)).trans start.radix,
    (frame 8 (by decide)).trans start.len,(frame 9 (by decide)).trans start.one,
    (frame 10 (by decide)).trans start.zero,(frame 15 (by decide)).trans start.digitPtr⟩

private theorem output_from_map {α β : Type} {P : PMF α} {Q : PMF β} {f : α → β}
    (law : Q = P.map f) {x : α} {y : β} (sampled : x ∈ P.support) (value : f x = y) :
    y ∈ Q.support := by
  subst Q
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x,sampled,value⟩

theorem supported_after {n : ℕ} (B : RationalBasis n) (p : ℕ) (z : ℤ) (y : Answer (Model.Gamma n))
    (sampled : z ∈ (Pilot.CoordinateDraw.model (p^n-1,attempts n (inputSize B))).value.support)
    (value : finish B p z = y) : y ∈ (Model.gamma B p).value.support :=
  output_from_map
    (P := (Pilot.CoordinateDraw.model (p^n-1,attempts n (inputSize B))).value)
    (Q := (Model.gamma B p).value) (f := finish B p) (x := z) (y := y)
    (model_value B p) sampled value

theorem positive_pick {a : Input} {p : ℕ} {z : ℤ}
    (two : 2 ≤ p) (pos : 0 < z)
    (sampled : z ∈ (Pilot.CoordinateDraw.model (p^a.n-1,attempts a.n (inputSize a.B))).value.support) :
    ∃ rank : ℕ, (rank : ℤ) = z ∧ rank ≤ p^a.n ∧
      finish a.B p z = .ok (result a p rank) ∧
      ∃ j, Model.pivot (digits a.n p rank) = some j := by
  obtain ⟨nonneg,high⟩ := tag_range (Preparation.rank_pos a two) sampled
  have valid : 0 < z ∧ z.toNat-1 < p^a.n-1 := ⟨pos,by omega⟩
  have tag : finish a.B p z = .ok (result a p z.toNat) := by
    unfold finish
    rw [ite_eq_left valid]
    rfl
  refine ⟨z.toNat,Int.toNat_of_nonneg nonneg,by omega,tag,?_⟩
  · let x : Fin (p^a.n-1) := ⟨z.toNat-1,valid.2⟩
    have eqRank : x.val+1 = z.toNat := by dsimp [x]; omega
    let _ : NeZero p := ⟨by omega⟩
    simpa only [eqRank] using pivot_exists x

theorem ranked_run (bound : GammaWordsBound) {a : Input} {w : Window} {p rank : ℕ}
    [NeZero p] {j : Fin a.n} {ell : ℚ} {m : Memory}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p)
    (fits : stdWidth a ≤ w.width) (pWidth : p.size ≤ payloadBits a)
    (space : scratchStart w a.n+a.n ≤ w.hi) (ready : Preparation.Ready a w p m)
    (cast : m 239 = (rank : ℤ)) (upper : rank ≤ p^a.n)
    (hj : Model.pivot (digits a.n p rank) = some j)
    (support : Except.ok (result a p rank) ∈ (Model.gamma a.B p).value.support) :
    ∃ u k, Steps w code m u k ∧ k+1 ≤ fuel a p ∧
      SameOutside (footprint w) m u ∧ PacketData w (answerWords gammaWords (.ok (result a p rank))) u := by
  have fitsW : Preparation.scale a ^ 2 ≤ (w.env 0).width :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Preparation.width_fits a fits)
  have rankWidth : addressBits rank ≤ (w.env 0).width :=
    (Nat.size_le_size upper).trans
      ((Preparation.power_width a pWidth).trans fitsW)
  obtain ⟨v,load,frame,init,kept⟩ := save_rank (rank := rank) ready cast rankWidth
  obtain ⟨u,k,rest,gas,same,out⟩ := output_paths (rank := rank) (j := j) bound he hp
    hj support fits pWidth space init rankWidth kept
  have countEq : (1+k)+1 = k+2 :=
    (congrArg (fun x => x+1) (Nat.add_comm 1 k)).trans (Nat.add_assoc k 1 1)
  exact ⟨u,1+k,load.seq rest,(countEq.symm ▸ gas),frame.trans same,out⟩

end LinftySVP.Layered.Main.Impl.Gamma.Success
