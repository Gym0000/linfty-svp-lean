import LinftySVP.Layered.Impl.Terminal.LightProbe

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
open private Machine.lightRow Machine.pending Machine.nextRow from LinftySVP.Layered.Impl.Terminal.Next

def visitRegs := ({156}:Finset ℕ) ∪ probeRegs ∪ Light.writes ∪ {141,245} ∪ pendingRegs ∪ {ctl}
def visitWrites (s : ℕ) := visitRegs ∪ {s+4,s+5,s+6,s+25}

structure Sources (s n L pos e rec mask lbase rbase stride i x : ℕ) (m : Memory) : Prop where
  spill : m 244=s
  zero : m 240=0
  one : m 241=1
  two : m 242=2
  row : m 154=i
  leftMask : m 157=x
  pos_ : m 141=pos
  limit : m 152=e
  records : m 146=rec
  masks : m 147=mask
  left : m 150=L
  search : m 178=1
  leftRows : m (s+12)=lbase
  rightRows : m (s+13)=rbase
  width : m (s+2)=stride

private theorem hits_le (n x y : ℕ) : Masks.hits n x y ≤ n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have prev := ih (x/2) (y/2)
    have bit : x%2*(y%2) ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> simp <;> omega
    simp only [Masks.hits]; omega

theorem light_visit_with_found_frame {w : Window} {s n L rec mask lbase rbase stride i pos e x y j : ℕ} {m : Memory}
    (h : Sources s n L pos e rec mask lbase rbase stride i x m) (active : pos<e) (low : 257<s)
    (area : s+44 ≤ rec) (ordered : rec+2*pos+1 < mask) (end_ : e ≤ w.hi)
    (word : mask+(L+j) < w.hi) (ls : lbase+i*stride ≤ w.hi) (rs : rbase+j*stride ≤ w.hi) (str : stride≤w.hi)
    (li : i≤w.hi) (ri : j≤w.hi) (cap : 2*2^n ≤ w.hi)
    (xm : x<2^n) (ym : y<2^n) (id : m (rec+2*pos+1)=((L+j : ℕ):ℤ)) (class_ : m (mask+(L+j))=(y : ℤ)) :
    ∃ u k, Steps w Machine.lightRow m u k ∧ k ≤ 10*n+43 ∧ SameOutside (visitWrites s) m u ∧
      if 0 < Masks.hits n y x then u 141=((pos+1 : ℕ):ℤ) ∧ u (s+25)=((pos+1 : ℕ):ℤ) ∧ u 178=1
      else Addresses s (lbase+i*stride) (rbase+j*stride) u ∧
        SameOutside (({156}:Finset ℕ) ∪ probeRegs ∪ Light.writes ∪ pendingWrites s ∪ {ctl}) m u := by
  have top : ctl < w.hi := by change 256 < _; omega
  have ew : addressBits e ≤ (w.env 0).width := Merge.Rank.address_word w end_
  have pw : addressBits pos ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  let t := m.update 156 ((e : ℤ)-pos)
  have first : Steps w (.atom (.sub 156 152 141)) m t 1 := by
    simpa [t,Named.Op.lower,bank,Op.eval,h.limit,h.pos_] using Steps.atom (w := w) (m := m) (.sub (156 : Fin 256) 152 141)
      (by intro d hd; cases hd) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.limit,h.pos_,ew,pw]; omega)
  have f : SameOutside {156} m t := (SameOutside.refl _ _).update (a := 156) (by simp) _
  have posFlag : 0 < t 156 := by simp [t]; omega
  have width : bits (t 156) ≤ (w.env 0).width := by
    rw [show t 156=((e-pos : ℕ):ℤ) by simp [t,Nat.cast_sub active.le]]; exact Merge.Rank.address_word w (by omega)
  obtain ⟨read,g,right,st⟩ := light_probe rec mask L pos j x y ((f 141 (by decide)).trans h.pos_)
    ((f 146 (by decide)).trans h.records) ((f 147 (by decide)).trans h.masks) ((f 150 (by decide)).trans h.left) ((f 157 (by decide)).trans h.leftMask)
    ((f 240 (by decide)).trans h.zero) ((f 241 (by decide)).trans h.one) ((f 242 (by decide)).trans h.two) (by omega) ordered word (by omega)
    ((f _ (by simp; omega)).trans id) ((f _ (by simp; omega)).trans class_)
  obtain ⟨v,k,maskRun,b,fr,result⟩ := Light.path n y x 0 st top ym xm (by omega) (by
    have small := Nat.lt_two_pow_self (n := n); omega)
  have before := (f.union_trans g).union_trans fr
  have reg (a : ℕ) (nr : a ∉ ({156}:Finset ℕ) ∪ probeRegs ∪ Light.writes) := before a nr
  have heap (i : ℕ) (hi : 257 < i) := reg i (by simp [probeRegs,Light.writes,show ctl=256 by rfl]; omega)
  have hits : v 161=(Masks.hits n y x : ℤ) := by simpa only [Nat.zero_add] using result
  have rightID : v 155=(j : ℤ) := (fr 155 (by decide)).trans right
  have hw : bits (v 161) ≤ (w.env 0).width := by
    rw [hits]; apply Merge.Rank.address_word
    have count := hits_le n y x
    have small := Nat.lt_two_pow_self (n := n); omega
  have subset : ({156}:Finset ℕ) ∪ probeRegs ∪ Light.writes ⊆ visitWrites s := by
    intro i h; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have prior := before.mono subset
  rw [Light.lightRow_text]
  by_cases match_ : 0 < Masks.hits n y x
  · obtain ⟨advance,f',idx,pos'⟩ := skip_right (w := w) ((reg 244 (by decide)).trans h.spill) ((reg 241 (by decide)).trans h.one)
      ((reg 141 (by decide)).trans h.pos_) low (by omega) (by omega)
    have inner := Steps.ifTrue (r := (161 : Fin 256)) (b := Machine.pending) (by change 0 < v 161; omega) top hw advance
    refine ⟨_,_,first.seq (Steps.ifTrue (r := (156 : Fin 256)) posFlag top width (read.seq (maskRun.seq (inner.seq (Steps.skip w _))))),
      by omega,prior.trans (f'.mono ?_),?_⟩
    · intro i hi; simp [skipWrites,visitWrites,visitRegs] at hi ⊢; tauto
    · rw [ite_eq_left match_]
      exact ⟨idx,pos',(f' 178 (by simp [skipWrites]; omega)).trans ((reg 178 (by decide)).trans h.search)⟩
  · obtain ⟨u,send,f',out⟩ := pending_path (w := w) ((reg 244 (by decide)).trans h.spill) ((reg 242 (by decide)).trans h.two)
      ((heap _ (by omega)).trans h.leftRows) ((heap _ (by omega)).trans h.rightRows) ((heap _ (by omega)).trans h.width)
      ((reg 154 (by decide)).trans h.row) rightID low (by omega) li ri str ls rs
    have inner := Steps.ifFalse (r := (161 : Fin 256)) (a := block skipOps) (by change ¬0 < v 161; omega) top hw send
    refine ⟨_,_,first.seq (Steps.ifTrue (r := (156 : Fin 256)) posFlag top width (read.seq (maskRun.seq (inner.seq (Steps.skip w _))))),
      by omega,(prior.trans (f'.mono ?_)).update (by simp [visitWrites,visitRegs]) 1,?_⟩
    · intro i hi; simp only [pendingWrites,visitWrites,visitRegs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi ⊢; tauto
    · rw [ite_eq_right match_]
      refine ⟨?_,((before.union_trans f').mono Finset.subset_union_left).update (by simp) 1⟩
      obtain ⟨a,b,c,d,e,f⟩ := out
      constructor <;> simp (disch := omega) [Finsupp.update_apply,show ctl=256 by rfl, *] <;> (repeat' split) <;> omega

theorem light_visit {w : Window} {s n L rec mask lbase rbase stride i pos e x y j : ℕ} {m : Memory}
    (h : Sources s n L pos e rec mask lbase rbase stride i x m) (active : pos<e) (low : 257<s)
    (area : s+44 ≤ rec) (ordered : rec+2*pos+1 < mask) (end_ : e ≤ w.hi)
    (word : mask+(L+j) < w.hi) (ls : lbase+i*stride ≤ w.hi) (rs : rbase+j*stride ≤ w.hi) (str : stride≤w.hi)
    (li : i≤w.hi) (ri : j≤w.hi) (cap : 2*2^n ≤ w.hi)
    (xm : x<2^n) (ym : y<2^n) (id : m (rec+2*pos+1)=((L+j : ℕ):ℤ)) (class_ : m (mask+(L+j))=(y : ℤ)) :
    ∃ u k, Steps w Machine.lightRow m u k ∧ k ≤ 10*n+43 ∧ SameOutside (visitWrites s) m u ∧
      if 0 < Masks.hits n y x then u 141=((pos+1 : ℕ):ℤ) ∧ u (s+25)=((pos+1 : ℕ):ℤ) ∧ u 178=1
      else Addresses s (lbase+i*stride) (rbase+j*stride) u := by
  obtain ⟨u,k,run,cost,frame,out⟩ :=
    light_visit_with_found_frame h active low area ordered end_ word ls rs str li ri cap xm ym id class_
  refine ⟨u,k,run,cost,frame,?_⟩
  by_cases hits : 0 < Masks.hits n y x
  · simpa only [ite_eq_left hits] using out
  · rw [ite_eq_right hits] at out ⊢
    exact out.1

end LinftySVP.Layered.Main.Impl.Terminal.Seek
