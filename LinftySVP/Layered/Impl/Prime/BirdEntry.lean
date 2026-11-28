import LinftySVP.Layered.Impl.Prime.BirdInner

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
open Algorithm Structured Model Kit

def nextValue (n : ℕ) (A F : Values) (i j : ℕ) :=
  -(BirdDet.sumFrom n (i+1) (fun l => F l l))*A i j + BirdDet.sumFrom n (i+1) (fun l => F i l*A l j)

def entryRegs : Finset ℕ := innerRegs ∪ {71,74}
private def setup : Ops := [.const 76 0,.const 77 0,.add 72 70 3,.sub 75 6 72]
private def subtract : Ops := [.mul 78 70 6,.add 78 78 71,.add 79 60 78,.load 79 79,.mul 76 76 79,.sub 77 77 76]
private def writeEntry : Ops := [.add 78 62 78,.store 78 77,.add 71 71 3,.sub 74 74 3]
private def finish := subtract ++ writeEntry
def entry : Text := sequence [block setup,inner,block finish]

private theorem addrWord {w : Window} (i : ℕ) (h : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

private theorem offset_cast (a i n j : ℕ) : ((a : ℤ)+((i : ℤ)*n+j)).toNat = a+(i*n+j) := by
  simp only [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]

private theorem initial {w n A F} {l : Layout w n} (i : ℕ) (m : Memory) (data : Data l A F m)
    (valid : i < n) (row : m 70 = i) :
    let u := evalBlock setup m
    Steps w (block setup) m u 4 ∧ SameOutside innerRegs m u ∧
      u 72 = ((i+1 : ℕ) : ℤ) ∧ u 75 = ((n-(i+1) : ℕ) : ℤ) ∧ u 76=0 ∧ u 77=0 := by
  have room : 256 < w.hi := by have := l.lowA; have := l.capA; omega
  have top : n ≤ w.hi := by have := Nat.le_mul_of_pos_right n (by omega : 0<n); have := l.capA; omega
  have wi : addressBits i ≤ _ := addrWord (w := w) i (by omega)
  have wn : addressBits n ≤ _ := addrWord (w := w) n top
  have wi' : bits ((i:ℤ)+1) ≤ _ := addrWord (w := w) (i+1) (by omega)
  have w0 := addrWord (w := w) 0 (by omega); have w1 := addrWord (w := w) 1 (by omega)
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := setup) (by simp [writesIn,setup,innerRegs,Named.Op.lower,bank,
    Op.writeAddress]),?_,?_,?_,?_⟩
  all_goals
    simp [setup,safeBlock,safeOp,evalBlock,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,data.one,data.dim,row] <;> (repeat' apply And.intro) <;> first | assumption | omega

private theorem combined {w n A F U M} {l : Layout w n} (s : Width l A F U M)
    (i j : ℕ) (d b : ℤ) (v : Memory) (st : Data l A F v) (hi : i < n) (hj : j < n)
    (r : v 70 = i) (c : v 71 = j) (diag : v 76 = d) (dot : v 77 = b)
    (dw : d.natAbs ≤ n*M) (bw : b.natAbs ≤ n*(M*U)) :
    let u := evalBlock subtract v
    Steps w (block subtract) v u 6 ∧ safeBlock w subtract v ∧ SameOutside innerRegs v u ∧
      u 78 = ((i*n+j : ℕ) : ℤ) ∧ u 77 = b-d*A i j := by
  have cap := l.capA; have low := l.lowA
  have ix := offset_lt hi hj
  have nRoom : n ≤ w.hi := by have := Nat.le_mul_of_pos_right n (by omega : 0<n); omega
  have room : 256 < w.hi := by omega
  have wc (k : ℕ) (hh : k ≤ w.hi) : addressBits k ≤ (w.env 0).width := addrWord _ hh
  have wn := wc n nRoom; have wi := wc i (by omega); have wj := wc j (by omega); have wa := wc l.a (by omega)
  have win : bits ((i:ℤ)*n) ≤ _ := wc (i*n) (by omega)
  have addr : bits ((i:ℤ)*n+j) ≤ _ := wc (i*n+j) (by omega)
  have ptr : bits ((l.a:ℤ)+((i:ℤ)*n+j)) ≤ _ := wc (l.a+(i*n+j)) (by omega)
  have sm : n*(M*U) ≤ 2*n*(M*U) := Nat.mul_le_mul_right _ (by omega)
  have D : d.natAbs ≤ 2*n*(M*U) := dw.trans ((Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right M s.unitPos)).trans sm)
  have Amax : U ≤ 2*n*(M*U) := (Nat.le_mul_of_pos_left U s.magnitudePos).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*n))
  have wd := s.word d D; have wb := s.word b (bw.trans sm)
  have we := s.word _ ((s.input i hi j hj).trans Amax)
  have wt := s.word (d*A i j) (by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul dw (s.input i hi j hj)).trans (by rwa [Nat.mul_assoc]))
  have ne79 : l.a+(i*n+j) ≠ 79 := by omega
  have ne78 : l.a+(i*n+j) ≠ 78 := by omega
  have get := st.input i hi j hj
  have safe : safeBlock w subtract v := by
    simp (disch := omega) [subtract,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,st.a,st.dim,r,c,diag,dot,offset_cast,get,ne78,ne79]
    simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false,
      offset_cast,get]; (repeat' apply And.intro) <;> first | assumption | omega
  refine ⟨Steps.block _ safe,safe,evalBlock_frame (ops := subtract) (by simp [writesIn,subtract,innerRegs,
    Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩
  all_goals simp (disch := omega) [subtract,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    st.a,st.dim,r,c,diag,dot,offset_cast,get,ne78,ne79]

private theorem written {w n A F U M} {l : Layout w n} (s : Width l A F U M)
    (i j : ℕ) (val : ℤ) (v : Memory) (data : Data l A F v) (hi : i < n) (hj : j < n)
    (col : v 71 = j) (left : v 74 = ((n-j : ℕ) : ℤ)) (index : v 78 = ((i*n+j : ℕ) : ℤ))
    (value : v 77 = val) (wval : bits val ≤ (w.env 0).width) :
    let u := evalBlock writeEntry v
    safeBlock w writeEntry v ∧ SameOutside (entryRegs ∪ {l.g+(i*n+j)}) v u ∧
      u 71 = ((j+1 : ℕ) : ℤ) ∧ u 74 = ((n-(j+1) : ℕ) : ℤ) ∧ u (l.g+(i*n+j)) = val := by
  have cap := l.capG; have low := l.lowG
  have ix := offset_lt hi hj
  have gp : l.g+(i*n+j) < w.hi := by omega
  have nroom : n ≤ w.hi := by have := Nat.le_mul_of_pos_right n (by omega : 0<n); omega
  have cw (i : ℕ) (h : i ≤ w.hi) : addressBits i ≤ (w.env 0).width := addrWord _ h
  have wg := cw l.g (by omega); have wi := cw (i*n+j) (by omega); have wj := cw j (by omega)
  have wpp : bits ((l.g:ℤ)+((i:ℤ)*n+j)) ≤ _ := cw (l.g+(i*n+j)) gp.le
  have wl := cw (n-j) (by omega); have w1 := addrWord (w := w) 1 (by omega)
  have wd : bits ((n:ℤ)-j) ≤ (w.env 0).width := by rw [← Nat.cast_sub hj.le]; exact wl
  have ww : bits ((i:ℤ)*n+j) ≤ _ := wi
  have room : 256 < w.hi := by omega
  refine ⟨?_,evalBlock_frame (ops := writeEntry) ?_,?_,?_,?_⟩
  all_goals
    simp (disch := omega) [writeEntry,safeBlock,safeOp,writesIn,entryRegs,innerRegs,evalBlock,Named.Op.lower,bank,
      Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,data.g,data.one,
      col,left,index,value,offset_cast] <;>
    simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_left,ite_eq_right,ite_true,ite_false] <;>
    (repeat' apply And.intro) <;> first | assumption | rfl | omega | simp

theorem entry_path {w n A F U M} {l : Layout w n} (s : Width l A F U M) (i j : ℕ) (m : Memory)
    (st : Data l A F m) (hi : i < n) (hj : j < n)
    (row : m 70 = i) (col : m 71 = j) (left : m 74 = ((n-j : ℕ) : ℤ)) :
    ∃ u, Steps w entry m u (4+(19*(n-(i+1))+3)+(10)) ∧ SameOutside (entryRegs ∪ {l.g+(i*n+j)}) m u ∧
      u 71 = ((j+1 : ℕ) : ℤ) ∧ u 74 = ((n-(j+1) : ℕ) : ℤ) ∧ u (l.g+(i*n+j)) = nextValue n A F i j := by
  let x := evalBlock setup m
  obtain ⟨head,kx,k,leftk,d,b⟩ := initial i m st hi row
  have sub : innerRegs ⊆ rowRegs ∪ cellRange l.g (n*n) := (by decide : innerRegs ⊆ rowRegs).trans (Finset.subset_union_left ..)
  obtain ⟨v,loop,kv,dv,bv⟩ := inner_path s i j (i+1) 0 0 x (st.keep (kx.mono sub)) hi hj hi
    ((kx _ (by decide)).trans row) ((kx _ (by decide)).trans col) k leftk d b (Nat.zero_le _) (Nat.zero_le _)
  have fr := kx.trans kv
  let diag := BirdDet.sumFrom n (i+1) (fun l => F l l)
  let dot := BirdDet.sumFrom n (i+1) (fun l => F i l*A l j)
  have wD := (bounded_sum n (i+1) M (fun l => F l l) (fun k hk => s.previous k hk k hk)).trans
    (Nat.mul_le_mul_right M (Nat.sub_le ..))
  have wB := (bounded_sum n (i+1) (M*U) (fun l => F i l*A l j) (fun k hk => by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (s.previous i hi k hk) (s.input k hk j hj))).trans
    (Nat.mul_le_mul_right (M*U) (Nat.sub_le ..))
  obtain ⟨_,sa,ka,index,answer⟩ := combined s i j diag dot v (st.keep (fr.mono sub)) hi hj
    ((fr _ (by decide)).trans row) ((fr _ (by decide)).trans col) (by simpa using dv) (by simpa using bv) wD wB
  let z := evalBlock subtract v
  have fz := fr.trans ka
  have vw : bits (dot-diag*A i j) ≤ (w.env 0).width := s.word _ (by
    rw [sub_eq_add_neg]; apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_neg,Int.natAbs_mul]
    calc dot.natAbs+diag.natAbs*(A i j).natAbs ≤ n*(M*U)+(n*M)*U := Nat.add_le_add wB (Nat.mul_le_mul wD (s.input i hi j hj))
         _ = _ := by ring)
  obtain ⟨sb,kb,c,lft,stored⟩ := written s i j (dot-diag*A i j) z (st.keep (fz.mono sub)) hi hj
    ((fz _ (by decide)).trans col) ((fz _ (by decide)).trans left) index answer vw
  have finishRun := Steps.block (w := w) (m := v) finish (safe_append _ _ sa sb)
  let u := evalBlock finish v
  have eqn : u = evalBlock writeEntry z := by simp only [u,finish,eval_append,z]
  have owned : innerRegs ⊆ entryRegs ∪ {l.g+(i*n+j)} := (by decide : innerRegs ⊆ entryRegs).trans (Finset.subset_union_left ..)
  refine ⟨u,?_,(fz.mono owned).trans (eqn ▸ kb),eqn ▸ c,eqn ▸ lft,?_⟩
  · change Steps w ((block setup).seq (inner.seq ((block finish).seq .skip))) m u _
    simpa only [show setup.length = 4 from rfl, show finish.length = 10 from rfl, Nat.add_zero,Nat.add_assoc] using
      head.seq (loop.seq (finishRun.seq (Steps.skip w u)))
  · rw [eqn,stored]; dsimp [nextValue,dot,diag]; ring

end LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
