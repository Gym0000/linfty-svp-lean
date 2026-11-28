import LinftySVP.Layered.Enumeration.Impl.Radix.Key
import LinftySVP.Layered.Enumeration.Impl.Radix.Sort

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input)
open Main.Impl.Kit
open Main.Impl.Prime.Prepare (power power_path powerCells)
open Main.Impl.Terminal.Directory.Sort (Pairs)

set_option linter.unusedSimpArgs false

structure IndexLayout (p : Prices) (a : Input) (m : Memory) : Prop where
  frame : m 244 = p.indexA a
  bufA : m 25 = bufferA p a
  bufB : m 26 = bufferB p a
  width : m 27 = p.keyWidth a

theorem IndexLayout.keep {p : Prices} {a : Input} {m u : Memory}
    (b : IndexLayout p a m) (f : ∀ i ∈ ({244,25,26,27} : Finset ℕ), u i = m i) :
    IndexLayout p a u :=
  ⟨(f 244 (by decide)).trans b.frame,(f 25 (by decide)).trans b.bufA,
    (f 26 (by decide)).trans b.bufB,(f 27 (by decide)).trans b.width⟩

theorem layout_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory} (b : JournalBank p a j m) :
    let u := evalBlock indexLayoutOps m
    Steps (p.window a) (block indexLayoutOps) m u 10 ∧
    SameOutside ({25,26,27,40,41,244} : Finset ℕ) m u ∧
    IndexLayout p a u ∧ u 40 = 2 ∧ u 41 = p.coordinate.atInput a := by
  have hi := window_low p a; have log := log_index p a
  obtain ⟨sa,sb,ab,bv⟩ := buffers_bounds p a; have range := p.handle_addresses_lt a
  have ws := slots_width p a (le_refl (p.slots a))
  have w2s' := Write.addrWidth (p.window a) (show 2*p.slots a ≤ (p.window a).hi by omega)
  have h3n : 3*a.n ≤ p.slots a*(3*a.n) := Nat.le_mul_of_pos_left _ (by unfold Prices.slots; omega)
  have hprod : p.slots a*(3*a.n) ≤ p.indexA a := Nat.le_add_left ..
  have wprod' := Write.addrWidth (p.window a) (hprod.trans range.2.1.le)
  have w3n' := Write.addrWidth (p.window a) ((h3n.trans hprod).trans range.2.1.le)
  have wbase := Write.addrWidth (p.window a) (log.trans range.2.1.le)
  have wa := Write.addrWidth (p.window a) range.2.1.le
  have wbufA := Write.addrWidth (p.window a) (show bufferA p a ≤ (p.window a).hi by omega)
  have wmid := Write.addrWidth (p.window a) (show bufferA p a + 2*p.slots a ≤ (p.window a).hi by omega)
  have wH : bits (p.coordinate.atInput a : ℤ) ≤ ((p.window a).env 0).width := p.handle_bits_zero a (by simp [Prices.handle])
  have wn : bits (a.n : ℤ) ≤ ((p.window a).env 0).width := p.handle_bits_zero a (by simp [Prices.handle])
  have ww : bits ((p.coordinate.atInput a+2 : ℕ) : ℤ) ≤ ((p.window a).env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((keyWidth_ge_H p a).trans ((Nat.le_add_right _ 3).trans (key_width p a)))
  have w2 := literal_width p a (i := 2) (by decide)
  have w0 := literal_width p a (i := 0) (by decide)
  have w64 := literal_width p a (i := 64) (by decide)
  have t := b.descriptor.two; have z := b.descriptor.zero; have pad := b.descriptor.pad
  have n := b.descriptor.dimension; have h := b.descriptor.height; have s := b.descriptor.slots
  have r := b.rows; have st := b.stride
  have eq1 : (p.slots a : ℤ)*((3*a.n : ℕ) : ℤ) = ((p.slots a*(3*a.n) : ℕ) : ℤ) := (Int.natCast_mul ..).symm
  have eq2 : (rowsBase p a : ℤ)+((p.slots a*(3*a.n) : ℕ) : ℤ) = (p.indexA a : ℤ) := by rw [← Int.natCast_add]; rfl
  have eq3 : (p.indexA a : ℤ)+64 = (bufferA p a : ℤ) := by exact_mod_cast (rfl : p.indexA a+64 = bufferA p a)
  have eq4 : 2*(p.slots a : ℤ) = ((2*p.slots a : ℕ) : ℤ) := by exact_mod_cast (rfl : 2*p.slots a = 2*p.slots a)
  have eq5 : (bufferA p a : ℤ)+((2*p.slots a : ℕ) : ℤ) = ((bufferA p a + 2*p.slots a : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have eq6 : ((bufferA p a+2*p.slots a : ℕ) : ℤ)+64 = (bufferB p a : ℤ) := by exact_mod_cast (rfl : bufferA p a+2*p.slots a+64 = bufferB p a)
  have eq7 : (p.coordinate.atInput a : ℤ)+2 = ((p.coordinate.atInput a+2 : ℕ) : ℤ) := (Int.natCast_add _ 2).symm
  have eq8 : (a.n : ℤ)*((p.coordinate.atInput a+2 : ℕ) : ℤ) = (p.keyWidth a : ℤ) := by rw [← Int.natCast_mul]; rfl
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := indexLayoutOps) (by unfold indexLayoutOps; ram_eval),⟨?_,?_,?_,?_⟩,?_,?_⟩
  · ram_step [indexLayoutOps,t,z,pad,n,h,s,r,st,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8,
      ws,w2s',wprod',w3n',wbase,wa,wbufA,wmid,wH,wn,ww,w2,w0,w64]
  all_goals ram_step [indexLayoutOps,t,z,pad,n,h,s,r,st,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8]

structure KeySetup (p : Prices) (a : Input) (m : Memory) : Prop where
  shift : m 28 = ((2^p.coordinate.atInput a : ℕ) : ℤ)
  radix : m 29 = ((2^(p.coordinate.atInput a+2) : ℕ) : ℤ)
  high : m 42 = ((2^p.keyWidth a : ℕ) : ℤ)

private theorem base_path {p : Prices} {a : Input} {m : Memory}
    (h : m 42 = ((2^p.coordinate.atInput a : ℕ) : ℤ)) (k : m 27 = p.keyWidth a)
    (two : m 4 = 2) (zero : m 5 = 0) (four : m 8 = 4) :
    let u := evalBlock keyBaseOps m
    Steps (p.window a) (block keyBaseOps) m u 4 ∧
      SameOutside ({28,29,40,41} : Finset ℕ) m u ∧
      u 28 = ((2^p.coordinate.atInput a : ℕ) : ℤ) ∧
      u 29 = ((2^(p.coordinate.atInput a+2) : ℕ) : ℤ) ∧ u 40 = 2 ∧ u 41 = p.keyWidth a := by
  have hi := window_low p a
  have wk : bits (p.keyWidth a : ℤ) ≤ ((p.window a).env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Nat.le_add_right _ 3).trans (key_width p a))
  have wp := pow_width p a ((Nat.le_add_right _ 2).trans (keyWidth_ge_H p a))
  have w0 := literal_width p a (i := 0) (by decide)
  have w2 := literal_width p a (i := 2) (by decide); have w4 := literal_width p a (i := 4) (by decide)
  have succPow : ((2^p.coordinate.atInput a : ℕ) : ℤ)*4 = ((2^(p.coordinate.atInput a+2) : ℕ) : ℤ) := by
    rw [pow_add]; push_cast; rfl
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := keyBaseOps) ?_,?_,?_,?_,?_⟩
  all_goals unfold keyBaseOps; ram_eval

theorem power_path_pair {p : Prices} {a : Input} {m : Memory}
    (b : IndexLayout p a m) (two : m 4=2) (zero : m 5=0) (four : m 8=4)
    (base : m 40=2) (exp : m 41=p.coordinate.atInput a) :
    ∃ x y u k j, Steps (p.window a) power m x k ∧ Steps (p.window a) (block keyBaseOps) x y 4 ∧
      Steps (p.window a) power y u j ∧ k+(4+j) ≤ 18*p.keyWidth a+12 ∧
      SameOutside ({28,29,40,41,42,43,256} : Finset ℕ) m u ∧ KeySetup p a u := by
  let H := p.coordinate.atInput a; let K := p.keyWidth a
  have hk : H ≤ K := (Nat.le_add_right _ 2).trans (keyWidth_ge_H p a)
  have room : 256 < (p.window a).hi := (by decide : 256 ≤ 264).trans_lt (window_low p a)
  have wh : bits (H : ℤ) ≤ ((p.window a).env 0).width := p.handle_bits_zero a (by simp [H,Prices.handle])
  have wk : bits (K : ℤ) ≤ ((p.window a).env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Nat.le_add_right _ 3).trans (key_width p a))
  obtain ⟨x,k,first,kb,kf,hx⟩ := power_path 2 H m room (by decide) (pow_width p a hk) wh two base exp
  obtain ⟨mid,mf,shift,radix,b2,e2⟩ := base_path hx ((kf 27 (by decide)).trans b.width)
    ((kf 4 (by decide)).trans two) ((kf 5 (by decide)).trans zero) ((kf 8 (by decide)).trans four)
  let y := evalBlock keyBaseOps x
  obtain ⟨u,j,last,jb,jf,high⟩ := power_path 2 K y room (by decide) (pow_width p a le_rfl) wk
    ((mf 4 (by decide)).trans ((kf 4 (by decide)).trans two)) b2 e2
  have hb := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := H))).trans hk
  have lb := Nat.size_le.mpr (Nat.lt_two_pow_self (n := K))
  exact ⟨x,y,u,k,j,first,mid,last,by change k+(4+j) ≤ 18*K+12; omega,
    (kf.mono (by decide)).trans ((mf.mono (by decide)).trans (jf.mono (by decide))),
    ⟨(jf 28 (by decide)).trans shift,(jf 29 (by decide)).trans radix,high⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
