import LinftySVP.Layered.Impl.Merge.Machine
import LinftySVP.Layered.Impl.Merge.Table

/-! Certificate for the per-coordinate ternary descent on actual RAM. The
second count is read only upon passing the first group. Unequal branch lengths
include every control transfer when placed in a surrounding program. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge
open Algorithm Structured Kit

namespace Rank
def scratch : Finset ℕ := {112,113,116,117,118,ctl}

theorem address_word (w : Window) {i : ℕ} (hi : i ≤ w.hi) :
    bits (i : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le hi).trans (by simp [Window.env]; omega)

private theorem difference_word (w : Window) {a b : ℕ} (ha : a ≤ w.hi) (hb : b ≤ w.hi) :
    bits ((a : ℤ)-b) ≤ (w.env 0).width := by
  rcases le_total b a with h | h
  · rw [← Nat.cast_sub h]
    exact address_word w ((Nat.sub_le ..).trans ha)
  · rw [← neg_sub (b : ℤ) a,← Nat.cast_sub h]
    change (-(↑(b-a) : ℤ)).natAbs.size ≤ _
    simpa [addressBits,FasterSVP.RAM.bitsN] using address_word w ((Nat.sub_le b a).trans hb)

/-- The layer begins at base, the current prefix at offset, and the
remaining bound contributes suffix. Branch one starts one stride later. -/
structure Input (w : Window) (m : Memory) (base stride offset rank suffix c₀ c₁ : ℕ) : Prop where
  baseReg : m 110 = base
  strideReg : m 111 = stride
  offsetReg : m 112 = offset
  rankReg : m 113 = rank
  suffixReg : m 114 = suffix
  first : m (base+offset+suffix) = c₀
  second : m (base+offset+suffix+stride) = c₁
  secondAddr : base+offset+suffix+stride < w.hi
  lastOffset : offset+2*stride ≤ w.hi
  rankBound : rank ≤ w.hi
  firstBound : c₀ ≤ w.hi
  secondBound : c₁ ≤ w.hi
  registers : ctl < w.hi

private theorem toNat_add (a b : ℕ) : ((a : ℤ)+b).toNat = a+b := by omega

private theorem cast_add_word (w : Window) {a b : ℕ} (h : a+b ≤ w.hi) :
    bits ((a : ℤ)+b) ≤ (w.env 0).width := by
  rw [← Nat.cast_add]; exact address_word w h

private theorem transfer_frame {m : Memory} : SameOutside scratch m (m.update ctl 1) := by
  intro a ha
  have h : a ≠ ctl := by intro h; subst a; simp [scratch] at ha
  simp [Finsupp.update_apply,h]

local macro "rank_block" : tactic => `(tactic|
  simp (disch := omega) [Machine.firstCount,Machine.secondCount,Machine.thirdChild,evalBlock,
    safeBlock,safeOp,writesIn,Named.Op.lower,bank,Op.instruction,Op.writeAddress,Op.eval,
    memoryAddresses,operands,Finsupp.update_apply,scratch,Nat.cast_add,Nat.add_assoc,Int.add_assoc,
    *,toNat_add] <;>
  (repeat' apply And.intro) <;> first | assumption | trivial | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip)

private theorem first {w m base stride offset rank suffix c₀ c₁}
    (h : Input w m base stride offset rank suffix c₀ c₁) (above : 256 < base) :
    let u := evalBlock Machine.firstCount m
    Steps w (block Machine.firstCount) m u 4 ∧ SameOutside scratch m u ∧
      u 111 = stride ∧ u 112 = offset ∧ u 113 = rank ∧
      u 116 = (base+offset+suffix : ℕ) ∧ u 117 = c₀ ∧ u 118 = (c₀ : ℤ)-rank ∧
      u (base+offset+suffix+stride) = c₁ := by
  obtain ⟨hb,hs,ho,hk,hu,h0,h1,room,last,kr,c0r,c1r,reg⟩ := h
  let a := base+offset+suffix
  have low : 118 < w.hi := by change 256 < _ at reg; omega
  have high : 256 < a := by dsimp [a]; omega
  have b0 := address_word w (show base ≤ w.hi by omega)
  have s0 := address_word w (show suffix ≤ w.hi by omega)
  have o0 := address_word w (show offset ≤ w.hi by omega)
  have ab := cast_add_word w (show base+offset ≤ w.hi by omega)
  have ac := address_word w (show a ≤ w.hi by dsimp [a]; omega)
  have kw := address_word w kr
  have cw := address_word w c0r
  have aEq : (base : ℤ)+(offset+suffix) = (a : ℤ) := by dsimp [a]; omega
  have h0' : m a = c₀ := h0
  have h1' : m (base+(offset+(suffix+stride))) = c₁ := by simpa [Nat.add_assoc] using h1
  have writes : writesIn scratch Machine.firstCount m := by rank_block
  refine ⟨Steps.block _ (by rank_block),evalBlock_frame writes,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rank_block

private theorem second {w : Window} {u : Memory} {stride offset rank a c₀ c₁ : ℕ}
    (hs : u 111 = stride) (ho : u 112 = offset) (hk : u 113 = rank)
    (ha : u 116 = a) (hc : u 117 = c₀) (word : u (a+stride) = c₁)
    (room : a+stride < w.hi) (last : offset+2*stride ≤ w.hi)
    (rb : rank ≤ w.hi) (cb : c₀ ≤ w.hi) (cb' : c₁ ≤ w.hi)
    (reg : ctl < w.hi) (above : 256 < a) (passed : c₀ ≤ rank) :
    let v := evalBlock Machine.secondCount u
    Steps w (block Machine.secondCount) u v 5 ∧ SameOutside scratch u v ∧
      v 111 = stride ∧ v 112 = (offset+stride : ℕ) ∧ v 113 = (rank-c₀ : ℕ) ∧
      v 117 = c₁ ∧ v 118 = (c₁ : ℤ)-(rank-c₀ : ℕ) := by
  have low : 118 < w.hi := by change 256 < _ at reg; omega
  have wa := address_word w (show a ≤ w.hi by omega)
  have ws := address_word w (show stride ≤ w.hi by omega)
  have wo := address_word w (show offset ≤ w.hi by omega)
  have wnext := cast_add_word w (show a+stride ≤ w.hi by omega)
  have wr := address_word w rb
  have wc := address_word w cb
  have wc' := address_word w cb'
  have diff := difference_word w rb cb
  have writes : writesIn scratch Machine.secondCount u := by rank_block
  refine ⟨Steps.block _ (by rank_block),evalBlock_frame writes,?_,?_,?_,?_,?_⟩
  all_goals rank_block

private theorem third {w : Window} {v : Memory} {stride offset rest c₁ : ℕ}
    (hs : v 111 = stride) (ho : v 112 = offset) (hk : v 113 = rest) (hc : v 117 = c₁)
    (last : offset+stride ≤ w.hi) (rb : rest ≤ w.hi) (cb : c₁ ≤ w.hi)
    (reg : ctl < w.hi) (passed : c₁ ≤ rest) :
    let z := evalBlock Machine.thirdChild v
    Steps w (block Machine.thirdChild) v z 2 ∧ SameOutside scratch v z ∧
      z 112 = (offset+stride : ℕ) ∧ z 113 = (rest-c₁ : ℕ) := by
  have low : 118 < w.hi := by change 256 < _ at reg; omega
  have ws := address_word w (show stride ≤ w.hi by omega)
  have wo := address_word w (show offset ≤ w.hi by omega)
  have wr := address_word w rb
  have wc := address_word w cb
  have writes : writesIn scratch Machine.thirdChild v := by rank_block
  refine ⟨Steps.block _ (by rank_block),evalBlock_frame writes,?_,?_⟩
  all_goals rank_block

/-- Every placed execution takes at most seventeen instructions, including
both false-branch transfers, and leaves all table cells and the frame intact
when the table resides above the bank. -/
theorem chooseChild_steps {w m base stride offset rank suffix c₀ c₁}
    (h : Input w m base stride offset rank suffix c₀ c₁) (above : 256 < base) :
    ∃ z k, Steps w Machine.chooseChild m z k ∧ k ≤ 17 ∧ SameOutside scratch m z ∧
      z 112 = (offset+(Table.child rank c₀ c₁).1.val*stride : ℕ) ∧
      z 113 = ((Table.child rank c₀ c₁).2 : ℕ) := by
  let u := evalBlock Machine.firstCount m
  obtain ⟨f,ff,us,uo,uk,ua,uc,uf,cell⟩ := first h above
  have fw : bits (u 118) ≤ (w.env 0).width := uf ▸ difference_word w h.firstBound h.rankBound
  by_cases inFirst : rank < c₀
  · have yes := Steps.ifTrue (b := .seq (block Machine.secondCount) (.ifPos 118 .skip (block Machine.thirdChild))) (r := (118 : Fin 256))
      (m := u) (by change 0 < u 118; rw [uf]; omega) h.registers fw (Steps.skip w u)
    refine ⟨u,5,f.seq (b := _) yes,by decide,ff,?_,?_⟩
    · simpa [Table.child,inFirst] using uo
    · simpa [Table.child,inFirst] using uk
  have off : ¬0 < u 118 := by rw [uf]; omega
  let v := evalBlock Machine.secondCount u
  obtain ⟨g,gf,vs,vo,vk,vc,vf⟩ := second us uo uk ua uc cell h.secondAddr h.lastOffset
    h.rankBound h.firstBound h.secondBound h.registers (by omega) (by omega)
  have sw : bits (v 118) ≤ (w.env 0).width :=
    vf ▸ difference_word w h.secondBound ((Nat.sub_le ..).trans h.rankBound)
  by_cases inSecond : rank < c₀+c₁
  · have yes := Steps.ifTrue (b := block Machine.thirdChild) (r := (118 : Fin 256))
      (m := v) (by change 0 < v 118; rw [vf]; omega) h.registers sw (Steps.skip w v)
    have path := f.seq (Steps.ifFalse (a := .skip) (r := (118 : Fin 256)) off h.registers fw (g.seq yes))
    refine ⟨_,_,path,by decide,ff.trans (gf.trans transfer_frame),?_,?_⟩
    · simpa [Table.child,inFirst,inSecond,Finsupp.update_apply,show ctl = 256 by rfl] using vo
    · simpa [Table.child,inFirst,inSecond,Finsupp.update_apply,show ctl = 256 by rfl] using vk
  have off' : ¬0 < v 118 := by rw [vf]; omega
  obtain ⟨j,jf,zo,zk⟩ := third vs vo vk vc (by have := h.lastOffset; omega)
    ((Nat.sub_le ..).trans h.rankBound) h.secondBound h.registers (by omega)
  have no := Steps.ifFalse (a := .skip) (r := (118 : Fin 256)) off' h.registers sw j
  have path := f.seq (Steps.ifFalse (a := .skip) (r := (118 : Fin 256)) off h.registers fw (g.seq no))
  refine ⟨_,_,path,by decide,ff.trans (gf.trans (jf.trans (transfer_frame.trans transfer_frame))),?_,?_⟩
  · simpa [Table.child,inFirst,inSecond,Finsupp.update_apply,show ctl = 256 by rfl,two_mul,Nat.add_assoc] using zo
  · simpa [Table.child,inFirst,inSecond,Finsupp.update_apply,show ctl = 256 by rfl,Nat.sub_sub] using zk

end Rank
end LinftySVP.Layered.Main.Impl.Merge
