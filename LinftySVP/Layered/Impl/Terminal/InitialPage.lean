import LinftySVP.Layered.Impl.Terminal.InitialFee
import LinftySVP.Layered.Impl.Merge.Addresses

/-! Construct the two exact summands of the first terminal spill page. The
power schedule is independent of the input, while the base words are loaded
from the dimension and bit length computed on this input. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Kit Model

open private Merge.Addresses.scale_run from LinftySVP.Layered.Impl.Merge.Addresses

def majSeed : Ops := [.add 82 40 Machine.two]
def majScale : Ops := [.const 83 (8*32^14),.mul 82 82 83]
def factors : Ops := [.const 83 4,.mul 83 83 40,.const 84 16,.add 83 83 84,
  .mul 82 82 83,.add 83 40 80,.add 83 83 Machine.two]
def pageParts : List Text := [block majSeed,Merge.Machine.literalPower 82 82 94,block majScale,
  Merge.Machine.literalPower 82 82 5,block factors,Merge.Machine.literalPower 83 83 2048]
def pageWrites : Finset ℕ := {82,83,84,213}
def pageLeft (n : ℕ) := (4*n+16)*(hMajor n)^5
def pageRight (n S : ℕ) := (n+S+2)^2048

local macro "page_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Merge.Words.valid,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,
    Merge.Words.replay,Finsupp.update_apply, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | skip))

private theorem seed {w : Window} {m : Memory} {n : ℕ} (dim : m 40=n) (two : m 242=2)
    (fit : n+2 ≤ w.hi) (reg : 256 < w.hi) :
    let u := evalBlock majSeed m
    Steps w (block majSeed) m u 1 ∧ SameOutside ({82}:Finset ℕ) m u ∧ u 82 = ((n+2 : ℕ) : ℤ) := by
  let tr : List Merge.Words.Instruction := [.add 82 40 242 n 2]
  have ok : Merge.Words.valid w {82} tr m := by unfold tr; page_trace
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi from reg) ok
  change safeBlock w majSeed m at safe
  change writesIn {82} majSeed m at write
  change evalBlock majSeed m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn]; unfold tr; page_trace

private theorem scale {w : Window} {m : Memory} {n : ℕ} (p : m 82=((n+2)^94 : ℕ))
    (fit : hMajor n ≤ w.hi) (reg : 256 < w.hi) :
    let u := evalBlock majScale m
    Steps w (block majScale) m u 2 ∧ SameOutside ({82,83}:Finset ℕ) m u ∧ u 82 = (hMajor n : ℤ) := by
  have eqn : (n+2)^94*(8*32^14) = hMajor n := Nat.mul_comm ..
  obtain ⟨safe,frame,word⟩ := Merge.Addresses.scale_run (w := w) ((n+2)^94) (8*32^14)
    (by positivity) (by decide) p reg (eqn.symm ▸ fit)
  exact ⟨safe,frame,eqn ▸ word⟩

private theorem product {w : Window} {m : Memory} {n S H : ℕ} (h : m 82=H) (dim : m 40=n)
    (size : m 80=S) (two : m 242=2) (hp : 0 < H)
    (cap : (4*n+16)*H ≤ w.hi) (sfit : n+S+2 ≤ w.hi) (reg : 256 < w.hi) :
    let u := evalBlock factors m
    Steps w (block factors) m u 7 ∧ SameOutside ({82,83,84}:Finset ℕ) m u ∧
      u 82 = (((4*n+16)*H : ℕ) : ℤ) ∧ u 83 = ((n+S+2 : ℕ) : ℤ) := by
  have hr : H ≤ w.hi := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*n+16)).trans cap
  have mul : 4*n+16 ≤ w.hi := (Nat.le_mul_of_pos_right _ hp).trans cap
  let tr : List Merge.Words.Instruction := [.lit 83 4,.mul 83 83 40 4 n,.lit 84 16,.add 83 83 84 (4*n) 16,
    .mul 82 82 83 H (4*n+16),.add 83 40 80 n S,.add 83 83 242 (n+S) 2]
  have ok : Merge.Words.valid w {82,83,84} tr m := by unfold tr; page_trace
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi from reg) ok
  change safeBlock w factors m at safe
  change writesIn {82,83,84} factors m at write
  change evalBlock factors m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn,Nat.mul_comm (4*n+16) H]; unfold tr; page_trace

theorem page_path {w : Window} {m : Memory} {n S : ℕ} (dim : m 40=n) (size : m 80=S)
    (two : m 242=2) (zero : m 12=0) (fit : page n S ≤ w.hi) (reg : 256 < w.hi) :
    ∃ u k, Steps w (Machine.seqs pageParts) m u k ∧ k ≤ 52 ∧ SameOutside pageWrites m u ∧
      u 82 = (pageLeft n : ℤ) ∧ u 83 = (pageRight n S : ℤ) := by
  have bound : pageLeft n+pageRight n S ≤ w.hi :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^n)).trans fit
  have major : (hMajor n)^5 ≤ w.hi :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*n+16)).trans (by change pageLeft n ≤ _; omega)
  have hfit : hMajor n ≤ w.hi := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans major
  have low : (n+2)^94 ≤ w.hi := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8*32^14)).trans hfit
  have sfit : (n+S+2)^2048 ≤ w.hi := by change pageRight n S ≤ _; omega
  have widths {v e : ℕ} (p : 0 < v) (lim : v^e ≤ w.hi) (i : ℕ) (le : i ≤ e) :=
    Merge.Rank.address_word w ((Nat.pow_le_pow_right p le).trans lim)
  obtain ⟨a,f,arg⟩ := seed dim two ((Nat.le_self_pow (by decide : 94 ≠ 0) _).trans low) reg
  obtain ⟨u,i,b,ib,g,x⟩ := Merge.Powers.literal (w := w) 82 82 94 (n+2) (by decide) (by decide)
    arg ((f 12 (by decide)).trans zero) reg (widths (by omega) low)
  obtain ⟨c,h,y⟩ := scale x hfit reg
  have pre := (f.union_trans g).union_trans h
  have hp : 0 < hMajor n := by unfold hMajor; positivity
  obtain ⟨t,j,e,jb,q,z⟩ := Merge.Powers.literal (w := w) 82 82 5 (hMajor n) (by decide) (by decide)
    y ((pre 12 (by decide)).trans zero) reg (widths hp major)
  have upto := pre.union_trans q
  obtain ⟨ff,wrote,first,v⟩ := product z ((upto 40 (by decide)).trans dim) ((upto 80 (by decide)).trans size)
    ((upto 242 (by decide)).trans two) (pow_pos hp 5) (by change pageLeft n ≤ _; omega)
    ((Nat.le_self_pow (by decide : 2048 ≠ 0) _).trans sfit) reg
  have early := upto.union_trans wrote
  obtain ⟨t',k,last,kb,lastF,result⟩ := Merge.Powers.literal (w := w) 83 83 2048 (n+S+2) (by decide) (by decide)
    v ((early 12 (by decide)).trans zero) reg (widths (by omega) sfit)
  exact ⟨_,_,a.seq (b.seq (c.seq (e.seq (ff.seq (last.seq (Steps.skip w _)))))),by omega,
    (early.union_trans lastF).mono (by decide),(lastF 82 (by decide)).trans first,result⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
