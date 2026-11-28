import LinftySVP.Layered.Impl.Merge.Powers
import LinftySVP.Layered.Impl.Merge.WireFacts

/-! Materialize the frozen childWindow pointer and the four nonempty merge
arrays from dimension, original input size, list count and the current break.
Every intermediate in this computation is bounded by the actual window. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Addresses
open Algorithm Structured Kit Model
open Machine (Reg)

def writes : Finset ℕ := {59,60,61,62,64,82,83,84,85,213}

structure Output (m : Memory) (n b M pg : ℕ) : Prop where
  layer : m 59 = (b+31 : ℕ)
  starts : m 60 = (b+31+(n+1)*3^n : ℕ)
  ids : m 61 = (b+31+(n+1)*3^n+3^n : ℕ)
  out : m 62 = (b+31+(n+1)*3^n+3^n+M : ℕ)
  child : m 64 = (b+pg : ℕ)

private theorem powAt {w : Window} {v e : ℕ} (pos : 0 < v) (fit : v^e ≤ w.hi) :
    ∀ i ≤ e, (v^i).size ≤ (w.env 0).width :=
  fun i hi => Rank.address_word w ((Nat.pow_le_pow_right pos hi).trans fit)

local macro "addr_trace" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [Words.valid,Words.replay,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
     Words.Instruction.value,Finsupp.update_apply,writes, *] <;> (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip)

private abbrev seed : Ops := [.add 82 40 14]
private abbrev major : Ops := [.const 83 (8*32^14),.mul 82 82 83]
private abbrev factors : Ops := [.const 83 4,.mul 83 83 40,.const 84 16,.add 83 83 84,
  .mul 82 82 83,.add 83 40 80,.add 83 83 14]
private abbrev last : Ops := [.add 82 82 83,.mul 82 82 42,.load 84 1,.add 64 84 82,.const 85 31,
  .add 59 84 85,.add 85 40 13,.mul 85 85 42,.add 60 59 85,.add 61 60 42,.add 62 61 58]

private theorem seed_run {w : Window} {m : Memory} (n : ℕ) (dim : m 40 = n) (two : m 14 = 2)
    (room : 256 < w.hi) (lim : n+2 ≤ w.hi) :
    let z := evalBlock seed m
    Steps w (block seed) m z 1 ∧ SameOutside ({82}:Finset ℕ) m z ∧ z 82 = (n+2 : ℕ) := by
  let tr : List Words.Instruction := [.add 82 40 14 n 2]
  have ok : Words.valid w {82} tr m := by dsimp [tr]; addr_trace
  obtain ⟨safe,fr,e⟩ := Words.trace room ok
  change evalBlock seed m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by rw [e]; dsimp [tr]; addr_trace⟩

private theorem scale_run {w : Window} {m : Memory} (t K : ℕ) (positive : 0 < t) (constPos : 0 < K)
    (read : m 82 = t) (room : 256 < w.hi) (fit : t*K ≤ w.hi) :
    let ops : Ops := [.const 83 K,.mul 82 82 83]
    let z := evalBlock ops m
    Steps w (block ops) m z 2 ∧ SameOutside ({82,83}:Finset ℕ) m z ∧ z 82 = (t*K : ℕ) := by
  have e1 : t ≤ w.hi := (Nat.le_mul_of_pos_right _ constPos).trans fit
  have e2 : K ≤ w.hi := (Nat.le_mul_of_pos_left _ positive).trans fit
  let tr : List Words.Instruction := [.lit 83 K,.mul 82 82 83 t K]
  have ok : Words.valid w {82,83} tr m := by dsimp [tr]; addr_trace
  obtain ⟨safe,fr,e⟩ := Words.trace room ok
  change evalBlock [.const 83 K,.mul 82 82 83] m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by rw [e]; dsimp [tr]; addr_trace⟩

private theorem factor_run {w : Window} {m : Memory} (n S H : ℕ) (positive : 0 < H) (read : m 82 = (H : ℤ))
    (dim : m 40 = n) (size : m 80 = S) (two : m 14 = 2) (room : 256 < w.hi)
    (fit : (4*n+16)*H ≤ w.hi) (small : n+S+2 ≤ w.hi) :
    let z := evalBlock factors m
    Steps w (block factors) m z 7 ∧ SameOutside ({82,83,84}:Finset ℕ) m z ∧
      z 82 = ((4*n+16)*H : ℕ) ∧ z 83 = (n+S+2 : ℕ) := by
  have h₁ := (Nat.le_mul_of_pos_right (4*n+16) positive).trans fit
  have h₂ := (Nat.le_mul_of_pos_left H (by omega : 0 < 4*n+16)).trans fit
  have wr : m 82 = (H:ℤ) := read
  let tr : List Words.Instruction := [.lit 83 4,.mul 83 83 40 4 n,.lit 84 16,.add 83 83 84 (4*n) 16,
    .mul 82 82 83 H (4*n+16),.add 83 40 80 n S,.add 83 83 14 (n+S) 2]
  have ok : Words.valid w {82,83,84} tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,wr,dim,size,two] <;> omega
  obtain ⟨safe,fr,e⟩ := Words.trace room ok
  change evalBlock factors m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  change _ = (↑((4*n+16)*H) : ℤ) ∧ _
  rw [e,Nat.mul_comm (4*n+16) H]; simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.value,Words.Instruction.dest,Finsupp.update_apply]

private theorem last_run {w : Window} {m : Memory} (n b M f t : ℕ)
    (dim : m 40 = n) (br : m 1 = 257) (old : m 257 = b) (one : m 13 = 1)
    (cap : m 42 = (3^n : ℕ)) (nr : m 58 = M) (left : m 82 = f) (right : m 83 = t)
    (parentRoom : 257 < b) (pageRoom : b+(f+t)*3^n ≤ w.hi)
    (arrayRoom : b+31+(n+1)*3^n+3^n+M ≤ w.hi) :
    let z := evalBlock last m
    Steps w (block last) m z 11 ∧ SameOutside writes m z ∧ Output z n b M ((f+t)*3^n) := by
  let C := 3^n
  let g := (f+t)*C
  have positive : 0 < C := by dsimp [C]; positivity
  have pg : (f+t)*C ≤ w.hi := by change b+(f+t)*C ≤ _ at pageRoom; omega
  have sf := (Nat.le_mul_of_pos_right (f+t) positive).trans (show g ≤ w.hi by change b+g ≤ _ at pageRoom; omega)
  have cc := Nat.le_mul_of_pos_left C (by omega : 0 < n+1)
  change b+31+(n+1)*C+C+M ≤ w.hi at arrayRoom
  have nfit := Nat.le_mul_of_pos_right (n+1) positive
  let l := b+31
  let s := l+(n+1)*C
  let tr : List Words.Instruction := [.add 82 82 83 f t,.mul 82 82 42 (f+t) C,.load 84 1 257 b,.add 64 84 82 b g,
    .lit 85 31,.add 59 84 85 b 31,.add 85 40 13 n 1,.mul 85 85 42 (n+1) C,.add 60 59 85 l ((n+1)*C),
    .add 61 60 42 s C,.add 62 61 58 (s+C) M]
  have cap' : m 42 = (C : ℤ) := cap
  have ok : Words.valid w writes tr m := by
    dsimp only [tr,g,l,s] at *
    addr_trace
  obtain ⟨safe,fr,e⟩ := Words.trace (by change 256 < _; omega) ok
  change evalBlock last m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  constructor <;> rw [e] <;> dsimp only [tr,g,l,s,C] <;> addr_trace

/-- Register 64 is the child pointer even for a non-root caller. The old
break and all input words are preserved. -/
theorem steps {w : Window} (a : Input) (m : Memory) (b M : ℕ)
    (dim : m 40 = a.n) (size : m 80 = a.S) (cap : m 42 = (3^a.n : ℕ)) (cnt : m 58 = M)
    (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (br : m 1 = 257) (old : m 257 = b)
    (high : 257 < b) (room : b+page a.n a.S ≤ w.hi) (amount : M ≤ Lcap a.n) :
    ∃ z k, Steps w Machine.addresses m z k ∧ k ≤ 63 ∧ SameOutside writes m z ∧
      Output z a.n b M (page a.n a.S) := by
  let n := a.n
  let S := a.S
  let H := hMajor n
  let f := (4*n+16)*H^5
  let t := (n+S+2)^2048
  have pe : page a.n a.S = (f+t)*3^n := Nat.mul_comm .. 
  have pr : (f+t)*3^n ≤ w.hi := by rw [← pe]; omega
  have factor : f+t ≤ w.hi := (Nat.le_mul_of_pos_right (f+t) (by positivity : 0 < (3:ℕ)^n)).trans pr
  have pos : 0 < H := by dsimp [H,hMajor]; positivity
  have H5 : H^5 ≤ w.hi := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*n+16)).trans (by change f ≤ _; omega)
  have H1 : H ≤ w.hi := (Nat.le_self_pow (by decide : 5 ≠ 0) H).trans H5
  have exp94 : (n+2)^94 ≤ w.hi := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8*32^14)).trans H1
  have n2 := (Nat.le_self_pow (by decide : 94 ≠ 0) (n+2)).trans exp94
  have xsmall := (Nat.le_self_pow (by decide : 2048 ≠ 0) (n+S+2)).trans (by change t ≤ _; omega : t ≤ w.hi)
  have bankOK : 256 < w.hi := by omega
  obtain ⟨p,fp,v⟩ := seed_run (w := w) n dim two bankOK n2
  let u := evalBlock seed m
  obtain ⟨z,i,pow,ic,fz,u94⟩ := Powers.literal (w := w) 82 82 94 (n+2) (by decide) (by decide) v
    ((fp 12 (by decide)).trans zero) bankOK (powAt (by omega) exp94)
  have majorEq : (n+2)^94*(8*32^14) = H := Nat.mul_comm .. 
  obtain ⟨mult,fm,zh⟩ := scale_run (w := w) ((n+2)^94) (8*32^14) (by positivity) (by decide)
    u94 bankOK (majorEq.symm ▸ H1)
  rw [majorEq] at zh
  let v := evalBlock major z
  have prev : SameOutside writes m v := (fp.mono (by decide)).trans ((fz.mono (by decide)).trans (fm.mono (by decide)))
  obtain ⟨q,j,power,jc,ff,HH⟩ := Powers.literal (w := w) 82 82 5 H (by decide) (by decide) zh
    ((prev 12 (by decide)).trans zero) bankOK (powAt pos H5)
  have keep := prev.trans (ff.mono (show {82,213} ⊆ writes by decide))
  obtain ⟨blockF,Ff,fst,snd⟩ := factor_run (w := w) n S (H^5) (pow_pos pos _) HH ((keep 40 (by decide)).trans dim)
    ((keep 80 (by decide)).trans size) ((keep 14 (by decide)).trans two) bankOK (by change f ≤ _; omega) xsmall
  let a' := evalBlock factors q
  have pre := keep.trans (Ff.mono (show {82,83,84} ⊆ writes by decide))
  obtain ⟨e,k,pt,kc,fe,rhs⟩ := Powers.literal (w := w) 83 83 2048 (n+S+2) (by decide) (by decide) snd
    ((pre 12 (by decide)).trans zero) bankOK (powAt (by omega) (by change t ≤ _; omega))
  have final := pre.trans (fe.mono (show {83,213} ⊆ writes by decide))
  have arrayRoom := workspace_room a amount (Nat.zero_le (Lcap a.n))
  simp only [Nat.mul_zero,Nat.add_zero] at arrayRoom
  obtain ⟨endRun,endFrame,out⟩ := last_run (w := w) n b M f t ((final 40 (by decide)).trans dim)
    ((final 1 (by decide)).trans br) ((final 257 (by decide)).trans old) ((final 13 (by decide)).trans one)
    ((final 42 (by decide)).trans cap) ((final 58 (by decide)).trans cnt) ((fe 82 (by decide)).trans fst) rhs high
    (pe ▸ room) (by change b+31+(a.n+1)*3^a.n+3^a.n+M ≤ _; omega)
  exact ⟨_,_,p.seq (pow.seq (mult.seq (power.seq (blockF.seq (pt.seq (endRun.seq (Steps.skip w _))))))),
    by change 1+(i+(2+(j+(7+(k+(11+0)))))) ≤ _; omega,final.trans endFrame,pe ▸ out⟩

end LinftySVP.Layered.Main.Impl.Merge.Addresses
