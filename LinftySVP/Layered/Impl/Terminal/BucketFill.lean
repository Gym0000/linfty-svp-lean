import LinftySVP.Layered.Impl.Terminal.BucketEnds

/-! Two single-output loops of the bucket initializer. The histogram pass
never reads the old counter. The leaf-link pass reads the actual bucket start
and publishes the absolute first-ID address. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Stable.Fill
open Algorithm Structured Kit ReduceBasis

inductive Kind | zeros | links

def Kind.ops : Kind → Ops
  | .zeros => [.store 142 Machine.zero,.add 142 142 Machine.one]
  | .links => [.load 159 152,.add 159 156 159,.store 158 159,.add 152 152 Machine.one,.add 158 158 Machine.three]

def Kind.stepSize : Kind → ℕ | .zeros => 1 | .links => 3
def regs : Finset ℕ := {142,152,158,159,ctl}
def writes (kind : Kind) (dst n : ℕ) := insert 143 regs ∪ Finset.Ico dst (dst+kind.stepSize*n)

def Kind.inputs (kind : Kind) (src ids dst i : ℕ) (m : Memory) : Prop := match kind with
  | .zeros => m 142 = ((dst+i : ℕ) : ℤ) ∧ m 240 = 0
  | .links => m 152 = ((src+i : ℕ) : ℤ) ∧ m 158 = ((dst+3*i : ℕ) : ℤ) ∧ m 156 = ids ∧ m 243 = 3

def Kind.val (kind : Kind) (ids offset : ℕ) := match kind with | .zeros => 0 | .links => ids+offset

private def trace (kind : Kind) (src ids dst i off : ℕ) : List Merge.Words.Instruction := match kind with
  | .zeros => [.store 142 240 (dst+i) 0,.add 142 142 241 (dst+i) 1]
  | .links => [.load 159 152 (src+i) off,.add 159 156 159 ids off,.store 158 159 (dst+3*i) (ids+off),
    .add 152 152 241 (src+i) 1,.add 158 158 243 (dst+3*i) 3]

local macro "fill_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [trace,Merge.Words.valid,Merge.Words.replay,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,
    regs,Kind.stepSize,Kind.val,show ctl=256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | rfl | assumption) | skip))

private theorem cell {w : Window} {m : Memory} (kind : Kind) (src ids dst i off : ℕ)
    (input : kind.inputs src ids dst i m) (one : m 241 = 1)
    (lo : 257 < dst) (room : dst+kind.stepSize*i+kind.stepSize ≤ w.hi)
    (link : kind = .links → 257 < src ∧ src+i < dst ∧ m (src+i) = (off : ℤ) ∧ ids+off ≤ w.hi) :
    let u := evalBlock kind.ops m
    Steps w (block kind.ops) m u kind.ops.length ∧ SameOutside (insert (dst+kind.stepSize*i) regs) m u ∧
      kind.inputs src ids dst (i+1) u ∧ u (dst+kind.stepSize*i) = (kind.val ids off : ℤ) := by
  have ok : Merge.Words.valid w (insert (dst+kind.stepSize*i) regs) (trace kind src ids dst i off) m := by
    cases kind with
    | zeros => obtain ⟨ptr,z⟩ := input; change dst+1*i+1 ≤ w.hi at room; fill_trace
    | links =>
      obtain ⟨sp,dp,base,three⟩ := input
      obtain ⟨high,cap,read,value⟩ := link rfl
      change dst+3*i+3 ≤ w.hi at room
      fill_trace
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (by (change 256 < _; omega)) ok
  cases kind with
  | zeros =>
    obtain ⟨ptr,z⟩ := input
    change safeBlock w Kind.zeros.ops m at safe
    change writesIn (insert (dst+1*i) regs) Kind.zeros.ops m at touch
    change evalBlock Kind.zeros.ops m = Merge.Words.replay (trace .zeros src ids dst i off) m at eqn
    refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;> rw [eqn]
    · constructor <;> fill_trace
    · fill_trace
  | links =>
    obtain ⟨sp,dp,base,three⟩ := input
    change safeBlock w Kind.links.ops m at safe
    change writesIn (insert (dst+3*i) regs) Kind.links.ops m at touch
    change evalBlock Kind.links.ops m = Merge.Words.replay (trace .links src ids dst i off) m at eqn
    refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;> rw [eqn]
    · dsimp only [Kind.inputs]; fill_trace
    · fill_trace

theorem path {w : Window} {m : Memory} (kind : Kind) (src ids dst n : ℕ) (offset : ℕ → ℕ)
    (high : 257 < dst) (room : dst+kind.stepSize*n ≤ w.hi)
    (input : kind.inputs src ids dst 0 m) (one : m 241 = 1) (counter : m 143 = n)
    (sources : kind = .links → 257 < src ∧ src+n ≤ dst ∧
      ∀ i < n, m (src+i) = (offset i : ℤ) ∧ ids+offset i ≤ w.hi) :
    ∃ u ticks, Steps w (Machine.counted 143 (block kind.ops)) m u ticks ∧ ticks ≤ (kind.ops.length+4)*n+3 ∧
      SameOutside (writes kind dst n) m u ∧ ∀ i < n, u (dst+kind.stepSize*i) = (kind.val ids (offset i) : ℤ) := by
  let I := fun left (v : Memory) => ∃ i, i+left=n ∧ kind.inputs src ids dst i v ∧ v 143=(left : ℤ) ∧ v 241=1 ∧
    (∀ j < i, v (dst+kind.stepSize*j) = (kind.val ids (offset j) : ℤ)) ∧
    (kind = .links → ∀ j < n, v (src+j) = (offset j : ℤ))
  have pos : 1 ≤ kind.stepSize := by cases kind <;> decide
  have sz := Nat.le_mul_of_pos_left n pos
  have control : ctl ∈ writes kind dst n := Finset.mem_union_left _ (by simp [regs])
  have init : I n m := ⟨0,by omega,input,counter,one,by intros; omega,fun eq j hj => ((sources eq).2.2 j hj).1⟩
  have guard {k v} (h : I k v) : v 143 = (k : ℤ) := h.choose_spec.2.2.1
  have width {k v} (h : I k v) : bits (v 143) ≤ (w.env 0).width :=
    guard h ▸ Merge.Rank.address_word w (by obtain ⟨i,e,_⟩ := h; omega)
  have updateInputs {a : ℕ} {v : Memory} {i : ℕ} (h : kind.inputs src ids dst i v) (z : ℤ)
      (addr : a = ctl ∨ a = 143) : kind.inputs src ids dst i (v.update a z) := by
    rcases addr with rfl|rfl <;> cases kind <;> simpa [Kind.inputs,Finsupp.update_apply,show ctl=256 by rfl] using h
  have transfer {k v} (h : I k v) : I k (v.update ctl 1) := by
    obtain ⟨i,eq,inp,c,o,wr,rd⟩ := h
    have keep (a : ℕ) (ne : a ≠ 256) : (v.update ctl 1) a = v a := by simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
    exact ⟨i,eq,updateInputs inp 1 (Or.inl rfl),(keep 143 (by decide)).trans c,(keep 241 (by decide)).trans o,
      fun j hj => (keep _ (by omega)).trans (wr j hj),fun hl j hj =>
        (keep _ (by have := (sources hl).1; omega)).trans (rd hl j hj)⟩
  have step {k v} (h : I (k+1) v) :
      ∃ t j, Steps w (.seq (block kind.ops) (.atom (.sub 143 143 Machine.one))) v t j ∧
        j ≤ kind.ops.length+1 ∧ SameOutside (writes kind dst n) v t ∧ I k t := by
    obtain ⟨i,eq,inp,c,o,wr,rd⟩ := h
    have ix : i < n := by omega
    have enough := Nat.mul_le_mul_left kind.stepSize ix
    rw [Nat.mul_succ] at enough
    obtain ⟨body,fr,out,write⟩ := cell kind src ids dst i (offset i) inp o high (by omega) (fun hl =>
      ⟨(sources hl).1,by have := (sources hl).2.1; omega,rd hl i ix,((sources hl).2.2 i ix).2⟩)
    let u := evalBlock kind.ops v
    have keep (j : ℕ) (nr : j ∉ regs) (ne : j ≠ dst+kind.stepSize*i) : u j = v j := fr j (by simp [nr,ne])
    have cc : u 143 = ((k+1 : ℕ) : ℤ) := (keep 143 (by decide) (by omega)).trans c
    have lit := (keep 241 (by decide) (by omega)).trans o
    let t := u.update 143 k
    have dec : Steps w (.atom (.sub 143 143 Machine.one)) u t 1 := by
      have kw : bits ((k : ℤ)+1) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w (show k+1 ≤ w.hi by omega)
      have ow : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
      simpa [t,Machine.one,Named.Op.lower,Main.bank,Op.eval,cc,lit] using
        Steps.atom (w := w) (m := u) (.sub (143 : Fin 256) 143 Machine.one) (by intro r hh; cases hh) (by
          simp [safeOp,Machine.one,Named.Op.lower,Main.bank,Op.instruction,memoryAddresses,operands,cc,lit,kw,ow]; omega)
    have unchanged (j : ℕ) (ne : j ≠ 143) : t j = u j := by simp [t,Finsupp.update_apply,ne]
    have sub : insert (dst+kind.stepSize*i) regs ⊆ writes kind dst n :=
      Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)) ((Finset.subset_insert ..).trans Finset.subset_union_left)
    refine ⟨t,_,body.seq dec,le_rfl,(fr.mono sub).update (Finset.mem_union_left _ (by simp [regs])) _,
      i+1,by omega,updateInputs out k (Or.inr rfl),by simp [t],(unchanged 241 (by decide)).trans lit,?_,?_⟩
    · intro j hj
      by_cases same : j=i
      · subst j; exact (unchanged _ (by omega)).trans write
      · have earlier := Nat.mul_lt_mul_of_pos_left (show j < i by omega) pos
        exact (unchanged _ (by omega)).trans ((keep _ (by simp [regs,show ctl=256 by rfl]; omega) (by omega)).trans (wr j (by omega)))
    · intro hl j hj
      have ih := (sources hl).1
      have fit := (sources hl).2.1
      exact (unchanged _ (by omega)).trans ((keep _ (by simp [regs,show ctl=256 by rfl]; omega) (by omega)).trans (rd hl j hj))
  obtain ⟨u,k,run,cost,frame,i,total,_,_,_,out,_⟩ := countDown (counter := (143 : Fin 256)) I
    (kind.ops.length+1) (by (change 256 < _; omega)) control guard width transfer step init
  exact ⟨u,k,run,by omega,frame,(show i=n by omega) ▸ out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Stable.Fill
