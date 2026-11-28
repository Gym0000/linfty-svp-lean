import LinftySVP.Layered.Impl.ReduceBasis.LLLWidthCell
import LinftySVP.Layered.Impl.ReduceBasis.LLLFold

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def prefSum {n} (f : Fin n → ℤ) (k : ℕ) := ∑ i ∈ range n k, f i
@[simp] theorem sum_zero {n} (f : Fin n → ℤ) : prefSum f 0=0 := by simp [prefSum]
@[simp] theorem sum_full {n} (f : Fin n → ℤ) : prefSum f n=∑ i, f i := by simp [prefSum]
theorem sum_step {n} (f : Fin n → ℤ) (j : Fin n) : prefSum f (j.val+1)=prefSum f j.val+f j := by
  simp [prefSum,range_succ,show j∉range n j.val by simp [range],add_comm]

def Fixed (p : Port) := p.val < 16 ∨ p=34 ∨ p=35
def Agrees (h g : Headers) := ∀ p, Fixed p → g p=h p
def Readable {K m d} (l : Layout K) (h : Headers) (a : Grid K) (e : Entry) (B : Mat m d) :=
  ∀ (g : Headers) (i : Fin m) (j : Fin d), Agrees h g → g 20=some (i.val : ℤ) → g 16=some (j.val : ℤ) →
    ∃ k, AtCell l g e k ∧ a k=some (B i j)

def field (q : ℚ) : ℤ := (encRat q).length
def shape (m d : ℕ) := m+d+3+2*(m.size+d.size)
def shapeOps (rd : Port) : List Arith :=
  [.add 50 41 42,.add 50 50 50,.add 50 50 rd,.add 50 50 1,.lit 42 3,.add 50 50 42]
def shapeCode (rd : Port) : Text := .seq (LLLBits.code rd 41) (.seq (LLLBits.code 1 42) (ArrayKernel.arithmetic (shapeOps rd)))
def widthCode (rows : Counter) (e : Entry) : Text := .seq (shapeCode rows.length) (rows.code (Gram.cols.code (chargeCell e)))

theorem shapePath {K : Type} {m d : ℕ} (l : Layout K) (h : Headers) (a : Grid K) (rd : Port) (low : rd.val < 16)
    (height : h rd=some (m : ℤ)) (rank : h 1=some (d : ℤ)) (empty : h 41=none ∧ h 42=none) :
    Nonempty (Path (shapeCode rd) (l.store h a) (l.store (Function.update h 50 (some (shape m d : ℤ))) a)) := by
  let h₁ := Function.update h (41 : Port) (some (bits (m : ℤ) : ℤ))
  let h₂ := Function.update h₁ (42 : Port) (some (bits (d : ℤ) : ℤ))
  obtain ⟨x⟩ := LLLBits.path l h a rd 41 (m : ℤ) height
  obtain ⟨y⟩ := LLLBits.path l h₁ a 1 42 (d : ℤ) (by simp [h₁,rank])
  have ne (i : Port) (e : 16 ≤ i.val) : rd≠i := by rintro rfl; omega
  have ok : defined (shapeOps rd) h₂ := by
    simp [shapeOps,defined,Arith.ready,Arith.val,Arith.dst,Arith.update,h₂,h₁,rank,height,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Function.update_apply]
  obtain ⟨finish⟩ := arithPath l a _ _ ok
  refine ⟨(x.seq (y.seq finish)).weaken ?_⟩
  apply headers_inc
  have bm : bits (m : ℤ)=m.size := rfl
  have bd : bits (d : ℤ)=d.size := rfl
  intro i z hv
  by_cases e : i=50 <;> by_cases f : i=41 <;> by_cases g : i=42 <;>
    simp_all [shape,shapeOps,result,Arith.update,Arith.dst,Arith.val,h₁,h₂,Function.update_apply,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Nat.cast_add,Nat.cast_mul] <;> omega

theorem widthPath {K m d} (l : Layout K) (h : Headers) (a : Grid K) (rows : Counter) (e : Entry)
    (B : Mat m d) (read : Readable l h a e B) (safe : EntrySafe e)
    (ri : rows.index=20) (rl : rows.left=21) (low : rows.length.val < 16)
    (md : h rows.length=some (m : ℤ)) (rank : h 1=some (d : ℤ))
    (fr : Gram.Free rows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none) :
    Nonempty (Path (widthCode rows e) (l.store h a) (l.store (Function.update h 50 (some (width B : ℤ))) a)) := by
  let term (i : Fin m) (j : Fin d) : ℤ := field (B i j)
  let line (i : Fin m) := ∑ j, term i j
  let val (k : ℕ) : ℤ := shape m d+prefSum line k
  let init := Function.update h (50 : Port) (some (shape m d : ℤ))
  have ne : rows.length≠50 := by intro eq; rw [eq] at low; change 50 < 16 at low; omega
  have fr' : Gram.Free rows init := by simpa [Gram.Free,init,ri,rl] using fr
  have whole := accLoop rows l a init 50 m val (Gram.cols.code (chargeCell e)) (by simp [init,ne,md])
    (by rw [ri]; decide) (by rw [rl]; decide) ne fr' (by simp [init,val])
  have each (i : Fin m) :
      let cur := rows.env (Function.update init 50 (some (val i.val))) m i.val
      Nonempty (Path (Gram.cols.code (chargeCell e)) (l.store cur a) (l.store (Function.update cur 50 (some (val (i.val+1)))) a)) := by
    intro cur
    let sub (k : ℕ) := val i.val+prefSum (term i) k
    have dim : cur 1=some (d : ℤ) := by simp [cur,Counter.env,ri,rl,init,rank]
    have cf : Gram.Free Gram.cols cur := by simpa [Gram.Free,Gram.cols,cur,Counter.env,ri,rl,init] using fc
    have loop := accLoop Gram.cols l a cur 50 d sub (chargeCell e) dim (by decide) (by decide) (by decide) cf
      (by simp [cur,Counter.env,ri,rl,sub])
    have enter (j : Fin d) :
        let hh := Gram.cols.env (Function.update cur 50 (some (sub j.val))) d j.val
        Nonempty (Path (chargeCell e) (l.store hh a) (l.store (Function.update hh 50 (some (sub (j.val+1)))) a)) := by
      intro hh
      have fixed : Agrees h hh := by
        intro p hf
        have different (t : Port) (ht : ¬Fixed t) : p≠t := fun eq => ht (eq ▸ hf)
        simp [hh,cur,Counter.env,Gram.cols,ri,rl,init,different 50 (by simp [Fixed]),different 16 (by simp [Fixed]),
          different 17 (by simp [Fixed]),different 20 (by simp [Fixed]),different 21 (by simp [Fixed])]
      obtain ⟨key,loc,stored⟩ := read hh i j fixed (by simp [hh,cur,Counter.env,Gram.cols,ri,rl]) (by simp [hh,Counter.env,Gram.cols])
      have free : hh 41=none ∧ hh 42=none := by simpa [hh,cur,Counter.env,Gram.cols,ri,rl,init] using empty
      have charge := chargeCellPath loc safe (B i j) stored (sub j.val) (by simp [hh,Counter.env,Gram.cols]) free
      simpa only [sub,field,term,sum_step,add_assoc] using charge
    have finish := loop enter
    simpa [sub,val,sum_step,line,add_assoc] using finish
  obtain ⟨start⟩ := shapePath l h a rows.length low md rank empty
  obtain ⟨total⟩ := whole each
  have bv : val m=(width B : ℤ) := by
    simp [val,field,term,line,shape,C5.width,Encoding.size_eq_sum,encNat_length,← Nat.size_eq_bits_len]; ring
  refine ⟨start.seq ?_⟩
  simpa [init,bv,Function.update_idem] using total

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
