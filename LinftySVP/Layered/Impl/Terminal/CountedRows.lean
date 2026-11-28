import LinftySVP.Layered.Impl.Terminal.Workspace
import LinftySVP.Layered.Impl.ReduceBasis.Traversal
import LinftySVP.Layered.Impl.Merge.Rank

/-! A register-counted pass of the C10 machine. Each body receives its
physical index; the wrapper executes the subtraction and the actual transfers. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Kit

theorem counted_rows {w : Window} {r : Fin 256} {body : Text} {D : Finset ℕ}
    (n cost : ℕ) (I : ℕ → Memory → Prop) (hi : ctl < w.hi) (fits : n ≤ w.hi)
    (distinct : r.val ≠ Machine.one.val) (counter : r.val ∉ D) (one : Machine.one.val ∉ D)
    (stable : ∀ i m (dst : ℕ) v, (dst = r.val ∨ dst = ctl) → I i m → I i (m.update dst v))
    (step : ∀ i < n, ∀ m, I i m → m r.val=((n-i : ℕ) : ℤ) → m Machine.one.val=1 →
      ∃ u k, Steps w body m u k ∧ k ≤ cost ∧ SameOutside D m u ∧ I (i+1) u)
    {m : Memory} (enter : I 0 m) (count : m r.val=(n : ℤ)) (lit : m Machine.one.val=1) :
    ∃ u k, Steps w (Machine.counted r body) m u k ∧ k ≤ (cost+4)*n+3 ∧
      SameOutside (insert r.val (insert ctl D)) m u ∧ I n u := by
  let J := fun left (v : Memory) => ∃ i, i+left=n ∧ I i v ∧ v r.val=(left : ℤ) ∧ v Machine.one.val=1
  change r.val ≠ 241 at distinct
  have ctlNe : r.val ≠ ctl := Nat.ne_of_lt r.isLt
  have guard {k v} (h : J k v) : v r.val=(k : ℤ) := h.choose_spec.2.2.1
  have width {k v} (h : J k v) : bits (v r.val) ≤ (w.env 0).width :=
    guard h ▸ Merge.Rank.address_word w (by obtain ⟨i,e,_⟩ := h; omega)
  have transfer {k v} (h : J k v) : J k (v.update ctl 1) := by
    obtain ⟨i,e,h,c,o⟩ := h
    exact ⟨i,e,stable i v ctl _ (.inr rfl) h,by simp [Finsupp.update_apply,ctlNe,c],
      by simpa [Finsupp.update_apply,show ctl=256 by rfl] using o⟩
  have iteration {k v} (h : J (k+1) v) :
      ∃ u j, Steps w (.seq body (.atom (.sub r r Machine.one))) v u j ∧ j ≤ cost+1 ∧
        SameOutside (insert r.val (insert ctl D)) v u ∧ J k u := by
    obtain ⟨i,e,inv,c,o⟩ := h
    obtain ⟨u,j,path,b,frame,rest⟩ := step i (by omega) v inv (by rw [c]; congr 1; omega) o
    have cnt := (frame _ counter).trans c
    have lit := (frame _ one).trans o
    change u 241=1 at lit
    have kw : bits ((k : ℤ)+1) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w (show k+1 ≤ w.hi by omega)
    have ow : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
    have low := r.isLt
    have bankHigh : 256 < w.hi := hi
    have safe : safeOp w u ((Named.Op.sub r r Machine.one).lower bank 0) := by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,cnt,lit,kw,ow]; omega
    have dec : Steps w (.atom (.sub r r Machine.one)) u (u.update r.val k) 1 := by
      simpa [Named.Op.lower,bank,Op.eval,cnt,lit] using Steps.atom (.sub r r Machine.one) (by intro d h; cases h) safe
    exact ⟨_,_,path.seq dec,by omega,(frame.mono (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))).update
      (Finset.mem_insert_self ..) _,i+1,by omega,stable (i+1) u r.val _ (.inl rfl) rest,
      by simp,by simpa [Finsupp.update_apply,Ne.symm distinct] using lit⟩
  have init : J n m := ⟨0,by omega,enter,count,lit⟩
  obtain ⟨u,k,path,b,fr,i,e,inv,_,_⟩ := ReduceBasis.countDown (counter := r) J (cost+1) hi
    (by simp : ctl ∈ insert r.val (insert ctl D)) guard width transfer iteration init
  exact ⟨u,k,path,b,fr,(show i=n by omega) ▸ inv⟩

end LinftySVP.Layered.Main.Impl.Terminal
