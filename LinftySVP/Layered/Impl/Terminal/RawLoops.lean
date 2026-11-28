import LinftySVP.Layered.Impl.Terminal.RawPath

/-! Syntactic fuel for straight-line arithmetic and branches, with a
checked register write set, and counted loops with a real decrement. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

private def target : Named.Op (Fin 256) → Option ℕ
  | .const d _ | .load d _ | .add d .. | .sub d .. | .mul d .. | .ediv d .. | .emod d .. => some d.val
  | .store .. | .fairBit _ => none

def registerOnly (D : Finset ℕ) : Text → Bool
  | .skip => true
  | .atom op => (target op).any (fun r => decide (r ∈ D))
  | .seq a b => registerOnly D a && registerOnly D b
  | .ifPos _ a b => decide (ctl ∈ D) && registerOnly D a && registerOnly D b
  | .whilePos .. => false

private theorem atom_frame {D : Finset ℕ} {op : Named.Op (Fin 256)} (h : registerOnly D (.atom op) = true) (m : Memory) :
    RawPath (.atom op) m ((op.lower bank 0).eval m false) 1 ∧ SameOutside D m ((op.lower bank 0).eval m false) := by
  cases op <;> simp [registerOnly,target] at h
  all_goals exact ⟨RawPath.atom m _ (by intro d hd; cases hd),by
    simpa [Named.Op.lower,bank,Op.eval] using (SameOutside.refl D m).update h _⟩

theorem register_path {D : Finset ℕ} (t : Text) (h : registerOnly D t=true) (m : Memory) :
    ∃ u k, RawPath t m u k ∧ k ≤ (lowered t).size ∧ SameOutside D m u := by
  induction t generalizing m with
  | skip => exact ⟨m,0,.skip m,le_rfl,.refl _ _⟩
  | atom op =>
    obtain ⟨r,f⟩ := atom_frame h m
    exact ⟨_,1,r,le_rfl,f⟩
  | seq a b ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,k,r,br,f⟩ := ih x m
    obtain ⟨u,j,t,bt,g⟩ := jh y v
    exact ⟨u,_,r.seq t,Nat.add_le_add br bt,f.trans g⟩
  | ifPos r a b ih jh =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ctlIn,x⟩ := Bool.and_eq_true_iff.mp x
    by_cases on : 0 < m r.val
    · obtain ⟨u,k,path,cost,frame⟩ := ih x m
      exact ⟨u,_,.yes on path,by change 1+k ≤ (lowered a).size+(lowered b).size+3; omega,frame⟩
    · obtain ⟨u,k,path,cost,frame⟩ := jh y m
      exact ⟨_,_,.no on path,by change 1+k+2 ≤ (lowered a).size+(lowered b).size+3; omega,frame.update (of_decide_eq_true ctlIn) 1⟩
  | whilePos => contradiction

theorem RawPath.block {m : Memory} (ops : Ops) (det : ∀ op ∈ ops, ∀ d, op.lower bank 0 ≠ .fairBit d) :
    RawPath (Layered.block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil => exact .skip _
  | cons op ops ih =>
    simpa only [Layered.block,evalBlock,List.length_cons,Nat.add_comm 1] using
      (RawPath.atom m op (det op List.mem_cons_self)).seq (ih (fun t ht => det t (List.mem_cons_of_mem _ ht)))

/-- An occurrence scan can therefore use its packet length as fuel even if
some input coordinates come from an unspecified reduction selector. -/
theorem raw_counted {r : Fin 256} {body : Text} {D : Finset ℕ} (n cost : ℕ)
    (I : ℕ → Memory → Prop) (diff : r.val ≠ 241) (counter : r.val ∉ D) (literal : 241 ∉ D)
    (stable : ∀ i m a z, (a=r.val ∨ a=ctl) → I i m → I i (m.update a z))
    (bodyRun : ∀ i < n, ∀ m, I i m → m r.val=((n-i : ℕ) : ℤ) → m 241=1 →
      ∃ u k, RawPath body m u k ∧ k ≤ cost ∧ SameOutside D m u ∧ I (i+1) u)
    {m : Memory} (entry : I 0 m) (count : m r.val=n) (one : m 241=1) :
    ∃ u k, RawPath (Machine.counted r body) m u k ∧ k ≤ (cost+4)*n+3 ∧
      SameOutside (insert r.val (insert ctl D)) m u ∧ I n u := by
  let ws := insert r.val (insert ctl D)
  have aux (left i : ℕ) (v : Memory) (eqn : i+left=n) (inv : I i v) (cnt : v r.val=left) (lit : v 241=1) :
      ∃ u k, RawPath (Machine.counted r body) v u k ∧ k ≤ (cost+4)*left+3 ∧ SameOutside ws v u ∧ I n u := by
    induction left generalizing i v with
    | zero =>
      exact ⟨_,3,.done (r := r) (by rw [cnt]; decide),by simp,(SameOutside.refl _ _).update (by simp [ws]) 1,
        (show i=n by omega) ▸ stable i v ctl 1 (.inr rfl) inv⟩
    | succ left ih =>
      obtain ⟨u,k,body,bc,f,next⟩ := bodyRun i (by omega) v inv (by rw [cnt]; congr 1; omega) lit
      have count' := (f _ counter).trans cnt
      have one' := (f _ literal).trans lit
      have dec : RawPath (.atom (.sub r r Machine.one)) u (u.update r.val left) 1 := by
        simpa [Named.Op.lower,bank,Op.eval,count',one'] using RawPath.atom u (.sub r r Machine.one) (by intro d h; cases h)
      let z := (u.update r.val left).update ctl 1
      have nxt : I (i+1) z := stable _ _ _ _ (.inr rfl) (stable _ _ _ _ (.inl rfl) next)
      have small : r.val≠ctl := Nat.ne_of_lt r.isLt
      obtain ⟨t,j,tail,bj,g,out⟩ := ih (i+1) z (by omega) nxt (by simp [z,Finsupp.update_apply,small])
        (by simp [z,Finsupp.update_apply,show ctl=256 by rfl,Ne.symm diff,one'])
      have rest : SameOutside ws v z :=
        ((f.mono (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))).update
          (by simp [ws] : r.val ∈ ws) _).update (by simp [ws] : ctl ∈ ws) _
      exact ⟨t,_,.more (r := r) (by rw [cnt]; positivity) (body.seq dec) tail,by rw [Nat.mul_succ]; omega,rest.trans g,out⟩
  exact aux n 0 m (by simp) entry count one

end LinftySVP.Layered.Main.Impl.Terminal.Termination
