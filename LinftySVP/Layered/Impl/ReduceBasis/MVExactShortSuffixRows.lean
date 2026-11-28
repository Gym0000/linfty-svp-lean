import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSuffixPieces

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
open Algorithm Structured Kit ArrayKernel C5 SlideMemory SlideShort PointerChart

private def positive : Value := ⟨.positive,.any,false⟩
private def scratch : Value := ⟨.scratch,.any,false⟩

def initial : Row := (3,PointerChart.frame 0)::(297,PointerChart.literal 0)::
  ([0,1,5].map (fun i => (257+i,positive)) ++
    [2,10,11,14,15,18,19,20].map (fun i => (257+i,scratch)))

theorem initialHolds {m d k qs} (l : Layout m d k qs) (D : Mat m d) (r : C5.Run (Change d))
    (hm : 0 < m) (hd : 0<d) (hk : 0<k) {u : Memory} (pre : Known (live l low D r) u) :
    Row.Holds l.fp initial u := by
  simp only [live,sourceWords,fixedFields,Low.regs,List.cons_append,List.nil_append,known_cons,
    known_nil,and_true,reg,field,scalar_holds,Nat.add_zero] at pre
  intro i v hit _
  simp only [initial,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq,Nat.reduceAdd] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp [positive,scratch,Value.Valid,Floor.Valid,Tag.Valid,loc,PointerChart.frame,PointerChart.literal]
  all_goals short_layout l

def returned (s : Row) : Row :=
  (146,⟨.nonneg,.any,true⟩)::s.filter (fun x => decide (x.1<10 ∨ 257≤x.1))

theorem returnedHolds {fp p m d} (B : Mat m d) (hp : 257<p) (base : 257<fp) (space : fp+96≤p)
    {s : Row} {u v : Memory} {w k} (pre : Represents (ArrayAudit.facts (Rank.seed p B)) u)
    (h : Row.Holds fp s u) (run : Steps w Mapped.basicCode u v k) : Row.Holds fp (returned s) v := by
  obtain ⟨z,sem,fr,borrow,_⟩ := Mapped.basic_return p hp B u pre
  have eq := sem.memory run
  subst z
  have bound := @Mapped.basic_heap p m d
  intro i word hit small
  rcases List.mem_cons.mp hit with pair|rest
  · cases pair
    change 0≤v 146 ∧ True ∧ (true=true → v 146=0 ∨ (fp:ℤ)+96≤v 146)
    rcases borrow with zero|⟨j,atJ,_,floor,_⟩
    · change v 146=0 at zero; simp [zero]
    · change v 146=(j:ℤ) at atJ; rw [atJ]; exact ⟨by positivity,trivial,fun _ => Or.inr (by omega)⟩
  · obtain ⟨before,which⟩ := List.mem_filter.mp rest
    have keep : loc fp i∉(Mapped.basicArea p m d).cells := by
      rcases of_decide_eq_true which with lo|high
      · simp [MVTrace.Area.cells,loc,show i≤256 by omega]; omega
      · simp [MVTrace.Area.cells,loc,show ¬ i ≤ 256 by omega]; omega
    rw [fr _ keep]; exact h i word before small

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
