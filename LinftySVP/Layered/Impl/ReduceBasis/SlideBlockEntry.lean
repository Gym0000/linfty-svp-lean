import LinftySVP.Layered.Impl.ReduceBasis.SlideBlock

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBlock
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

def basicHeaders (p m d start len : ℕ) : Headers := fun b =>
  match b.val with
  | 0 => some m | 1 => some d | 4 => some p | 22 => some start | 23 => some len | _ => none

def descriptorOps : List Arith := [.lit 3 0,.lit 10 2,.mul 2 10 1,.mul 28 0 2,.add 5 4 28,
  .add 6 5 28,.add 7 6 2,.mul 28 0 10,.add 8 7 28,.add 9 8 10,.add 24 9 10,.mul 25 23 10]
def arrayCode : Text := .seq (ArrayKernel.arithmetic descriptorOps) code

private theorem prepare {K} (l : Layout K) (g : Grid K) (p m d start len : ℕ) :
    Nonempty (Path (ArrayKernel.arithmetic descriptorOps) (l.store (basicHeaders p m d start len) g)
      (l.store (headers p m d start len) g)) := by
  let h := basicHeaders p m d start len
  have ok : defined descriptorOps h := by
    simp [h,basicHeaders,descriptorOps,defined,Arith.ready,Arith.update,Arith.dst,Function.update_apply]
  obtain ⟨f⟩ := arithPath l g descriptorOps h ok
  refine ⟨f.weaken (headers_inc l g ?_)⟩
  intro b z hz
  fin_cases b <;> simp [headers,Gram.headers] at hz <;> subst z
  all_goals simp [result,descriptorOps,Arith.update,Arith.val,Arith.dst,h,basicHeaders,
    target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] <;> ring

theorem arrayPath {p m d} (hp : 257<p) (B : Mat m d) (start len : ℕ) :
    let l := layout p m d len hp (fun _ => none)
    Invocation l arrayCode (basicHeaders p m d start len) (headers p m d start len)
      (input B) (output B start len) := by
  intro l bg
  obtain ⟨f⟩ := prepare (l.withBG bg) (input B) p m d start len
  obtain ⟨g⟩ := bodyPath (hp := hp) (bg := bg) (start := start) (len := len) B
  exact ⟨f.seq g⟩

def owned (p m d len : ℕ) := Finset.Icc 10 256 ∪ Finset.Ico p (limit p m d len)

theorem cover {p m d len} (hp : 257<p) (bg : Store) : Covers (owned p m d len) (layout p m d len hp bg) := by
  have before : p≤target p m d := by dsimp [target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have bounds (k : Key m d len) :
      p≤(layout p m d len hp bg).addr k ∧ (layout p m d len hp bg).addr k+1<limit p m d len := by
    rcases k with k|⟨i,j⟩
    · have b := Gram.limitKey hp k
      change p≤(Gram.layout p m d hp).addr k ∧ _
      exact ⟨Nat.le_add_right ..,b.trans_le (Nat.le_add_right ..)⟩
    · have b := Gram.index_lt i j
      change p≤target p m d+2*(i.val*len+j.val) ∧ _
      dsimp [layout,Layout.banks,extra,limit]; omega
  constructor
  · rintro (b|k|k)
    · have := b.high; have := b.reg.isLt; simp [owned,Layout.physical]; omega
    all_goals have b := bounds k; simp [owned,Layout.physical]; omega
  · intro i hi; simp [owned,temps,show ctl=256 from rfl] at *; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBlock
