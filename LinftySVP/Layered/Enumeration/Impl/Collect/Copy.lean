import LinftySVP.Layered.Enumeration.Impl.Collect.Common

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect
open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf

set_option linter.unusedSimpArgs false

theorem copyFrom_path {W : Window} {m : Memory} {src dst : ℕ} {xs : List ℤ}
    (s d k : Fin 256) (slo : 18 < s.val) (dlo : 18 < d.val) (klo : 18 < k.val)
    (one : m 5 = 0) (rs : m s.val = src) (rd : m d.val = dst) (rk : m k.val = xs.length)
    (source : 257 < src) (dest : 257 < dst)
    (sourceEnd : src+xs.length ≤ W.hi) (destEnd : dst+xs.length ≤ W.hi)
    (no : dst ≤ src ∨ src+xs.length ≤ dst)
    (data : Copy.Stored m src xs) (width : ∀ z ∈ xs, bits z ≤ (W.env 0).width) :
    ∃ u, Steps W (copyFrom s d k) m u (8*xs.length+7) ∧
      SameOutside (Copy.writes dst xs.length) m u ∧ Copy.Stored u dst xs := by
  let ops : Ops := [.add 16 s 5, .add 17 d 5, .add 18 k 5]
  have d16 : d.val ≠ 16 := by omega
  have k16 : k.val ≠ 16 := by omega
  have k17 : k.val ≠ 17 := by omega
  have hs := s.isLt
  have hd := d.isLt
  have hk := k.isLt
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wl : addressBits xs.length ≤ (W.env 0).width :=
    addressWord W (show xs.length ≤ W.hi by omega)
  have safe : safeBlock W ops m := by
    collect_eval [ops,rs,rd,rk,one,d16,k16,k17,w0,wl]
    all_goals first | omega | (apply addressWord; omega)
  have wr : writesIn Copy.bankWrites ops m := by collect_eval [ops,Copy.bankWrites]
  let t := evalBlock ops m
  have cur : Copy.Cursor t src dst xs.length := by
    constructor <;> collect_eval [t,ops,rs,rd,rk,one,d16,k16,k17]
  have frame := evalBlock_frame wr
  have input := stored_stable data frame (by
    intro i h
    simp only [Copy.bankWrites,Finset.mem_insert,Finset.mem_singleton]
    omega)
  obtain ⟨u,run,fu,out⟩ := Copy.path source dest sourceEnd destEnd no cur input width
  refine ⟨u, ?_,(frame.mono Finset.subset_union_left).trans fu,out⟩
  rw [show 8*xs.length+7 = 3+(8*xs.length+4) by omega]
  exact (Steps.block ops safe).seq run

end LinftySVP.Layered.Enumeration.Impl.Collect
