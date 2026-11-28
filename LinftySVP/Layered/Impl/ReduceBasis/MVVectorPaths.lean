import LinftySVP.Layered.Impl.ReduceBasis.MVVectorLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 4000

def ReadableDuring (src dst d : ℕ) := ∀ i : Fin d, src≠0 → src+i.val∉words dst i.val
theorem ReadableDuring.self (p d : ℕ) : ReadableDuring p p d := by simp [ReadableDuring,words]
theorem ReadableDuring.left {p a d : ℕ} (sep : p+d≤a) : ReadableDuring p a d := by
  intro i _; have := i.isLt; simp [words]; omega
theorem ReadableDuring.right {p a d : ℕ} (sep : a+d≤p) : ReadableDuring p a d := by
  intro i _; have := i.isLt; simp [words]; omega

theorem outside_cursor {dest k a b} (hi : 257<dest) (fr : SameOutside (vecTemps ∪ words dest k) a b)
    (r : R) (bound : 120≤r.val) : b r.val=a r.val :=
  fr _ (by have := r.isLt; simp [vecTemps,words,outside_reg r bound]; omega)

theorem vector_literals {p k a b} (hi : 257<p) (fr : SameOutside (vecTemps ∪ words p k) a b)
    (lit : Literals a) : Literals b := by
  refine ⟨(fr _ ?_).trans lit.1,(fr _ ?_).trans lit.2.1,(fr _ ?_).trans lit.2.2⟩ <;>
    simp [vecTemps,locals,words,show ctl=256 from rfl] <;> omega

theorem fetchDuring {d dst src : ℕ} {a v : Memory} {sh : R} (high : 257<dst) (r : R) (rh : 120≤r.val) (arg : a r.val=(src : ℤ))
    (z : Coeff d) (read : CoeffAt a src z) (i : Fin d) (safe : ReadableDuring src dst d)
    (fr : SameOutside (vecTemps ∪ words dst i.val) a v) (ix : v 116=(i.val : ℤ)) :
    ∃ b, Physical (getZ sh r 116) v b ∧ SameOutside (insert sh.val (locals 50)) v b ∧ b sh.val=z i := by
  obtain ⟨b,st,f,ans⟩ := getZ_path sh r 116 v src i.val (read.imp And.left And.left)
    ((outside_cursor high fr r rh).trans arg) ix
  exact ⟨b,st,f,ans.trans (source_digit read fr i (safe i))⟩

theorem vectorOutput {d p t m D} {z : Coeff d} (hi : 257 < p)
    (run : ∃ u, Physical t m u ∧ SameOutside D m u ∧ ∀ i : Fin d, u (p+i.val)=z i) :
    ∃ u, Physical t m u ∧ SameOutside D m u ∧ CoeffAt u p z :=
  run.imp fun _ h => ⟨h.1,h.2.1,Or.inr ⟨hi,h.2.2⟩⟩

theorem vectorCellWrites (j : ℕ) : ({48,j} : Finset ℕ) ⊆ insert j vecBodyTemps := by
  simp [Finset.insert_subset_iff, show 48 ∈ vecBodyTemps by decide]

theorem extendVectorFrame {p k m a b} (prior : SameOutside (vecTemps ∪ words p k) m a)
    (body : SameOutside vecBodyTemps a b) : SameOutside (vecTemps ∪ words p k) m b :=
  prior.trans (body.mono ((show vecBodyTemps ⊆ vecTemps by decide).trans Finset.subset_union_left))

theorem storeDuring {p k : ℕ} {m a b : Memory} {z : ℤ} (hi : 257 < p) (dst : R) (dh : 120 ≤ dst.val)
    (ptr : m dst.val=(p : ℤ)) (prior : SameOutside (vecTemps ∪ words p k) m a)
    (body : SameOutside vecBodyTemps a b) (ix : a 116=(k : ℤ)) (val : b 118=z) :
    ∃ c, Physical (setZ dst 116 118) b c ∧ SameOutside (insert (p+k) vecBodyTemps) a c ∧ c (p+k)=z := by
  obtain ⟨c,run,fr,out⟩ := setZ_path dst 116 118 b p k z
    ((outside_cursor hi (extendVectorFrame prior body) dst dh).trans ptr) ((body _ (by decide)).trans ix) val (by decide)
  exact ⟨c,run,(body.mono (Finset.subset_insert ..)).trans (fr.mono (vectorCellWrites _)),out⟩

theorem fetchPairDuring {d p xp yp : ℕ} {m a : Memory} (hi : 257 < p) (x y : R) (xh : 120 ≤ x.val) (yh : 120 ≤ y.val)
    (px : m x.val=(xp : ℤ)) (py : m y.val=(yp : ℤ)) {u v : Coeff d}
    (rx : CoeffAt m xp u) (ry : CoeffAt m yp v) (i : Fin d) (sx : ReadableDuring xp p d) (sy : ReadableDuring yp p d)
    (fr : SameOutside (vecTemps ∪ words p i.val) m a) (ix : a 116=(i.val : ℤ)) :
    ∃ b c, Physical (getZ 118 x 116) a b ∧ Physical (getZ 119 y 116) b c ∧
      SameOutside vecBodyTemps a c ∧ c 118=u i ∧ c 119=v i := by
  obtain ⟨b,left,ab,l⟩ := fetchDuring (sh := 118) hi x xh px u rx i sx fr ix
  have ab' := ab.mono (show insert 118 (locals 50) ⊆ vecBodyTemps by decide)
  obtain ⟨c,right,bc,r⟩ := fetchDuring (sh := 119) hi y yh py v ry i sy (extendVectorFrame fr ab') ((ab _ (by decide)).trans ix)
  exact ⟨b,c,left,right,ab'.trans (bc.mono (by decide)),(bc 118 (by decide)).trans l,r⟩

theorem copyZ_path {d} (dst src : R) (dp sp : ℕ) (z : Coeff d) (m : Memory) (hi : 257<dp)
    (dh : 120≤dst.val) (sh : 120 ≤ src.val) (destPtr : m dst.val=(dp : ℤ)) (arg : m src.val=(sp : ℤ))
    (dim : m rank.val=(d : ℤ)) (lit : Literals m) (read : CoeffAt m sp z) (safe : ReadableDuring sp dp d) :
    ∃ u, Physical (copyZ dst src) m u ∧ SameOutside (vecTemps ∪ words dp d) m u ∧ CoeffAt u dp z := by
  refine vectorOutput hi (vectorLoop dp hi z _ m dim lit ?_)
  intro i a fr ix
  obtain ⟨b,get,ab,x⟩ := fetchDuring (sh := 118) hi src sh arg z read i safe fr ix
  obtain ⟨u,set,frame,out⟩ := storeDuring hi dst dh destPtr fr (ab.mono (by decide)) ix x
  exact ⟨u,get.seq set,frame,out⟩

/-- Both operands are read before the current destination word is replaced. -/
theorem addZ_path {d} (dst x y : R) (dp xp yp : ℕ) (a b : Coeff d) (m : Memory) (hi : 257<dp)
    (dh : 120≤dst.val) (xh : 120≤x.val) (yh : 120≤y.val)
    (destPtr : m dst.val=(dp : ℤ)) (ax : m x.val=(xp : ℤ)) (ay : m y.val=(yp : ℤ))
    (dim : m rank.val=(d : ℤ)) (lit : Literals m) (rx : CoeffAt m xp a) (ry : CoeffAt m yp b)
    (sx : ReadableDuring xp dp d) (sy : ReadableDuring yp dp d) :
    ∃ u, Physical (addZ dst x y) m u ∧ SameOutside (vecTemps ∪ words dp d) m u ∧ CoeffAt u dp (a+b) := by
  refine vectorOutput hi (vectorLoop dp hi (a+b) _ m dim lit ?_)
  intro i v fr ix
  obtain ⟨e,f,left,right,vf,xval,vb⟩ := fetchPairDuring hi x y xh yh ax ay rx ry i sx sy fr ix
  let u := f.update 118 (f 118+f 119)
  have add : Physical (op (.add 118 118 119)) f u := Physical.instruction _ _ (by simp [Named.Op.lower])
  have vu := vf.update (by decide : 118∈vecBodyTemps) (f 118+f 119)
  have q : u 118=(a+b) i := by simp [u,Finsupp.update_apply,xval,vb]
  obtain ⟨c,set,frame,out⟩ := storeDuring hi dst dh destPtr fr vu ix q
  exact ⟨c,left.seq (right.seq (add.seq (set.seq (Physical.skip _)))),frame,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
