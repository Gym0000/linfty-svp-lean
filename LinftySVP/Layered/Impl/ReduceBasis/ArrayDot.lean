import LinftySVP.Layered.Impl.ReduceBasis.ArrayCells
import LinftySVP.Layered.Impl.ReduceBasis.DotProduct

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

structure Column where
  base : Port
  stride : Port
  col : Port

structure AtColumn {K n} (l : Layout K) (h : Headers) (c : Column) (v : DotProduct.View)
    (key : Fin n → K) : Prop where
  base : (h c.base).isSome
  stride : h c.stride=some (v.stride : ℤ)
  col : (h c.col).isSome
  first : (h c.base).getD 0 + 2*(h c.col).getD 0=(v.base : ℤ)
  above : 257 < v.base
  address : ∀ i, l.addr (key i)=v.atIndex i.val

def dotSetup (n : Port) (x y : Column) : Ops :=
  [.const 130 0,.add 90 x.col.reg x.col.reg,.add 90 x.base.reg 90,.add 91 x.stride.reg 130,
   .add 92 y.col.reg y.col.reg,.add 92 y.base.reg 92,.add 93 y.stride.reg 130,.add 94 n.reg 130]

def dot (n : Port) (x y : Column) (out : Entry) : Text :=
  .seq (block (dotSetup n x y)) (.seq DotProduct.code (block (savePair out 10 11)))

private def top (n : ℕ) (v : DotProduct.View) :=
  max (max v.base v.stride) (v.base+n*v.stride+2)

private theorem fitsDot {w : Window} (n : ℕ) (v : DotProduct.View) (above : 257<v.base)
    (cap : top n v ≤ w.hi) : v.fits w n := by
  refine ⟨above,(le_max_right _ _).trans ((le_max_left _ _).trans cap),?_⟩
  intro i
  have mul := Nat.mul_le_mul_right v.stride i.isLt.le
  have lim := (le_max_right _ _).trans cap
  dsimp [DotProduct.View.atIndex]; omega

private def qbits (q : ℚ) := max (bits q.num) (bits (q.den : ℤ))
private def dotBits {n} (x y : Fin n → ℚ) :=
  Finset.univ.sup (fun i => max (qbits (x i)) (qbits (y i)))

private theorem inputWidth {n} (x y : Fin n → ℚ) (i : Fin n) :
    Rational.Width (x i) (dotBits x y) ∧ Rational.Width (y i) (dotBits x y) := by
  have bd : max (qbits (x i)) (qbits (y i)) ≤ dotBits x y := Finset.le_sup (f := fun j => max (qbits (x j)) (qbits (y j))) (Finset.mem_univ i)
  unfold qbits at bd; exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private def ports (s : Store) (n : ℕ) (v u : DotProduct.View) :=
  Put (Put (Put (Put (Put s 90 v.base) 91 v.stride) 92 u.base) 93 u.stride) 94 n

private theorem setupPath {K n} {l : Layout K} {h : Headers} {x y : Column} {v u : DotProduct.View}
    {kx ky : Fin n → K} (a : Grid K) (r : Port) (rn : h r=some (n : ℤ))
    (vx : AtColumn l h x v kx) (vy : AtColumn l h y u ky) :
    Nonempty (Path (block (dotSetup r x y)) (l.store h a) (ports (l.store h a) n v u)) := by
  obtain ⟨bx,ebx⟩ := Option.isSome_iff_exists.mp vx.base
  obtain ⟨ix,ex⟩ := Option.isSome_iff_exists.mp vx.col
  obtain ⟨by',eby⟩ := Option.isSome_iff_exists.mp vy.base
  obtain ⟨iy,ey⟩ := Option.isSome_iff_exists.mp vy.col
  have ax : bx+(ix+ix)=v.base := by simpa [ebx,ex,two_mul] using vx.first
  have ay : by'+(iy+iy)=u.base := by simpa [eby,ey,two_mul] using vy.first
  have high (p : Port) : 139 < p.reg.val := by have := p.high; omega
  have hb := high x.base; have hi := high x.col; have hc := high x.stride
  have zb := high y.base; have zi := high y.col; have zc := high y.stride; have zr := high r
  have ok : Ready (dotSetup r x y) (l.store h a) := by
    simp (disch := omega) [dotSetup,Ready,Access.ready,Named.Op.lower,bank,access,access.bin,after,Put,
      Function.update_apply,ite_eq_right,word,ebx,ex,eby,ey,vx.stride,vy.stride,rn]
  refine ⟨(blockPath _ _ ok).weaken ?_⟩
  intro j z hz
  by_cases jt : j=130
  · subst j; simp [ports,Put,l.publicStore h a 130 (by decide)] at hz
  · simpa (disch := omega) [dotSetup,outBlock,ports,after,access,access.bin,Put,Function.update_apply,
      ite_eq_right,word,ebx,ex,eby,ey,ax,ay,vx.stride,vy.stride,rn,jt] using hz

noncomputable def dotPath {K n} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {x y : Column} {v u : DotProduct.View} {kx ky : Fin n → K} {e : Entry} {key : K}
    (r : Port) (rn : h r=some (n : ℤ)) (vx : AtColumn l h x v kx) (vy : AtColumn l h y u ky)
    (dst : AtCell l h e key) (f g : Fin n → ℚ)
    (xf : ∀ i, a (kx i)=some (f i)) (yg : ∀ i, a (ky i)=some (g i)) :
    Row l h (dot r x y e) a (Function.update a key (some (f ⬝ᵥ g))) := by
  let s := l.store h a
  let B := dotBits f g
  let D := 1+n*(2*B+1)
  let work : Budget := ⟨41+20*n+30*D,max 257 (max n (max (top n v) (top n u))),D⟩
  let middle : Path DotProduct.code (ports s n v u) (putPair s 10 (f ⬝ᵥ g)) := by
    refine ⟨work,∅,?_⟩
    intro w m fit rep
    obtain ⟨cap,wide⟩ := fit
    change max 257 (max n (max (top n v) (top n u)))≤w.hi at cap
    have same (i : ℕ) (hi : i < 90 ∨ 94 < i) (z : ℤ) (hz : s i=some z) : m i=z :=
      rep i z (by simp (disch := omega) [ports,Put,Function.update_apply,ite_eq_right,hz])
    have get {k : K} {z : ℚ} (hk : a k=some z) : Rational.Pair m (l.addr k) z := by
      have up := l.above k; obtain ⟨p,q⟩ := l.known h hk
      exact ⟨same _ (by omega) _ p,same _ (by omega) _ q⟩
    have head : DotProduct.Header m v u := by
      constructor <;> apply rep <;> simp [ports,Put]
    have dim : m 94=n := rep _ _ (by simp [ports,Put])
    obtain ⟨t,k,st,bd,fr,pr,_⟩ := DotProduct.run v u f g (fitsDot n v vx.above (by omega))
      (fitsDot n u vy.above (by omega)) dim head
      (fun i => vx.address i ▸ get (xf i)) (fun i => vy.address i ▸ get (yg i))
      (fun i => (inputWidth f g i).1) (fun i => (inputWidth f g i).2) (by omega) (by omega) wide
    have subs : DotProduct.writes ⊆ temps := by decide
    have ps : Represents s m := by
      intro i z hz
      by_cases hi : i < 90 ∨ 94 < i
      · exact same i hi z hz
      · have ht : i∈temps := by simp [temps,show ctl=256 from rfl]; omega
        change l.store h a i=some z at hz; rw [l.publicStore h a i ht] at hz; contradiction
    have post := represents_frame (l.publicStore h a) ps (fr.mono subs)
    refine ⟨t,k,st,bd,by simpa using fr.mono subs,?_⟩
    intro i z hz
    by_cases hn : i=10 <;> by_cases hd : i=11 <;> simp_all [putPair,Put,pr.num,show t 11=(f ⬝ᵥ g).den from pr.den]
    exact post i z hz
  exact (Classical.choice (setupPath a r rn vx vy)).seq (middle.seq (writeCell dst _))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
