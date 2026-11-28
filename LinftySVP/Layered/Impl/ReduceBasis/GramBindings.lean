import LinftySVP.Layered.Impl.ReduceBasis.GramLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured ArrayKernel

structure Static (p m d : ℕ) (h : Headers) : Prop where
  n : h 0=some (m : ℤ)
  rank : h 1=some (d : ℤ)
  stride : h 2=some ((2*d : ℕ) : ℤ)
  zero : h 3=some 0
  basis : h 4=some (p : ℤ)
  star : h 5=some (baseG p m d : ℤ)
  square : h 6=some (baseS p m d : ℤ)
  vec : h 7=some (baseV p m d : ℤ)
  q : h 8=some (baseQ p m d : ℤ)
  t : h 9=some (baseT p m d : ℤ)
  two : h 10=some 2

theorem Static.initial (p m d : ℕ) : Static p m d (headers p m d) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def rows : Counter := ⟨0,20,21,by decide,by decide,by decide⟩
def cols : Counter := ⟨1,16,17,by decide,by decide,by decide⟩
def prior : Counter := ⟨16,18,19,by decide,by decide,by decide⟩
def cutoff : Counter := ⟨22,18,19,by decide,by decide,by decide⟩

def Free (c : Counter) (h : Headers) := h c.index=none ∧ h c.left=none

theorem Static.counter {p m d h} (s : Static p m d h) (c : Counter)
    (ib : 10<c.index.val) (lb : 10<c.left.val) (n j : ℕ) : Static p m d (c.env h n j) := by
  have keep (i : Port) (v : ℤ) (hi : i.val≤10) (hv : h i=some v) : c.env h n j i=some v := by
    have e : i≠c.index := fun eq => by subst i; omega
    have f : i≠c.left := fun eq => by subst i; omega
    simpa [Counter.env,e,f] using hv
  exact ⟨keep 0 _ (by decide) s.n,
    keep 1 _ (by decide) s.rank,
    keep 2 _ (by decide) s.stride,
    keep 3 _ (by decide) s.zero,
    keep 4 _ (by decide) s.basis,
    keep 5 _ (by decide) s.star,
    keep 6 _ (by decide) s.square,
    keep 7 _ (by decide) s.vec,
    keep 8 _ (by decide) s.q,
    keep 9 _ (by decide) s.t,
    keep 10 _ (by decide) s.two⟩

private theorem pairAt {K} {l : Layout K} {h : Headers} {e : Entry} {k : K}
    (b s r c : ℕ) (hb : h e.base=some (b : ℤ)) (hs : h e.stride=some (s : ℤ))
    (hr : h e.row=some (r : ℤ)) (hc : h e.col=some (c : ℤ))
    (place : b+(r*s+2*c)=l.addr k) : AtCell l h e k := by
  refine ⟨by simp [hb],by simp [hs],by simp [hr],by simp [hc],?_⟩
  simpa [hb,hs,hr,hc] using congrArg (Nat.cast : ℕ → ℤ) place

variable {bg : Store} {p m d : ℕ} {hp : 257<p} {h : Headers}
variable (s : Static p m d h)
include s
local notation "L" => layout p m d hp bg

theorem Static.basisAt {r : Fin m} {j : Fin d} {a b : Port}
    (ra : h a=some (r.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (elem (basisCol b) a) (.basis r j) := by
  apply pairAt p (2*d) r.val j.val s.basis s.stride ra jb
  simp [layout,offset]; ring

theorem Static.starAt {r : Fin m} {j : Fin d} {a b : Port}
    (ra : h a=some (r.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (elem (gsCol b) a) (.star r j) := by
  apply pairAt (baseG p m d) (2*d) r.val j.val s.star s.stride ra jb
  simp [layout,offset,baseG]; ring

theorem Static.resAt {r : Fin m} {a : Port} (ra : h a=some (r.val : ℤ)) :
    AtCell L h (elem resCol a) (.residual r) := by
  apply pairAt (baseV p m d) 2 r.val 0 s.vec s.two ra s.zero
  simp [layout,offset,baseV,baseS,baseG]; ring

theorem Static.sqAt {j : Fin d} {b : Port} (jb : h b=some (j.val : ℤ)) :
    AtCell L h (sqCell b) (.square j) := by
  apply pairAt (baseS p m d) 0 0 j.val s.square s.zero s.zero jb
  simp [layout,offset,baseS,baseG]; ring

theorem Static.ratioAt : AtCell L h ratioCell .ratio := by
  apply pairAt (baseQ p m d) 0 0 0 s.q s.zero s.zero s.zero
  simp [layout,offset,baseQ,baseV,baseS,baseG]; ring

theorem Static.productAt : AtCell L h productCell .product := by
  apply pairAt (baseT p m d) 0 0 0 s.t s.zero s.zero s.zero
  simp [layout,offset,baseT,baseQ,baseV,baseS,baseG]; ring

theorem Static.basisView {j : Fin d} {b : Port} (jb : h b=some (j.val : ℤ)) :
    AtColumn L h (basisCol b) ⟨p+2*j.val,2*d⟩ (fun r => .basis r j) := by
  refine ⟨by simp [basisCol,s.basis],s.stride,by simp [basisCol,jb],?_,by dsimp; omega,?_⟩
  · simp [basisCol,s.basis,jb]
  · intro i; simp [layout,offset,DotProduct.View.atIndex]; ring

theorem Static.starView {j : Fin d} {b : Port} (jb : h b=some (j.val : ℤ)) :
    AtColumn L h (gsCol b) ⟨baseG p m d+2*j.val,2*d⟩ (fun r => .star r j) := by
  refine ⟨by simp [gsCol,s.star],s.stride,by simp [gsCol,jb],?_,by dsimp [baseG]; omega,?_⟩
  · simp [gsCol,s.star,jb]
  · intro i; simp [layout,offset,baseG,DotProduct.View.atIndex]; ring

theorem Static.resView : AtColumn L h resCol ⟨baseV p m d,2⟩ (fun r => .residual r) := by
  refine ⟨by simp [resCol,s.vec],s.two,by simp [resCol,s.zero],?_,by dsimp [baseV,baseS,baseG]; omega,?_⟩
  · simp [resCol,s.vec,s.zero]
  · intro i; simp [layout,offset,baseV,baseS,baseG,DotProduct.View.atIndex]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
