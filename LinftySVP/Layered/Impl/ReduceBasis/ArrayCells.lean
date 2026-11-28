import LinftySVP.Layered.Impl.ReduceBasis.ArrayLayout
import LinftySVP.Layered.Impl.ReduceBasis.Rounding

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

def Included (s t : Store) := ∀ i z, s i=some z → t i=some z

theorem Included.refl (s : Store) : Included s s := fun _ _ => id
theorem Included.trans {a b c : Store} (h : Included a b) (g : Included b c) : Included a c :=
  fun i z hz => g i z (h i z hz)
theorem Included.put {s t : Store} (h : Included s t) (i : ℕ) (z : ℤ) : Included (Put s i z) (Put t i z) := by
  intro j v hv; by_cases e : j=i
  · subst j; simpa [Put] using hv
  · simpa [Put,e] using h j v (by simpa [Put,e] using hv)
theorem Included.add {s : Store} {i : ℕ} (z : ℤ) (empty : s i=none) : Included s (Put s i z) := by
  intro j v hv; by_cases e : j=i
  · subst j; simp [empty] at hv
  · simpa [Put,e] using hv
theorem Included.pair {s t} (h : Included s t) (p : ℕ) (q : ℚ) : Included (putPair s p q) (putPair t p q) :=
  (h.put p _).put (p+1) _

def Path.pre {c s t u} (f : Path c s u) (h : Included s t) : Path c t u where
  budget := f.budget
  changes := f.changes
  run w m hw ht := f.run w m hw (fun i z hz => ht i z (h i z hz))

theorem public_pair {s : Store} (pub : PublicStore s) (r : ℕ) (q : ℚ) (a : r∈temps) (b : r+1∈temps) :
    Included s (putPair s r q) := by
  apply (Included.add _ (pub r a)).trans
  apply Included.add; simp [Put,pub _ b]

theorem pair_known (s : Store) (p : ℕ) (q : ℚ) : Known (putPair s p q) p q := by simp [Known,putPair,Put]

theorem prep_includes (e : Entry) {s : Store} (a : s 130=none) (b : s 131=none) :
    Included s (prepare e s) :=
  (Included.add _ a).trans (Included.add _ (by simp [Put,b]))

theorem header_lift {s t : Store} {e : Entry} (h : e.header s) (inc : Included s t) :
    e.header t ∧ e.address t=e.address s := by
  obtain ⟨hb,hs,hr,hc⟩ := h
  obtain ⟨b,eb⟩ := Option.isSome_iff_exists.mp hb; obtain ⟨r,er⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨c,ec⟩ := Option.isSome_iff_exists.mp hc; obtain ⟨k,ek⟩ := Option.isSome_iff_exists.mp hs
  simp [Entry.header,Entry.address,word,eb,er,ec,ek,inc _ _ eb,inc _ _ er,inc _ _ ec,inc _ _ ek]

def readCell {s : Store} (e : Entry) (p : ℕ) (q : ℚ) (head : e.header s) (addr : e.address s=p)
    (hi : 257<p) (inQ : Known s p q) (r d : Reg) (hr : r.val<130) (hd : d.val<130)
    (a : s 130=none) (b : s 131=none) :
    Path (block (loadPair e r d)) s (Put (Put s r.val q.num) d.val q.den) := by
  obtain ⟨ok,out⟩ := e.load q p head addr hi inQ r d hr hd
  apply (blockPath _ s ok).weaken
  rw [out]; exact ((prep_includes e a b).put _ _).put _ _

noncomputable def writeCell {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {e : Entry} {k : K} (v : AtCell l h e k) (q : ℚ) :
    Path (block (savePair e 10 11)) (putPair (l.store h a) 10 q)
      (l.store h (Function.update a k (some q))) := by
  let s := l.store h a
  have pub := l.publicStore h a
  have inc := public_pair pub 10 q (by decide) (by decide)
  obtain ⟨head,addr⟩ := header_lift (v.header a) inc
  obtain ⟨ok,out⟩ := e.save q (l.addr k) head (addr.trans (v.pointer a)) (l.above k) (pair_known s 10 q)
  apply (blockPath _ _ ok).weaken
  rw [out,l.set]
  apply Included.pair
  apply inc.trans (prep_includes e ?_ ?_)
  · simp [putPair,Put,s,pub 130 (by decide)]
  · simp [putPair,Put,s,pub 131 (by decide)]

noncomputable def fetch {K} {l : Layout K} {h : Headers} {a : Grid K}
    {e : Entry} {k : K} (v : AtCell l h e k) {q : ℚ} (hq : a k=some q) :
    Path (block (loadPair e 10 11)) (l.store h a) (putPair (l.store h a) 10 q) :=
  readCell e _ q (v.header a) (v.pointer a) (l.above k) (l.known h hq) 10 11
    (by decide) (by decide) (l.publicStore h a 130 (by decide)) (l.publicStore h a 131 (by decide))

def copy (x z : Entry) : Text := .seq (block (loadPair x 10 11)) (block (savePair z 10 11))

noncomputable def copyPath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {x z i j}
    (src : AtCell l h x i) (dst : AtCell l h z j) {q : ℚ} (val : a i=some q) :
    Row l h (copy x z) a (Function.update a j (some q)) :=
  (fetch src val).seq (writeCell dst q)

def binary (op : Rational.Kind) (x y z : Entry) : Text := .seq (block (loadPair x 10 11))
  (.seq (block (loadPair y 12 13)) (.seq (Rational.code op) (block (savePair z 10 11))))

noncomputable def binaryPath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {x y z i j k}
    (op : Rational.Kind) (vx : AtCell l h x i) (vy : AtCell l h y j) (vz : AtCell l h z k)
    {f g : ℚ} (fx : a i=some f) (gy : a j=some g) :
    Row l h (binary op x y z) a (Function.update a k (some (op.value f g))) := by
  let s := l.store h a
  have pub := l.publicStore h a
  let u := putPair s 10 f
  have inc := public_pair pub 10 f (by decide) (by decide)
  obtain ⟨hy,ey⟩ := header_lift (vy.header a) inc
  obtain ⟨yn,yd⟩ := l.known h gy
  let right := readCell y (l.addr j) g hy (ey.trans (vy.pointer a)) (l.above j) ⟨inc _ _ yn,inc _ _ yd⟩
    12 13 (by decide) (by decide)
    (by simp [putPair,Put,s,pub 130 (by decide)]) (by simp [putPair,Put,s,pub 131 (by decide)])
  have lhs : Known (putPair u 12 g) 10 f := by simp [Known,u,putPair,Put]
  let opPath := rational op f g lhs (pair_known u 12 g)
  have clean : finish (putPair u 12 g)=s := by
    funext n
    by_cases hn : n∈temps
    · simp [finish,hn,pub _ hn,s]
    · have ex (i : ℕ) (hi : i∈temps) : n≠i := fun eq => hn (eq ▸ hi)
      simp [finish,hn,u,putPair,Put,ex 10 (by decide),ex 11 (by decide),ex 12 (by decide),ex 13 (by decide)]
  exact (fetch vx fx).seq (right.seq (opPath.seq (clean.symm ▸ writeCell (a := a) vz (op.value f g))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
