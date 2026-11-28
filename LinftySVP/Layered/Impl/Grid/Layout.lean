import LinftySVP.Layered.Impl.Grid.Program

namespace LinftySVP.Layered.Main.Impl.Grid.Layout
open Algorithm Structured Model Kit

def tag : Mode → ℤ | .root => 0 | .shift => 1
def suffix {n} (mode : Mode) (d : GridData n) :=
  match mode with | .root => [] | .shift => wordsQ d.delta

def payload {n} (B : RationalBasis n) (mode : Mode) (d : GridData n) :=
  [tag mode] ++ wordsB B ++ gammaWords d.gamma ++ wordsQ d.ell ++ suffix mode d

theorem root_payload (a : Input) (g : Model.Gamma a.n) (ell : ℚ) :
    (Request.root (a := a) g ell).payload = payload a.B .root (rootData a.B g ell) := by
  simp [Request.payload,payload,suffix,tag,rootData]

theorem shift_payload (a : Input) (d : GridData a.n) :
    (Request.shift (a := a) d).payload = payload a.B .shift d := by
  simp [Request.payload,payload,gridWords,suffix,tag,List.append_assoc]

def Read (m : Memory) (p : ℕ) (xs : List ℤ) := ∀ i (h : i < xs.length), m (p+i) = xs[i]

theorem Read.append {m p xs ys} (h : Read m p (xs++ys)) :
    Read m p xs ∧ Read m (p+xs.length) ys := by
  constructor
  · intro i hi; exact (h i (by simp; omega)).trans (List.getElem_append_left hi)
  · intro i hi
    have v := h (xs.length+i) (by simp [hi])
    simp only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i),Nat.add_sub_cancel_left] at v
    simpa only [Nat.add_assoc] using v

theorem Read.cons {m p x xs} (h : Read m p (x::xs)) : m p=x ∧ Read m (p+1) xs := by
  have s := Read.append (xs := [x]) h
  exact ⟨s.1 0 (by simp),s.2⟩

def gammaBase (w : Window) (n : ℕ) := w.ptr+3+2*n*n
def matrixBase (w : Window) (n : ℕ) := gammaBase w n+n+2
def scaleBase (w : Window) (n : ℕ) := matrixBase w n+2*n*n
def scratch {n} (w : Window) (B : RationalBasis n) (mode : Mode) (d : GridData n) :=
  w.ptr+(payload B mode d).length+1

/-- These addresses are computed by Machine.headers. The original and
reduced matrices are stored row-major as canonical rational pairs. -/
structure View {n} (w : Window) (B : RationalBasis n) (mode : Mode) (d : GridData n) (m : Memory) : Prop where
  modeWord : m (w.ptr+1)=tag mode
  dimension : m (w.ptr+2)=(n:ℤ)
  original : Read m (w.ptr+3) (Gamma.InputSize.fractionWords B)
  modulus : m (gammaBase w n)=(d.gamma.p:ℤ)
  lift : Read m (gammaBase w n+1) (List.ofFn fun i => (d.gamma.u i:ℤ))
  basis : Read m (matrixBase w n) (Gamma.InputSize.fractionWords d.gamma.basis)
  scale : Read m (scaleBase w n) (wordsQ d.ell)
  mesh : Read m (scaleBase w n+2) (suffix mode d)
  brk : m 257=(scratch w B mode d:ℕ)

theorem read {n w mode m} (B : RationalBasis n) (d : GridData n)
    (data : PacketData w (payload B mode d) m) : View w B mode d m := by
  let u := List.ofFn fun i => (d.gamma.u i : ℤ)
  let xs := Gamma.InputSize.fractionWords B
  let ys := Gamma.InputSize.fractionWords d.gamma.basis
  have xf : xs.length=2*n*n := Gamma.InputSize.fraction_length B
  have yf : ys.length=2*n*n := Gamma.InputSize.fraction_length d.gamma.basis
  have uf : u.length=n := List.length_ofFn
  have form : payload B mode d = tag mode :: (n:ℤ) :: (xs ++ ((d.gamma.p:ℤ) :: (u ++ ((n:ℤ) ::
      (ys ++ (wordsQ d.ell ++ suffix mode d)))))) := by
    simp [payload,gammaWords,wordsB,Gamma.InputSize.fractionWords,xs,ys,u,List.append_assoc]
  have raw : Read m (w.ptr+1) (payload B mode d) := data.word
  rw [form] at raw
  obtain ⟨flag,rest⟩ := Read.cons raw
  obtain ⟨dim,tail⟩ := Read.cons rest
  have at3 : w.ptr+1+1+1 = w.ptr+3 := by omega
  rw [at3] at tail
  obtain ⟨original,rg⟩ := Read.append tail
  have gp : w.ptr+3+xs.length = gammaBase w n := by simp [gammaBase,xf]
  rw [gp] at rg
  obtain ⟨prime,digits⟩ := Read.cons rg
  obtain ⟨vec,rr⟩ := Read.append digits
  obtain ⟨_,pairs⟩ := Read.cons rr
  have bp : gammaBase w n+1+u.length+1 = matrixBase w n := by simp [matrixBase,uf]; omega
  rw [bp] at pairs
  obtain ⟨matrix,sc⟩ := Read.append pairs
  have atScale : matrixBase w n+ys.length=scaleBase w n := by simp [scaleBase,yf]
  rw [atScale] at sc
  obtain ⟨ell,offset⟩ := Read.append sc
  exact ⟨flag,dim,original,prime,vec,matrix,ell,offset,data.brk⟩

theorem room {w : Window} {a : Input} {mode d} {k : ℕ} (hk : 1 ≤ k)
    (fits : sized w a k (payload a.B mode d)) :
    scratch w a.B mode d+4*(a.n*a.n)+5*a.n ≤ w.hi := by
  have pad := packet_capacity a.n a.S
  have pageRoom := Nat.le_mul_of_pos_left (page a.n a.S) hk
  have total := fits.1
  unfold packetPadding at pad
  unfold scratch
  omega

end LinftySVP.Layered.Main.Impl.Grid.Layout
