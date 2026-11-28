import LinftySVP.Layered.Impl.Kit

/-! Physical locations in the original terminal request. Both occurrence
lists retain their row-major coordinates, even if two rows have equal values. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model Kit

theorem vector_length {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem basis_length {n : ℕ} (B : RationalBasis n) : (wordsB B).length = 1+2*n*n := by
  simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,vector_length,Nat.mul_comm,Nat.add_comm]

def front {a : Input} (d : GridData a.n) (z : Vec a.n) :=
  wordsB a.B ++ gridWords d ++ wordsV z

def dataWords (n l r : ℕ) := (2*n)*(l+r)
def fixedWords (n : ℕ) := (2*n)*(2*n)+5*n+9

theorem front_length {a : Input} (d : GridData a.n) (z : Vec a.n) :
    (front (a := a) d z).length = (2*a.n)*(2*a.n)+3*a.n+7 := by
  simp [front,gridWords,gammaWords,wordsQ,vector_length,basis_length]
  ring

theorem payload_length {a : Input} (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (best : Candidate a.B) :
    (Request.terminal (a := a) d z xs ys best).payload.length =
      fixedWords a.n + dataWords a.n xs.length ys.length := by
  change ((front (a := a) d z ++ listWords xs ++ listWords ys) ++ wordsV best.val).length = _
  simp only [List.length_append,listWords_length,vector_length,front_length,fixedWords,dataWords]
  ring

def resultTag : Option Stop → ℤ
  | none => 0
  | some e => -((e.ctorIdx+1 : ℕ) : ℤ)

def resultWords {n : ℕ} {B : RationalBasis n} (v : SearchResult B) :=
  resultTag v.stop :: wordsV v.best.val

theorem result_encoding {n : ℕ} {B : RationalBasis n} (v : SearchResult B) :
    answerWords (fun _ : Unit => []) (match v.stop with | none => .ok () | some e => .error e) ++
      wordsV v.best.val = resultWords v := by
  cases v with | mk _ stop => cases stop <;> rfl

namespace Packet

def Stored (m : Memory) (p : ℕ) (ws : List ℤ) := ∀ i (hi : i < ws.length), m (p+i) = ws[i]

theorem left {m p} {xs ys : List ℤ} (h : Stored m p (xs++ys)) : Stored m p xs := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem_append_left hi)

theorem right {m p} {xs ys : List ℤ} (h : Stored m p (xs++ys)) :
    Stored m (p+xs.length) ys := by
  intro i hi
  have read := h (xs.length+i) (by simp; omega)
  simpa [Nat.add_assoc,List.getElem_append_right (show xs.length ≤ xs.length+i by omega)] using read

theorem head {m p z xs} (h : Stored m p (z::xs)) : m p = z := by
  have eqn := h 0 (by simp)
  change m (p+0) = z at eqn
  exact eqn

def leftPtr (w : Window) (n : ℕ) := w.ptr+1+((2*n)*(2*n)+3*n+7)
def rightPtr (w : Window) (n l : ℕ) := leftPtr w n+(1+2*n*l)
def bestPtr (w : Window) (n l r : ℕ) := rightPtr w n l+(1+2*n*r)

structure InputData (w : Window) (n l r : ℕ) (best : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  breakReg : m 1 = 257
  top : m 2 = w.hi
  size : m w.ptr = ((fixedWords n + dataWords n l r : ℕ) : ℤ)
  dimension : m (w.ptr+1) = n
  lhs : m (leftPtr w n) = l
  rhs : m (rightPtr w n l) = r
  brk : m 257 = ((bestPtr w n l r+2*n : ℕ) : ℤ)
  room : bestPtr w n l r+2*n ≤ w.hi
  words : Stored m (bestPtr w n l r) best

theorem read {a : Input} {d : GridData a.n} {z xs ys b w m}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m) :
    InputData w a.n xs.length ys.length (wordsV b.val) m := by
  let pref := front (a := a) d z
  let lx := listWords xs
  let ry := listWords ys
  have words : Stored m (w.ptr+1) (((pref++lx)++ry)++wordsV b.val) := data.word
  have xwords := right (left (left words))
  have ywords := right (left words)
  have endwords := right words
  have xp : w.ptr+1+pref.length = leftPtr w a.n := by rw [front_length]; rfl
  have yp : w.ptr+1+(pref++lx).length = rightPtr w a.n xs.length := by
    simp only [List.length_append, rightPtr, ← xp, Nat.add_assoc, lx,listWords_length]
  have bp : w.ptr+1+((pref++lx)++ry).length = bestPtr w a.n xs.length ys.length := by
    rw [List.length_append,← Nat.add_assoc,yp]
    simp [bestPtr,ry,listWords_length]
  rw [xp] at xwords
  rw [yp] at ywords
  rw [bp] at endwords
  have length := payload_length d z xs ys b
  have endAddr : w.ptr+(Request.terminal (a := a) d z xs ys b).payload.length+1 =
      bestPtr w a.n xs.length ys.length+2*a.n := by
    rw [length]
    unfold bestPtr rightPtr leftPtr fixedWords dataWords
    ring
  refine ⟨data.base,data.brkReg,data.top,?_,?_,head xwords,head ywords,
    endAddr ▸ data.brk,endAddr ▸ data.room,endwords⟩
  · rw [data.head,length]
  · exact head (left (left (left (left (left words)))))

theorem source_room (w : Window) (n l r : ℕ) :
    w.ptr+2 ≤ bestPtr w n l r := by
  unfold bestPtr rightPtr leftPtr
  omega

end Packet
end LinftySVP.Layered.Main.Impl.Terminal
