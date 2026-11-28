import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileBlock

/-! Append-only binary vectors. Descriptors hold pointers and digit counts;
virtual values are not decoded into physical words for arithmetic. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine Block

def ptr (s : ℕ) : ℕ := 200 + 2 * s
def len (s : ℕ) : ℕ := 201 + 2 * s
def assign (d s : ℕ) : Block := mov (ptr d) (ptr s) ⋙ mov (len d) (len s)

/-- Frontier 112 counts lane-one cells, including allocated zero digits. -/
def allocate (s n : ℕ) : Block :=
  mov (ptr s) 112 ⋙ mov (len s) n ⋙ add 112 112 n

def literal (s n : ℕ) : Block :=
  mov (ptr s) 112 ⋙ set (len s) n.bits.length ⋙
  n.bits.foldr (fun b rest =>
    set 300 (if b then 1 else 0) ⋙ store 112 1 300 ⋙ inc 112 ⋙ rest)
    (raw [] (by simp [Program.Deterministic]))

/-- Convert a native length or loop index, never a virtual word value. -/
def number (s r : ℕ) : Block :=
  mov (ptr s) 112 ⋙ set (len s) 0 ⋙ mov 300 r ⋙
  loop (mov 301 300)
    (raw [.mod (ar 302) (ar 300) (ar 137), .div (ar 300) (ar 300) (ar 137)]
      (by simp [Program.Deterministic]) ⋙
     store 112 1 302 ⋙ inc 112 ⋙ inc (len s)) (ar 301)

def normalize (s : ℕ) : Block :=
  loop (set 300 0 ⋙ branch (ar (len s))
    (add 301 (ptr s) (len s) ⋙ dec 301 ⋙ load 302 301 1 ⋙
      raw [.lt (ar 300) (ar 302) oneReg] (by simp [Program.Deterministic]))
    (raw [] (by simp [Program.Deterministic])))
    (dec (len s)) (ar 300)

def getDigit (d s index : ℕ) : Block :=
  less 304 index (len s) ⋙ branch (ar 304)
    (add 303 (ptr s) index ⋙ load d 303 1) (set d 0)

def maxLength (r x y : ℕ) : Block :=
  mov r (len x) ⋙ less 301 (len x) (len y) ⋙
    branch (ar 301) (mov r (len y)) (raw [] (by simp [Program.Deterministic]))

/-- Full addition, or subtraction with a borrow test for truncation at zero. -/
def addSub (subtract : Bool) (x y z : ℕ) : Block :=
  maxLength 310 x y ⋙ inc 310 ⋙ allocate z 310 ⋙ set 311 0 ⋙ set 312 0 ⋙
  loop (less 313 311 310)
    (getDigit 305 x 311 ⋙ getDigit 306 y 311 ⋙
     (if subtract then
       add 307 305 137 ⋙ sub 307 307 306 ⋙ sub 307 307 312 ⋙
       raw [.mod (ar 308) (ar 307) (ar 137),
         .div (ar 312) (ar 307) (ar 137), .sub (ar 312) oneReg (ar 312)]
         (by simp [Program.Deterministic])
      else add 307 305 306 ⋙ add 307 307 312 ⋙
       raw [.mod (ar 308) (ar 307) (ar 137), .div (ar 312) (ar 307) (ar 137)]
         (by simp [Program.Deterministic])) ⋙
     add 309 (ptr z) 311 ⋙ store 309 1 308 ⋙ inc 311) (ar 313) ⋙
  (if subtract then branch (ar 312) (set (len z) 0) (normalize z) else normalize z)

/-- Higher differing digits override lower ones. Result register 314 is Boolean. -/
def compare (x y : ℕ) : Block :=
  maxLength 310 x y ⋙ set 311 0 ⋙ set 314 0 ⋙
  loop (less 313 311 310)
    (getDigit 305 x 311 ⋙ getDigit 306 y 311 ⋙
     less 307 305 306 ⋙ branch (ar 307) (set 314 1)
       (less 307 306 305 ⋙ branch (ar 307) (set 314 0)
         (raw [] (by simp [Program.Deterministic]))) ⋙ inc 311) (ar 313)

def slice (high : Bool) (x z : ℕ) : Block :=
  assign z x ⋙
  (if high then
    less 300 (len z) 131 ⋙ branch (ar 300) (set (len z) 0)
      (add (ptr z) (ptr z) 131 ⋙ sub (len z) (len z) 131)
   else less 300 131 (len z) ⋙ branch (ar 300) (mov (len z) 131)
      (raw [] (by simp [Program.Deterministic]))) ⋙ normalize z

/-- Only lengths known to fit are decoded by this native accumulation loop. -/
def decode (s r : ℕ) : Block :=
  set r 0 ⋙ mov 310 (len s) ⋙
  loop (mov 313 310)
    (dec 310 ⋙ add 303 (ptr s) 310 ⋙ load 305 303 1 ⋙
      add r r r ⋙ add r r 305) (ar 313)

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
