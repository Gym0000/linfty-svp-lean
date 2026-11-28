import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileVec

/-! Polynomial digit algorithms, each using only existing RAM instructions. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary.Machine Block

def zeroFill (s : ℕ) : Block :=
  set 315 0 ⋙ set 316 0 ⋙
  loop (less 317 315 (len s))
    (add 318 (ptr s) 315 ⋙ store 318 1 316 ⋙ inc 315) (ar 317)

def product (x y z : ℕ) : Block :=
  add 319 (len x) (len y) ⋙ inc 319 ⋙ allocate z 319 ⋙ zeroFill z ⋙ set 320 0 ⋙
  loop (less 321 320 (len x))
    (getDigit 322 x 320 ⋙ set 323 0 ⋙ set 324 0 ⋙
     loop (less 325 323 (len y))
       (getDigit 326 y 323 ⋙ add 327 320 323 ⋙ add 327 (ptr z) 327 ⋙
        load 328 327 1 ⋙ mul 329 322 326 ⋙ add 329 329 328 ⋙ add 329 329 324 ⋙
        raw [.mod (ar 328) (ar 329) (ar 137), .div (ar 324) (ar 329) (ar 137)]
          (by simp [Program.Deterministic]) ⋙ store 327 1 328 ⋙ inc 323) (ar 325) ⋙
     add 327 320 (len y) ⋙ add 327 (ptr z) 327 ⋙ store 327 1 324 ⋙ inc 320)
    (ar 321) ⋙ normalize z

def shiftIn (x bit z : ℕ) : Block :=
  mov 330 (len x) ⋙ inc 330 ⋙ allocate z 330 ⋙
  mov 331 (ptr z) ⋙ store 331 1 bit ⋙ inc 331 ⋙ set 332 0 ⋙
  loop (less 333 332 (len x))
    (add 334 (ptr x) 332 ⋙ load 335 334 1 ⋙ store 331 1 335 ⋙
      inc 331 ⋙ inc 332) (ar 333) ⋙ normalize z

/-- Restoring division. Slots 20--22 hold successive remainders. -/
def quotientRemainder (remainder : Bool) (x y z : ℕ) : Block :=
  branch (ar (len y))
    (mov 340 (len x) ⋙ allocate z 340 ⋙ zeroFill z ⋙ literal 20 0 ⋙
     loop (mov 341 340)
       (dec 340 ⋙ getDigit 342 x 340 ⋙ shiftIn 20 342 21 ⋙
        compare 21 y ⋙ branch (ar 314)
          (assign 20 21 ⋙ set 343 0)
          (addSub true 21 y 22 ⋙ assign 20 22 ⋙ set 343 1) ⋙
        add 344 (ptr z) 340 ⋙ store 344 1 343) (ar 341) ⋙
     (if remainder then assign z 20 else normalize z))
    (if remainder then assign z x else literal z 0)

def arithmetic (op : Sim.Arithmetic) : Block :=
  match op with
  | .add => addSub false 0 1 2 ⋙ slice false 2 2
  | .addCarry => addSub false 0 1 2 ⋙ slice true 2 2
  | .sub => addSub true 0 1 2
  | .mul => product 0 1 2 ⋙ slice false 2 2
  | .mulHigh => product 0 1 2 ⋙ slice true 2 2
  | .div => quotientRemainder false 0 1 2
  | .mod => quotientRemainder true 0 1 2
  | .lt => compare 0 1 ⋙ number 2 314

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
