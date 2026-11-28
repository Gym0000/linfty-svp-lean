import LinftySVP.Layered.Impl.Grid.Gram
import LinftySVP.Layered.Impl.Grid.MeshPass
import LinftySVP.Layered.Impl.Grid.Products
import LinftySVP.Layered.Impl.Grid.SampleRange
import LinftySVP.Layered.Impl.Grid.Sampler
import LinftySVP.Layered.Impl.Gamma.Attempt
import LinftySVP.Layered.Impl.Gamma.Arithmetic
import LinftySVP.Layered.Impl.Gamma.Digits
import LinftySVP.Layered.Impl.Gamma.InputSize

/-! Fixed text for both wire modes. All pointers are read or computed on
the machine. Buffers for the integer matrices, rank digits, floors and
products start at the input packet's break. -/

namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Structured Model Kit

namespace Machine
abbrev Reg := Fin 256
def sequence (ts : List Text) : Text := ts.foldr .seq .skip
def move (dst src : Reg) : Named.Op Reg := .add dst src 175

/-- The original basis starts one word later than in the Gamma packet. The
size scanner consumes its exact pair stream with this temporary base. -/
def entry : Ops := [.const 9 1,.const 10 0,.const 4 2,.add 5 0 4,.load 5 5,
  .mul 8 5 5,.mul 8 8 4,.add 8 8 4,.add 0 0 9]

def headers : Ops :=
  [.const 175 0,.const 176 1,.const 177 2,move 174 68,move 178 5,.mul 179 178 178,
   .add 180 0 176,.load 180 180,.add 181 0 177,.add 181 181 176,
   .mul 182 179 177,.add 182 181 182,.add 183 182 178,.add 183 183 177,
   .mul 184 179 177,.add 184 183 184,.load 187 1]

def readMesh : Ops :=
  [.add 200 184 177,.load 186 200,.add 200 200 176,.load 185 200]

/-- 43..50 match the established Gram kernel's buffers and headers. 193,
194 and 195 are disjoint n-word arrays after all four matrix buffers. -/
def layout : Ops :=
  [move 4 176,move 5 175,move 6 177,move 7 178,move 43 187,
   .add 44 43 179,.add 45 44 178,.add 46 45 179,.add 47 46 178,.add 48 47 179,
   .const 49 1,move 50 179,move 51 183,
   move 196 43,move 199 48,.add 193 48 179,.add 194 193 178,.add 195 194 178]

def factors : Ops :=
  [move 188 49,.mul 190 189 186,.mul 190 190 188,.mul 191 189 189,.mul 191 191 185]

def transposeRow : Text := sequence [
  block [move 203 201,move 204 178],
  .whilePos 204 (block [.load 206 200,.mul 206 206 190,.store 203 206,
    .add 200 200 176,.add 203 203 178,.sub 204 204 176]),
  block [.add 201 201 176,.sub 202 202 176]]

def coefficients : Text := .seq (block [move 200 45,move 201 199,move 202 178]) (.whilePos 202 transposeRow)

def sample : Text := sequence [
  coefficients,block [move 150 199,move 151 179,move 153 191],Period.code,
  block [move 5 178,move 68 174],SampleRange.code,block Sampler.setup,Leaf.Draw.code]

def digitInput : Ops := [move 5 178,.sub 7 239 176,move 15 193]
def floorInput : Ops :=
  [move 4 176,move 5 175,move 7 178,move 60 199,move 61 193,move 62 194]
def floorDivisions : Text := .seq (block [move 200 194,move 201 178])
  (.whilePos 201 (block [.load 202 200,.ediv 202 202 191,.store 200 202,
    .add 200 200 176,.sub 201 201 176]))

def copyGrid : Text := sequence [
  block [move 200 182,.add 201 184 177,.sub 201 201 182],
  .whilePos 201 (block [.load 202 200,.store 205 202,.add 200 200 176,
    .add 205 205 176,.sub 201 201 176]),
  block [.store 205 186,.add 205 205 176,.store 205 185,.add 205 205 176]]

def canonicalRow : Text := sequence [
  block [.load 20 200,.mul 20 20 186,.mul 20 20 188,.load 22 201,.mul 22 22 185,
    .sub 20 20 22,.mul 21 185 188],
  Gamma.Arithmetic.normalize,
  block [.store 205 22,.add 205 205 176,.store 205 23,.add 205 205 176,
    .add 200 200 176,.add 201 201 176,.sub 202 202 176]]

def publish : Text := sequence [
  block [.add 205 0 176,.store 205 175,.add 205 205 176],
  .ifPos 180 .skip copyGrid,
  block [move 200 193,move 201 195,move 202 178],.whilePos 202 canonicalRow,
  block [.sub 202 205 0,.sub 202 202 176,.store 0 202,.store 1 205]]

def success : Text := sequence [
  block digitInput,Gamma.Digits.code,block floorInput,Products.mv false,floorDivisions,
  block [move 60 196,move 61 194,move 62 195],Products.mv false,publish]

def sampled : Text := .seq sample (.ifPos 239 success (block Gamma.timeoutOps))

end Machine

/-- A singular intermediate basis can only be supplied by an unconstrained
selector. The zero-scalar branch still returns a bounded physical packet. -/
def code : Text := Machine.sequence [
  block Machine.entry,Gamma.InputSize.code,block [.sub 0 0 9],Gamma.Attempt.code,
  block Machine.headers,.ifPos 180 (block Machine.readMesh) MeshPass.code,
  block Machine.layout,Gram.clearBasis,Gram.products,block Machine.factors,
  .ifPos 191 Machine.sampled (block Gamma.timeoutOps)]

end LinftySVP.Layered.Main.Impl.Grid
