import LinftySVP.Layered.Impl.Merge.Sampler

/-! The five Merge parts and the two caller-owned guard wrappers. All addresses
and loop counts come from the incoming packet. Scratch between the input and
the child contains the saved registers, the suffix-count layers, the stable
bucket offsets, one ID per right occurrence, and the retained difference words. -/
namespace LinftySVP.Layered.Main.Impl.Merge
open Algorithm Structured Kit

namespace Machine
abbrev Reg := Fin 256
abbrev Op := Named.Op Reg

/- Registers 40 through 70 survive both guard calls, saved consecutively
starting at the parent packet's original break. -/
namespace Reg
abbrev dim : Reg := 40
abbrev vecSize : Reg := 41
abbrev capacity : Reg := 42
abbrev listCap : Reg := 43
abbrev budget : Reg := 44
abbrev fee : Reg := 45
abbrev setupCost : Reg := 46
abbrev trials : Reg := 47
abbrev coinNum : Reg := 48
abbrev coinDen : Reg := 49
abbrev coinBits : Reg := 50
abbrev rNum : Reg := 51
abbrev rDen : Reg := 52
abbrev bigNum : Reg := 53
abbrev bigDen : Reg := 54
abbrev leftPtr : Reg := 55
abbrev leftCount : Reg := 56
abbrev rightBase : Reg := 57
abbrev rightCount : Reg := 58
abbrev layers : Reg := 59
abbrev offsets : Reg := 60
abbrev ids : Reg := 61
abbrev output : Reg := 62
abbrev length : Reg := 63
abbrev childPtr : Reg := 64
abbrev setupPhase : Reg := 65
abbrev status : Reg := 66
abbrev boundCode : Reg := 67
abbrev reportCount : Reg := 68
abbrev rank : Reg := 69
abbrev rightPtr : Reg := 70
abbrev zero : Reg := 12
abbrev one : Reg := 13
abbrev two : Reg := 14
abbrev three : Reg := 15
end Reg
open Reg

def savedRegs : List Reg := (List.range 31).map fun i => Fin.ofNat 256 (40+i)
def constants : Ops := [.const zero 0,.const one 1,.const two 2,.const three 3]
def mov (dst src : Reg) : Op := .add dst src zero
def chain (xs : List Text) : Text := xs.foldr .seq .skip
def set (dst : Reg) (z : ℤ) : Text := .atom (.const dst z)
def countdown (counter : Reg) (body : Text) : Text :=
  .whilePos counter (.seq body (.atom (.sub counter counter one)))

/-- Consecutive multiplications for a dynamic natural exponent. The answer
and both input registers are distinct from scratch 212. -/
def power (dst base exponent : Reg) : Text :=
  .seq (block [.const dst 1,mov 212 exponent])
    (countdown 212 (.atom (.mul dst dst base)))

private def squares (dst scratch : Reg) : List Bool → Ops
  | [] => []
  | b::bs => (if b then [.mul dst dst scratch] else []) ++
    (if bs.isEmpty then [] else [.mul scratch scratch scratch]) ++ squares dst scratch bs

def literalPower (dst base : Reg) (e : ℕ) : Text :=
  block ([mov 213 base,.const dst 1] ++ squares dst 213 e.bits)

/-- Accumulate the bit length of an integer, including zero and negative words. -/
def addBits (dest src : Reg) : Text :=
  chain [block [mov 215 src,.sub 216 zero src],
    .ifPos 216 (.atom (mov 215 216)) .skip,
    .whilePos 215 (block [.add dest dest one,.ediv 215 215 two])]

def gcd (dst x y : Reg) : Text :=
  chain [block [mov 209 x,.sub 211 zero x,mov 210 y],
    .ifPos 211 (.atom (mov 209 211)) .skip,
    .whilePos 210 (block [.emod 211 209 210,mov 209 210,mov 210 211]),
    .atom (mov dst 209)]

/-- Size of the underlying tagged matrix, from n and the n² pairs of signed
numerator and positive denominator words. The stream starts at base+2. -/
def inputSizeCode : Text :=
  chain [block [.const 80 0,.add 81 0 two,.mul 82 dim dim],addBits 80 dim,
    block [.const 83 4,.mul 80 80 83,.add 80 80 two,.mul 83 82 three,.add 80 80 83,
      .mul 82 82 two,.const 84 0],
    countdown 82 (chain [block [.load 85 81,.add 81 81 one],addBits 84 85]),
    block [.mul 84 84 two,.add 80 80 84]]

/-- Q and H=2^h from the integer cross-products defining the rational depth
test. The two sides of the inequality are positive for represented inputs. -/
def height : Text :=
  chain [literalPower 83 dim 3,literalPower 84 dim 5,
    block [.add 85 dim one,.mul 84 84 85,.mul 84 84 83,.const 86 16,.mul 84 84 86,
      .add 85 83 one,.const 86 19,.const 87 20,.const 88 4,.sub 89 84 85],
    .whilePos 89 (block [.mul 84 84 86,.mul 85 85 87,.mul 88 88 two,.sub 89 84 85]),
    block [.add 84 dim two],literalPower 84 84 10,
    block [.mul 84 84 88,.const 89 1,.sub 85 84 89],
    .whilePos 85 (block [.mul 89 89 two,.sub 85 84 89])]

/-- Least integer k with 9^n ≤ 2^n k². The half-open binary search starts
at zero and at the valid upper endpoint 3^n. -/
def intensity : Text :=
  chain [power capacity three dim,block [.const 83 9],power 84 83 dim,power 85 two dim,
    block [.const 86 0,mov 87 capacity,.sub 90 87 86,.sub 90 90 one],
    .whilePos 90 (chain [block [.add 91 86 87,.ediv 91 91 two,.mul 92 91 91,
      .mul 92 92 85,.sub 92 84 92],.ifPos 92 (.atom (mov 86 91)) (.atom (mov 87 91)),
      block [.sub 90 87 86,.sub 90 90 one]]),
    literalPower 90 89 3,block [.mul 90 90 87,.mul listCap 89 89,.mul listCap listCap 90]]

/-- Registers 80, 88, 89, 90 hold S, Q, 2^h, N on entry. -/
def tariffs : Text :=
  chain [block [.add 91 dim 80,.add 91 91 one],literalPower fee 91 128,
    block [.const 92 (10^60),.mul fee fee 92],literalPower budget 89 8,
    block [.mul budget budget capacity,.mul budget budget fee,.add 92 80 one],literalPower 92 92 7,
    block [.const 93 10000,.mul 92 92 93,.add 93 88 one,.mul 92 92 93,.add 93 dim one,
      .mul 94 three 90,.mul 94 94 93,.add 94 94 93,.add 94 94 budget,.mul 94 92 94,
      .sub 94 94 one,.const trials 0],addBits trials 94,
    block [.const 94 20,.add trials trials dim,.add trials trials 94,.const 92 40,.const 93 19],
    power coinNum 92 dim,power coinDen 93 dim,
    block [.mul coinDen coinDen 90],gcd 94 coinNum coinDen,
    block [.ediv coinNum coinNum 94,.ediv coinDen coinDen 94,.sub 94 coinDen one,.const coinBits 0],
    addBits coinBits 94]

/-- The two input lists share the original packet. Skip the two n² matrices,
the gamma prime/lift/header, then read ell and the level from their wire slots. -/
def wireFields : Text :=
  chain [block [.mul 82 dim dim,.const 83 4,.mul 82 82 83,.add 82 82 dim,.add 82 82 83,
      .add 82 82 0,.load rNum 82,.add 82 82 one,.load rDen 82,.add 82 82 three,
      .load 83 82,.add 82 82 one,.load leftCount 82,.add leftPtr 82 one,
      .mul vecSize dim two,.mul 84 vecSize leftCount,.add 84 leftPtr 84,
      .load rightCount 84,.add rightBase 84 one],literalPower 84 dim 3,
    block [.add 85 84 one,.mul rNum rNum 85,.mul rDen rDen 84,.const 85 20,.const 86 19],
    countdown 83 (block [.mul rNum rNum 85,.mul rDen rDen 86]),
    block [.mul bigNum rNum 85,.mul bigDen rDen 86,.add setupCost capacity leftCount,
      .add setupCost setupCost rightCount,.add setupCost setupCost one,.mul setupCost setupCost fee]]

/-- Reserve the same page as childWindow. The actual table uses n+1 count
layers followed by starts, IDs and the increasing-order retained array. -/
def addresses : Text :=
  chain [block [.add 82 dim two],literalPower 82 82 94,
    block [.const 83 (8*32^14),.mul 82 82 83],literalPower 82 82 5,
    block [.const 83 4,.mul 83 83 dim,.const 84 16,.add 83 83 84,.mul 82 82 83,
      .add 83 dim 80,.add 83 83 two],literalPower 83 83 2048,
    block [.add 82 82 83,.mul 82 82 capacity,.load 84 1,.add childPtr 84 82,.const 85 31,
      .add layers 84 85,.add 85 dim one,.mul 85 85 capacity,.add offsets layers 85,
      .add ids offsets capacity,.add output ids rightCount]]

def startNonempty : Text := chain [block (constants ++ savedRegs.map (fun r => .const r 0) ++
    [.add 81 0 one,.load dim 81]),inputSizeCode,height,intensity,tariffs,wireFields,addresses,
    block [.const setupPhase 1,.const 4 1]]

/-- Addresses of both list lengths, computed without traversing the lists. -/
def probeLeft : Ops :=
  [.const one 1,.const two 2,.add 81 0 one,.load dim 81,.mul 82 dim dim,.const 83 4,
   .mul 82 82 83,.add 82 82 dim,.const 83 9,.add 82 82 83,.add 82 0 82,.load leftCount 82]
def probeRight : Ops :=
  [.add 83 82 one,.mul 84 dim two,.mul 84 84 leftCount,.add 83 83 84,.load rightCount 83]
def emptyReply : Ops :=
  [.const 4 0,.const 5 1,.const 3 0,.store 0 two,.add 81 0 one,.store 81 3,
   .add 81 81 one,.store 81 3,.add 81 81 one,.store 1 81]
def start : Text :=
  .seq (block probeLeft) (.ifPos leftCount
    (.seq (block probeRight) (.ifPos rightCount startNonempty (block emptyReply))) (block emptyReply))

/-- Compute the lexicographic base-three key into register 100. A left key uses
2-category in each coordinate. Equal boundary points stay in the lower class. -/
def key (ptr : Reg) (complement : Bool) : Text :=
  chain [block [mov 101 ptr,mov 102 dim,.const 100 0],
    countdown 102 (chain [block [.load 103 101,.add 101 101 one,.load 104 101,.add 101 101 one,
        .sub 105 zero 103],.ifPos 105 (.atom (mov 103 105)) .skip,
      block [.mul 103 103 three,.mul 103 103 bigDen,.mul 104 104 bigNum,
        .sub 105 103 104,.const 106 0],
      .ifPos 105 (chain [block [.const 106 1,.sub 105 105 104],
        .ifPos 105 (set 106 2) .skip]) .skip,
      block ((if complement then [.sub 106 two 106] else []) ++
        [.mul 100 100 three,.add 100 100 106])])]

def buildBuckets : Text :=
  chain [block [.sub 110 offsets capacity,mov 111 capacity,mov 112 110],
    countdown 111 (block [.store 112 zero,.add 112 112 one]),
    block [mov 111 rightCount,mov 113 rightBase],
    countdown 111 (chain [key 113 false,block [.add 112 110 100,.load 114 112,
      .add 114 114 one,.store 112 114,.add 113 113 vecSize]]),
    block [mov 111 capacity,mov 112 110,mov 113 offsets,.const 114 0],
    countdown 111 (block [.load 115 112,.add 114 114 115,.store 113 114,
      .add 112 112 one,.add 113 113 one]),
    block [mov 111 rightCount,.mul 113 rightCount vecSize,.add 113 113 rightBase],
    countdown 111 (chain [.atom (.sub 113 113 vecSize),key 113 false,
      block [.add 112 offsets 100,.load 114 112,.sub 114 114 one,.store 112 114,
        .add 114 ids 114,.sub 115 111 one,.store 114 115]])]

def layerRead : Ops :=
  [.add 116 110 114,.load 117 116,.add 116 113 114,.ediv 118 114 111,.emod 118 118 three]
def layerAdd : Ops := [.sub 119 116 111,.load 119 119,.add 117 117 119]
def layerWrite : Ops := [.store 116 117,.add 114 114 one]
def layerCell : Text := chain [block layerRead,.ifPos 118 (block layerAdd) .skip,block layerWrite]
def layerBegin : Ops := [.sub 113 110 capacity,.const 114 0,mov 115 capacity]
def layerNext : Ops := [mov 110 113,.mul 111 111 three]
def layerPass : Text :=
  chain [block layerBegin,countdown 115 layerCell,block layerNext]

/-- Incorporate one suffix coordinate per layer. Within a layer the preceding
cell at this stride has already been written whenever its ternary digit is positive. -/
def buildLayers : Text :=
  .seq (block [.sub 110 offsets capacity,.const 111 1,mov 112 dim]) (countdown 112 layerPass)

def firstCount : Ops :=
  [.add 116 110 112,.add 116 116 114,.load 117 116,.sub 118 117 113]
def secondCount : Ops :=
  [.sub 113 113 117,.add 112 112 111,.add 116 116 111,.load 117 116,.sub 118 117 113]
def thirdChild : Ops := [.sub 113 113 117,.add 112 112 111]

/-- Select a single compatible right occurrence by its current rank. The
bound suffix is shared by all three child counts. The right list is untouched. -/
def chooseChild : Text :=
  .seq (block firstCount) (.ifPos 118 .skip
    (.seq (block secondCount) (.ifPos 118 .skip (block thirdChild))))

def selectStart : Ops :=
  [mov 110 layers,mov 111 capacity,.const 112 0,mov 113 rank,mov 114 boundCode,mov 115 dim]
def descend : Ops := [.add 110 110 capacity,.ediv 111 111 three,.emod 114 114 111]
def selectBody : Text := chain [block descend,chooseChild]
def readId : Ops :=
  [.add 116 offsets 112,.load 116 116,.add 116 116 113,.add 116 ids 116,.load 116 116,
   .mul 116 116 vecSize,.add rightPtr rightBase 116]
def selectId : Text := chain [block selectStart,countdown 115 selectBody,block readId]

/-- Cross-products for x-y, x+y and the common positive denominator, in
registers 103, 104 and 105 respectively. Both cursors advance by two words. -/
def coordinate : Ops :=
  [.load 100 120,.load 101 121,.add 120 120 one,.add 121 121 one,.load 102 120,
   .load 105 121,.add 120 120 one,.add 121 121 one,.mul 100 100 105,.mul 101 101 102,
   .sub 103 100 101,.add 104 100 101,.mul 105 102 105]

/-- Half-open interval -num/den ≤ x/common < num/den, with integer comparisons. -/
def testBound (x num den : Reg) : Text :=
  chain [block [.mul 106 x den,.mul 107 num 105,.sub 108 106 107,.add 108 108 one],
    .ifPos 108 (set 3 0) .skip,
    block [.sub 108 zero 107,.sub 108 108 106],.ifPos 108 (set 3 0) .skip]

def geometry : Text :=
  chain [block [mov 120 leftPtr,mov 121 rightPtr,mov 122 dim,.const 3 1],
    countdown 122 (chain [block coordinate,testBound 103 rNum rDen,testBound 104 bigNum bigDen])]

/-- Prepare the independently certified high bank. The frozen sampler uses one
additional fair bit at a trial boundary and discards that bit. -/
def seedSampler : Ops :=
  [.const 240 49,.const 241 50,.const 242 47,.const 243 123] ++
    (List.range 12).map (fun i => .const (Fin.ofNat 256 (244+i)) 0) ++ [.const 123 0]

def readSampler : Text :=
  .ifPos 123 (chain [block [.const status 0,.sub 124 123 one,.sub 124 coinNum 124],
    .ifPos 124 (set 3 1) (set 3 0)]) (block [.const 3 0,.const status (-3)])

def retention : Text := chain [block seedSampler,Sampler.core,readSampler]

def appendDifference : Text :=
  chain [block [mov 120 leftPtr,mov 121 rightPtr,mov 122 dim,.mul 123 length vecSize,
      .add 123 output 123],
    countdown 122 (chain [block coordinate,gcd 106 103 105,
      block [.ediv 103 103 106,.ediv 105 105 106,.store 123 103,.add 123 123 one,
        .store 123 105,.add 123 123 one]]),.atom (.add length length one)]

def seek : Text :=
  chain [block [.const rank 0,.const reportCount 0,.const 4 0,mov 110 leftCount],
    .whilePos 110 (chain [key leftPtr true,block [mov boundCode 100,.add 111 layers 100,
        .load reportCount 111],
      .ifPos reportCount (block [.const 4 1,.const 110 0]) (block [.add leftPtr leftPtr vecSize,
        .sub leftCount leftCount one,mov 110 leftCount])])]

/-- The first guard reserves table construction and all left query starts. A
subsequent invocation reserves one fee before fetching its candidate ID. -/
def query : Text := .ifPos setupPhase (.atom (mov 25 setupCost)) (.atom (mov 25 fee))
def test : Text := .ifPos setupPhase (chain [buildBuckets,buildLayers,set 3 0])
  (chain [selectId,geometry,.ifPos 3 retention .skip])

def next : Text :=
  chain [block [.sub 24 zero status,.const 4 0,.const 5 0],
    .ifPos 24 .skip (.ifPos setupPhase (chain [set setupPhase 0,seek])
      (chain [block [.add rank rank one,.sub 24 reportCount rank],
        .ifPos 24 (set 4 1) (chain [block [.add leftPtr leftPtr vecSize,.sub leftCount leftCount one],seek])]))]

def finishNormal : Text :=
  chain [block [.sub 24 zero status,.add 20 0 one],
    .ifPos 24 (block [.store 0 one,.store 20 status,.add 20 20 one,.store 1 20])
      (chain [block [.mul 21 length vecSize,.add 22 21 two,.store 0 22,.store 20 zero,
        .add 20 20 one,.store 20 length,.add 20 20 one,mov 22 output],
        countdown 21 (block [.load 23 22,.store 20 23,.add 20 20 one,.add 22 22 one]),
        .atom (.store 1 20)])]

/-- The empty-input path has already published its packet. Every normal
loop exit sets register 5 to zero in next. -/
def finish : Text := .ifPos 5 .skip finishNormal

def spill (load : Bool) (rs : List Reg) : Ops := rs.flatMap fun r =>
  [if load then .load r 20 else .store 20 r,.add 20 20 one]

def save : Ops := spill false savedRegs
def restore : Ops := spill true savedRegs

/-- Input 25 carries the requested work fee. The child starts at the frozen
offset even when the parent window lives above the root. -/
def stage (listMode : Bool) : Text :=
  block ([.load 20 0,.add 20 20 0,.add 20 20 one] ++ save ++
    [.sub 20 childPtr one,.store 20 0,.store childPtr three,.add 20 childPtr one] ++
    (if listMode then [.store 20 one,.add 20 20 one,.store 20 length,.add 20 20 one,.store 20 listCap]
     else [.store 20 zero,.add 20 20 one,.store 20 budget,.add 20 20 one,.store 20 25]) ++
    [.add 20 20 one,.store 1 20,mov 7 childPtr,.const 8 0])

/-- Only the fixed bank ABI and the parked heap survive the child. In
particular the untested limit site must inspect the returned tag itself. -/
def resume : Ops := constants ++ [.load 20 0,.add 20 20 0,.add 20 20 one,.store 1 20] ++
  restore ++ [.add 20 childPtr one,.load status 20,.sub 21 zero status,.const 3 0]

def receiveBudget : Text := .seq (block resume)
  (.ifPos 21 .skip (block [.add 20 20 one,.load budget 20,.const 3 1]))
def receiveLimit : Text := .seq (block resume) (.ifPos 21 .skip appendDifference)

end Machine

def mergeStart := Machine.start
def mergeQuery := Machine.query
def mergeTest := Machine.test
def mergeNext := Machine.next
def mergeEnd := Machine.finish
def prepareMergeBudget := Machine.stage false
def receiveMergeBudget := Machine.receiveBudget
def prepareMergeLimit := Machine.stage true
def receiveMergeLimit := Machine.receiveLimit

structure Installed (s : Image) : Prop where
  start : s.part .mergeStart = mergeStart
  query : s.part .mergeQuery = mergeQuery
  test : s.part .mergeTest = mergeTest
  next : s.part .mergeNext = mergeNext
  finish : s.part .mergeEnd = mergeEnd
  prepareBudget : s.prepare .mergeBudget = prepareMergeBudget
  receiveBudget : s.receive .mergeBudget = receiveMergeBudget
  prepareLimit : s.prepare .mergeLimit = prepareMergeLimit
  receiveLimit : s.receive .mergeLimit = receiveMergeLimit

def code (s : Image) : Text :=
  let guardCall (site : Site) (prepare receive : Text) :=
    Named.Stmt.seq prepare (.seq (s.call site (s.part .guard)) receive)
  let budget := guardCall .mergeBudget prepareMergeBudget receiveMergeBudget
  let limit := guardCall .mergeLimit prepareMergeLimit receiveMergeLimit
  .seq mergeStart (.seq (.whilePos 4 (.seq mergeQuery (.seq budget
    (.seq (Image.whenLive (.seq mergeTest (Image.whenLive limit))) mergeNext)))) mergeEnd)

/-- Substitution leaves the two real enter/guard/leave texts in place. -/
theorem text_eq (s : Image) (own : Installed s) : s.text .merge = code s := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := own
  change Named.Stmt.seq (s.part .mergeStart) _ = _
  simp only [code,Image.invoke,a,b,c,d,e,f,g,h,i]

end LinftySVP.Layered.Main.Impl.Merge
