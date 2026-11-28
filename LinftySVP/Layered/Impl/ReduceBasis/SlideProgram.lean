import LinftySVP.Layered.Impl.ReduceBasis.SlideCalls
import LinftySVP.Layered.Impl.ReduceBasis.SlideHead
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourDecision
import LinftySVP.Layered.Impl.ReduceBasis.SlideSweep
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelPaid
import LinftySVP.Layered.Impl.ReduceBasis.CompletionInWindow

/-! Fixed frame programs for the selected C5 slide. All pointer, rank, fuel,
table, ledger and score operations below are instructions. Text specialization
chooses only the oracle instruction sequence, never a matrix or a result. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideProgram
open Algorithm Structured Kit ArrayKernel C5
open MV (seqs op)
open SlideWorkspace (get put set move subNat)
open SlideCalls (rows rank B U z k origin len dualFlag fuel output cursor localOps peak descriptor data count
  changed zeroSlot oneSlot beginCode enterNested matrix compactSquare pairVector invoke fee basisSize coeffSize ask)

def install : Text := seqs [
  beginCode,subNat 18 rank oneSlot,compactSquare 19 rank,matrix 20 rank rank,matrix 21 rows rank,
  matrix 22 rows 18,matrix 23 18 18,matrix 24 rank rank,
  get rank 50,get z 51,get 19 52,Completion.code,SlideMatrices.transfer true rank rank 19 20,
  SlideMatrices.applyChange rows rank B 20 21,SlideMatrices.blockMatrix rows rank 21 oneSlot 18 22,
  fee [basisSize rows rank B,coeffSize rank z,basisSize rows rank 21,basisSize rows 18 22,basisSize rank rank 20],
  SlideMatrices.lll rows 18 22 23,SlideMatrices.embedCombine rank 20 oneSlot 18 23 24,
  SlideMatrices.tidy rows rank B 24 output]

def primal {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,ask s rows rank B 18,invoke install [(rows,rows),(rank,rank),(B,B),(z,18),(output,output)]]

def dualMove {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,matrix 18 rows rank,matrix 19 rank rank,matrix 20 rank rank,matrix 21 rows rank,
  matrix 22 rank rank,matrix 23 rank rank,
  SlideMatrices.dual true rows rank B 18,fee [basisSize rows rank B,basisSize rows rank 18],
  invoke (primal s) [(rows,rows),(rank,rank),(B,18),(output,19)],
  SlideMatrices.returnDual rank 19 20,SlideMatrices.applyChange rows rank B 20 21,
  fee [basisSize rows rank 21,basisSize rank rank 19,basisSize rank rank 20],
  SlideMatrices.lll rows rank 21 22,SlideMatrices.combine rank 20 22 23,SlideMatrices.tidy rows rank B 23 output]

def moveAt {o : Oracle} (s : SlideOracle.Interface o) : Text :=
  let args := [(rows,rows),(rank,len),(B,19),(output,20)]
  seqs [enterNested,matrix 18 rows rank,matrix 19 rows len,matrix 20 len len,matrix 21 rank rank,
    SlideMatrices.applyChange rows rank B U 18,SlideMatrices.blockMatrix rows rank 18 origin len 19,
    fee [basisSize rows rank B,basisSize rows rank 18,basisSize rows len 19,basisSize rank rank U],
    get dualFlag 140,.ifPos 140 (invoke (dualMove s) args) (invoke (primal s) args),
    SlideMatrices.embedCombine rank U origin len 20 21,SlideMatrices.tidy rows rank B 21 output]

/-- Sweep controls 4–7 are restored across the entire move transaction.
The current change lives in the caller's output table. -/
def sweepMove {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  put 18 6,put 19 7,invoke (moveAt s) [(rows,rows),(rank,rank),(B,B),(U,output),
    (origin,18),(len,19),(dualFlag,zeroSlot),(output,output)]]

def primalSweep {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,SlideMatrices.copyMat rank rank U output,get rank 4,get k 5,SlideSweep.code (sweepMove s)]

def tour {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,subNat 18 rank k,matrix 19 rank rank,matrix 20 rank rank,matrix 21 rows rank,matrix 22 rows rank,
  pairVector 23 rank,pairVector 24 rank,
  invoke (primalSweep s) [(rows,rows),(rank,rank),(B,B),(U,U),(k,k),(output,19)],
  invoke (moveAt s) [(rows,rows),(rank,rank),(B,B),(U,19),(origin,oneSlot),(len,18),(dualFlag,oneSlot),(output,20)],
  SlideMatrices.applyChange rows rank B 19 21,SlideMatrices.applyChange rows rank B 20 22,
  fee [basisSize rows rank 21,basisSize rows rank 22],SlideMatrices.squares rows rank 21 23,SlideMatrices.squares rows rank 22 24,
  get 23 170,get 24 171,get 18 172,get rank 161,SlideTour.decision,put changed 9,
  .ifPos 9 (SlideMatrices.copyMat rank rank 20 output) (SlideMatrices.copyMat rank rank 19 output)]

def oneTour {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  put localOps 216,invoke (tour s) [(rows,rows),(rank,rank),(B,B),(U,output),(k,k),(output,output)] true,get localOps 216]

def slideLoop {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,SlideMatrices.copyMat rank rank U output,get fuel 8,get localOps 216,SlideFuel.code (oneTour s),put localOps 216]

def slide {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,SlideMatrices.volume rows rank B k 18 19,fee [basisSize rows rank B,SlideWorkspace.addSlot 50 50 19],
  SlideMatrices.identity rank output,
  invoke (slideLoop s) [(rows,rows),(rank,rank),(B,B),(U,output),(k,k),(fuel,18),(output,output)]]

def shortVia {o : Oracle} (s : SlideOracle.Interface o) : Text := seqs [
  enterNested,matrix 18 rank rank,matrix 19 rows rank,matrix 20 rows k,
  invoke (slide s) [(rows,rows),(rank,rank),(B,B),(k,k),(output,18)],
  SlideMatrices.applyChange rows rank B 18 19,SlideMatrices.blockMatrix rows rank 19 zeroSlot k 20,
  ask s rows k 20 21,fee [basisSize rows rank B,basisSize rows rank 19,basisSize rows k 20,
    basisSize rank rank 18,coeffSize k 21],
  get rank 161,get k 163,get 18 164,get 21 165,get output 166,SlideHead.code]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideProgram
