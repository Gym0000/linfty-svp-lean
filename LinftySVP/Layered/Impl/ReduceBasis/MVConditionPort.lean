import LinftySVP.Layered.Impl.ReduceBasis.MVRank
import LinftySVP.Layered.Proofs.C5.Slide

/-! ABI requested of the reversed-dual preconditioner. Query records describe
the actual child basis and coefficients, as required by the frozen Run. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionPort
open Algorithm Structured Kit C5 ArrayKernel
open ArrayAudit (facts)

def changePtr : ℕ := 248
def queriesPtr : ℕ := 249
def queriesLen : ℕ := 250
def prefixCount : ℕ := 251

def readBasis (v : Memory) (p m d : ℕ) : Mat m d :=
  fun i j => Gram.wordRat v (p+2*(i.val*d+j.val))
def readChange (v : Memory) (d : ℕ) : Change d :=
  fun i j => v ((v changePtr).toNat+2*(j.val*d+i.val))
def readQuery (v : Memory) (p : ℕ) : C5.Query :=
  let m := (v p).toNat
  let d := (v (p+1)).toNat
  let bp := (v (p+2)).toNat
  let zp := (v (p+3)).toNat
  ⟨m,d,readBasis v bp m d,fun j => v (zp+j.val),(v (p+4)).toNat⟩
def decode (v : Memory) (d : ℕ) : Run (Change d) :=
  let p := (v queriesPtr).toNat
  ⟨readChange v d,(v ledger.val).toNat,
    (List.range (v queriesLen).toNat).map (fun j => readQuery v (p+5*j)),(v peak.val).toNat⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionPort
