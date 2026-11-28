import LinftySVP.Layered.Impl.ReduceBasis.MVFilter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words)

/-- The full row stride and the packed facet vector from the preceding rank
survive the whole child call. Every prefix is constructed exactly once. -/
def fullRank : R := 240
def saved : R := 241
def work : R := 242
def remaining : R := 243
def next : Text := seqs [block [inc rank,mov arena work],Layer.representatives,
  block [mov facets Enum.output,mov count Enum.length,.mul aux count rank,.add arena facets aux],
  Filter.body,block [mov facets saved,mov count Enum.length],
  times 244 245 count (seqs [block [.mul aux 244 rank,.add 246 Enum.output aux,.add 247 facets aux],
    copyZ 247 246]),op (dec remaining)]
def body : Text := seqs [block [mov fullRank rank,mov saved arena],powerTwo fullRank 248,
  block [.mul aux 248 rank,.add aux aux aux,.add work saved aux,mov remaining rank,
    .const rank 0,mov facets saved,.const count 0,inc ledger],
  .whilePos remaining next,block [mov Enum.output facets,mov Enum.length count]]

def seed {m d} (p : ℕ) (B : Mat m d) : Words :=
  let s := putAt (putAt ∅ 160 [m,d,2*d]) 164 [p,0,0,0,p+2*m*d]
  putAt s p (basisData B)
def limit (p m d : ℕ) :=
  let n := 2^d
  let a := p+2*m*d+2*n*d
  max (Layer.top a m d n) (Layer.scratch a m d n+n*d+Filter.footprint d n)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def best : R := 144
def winner : R := 146
def candidate : R := 147
def take : Text := block (qmov best metric ++ [mov winner candidate])
def step : Text := seqs [block [.mul aux 148 rank,.add candidate facets aux],scoreCode zero candidate,
  coeffWidth candidate 139,op (.add widthArg wb 139),charge,
  .ifPos winner (qlt metric best take .skip) take]
def body : Text := seqs [op (.const winner 0),times 148 149 count step]
def prepared : Text := start (seqs [Rank.body,basisWidth,body])

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
