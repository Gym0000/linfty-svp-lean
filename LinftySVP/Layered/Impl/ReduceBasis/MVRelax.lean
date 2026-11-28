import LinftySVP.Layered.Impl.ReduceBasis.MVPop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel MVTrace

def u : R := 181
def lo : R := 182
def v : R := 184
def q : R := 188
def old : R := 190
def key : R := 191
def slot : R := 192
def oldWidth : R := 193
def improve : R := 194
def store : Text := seqs [op (.store slot two),op (.add old slot one),copyZ old trial]
def inspect : Text := seqs [Slots.entry slot key,op (.load flag slot),
  .ifPos flag (seqs [op (.add old slot one),coeffWidth old oldWidth,scoreCode target old,
    qlt q metric .skip (op (.const improve 0))]) .skip]
def body : Text := seqs [addZ trial u v,keyOf trial key,scoreCode target trial,block (qmov q metric),
  block [.const oldWidth 0,.const improve 1],ifLT key slots inspect (op (.const improve 0)),
  coeffWidth u 140,coeffWidth v 141,
  block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,
    .add widthArg widthArg oldWidth],charge,
  .ifPos improve (qle lo q store .skip) .skip]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
