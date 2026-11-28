import LinftySVP.Layered.Impl.ReduceBasis.MVRankResult
import LinftySVP.Layered.Impl.ReduceBasis.SlidePort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit C5 Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def widthArg {m d} (B : Mat m d) (U : Change d) :=
  let C := applyChange B U
  width B + width C + width (intMatrixRat U) + zwidth (svpPrepared C).out

theorem prepared_noCalls {m d} (B : Mat m d) : (svpPrepared B).calls=[] := by
  rw [Pick.prepared_model]

/-- The only persistent history is produced by preparation. The local ledger
adds the prepared SVP and the transport fee even when their answer is zero. -/
theorem fields {m d} (B : Mat m d) (s : Run (Change d)) :
    let t := svpPrepared (applyChange B s.out)
    let w := widthArg B s.out
    mappedSVP B s = ⟨s.out.mulVec t.out, s.localOps+t.localOps+arithmeticFee w,
      s.calls, max (max s.peak t.peak) w⟩ := by
  simp only [mappedSVP, C5.ArithmeticProof.matRead, Bind.bind, Pure.pure, paid, arithmetic,
    prepared_noCalls, List.append_nil, Nat.add_zero, Nat.max_zero, Nat.add_assoc, max_assoc, widthArg]

theorem pooled {m d} (o : Oracle) (B : Mat m d) (s : Run (Change d))
    (model : o B=mappedSVP B s) :
    (query o B).work = s.work+(svpPrepared (applyChange B s.out)).work+
      arithmeticFee (widthArg B s.out)+arithmeticFee (width B+zwidth (o B).out) := by
  rw [(SlideOracle.query_fields o B).2.2.1,model,fields]
  simp only [Run.work,prepared_noCalls,List.map_nil,List.sum_nil,Nat.add_zero]
  unfold widthArg
  omega

def shortArgs {m r} (D : Mat m r) : SlidePort.Args m r := {basis := D, k := half r}

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
