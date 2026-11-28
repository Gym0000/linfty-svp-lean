import LinftySVP.Layered.Impl.Terminal.FuelPath
import LinftySVP.Layered.Impl.Candidate

/-! C2 denominator and scaling passes for a terminal proposal whose words
may exceed its frozen payload allowance. The original loops retain their
dimension-only instruction bound in a word envelope chosen from their input. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit
open Candidate Candidate.IntegerPreimage
open Implementation.MatrixParsing (matrixValues matrixValues_length)
open private Path UpdateRegs Ratio Ratio.small Ratio.ofRat
  updateWords proposedAt incumbentAt update_word_count Coordinates
  vector_coordinates read_update_new ReadWords Coordinates.keep from LinftySVP.Layered.Impl.Candidate
open private entryEnd Workspace normalizationCells
  clearFractions cleared commonDen
  matrixDen denominator_product workspace_capacity
  matrixRead den_positive denCells scaled_array
  scaleCells scaleScratch from LinftySVP.Layered.Impl.Candidate

theorem normalize {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (work : Workspace w a.n (entryEnd w (updateWords a b v)) m) (size : sized w a 2 (updateWords a b v))
    {T E : ℕ} (matSmall : ∀ q ∈ matrixValues a.B, Ratio.small T (Ratio.ofRat q))
    (vecSmall : ∀ q ∈ List.ofFn v, Ratio.small T (Ratio.ofRat q))
    (denCap : commonDen a v ≤ 2^E) (width : T+E+1 ≤ (w.env 0).width) :
    let p := entryEnd w (updateWords a b v)
    Path w (normalizationCells p a.n) clearFractions m (19*(a.n*a.n+a.n)+22)
      (fun u => ReadWords u p ((matrixValues a.B).map (cleared (commonDen a v))) ∧
        ReadWords u (p+a.n*a.n) ((List.ofFn v).map (cleared (commonDen a v)))) := by
  let p := entryEnd w (updateWords a b v)
  let mat := matrixValues a.B
  let vec := List.ofFn v
  let raw := w.ptr+3
  let cand := proposedAt w a
  have above := w.above
  have endAt : p = cand+2*a.n := by
    dsimp [p,cand,entryEnd,proposedAt,incumbentAt]
    rw [update_word_count]
    omega
  have mlen : mat.length = a.n*a.n := matrixValues_length _
  have vlen : vec.length = a.n := List.length_ofFn
  have aroom : p+4*(a.n*a.n)+2*a.n ≤ w.hi := workspace_capacity a size
  have rawEnd : raw+2*mat.length ≤ p := by
    rw [mlen,endAt]
    unfold raw cand proposedAt incumbentAt
    omega
  have atV : 257 ≤ cand := by unfold cand proposedAt incumbentAt; omega
  have vFit : cand+2*vec.length ≤ p := by rw [endAt,vlen]
  have rawRead : Coordinates m raw 2 mat := matrixRead data
  have vecRead : Coordinates m cand 2 vec := vector_coordinates v (read_update_new data)
  have ca : 1*(mat.map Rat.den).prod ≤ 2^E := by
    rw [Nat.one_mul]
    exact (Nat.le_mul_of_pos_right _ (den_positive vec)).trans denCap
  have wd : max T E+1 ≤ (w.env 0).width :=
    (Nat.add_le_add_right (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) 1).trans width
  obtain ⟨u,k,denB,hk,fu,pd⟩ := denominator_product mat 51 50 (Workspace.raw work) (mlen.symm ▸ (Workspace.square work))
    (by decide) (UpdateRegs.one regs) (UpdateRegs.zero regs) (UpdateRegs.two regs) (Workspace.den work) rawRead (by change 257 ≤ w.ptr+3; omega)
    (by omega) (by rw [mlen]; omega) (fun q h => (matSmall q h).2) ca wd
  have keep (q : ℕ) (h : q ≤ 48) : u q = m q := fu q (by simp [denCells]; omega)
  have vc' := Coordinates.keep vecRead fu (by intro i h; simp [denCells]; omega)
  have Bden : u 49 = matrixDen a := by simpa [matrixDen,mat] using pd
  obtain ⟨t,l,denV,hl,ft,fullDen⟩ := denominator_product vec 39 7
    ((keep 39 (by decide)).trans (UpdateRegs.proposed regs)) ((keep 7 (by decide)).trans (vlen.symm ▸ (UpdateRegs.dim regs)))
    (by decide) ((keep 4 (by decide)).trans (UpdateRegs.one regs)) ((keep 5 (by decide)).trans (UpdateRegs.zero regs))
    ((keep 6 (by decide)).trans (UpdateRegs.two regs)) Bden vc' atV (by omega) (by rw [vlen]; omega)
    (fun q h => (vecSmall q h).2) denCap wd
  have frame := fu.trans ft
  have rawNow := Coordinates.keep rawRead frame (by intro i h; dsimp [raw]; simp [denCells]; omega)
  have keep' (x : ℕ) (h : x ∉ denCells) : t x = m x := frame x h
  obtain ⟨x,e,scaleB,he,fx,matOut⟩ := scaled_array mat 51 43 50 (by decide) (by decide) (by decide)
    ((keep' 51 (by decide)).trans (Workspace.raw work)) ((keep' 43 (by decide)).trans (Workspace.mat work))
    ((keep' 50 (by decide)).trans (mlen.symm ▸ (Workspace.square work)))
    ((keep' 4 (by decide)).trans (UpdateRegs.one regs)) ((keep' 6 (by decide)).trans (UpdateRegs.two regs))
    ((keep' 5 (by decide)).trans (UpdateRegs.zero regs)) fullDen rawNow (by change 257 ≤ w.ptr+3; omega)
    rawEnd (by rw [mlen]; omega) matSmall denCap width
  have hroom : 257 ≤ p := by rw [endAt]; omega
  have stable (r : ℕ) (lo : r ≤ 49) : x r = t r := fx r (by simp [scaleCells,scaleScratch]; omega)
  have rv := Coordinates.keep (Coordinates.keep vecRead frame (by intro i h; simp [denCells]; omega)) fx (by
    intro i h
    simp [scaleCells,scaleScratch]
    have q : cand+i*2+1 < p := by rw [endAt]; rw [vlen] at h; omega
    omega)
  obtain ⟨z,j,scaleV,hj,fz,vecOut⟩ := scaled_array vec 39 44 7 (by decide) (by decide) (by decide)
    (((stable 39 (by decide)).trans (keep' 39 (by decide))).trans (UpdateRegs.proposed regs))
    (((stable 44 (by decide)).trans (keep' 44 (by decide))).trans (Workspace.vector work))
    (((stable 7 (by decide)).trans (keep' 7 (by decide))).trans (vlen.symm ▸ (UpdateRegs.dim regs)))
    (((stable 4 (by decide)).trans (keep' 4 (by decide))).trans (UpdateRegs.one regs))
    (((stable 6 (by decide)).trans (keep' 6 (by decide))).trans (UpdateRegs.two regs))
    (((stable 5 (by decide)).trans (keep' 5 (by decide))).trans (UpdateRegs.zero regs))
    ((stable 49 (by decide)).trans fullDen) rv atV (by omega) (by rw [vlen]; omega) vecSmall denCap width
  have include₁ : scaleCells p mat.length ⊆ normalizationCells p a.n := by
    intro i h
    simp only [scaleCells,normalizationCells,Finset.mem_union,Finset.mem_Ico,mlen] at h ⊢
    exact Or.inr (h.imp_right (by intro k; omega))
  have include₂ : scaleCells (p+a.n*a.n) vec.length ⊆ normalizationCells p a.n := by
    intro i h
    simp only [scaleCells,normalizationCells,Finset.mem_union,Finset.mem_Ico,vlen] at h ⊢
    exact Or.inr (h.imp_right (by intro k; omega))
  rw [mlen] at hk he
  rw [vlen] at hl hj
  refine ⟨z,k+(l+(e+j)),denB.seq (denV.seq (scaleB.seq scaleV)),by omega,
    (frame.mono Finset.subset_union_left).trans ((fx.mono include₁).trans (fz.mono include₂)),?_,vecOut⟩
  intro i hi
  have h := hi
  simp only [List.length_map,matrixValues_length] at h
  rw [fz _ (by simp [scaleCells,scaleScratch]; omega)]
  exact matOut i hi

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
