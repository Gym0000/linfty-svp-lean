import LinftySVP.Layered.Impl.Terminal.DirectoryHalts
import LinftySVP.Layered.Impl.Terminal.PlacedLabels

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit Model Compose Directory
open private Directory.live_inputs Directory.groupArm from LinftySVP.Layered.Impl.Terminal.PlacedLabels
open private Directory.gateRegs from LinftySVP.Layered.Impl.Terminal.DirectoryOpening
open private Termination.combine Termination.enlarge Termination.envelope from LinftySVP.Layered.Impl.Terminal.RawPath

def noteFlags : Ops := [.const 25 0,.const 3 0]
def reportChanges (s n l r : ℕ) := Directory.gateRegs ∪ directoryWrites s n l r ∪ {3,25,ctl}

theorem paid_report {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b m}
    (paid : AfterFirst a w d z xs ys b m) (dom : (Request.terminal (a := a) d z xs ys b).domain r)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let A := Layout.areas s a.n xs.length ys.length
    ∃ (u : Memory) (k : ℕ) (env : Window), Steps env terminalReport m u k ∧ k ≤ directoryFuel a (xs.length+ys.length)+19 ∧
      SameOutside (reportChanges s a.n xs.length ys.length) m u ∧ u 3=0 ∧ u 25=0 ∧
      sorted s A.records A.sortTemp A.masks a.n (xs.length+ys.length) d.gamma.p u := by
  intro s A
  obtain ⟨header,f,zero,minus,page,rest⟩ := Directory.live_inputs paid dom size
  have member : (d.gamma.p : ℤ) ∈ gridWords d := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have width := wide _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member)))))
  have mw := width.trans ((payload_fits_word a).trans (size.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega)))
  obtain ⟨v,k,env,dir,bnd,fr,done⟩ := make_directory page dom size mw rest
  obtain ⟨h₁,h₂,w₁,w₂⟩ := Termination.combine w env
  have gate := Termination.enlarge header h₁ w₁
  let e := Termination.envelope (max w.hi env.hi) (max w.width env.width)
  have stage : Steps e Machine.makeDirectory _ v k := Termination.enlarge dir h₂ w₂
  have hi : ctl < e.hi := by change 256 < max w.hi env.hi+258; omega
  let x := evalBlock Report.testOps m
  have z : ¬0 < x 120 := by change ¬0 < evalBlock Report.testOps m 120; rw [zero]; omega
  have neg : ¬0 < x 121 := by change ¬0 < evalBlock Report.testOps m 121; rw [minus]; omega
  have zw : bits (x 120) ≤ (e.env 0).width := zero ▸ (show bits 0 ≤ _ from Nat.zero_le _)
  have nw : bits (x 121) ≤ (e.env 0).width := minus ▸ (show bits (-1) ≤ _ from Merge.Rank.address_word e (by change 1 ≤ _; change 256 < e.hi at hi; omega))
  have branch := Steps.ifFalse (r := (120 : Fin 256)) (a := Directory.groupArm) z hi zw stage
  let t := v.update ctl 1
  have tail : safeBlock e noteFlags t := by
    have h : 256 < e.hi := hi
    simp [noteFlags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits 0=0 by rfl]; omega
  let y := evalBlock noteFlags t
  have arm := branch.seq ((Steps.block _ tail).seq (Steps.skip e y))
  have complete := Steps.ifFalse (r := (121 : Fin 256)) (a := Machine.reportPair) neg hi nw arm
  let u := y.update ctl 1
  have all := gate.seq (complete.seq (Steps.skip e u))
  have changeRegs : SameOutside ({3,25,ctl}:Finset ℕ) v u := by
    have write : writesIn ({3,25,ctl}:Finset ℕ) noteFlags t := by simp [noteFlags,writesIn,Named.Op.lower,bank,Op.writeAddress]
    exact (((SameOutside.refl _ v).update (a := ctl) (by simp) 1).trans (evalBlock_frame write)).update (by simp) 1
  have lo := w.above
  have high : 257<s := by dsimp [s,Frame.spill]; omega
  obtain ⟨gap,tmp,mask,extra⟩ := buffer_bounds s a.n xs.length ys.length
  change s+44 ≤ A.records at gap
  change A.records+2*_=A.sortTemp at tmp
  change A.sortTemp+2*_=A.masks at mask
  rcases done with ⟨key,binary,src,dst,sides,sr,ds,rec,msk⟩
  change Sort.Sides A.records A.sortTemp src dst at sides
  have before : 257 < src := by rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have keep (i : ℕ) (hi : 257 < i) := changeRegs i (by simp [show ctl=256 by rfl]; omega)
  refine ⟨u,_,e,all,by change 11+(1+((1+k+2)+(2+0))+2+0) ≤ _; omega,
    (f.union_trans fr).union_trans changeRegs,?_,?_,key,binary,src,dst,sides,(keep _ (by omega)).trans sr,
    (keep _ (by omega)).trans ds,rec.keep (fun i lo _ => keep i (by omega)),fun i => (keep _ (by omega)).trans (msk i)⟩
  all_goals simp [u,y,noteFlags,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 by rfl]

end LinftySVP.Layered.Main.Impl.Terminal.Termination
