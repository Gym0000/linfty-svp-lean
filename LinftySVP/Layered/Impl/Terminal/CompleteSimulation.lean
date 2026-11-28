import LinftySVP.Layered.Impl.Terminal.ChargedScan
import LinftySVP.Layered.Impl.Terminal.FirstEvents

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Search.Terminal

def ledger (x : ScanPacket) : RunState x.a.B :=
  ((groupsOf x).flatMap (Events.forGroup x)).foldl (Events.advance x.fee) ((⟨x.original,none⟩,reserved x.a x.total),0)

def encoding {n : ℕ} {B : RationalBasis n} (v : SearchResult B) : List ℤ := tag v :: wordsV v.best.val

theorem tag_word {n : ℕ} {B : RationalBasis n} (v : SearchResult B) : bits (tag v) ≤ 4 := by
  cases v with
  | mk best stop =>
    cases stop with
    | none => change bits (0 : ℤ) ≤ 4; decide
    | some e => change bits (-((e.ctorIdx+1 : ℕ):ℤ)) ≤ 4; cases e <;> decide

theorem complete (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code) (cand : s.part .candidate=Candidate.code)
    {r : Reduction} (math : ReductionSpec r) (words : ReportWordsBound r) (x : ScanPacket) (hc : s.available r x.req x.w)
    (size : sized x.w x.a 8 x.req.payload) (ne : Component.HasEntries x.left x.right) {m : Memory} (pk : PacketData x.w x.req.payload m) :
    ∃ u k, Steps x.w (s.text .terminal) m u k ∧ k ≤ (1+x.total)*x.fee+(ledger x).2 ∧ SameOutside (footprint x.w) m u ∧
      PacketData x.w (encoding (ledger x).1.1) u := by
  have fit := x.fits hc.1.2.1 size
  obtain ⟨t,v,d,mode,k,start,on,width,f,first,h,data,ready,events,masks,cost⟩ := first_events s own ad gd x hc size fit ne pk
  have ctx : Context s r x d := ⟨own,ad,gd,cand,math,words,hc,size,fit,masks⟩
  have same : modelEnd mode x.original (reserved x.a x.total) 0=ledger x := by unfold modelEnd ledger; rw [events]
  obtain ⟨u,j,tail,g,out,ticks⟩ := all_events ctx _ mode x.original 0 hc.1.2.1.2 (data_control fit data) (state_control fit mode ready)
  rw [same] at out ticks
  have cap := fit.spill_limit; have low := fit.low; have pre := fit.pre; have end_ := fit.parent; have split := fit.split
  have top : ctl < x.w.hi := by change 256 < x.w.hi; omega
  have cheap := (payload_fits_word x.a).trans (size.2.trans (show x.w.width ≤ (x.w.env 0).width by simp [Window.env]; omega))
  have ww := incumbent_bits x.a (ledger x).1.1.best out.1
  have room : 15 ≤ x.w.hi := by change 256 < x.w.hi at top; omega
  have four : 4 ≤ (x.w.env 0).width := Merge.Rank.address_word x.w room
  let ws := wordsV (ledger x).1.1.best.val
  have length : ws.length=2*x.a.n := vector_length _
  obtain ⟨z,finish,fr,packet⟩ := end_path out.2 (by change x.w.ptr+2 ≤ x.areas.incumbent; omega)
    (by change x.areas.incumbent+ws.length ≤ x.w.hi; omega) (fun i hi => (ww i hi).trans cheap) ((tag_word _).trans four)
  have ending : Steps x.w (s.part .terminalEnd) u z (8*ws.length+12) := own.finish.symm ▸ finish
  have full := start.seq ((Steps.whileMore (r := (4 : Fin 256)) on top width first tail).seq ending)
  exact ⟨z,_,full,by rw [length]; omega,(f.trans ((h.update (ctl_owned _) 1).trans g)).trans fr,packet⟩

end LinftySVP.Layered.Main.Impl.Terminal.Execution
