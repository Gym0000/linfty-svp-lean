import LinftySVP.Layered.Impl.Parameters.Execution
import LinftySVP.Layered.Assembly.RowContract

/-! C1 configuration on its frozen root port. The row and its local contract
share the same bounded execution for every reduction and small solver. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters
open Algorithm Structured Model Kit

private def port (a : Input) := fixed (packet (rootWindow a) (wordsB a.B))
  (packet (rootWindow a) (0::ctx a)) (mapC (fun _ => ()) (configure a.B a.valid.1))

private def realization (a : Input) :
    Realization code (port a) (rootWindow a) (fun _ => ()) (fun _ => overhead a.n a.S) where
  ceiling := Billing.total a
  paths := by
    rintro m ⟨_,entry⟩
    obtain ⟨u,k,run,bound,frame,out⟩ := path a (packetData entry)
    refine ⟨u,k,run,bound,fun _ F hs => ⟨?_,bound.trans (Billing.within_price a)⟩⟩
    exact replaceSlice hs (fun _ h => packet_domain h) frame out.packet

private theorem port_contract (a : Input) (L : ℕ) :
    Contract (realization a).certificate (rootWindow a) L := by
  apply (realization a).contract
  · intro x
    simp [port,fixed,configure,mapC,costed,Comp.pay,Comp.bind_assoc]
  · rintro ⟨⟩ _ _
    rfl

private def certified (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (q : Request a .parameters) (hc : s.available r q w) :
    {c : Certificate code (protocol r sm a w q) // ∀ L, Contract c w L} := by
  cases q
  have whereAt : w = rootWindow a := hc.1.1
  subst w
  exact ⟨(realization a).certificate,port_contract a⟩

def localCertificate (s : Image) : CodeCert s .parameters code :=
  fun r sm a w q hc => (certified s r sm a w q hc).1

def certificate (s : Image) (part : s.part .parameters = code) : SlotCert s .parameters :=
  install (text_eq s part) (localCertificate s)

theorem parametersCodeRefines (s : Image) (part : s.part .parameters = code) :
    s.ForSpecs fun r sm => Assembly.Local s .parameters (certificate s part) r sm := by
  intro r sm _ _
  apply Assembly.installLocal (ht := text_eq s part) (c := localCertificate s)
  exact fun a w q hc L _ => (certified s r sm a w q hc).2 L

end LinftySVP.Layered.Main.Impl.Parameters
