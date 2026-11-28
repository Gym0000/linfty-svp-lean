import LinftySVP.Layered.Impl.Kit

/-! The frozen `Image.assemble` is stated on a complete certificate table. A
composite row needs the call contracts of its children before that table can
be written, so here the same assembly is given from one child row alone. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model

private theorem wire_tagged {α : Type} {a : Input} {c : Window} {levels : ℕ} {payload : List ℤ}
    {encode : α → List ℤ} {law : Comp (Answer α)} {x : Unit} {y : List ℤ}
    (hy : y ∈ (mapC (answerWords encode) law).value.support) :
    TaggedReturn c (wire a c levels payload (answerWords encode) law) x y := by
  refine ⟨hy,?_⟩
  rw [value_mapC] at hy
  obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  cases out with
  | ok v => exact ⟨0,encode v,Or.inl rfl,fun _ h => h⟩
  | error e => exact ⟨_,[],Or.inr ⟨e,rfl⟩,fun _ h => h⟩

private theorem site_tagged {a : Input} {c : Window} {r : Reduction} {cutoff : ℕ}
    {sm : SmallSolution cutoff} {site : Site} (test : site.testsTag = true)
    (req : Request a site.child) {x : (protocol r sm a c req).In} {y : (protocol r sm a c req).Out}
    (hy : y ∈ ((protocol r sm a c req).model x).value.support) :
    TaggedReturn c (protocol r sm a c req) x y := by
  cases site <;> simp only [Site.testsTag,Bool.false_eq_true] at test
  all_goals cases req <;> exact wire_tagged hy

/-- The call contract of one site from the row of its child and the adapters.
No other row of the certificate table is consulted. -/
theorem callAt_of_row (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site)
    (row : Kit.SlotCert s site.child) (child : Kit.CodeRefines row r sm)
    (ad : s.Adapters r sm site) : s.CallAt r sm site := by
  intro a w p q hp hs mode domain width small placed saved room L hl
  let c := childWindow p w (Site.spill p)
  let port := protocol r sm a c q
  let F := parked p w c saved
  have hq : s.available r q c := ⟨⟨site.child_placement q c mode,domain,width⟩,small⟩
  have layout := (site.layout p q w hs (q.listsFit_of_domain r domain)).2.2.2
  refine ⟨layout,fun x => ?_⟩
  obtain ⟨⟨en⟩,⟨ex⟩⟩ := ad a w p q hp hs mode domain width small saved room L hl layout x
  let sub : Component (s.text site.child) port c L := ⟨row r sm a c q hq,child a c q hq L hl⟩
  let framed := sub.framedInput x F
  let inside := Component.inParent w p.payload.length (Site.spill p) (page a.n a.S) L framed
  cases ht : site.testsTag <;> simp only [leavePort,ht] at ex
  · exact ⟨en.thenCall (inside.thenCall ex)⟩
  · let tagged := inside.ensure (TaggedReturn c port x) (fun _ _ hy => site_tagged ht q hy)
    exact ⟨en.thenCall (tagged.thenCall ex)⟩

end LinftySVP.Layered.Main.Impl.Basic
