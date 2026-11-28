import LinftySVP.Layered.Impl.Basic.Trial

/-! The seven sites of one trial, instantiated from the frozen call contracts.
Each stage states the log kept in the spill page and the model continuation. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

variable {s : Image} {r : Reduction} {sm : SmallSolution s.cutoff.value} {a : Input} {w : Window}
  {k : Charges} {L : ℕ}

theorem root_words (x : Ctx s r sm a w k L) {ell : ℚ} (he : ell ∈ grid a) {d : GridData a.n}
    {z : Vec a.n} (hroot : RootAt r a ell d z) :
    ∀ v ∈ gridWords d ++ wordsV z, bits v ≤ payloadBits a := by
  obtain ⟨g,hr,hz⟩ := hroot
  have eqd := (root_return hz).1
  intro v hv
  rcases List.mem_append.mp hv with hg | hz'
  · simp only [gridWords,List.mem_append] at hg
    rcases hg with (hgam | hell) | hdel
    · rw [eqd] at hgam
      exact x.reducedWords a ell he g hr v hgam
    · rw [eqd] at hell
      exact seeded_bits a (mem_seeded_scale he hell)
    · exact root_mesh_bits r a he ⟨g,hr,hz⟩ v hdel
  · exact x.nodeWords a d (treeDepth a.n) z (NodeAt.root he ⟨g,hr,hz⟩) v hz'

theorem termWords_drop {n : ℕ} {B : RationalBasis n} (t : SearchResult B) :
    (termWords t).drop 1 = wordsV t.best.val :=
  List.drop_left' (termTag_length _)

theorem termWords_length {n : ℕ} {B : RationalBasis n} (t : SearchResult B) :
    (termWords t).length = 1+2*n := by
  rw [termWords,List.length_append,termTag_length,wordsV_length]

theorem tree_take (d : GridData a.n) (z : Vec a.n) (rest : List ℤ) :
    (gridWords d ++ wordsV z ++ rest).take (gridLen a.n) = gridWords d ∧
    ((gridWords d ++ wordsV z ++ rest).drop (gridLen a.n)).take (2*a.n) = wordsV z := by
  have gl : (gridWords d).length = gridLen a.n := gridWords_length d
  rw [List.append_assoc]
  exact ⟨List.take_left' gl,by rw [List.drop_left' gl]; exact List.take_left' (wordsV_length z)⟩

theorem tree_width (x : Ctx s r sm a w k L) {ell : ℚ} (he : ell ∈ grid a) {d : GridData a.n}
    {z : Vec a.n} (hroot : RootAt r a ell d z) :
    ∀ v ∈ wordsB a.B ++ gridWords d ++ [(treeDepth a.n : ℤ)] ++ wordsV z,
      bits v ≤ payloadBits a := by
  have rootW := root_words x he hroot
  intro v hv
  simp only [List.mem_append,List.mem_singleton] at hv
  rcases hv with ((hB | hg) | hd) | hz
  · exact seeded_bits a (mem_seeded_basis hB)
  · exact rootW v (List.mem_append_left _ hg)
  · rw [hd]
    exact seeded_bits a mem_seeded_depth
  · exact rootW v (List.mem_append_right _ hz)

theorem prime_word {ell : ℚ} (he : ell ∈ grid a) {p : ℕ} (hp : PrimeAt a ell p) :
    bits (p : ℤ) ≤ payloadBits a := by
  have h : p.size ≤ primeBits a := prime_bits a he hp
  have le : primeBits a ≤ payloadBits a := by
    unfold payloadBits
    omega
  exact h.trans le

section Stages
variable (x : Ctx s r sm a w k L) (F : HProp) {rem : ℕ} (pos : 0 < rem)
  (le : rem ≤ (grid a).length) {best : Candidate a.B} (inc : incumbent a best)
include x pos le inc

theorem term_usim {d : GridData a.n} {z : Vec a.n} {xs ys : List (Vec a.n)}
    (hroot : RootAt r a (scaleOf a rem) d z)
    (hxs : Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support)
    (hys : Except.ok ys ∈ (build a.S d (treeDepth a.n) z).value.support) :
    USim w L (lowered (s.invoke .terminal (s.text .terminal)))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val)
        (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys) m)
      ((Comp.pay k.costs.term (mapC termWords (terminal d z xs ys best))).bind fun y =>
        Comp.pure (pickBest (terminal d z xs ys best) best y))
      (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have node : NodeAt r a d (treeDepth a.n) z := NodeAt.root he hroot
  have bwLen := wordsV_length best.val
  have rootW := root_words x he hroot
  have cap : (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys).length ≤ logCap a := by
    have lx := listWords_cap (build_length _ _ _ _ _ hxs)
    have ly := listWords_cap (build_length _ _ _ _ _ hys)
    rw [List.length_append,List.length_append,rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  have fits := fits_of_cap w (kid a w) rem bwLen cap
  have width : ∀ v ∈ wordsB a.B ++ gridWords d ++ wordsV z ++ listWords xs ++ listWords ys ++
      wordsV best.val, bits v ≤ payloadBits a := by
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with ((((hB | hg) | hz) | hx) | hy) | hb
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact rootW v (List.mem_append_left _ hg)
    · exact rootW v (List.mem_append_right _ hz)
    · exact (x.listWords a d _ z node xs hxs) v hx
    · exact (x.listWords a d _ z node ys hys) v hy
    · exact (incumbent_bits a best inc) v hb
  have h := x.terminal a w .basic (.terminal d z xs ys best) x.avail x.fit trivial
    ⟨⟨⟨_,he,hroot⟩,hxs,hys⟩,inc⟩ width (by intro e; cases e)
    (savedWords a w (kid a w) rem (wordsV best.val)
      (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys))
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits) L x.limit
  have ret : ∀ y ∈ (mapC termWords (terminal d z xs ys best)).value.support, y ≠ [] ∧
      (∀ v ∈ y, bits v ≤ payloadBits a) ∧ (Site.terminal = .terminal → y.length = 1+2*a.n) ∧
      (savedWords a w (kid a w) rem (siteBest .terminal (wordsV best.val) y)
        (siteLog .terminal (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys) y)).length+1 ≤
          page a.n a.S ∧
      (siteLog .terminal (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys) y).length ≤
        logCap a := by
    intro y hy
    rw [value_mapC] at hy
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    refine ⟨?_,?_,fun _ => termWords_length t,?_,cap⟩
    · intro e
      have len := termWords_length t
      rw [e,List.length_nil] at len
      omega
    · intro v hv
      rcases List.mem_append.mp hv with tag | word
      · exact (answer_ret a (enc := fun _ : Unit => []) _ (fun _ _ _ hz => by cases hz)).2 v tag
      · exact incumbent_bits a t.best ((terminal_norm d z xs ys best t ht).trans inc) v word
    · change (savedWords a w (kid a w) rem ((termWords t).drop 1) _).length+1 ≤ _
      rw [termWords_drop]
      exact fits_of_cap w (kid a w) rem (wordsV_length _) cap
  refine USim.map (pickBest (terminal d z xs ys best) best)
    (site_usim x.paths (kid_geometry a w) (site := .terminal) rfl
      (by show wordsB a.B ++ (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys) ++
            wordsV best.val = wordsB a.B ++ gridWords d ++ wordsV z ++ listWords xs ++
              listWords ys ++ wordsV best.val
          simp only [List.append_assoc])
      (Classical.choice (h.2 ())) h.1 pos le bwLen trivial x.wide width fits cap ret F) ?_
  intro y u hy hl
  rw [Comp.value_pay,value_mapC] at hy
  have hv : ∃ t, t ∈ (terminal d z xs ys best).value.support ∧ termWords t = y := by
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨t,ht,rfl⟩
  have spec := Classical.choose_spec hv
  have picked : pickBest (terminal d z xs ys best) best y = (Classical.choose hv).best := by
    unfold pickBest
    rw [dite_eq_left hv]
  rw [picked]
  have home := hl.2.home
  change Home a w (kid a w) rem (y.drop 1) _ u at home
  rw [← spec.2,termWords_drop] at home
  exact ⟨(terminal_norm d z xs ys best _ spec.1).trans inc,hl.1,_,cap,home⟩

theorem second_usim {d : GridData a.n} {z : Vec a.n} {xs : List (Vec a.n)}
    (hroot : RootAt r a (scaleOf a rem) d z)
    (hxs : Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support) :
    USim w L (lowered (.seq (s.invoke .secondTree (s.text .build))
        (Image.whenLive (s.invoke .terminal (s.text .terminal)))))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val)
        (gridWords d ++ wordsV z ++ listWords xs) m)
      (opStage k.costs.second (build a.S d (treeDepth a.n) z) listWords
        (Comp.pay 0 (Comp.pure best)) fun ys =>
          (Comp.pay k.costs.term (mapC termWords (terminal d z xs ys best))).bind fun y =>
            Comp.pure (pickBest (terminal d z xs ys best) best y))
      (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have node : NodeAt r a d (treeDepth a.n) z := NodeAt.root he hroot
  have bwLen := wordsV_length best.val
  have lx := listWords_cap (build_length _ _ _ _ _ hxs)
  have cap : (gridWords d ++ wordsV z ++ listWords xs).length ≤ logCap a := by
    rw [List.length_append,rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  have width := tree_width x he hroot
  have h := x.secondTree a w .basic (.build d ⟨treeDepth a.n,Nat.lt_succ_self _⟩ z) x.avail x.fit
    trivial node width (by intro e; cases e)
    (savedWords a w (kid a w) rem (wordsV best.val) (gridWords d ++ wordsV z ++ listWords xs))
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits_of_cap w (kid a w) rem bwLen cap)
    L x.limit
  have take := tree_take d z (listWords xs)
  refine tagged_stage x F (site := .secondTree) rfl (fun _ _ => rfl) (by intro e; cases e) pos le inc
    (by show wordsB a.B ++ List.take _ _ ++ [_] ++ List.take _ (List.drop _ _) = _
        rw [take.1,take.2]; rfl)
    (Classical.choice (h.2 ())) h.1
    (by show gridLen a.n+2*a.n ≤ _
        rw [List.length_append,rootWords_length]; omega)
    width cap (fun t => by
      change (_ ++ ([] : List ℤ)).length ≤ _
      rw [List.append_nil]
      exact cap) ?_ ?_
  · intro ys hys
    refine ⟨x.listWords a d _ z node ys hys,?_⟩
    have ly := listWords_cap (build_length _ _ _ _ _ hys)
    change (gridWords d ++ wordsV z ++ listWords xs ++ listWords ys).length ≤ _
    rw [List.length_append,List.length_append,rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  · intro ys hys
    exact term_usim x F pos le inc hroot hxs hys

theorem first_usim {d : GridData a.n} {z : Vec a.n} (hroot : RootAt r a (scaleOf a rem) d z) :
    USim w L (lowered (.seq (s.invoke .firstTree (s.text .build))
        (Image.whenLive (.seq (s.invoke .secondTree (s.text .build))
          (Image.whenLive (s.invoke .terminal (s.text .terminal)))))))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val) (gridWords d ++ wordsV z) m)
      (opStage k.costs.first (build a.S d (treeDepth a.n) z) listWords
        (Comp.pay 0 (Comp.pure best)) fun xs =>
        opStage k.costs.second (build a.S d (treeDepth a.n) z) listWords
          (Comp.pay 0 (Comp.pure best)) fun ys =>
            (Comp.pay k.costs.term (mapC termWords (terminal d z xs ys best))).bind fun y =>
              Comp.pure (pickBest (terminal d z xs ys best) best y))
      (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have node : NodeAt r a d (treeDepth a.n) z := NodeAt.root he hroot
  have bwLen := wordsV_length best.val
  have cap : (gridWords d ++ wordsV z).length ≤ logCap a := by
    rw [rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  have width := tree_width x he hroot
  have h := x.firstTree a w .basic (.build d ⟨treeDepth a.n,Nat.lt_succ_self _⟩ z) x.avail x.fit
    trivial node width (by intro e; cases e)
    (savedWords a w (kid a w) rem (wordsV best.val) (gridWords d ++ wordsV z))
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits_of_cap w (kid a w) rem bwLen cap)
    L x.limit
  have take := tree_take d z []
  rw [List.append_nil] at take
  refine tagged_stage x F (site := .firstTree) rfl (fun _ _ => rfl) (by intro e; cases e) pos le inc
    (by show wordsB a.B ++ List.take _ _ ++ [_] ++ List.take _ (List.drop _ _) = _
        rw [take.1,take.2]; rfl)
    (Classical.choice (h.2 ())) h.1
    (by show gridLen a.n+2*a.n ≤ _
        rw [rootWords_length])
    width cap (fun t => by
      change (_ ++ ([] : List ℤ)).length ≤ _
      rw [List.append_nil]
      exact cap) ?_ ?_
  · intro xs hxs
    refine ⟨x.listWords a d _ z node xs hxs,?_⟩
    have lx := listWords_cap (build_length _ _ _ _ _ hxs)
    change (gridWords d ++ wordsV z ++ listWords xs).length ≤ _
    rw [List.length_append,rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  · intro xs hxs
    exact second_usim x F pos le inc hroot hxs

theorem root_usim {g' : Gamma a.n} (hr : ReducedAt r a (scaleOf a rem) g') :
    USim w L (lowered (.seq (s.invoke .root (s.text .grid))
        (Image.whenLive (.seq (s.invoke .firstTree (s.text .build))
          (Image.whenLive (.seq (s.invoke .secondTree (s.text .build))
            (Image.whenLive (s.invoke .terminal (s.text .terminal)))))))))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val) (gammaWords g') m)
      (opStage k.costs.root (root a.B g' (scaleOf a rem))
        (fun dz : GridData a.n × Vec a.n => gridWords dz.1 ++ wordsV dz.2)
        (Comp.pay 0 (Comp.pure best)) fun dz =>
        opStage k.costs.first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure best)) fun xs =>
        opStage k.costs.second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure best)) fun ys =>
            (Comp.pay k.costs.term (mapC termWords (terminal dz.1 dz.2 xs ys best))).bind fun y =>
              Comp.pure (pickBest (terminal dz.1 dz.2 xs ys best) best y))
      (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length best.val
  have cap := gammaWords_cap g'
  have width : ∀ v ∈ [0] ++ wordsB a.B ++ gammaWords g' ++ wordsQ (scaleOf a rem),
      bits v ≤ payloadBits a := by
    intro v hv
    simp only [List.mem_append,List.mem_singleton] at hv
    rcases hv with ((hz | hB) | hg) | hell
    · rw [hz]
      exact zero_bits a
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact x.reducedWords a _ he g' hr v hg
    · exact seeded_bits a (mem_seeded_scale he hell)
  have h := x.root a w .basic (.root g' (scaleOf a rem)) x.avail x.fit trivial ⟨he,hr⟩ width
    (by intro e; cases e) (savedWords a w (kid a w) rem (wordsV best.val) (gammaWords g'))
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits_of_cap w (kid a w) rem bwLen cap)
    L x.limit
  refine tagged_stage x F (site := .root) rfl (fun _ _ => rfl) (by intro e; cases e) pos le inc rfl
    (Classical.choice (h.2 ())) h.1 trivial width cap (fun t => Nat.zero_le _) ?_ ?_
  · intro dz hz
    refine ⟨root_words x he ⟨g',hr,hz⟩,?_⟩
    change (gridWords dz.1 ++ wordsV dz.2).length ≤ _
    rw [rootWords_length]
    unfold logCap gridLen
    rw [Nat.mul_assoc]
    omega
  · intro dz hz
    exact first_usim x F pos le inc ⟨g',hr,hz⟩

theorem prep_usim {g : Gamma a.n} (hg : GammaAt a (scaleOf a rem) g) :
    USim w L (lowered (.seq (s.invoke .preprocess (s.text .preprocess))
        (Image.whenLive (.seq (s.invoke .root (s.text .grid))
          (Image.whenLive (.seq (s.invoke .firstTree (s.text .build))
            (Image.whenLive (.seq (s.invoke .secondTree (s.text .build))
              (Image.whenLive (s.invoke .terminal (s.text .terminal)))))))))))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val) (gammaWords g) m)
      (opStage k.costs.prep (preprocess r a.S (scaleOf a rem) g) gammaWords
        (Comp.pay 0 (Comp.pure best)) fun g' =>
        opStage k.costs.root (root a.B g' (scaleOf a rem))
          (fun dz : GridData a.n × Vec a.n => gridWords dz.1 ++ wordsV dz.2)
          (Comp.pay 0 (Comp.pure best)) fun dz =>
        opStage k.costs.first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure best)) fun xs =>
        opStage k.costs.second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure best)) fun ys =>
            (Comp.pay k.costs.term (mapC termWords (terminal dz.1 dz.2 xs ys best))).bind fun y =>
              Comp.pure (pickBest (terminal dz.1 dz.2 xs ys best) best y))
      (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length best.val
  have cap := gammaWords_cap g
  have width : ∀ v ∈ wordsB a.B ++ wordsQ (scaleOf a rem) ++ gammaWords g,
      bits v ≤ payloadBits a := by
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with (hB | hell) | hgw
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact seeded_bits a (mem_seeded_scale he hell)
    · exact x.gammaWords a _ he g hg v hgw
  have h := x.preprocess a w .basic (.preprocess (scaleOf a rem) g) x.avail x.fit trivial ⟨he,hg⟩
    width (by intro e; cases e) (savedWords a w (kid a w) rem (wordsV best.val) (gammaWords g))
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits_of_cap w (kid a w) rem bwLen cap)
    L x.limit
  refine tagged_stage x F (site := .preprocess) rfl (fun _ _ => rfl) (by intro e; cases e) pos le inc
    rfl (Classical.choice (h.2 ())) h.1 trivial width cap (fun t => Nat.zero_le _) ?_ ?_
  · intro g' hg'
    exact ⟨x.reducedWords a _ he g' ⟨g,hg,hg'⟩,gammaWords_cap g'⟩
  · intro g' hg'
    exact root_usim x F pos le inc ⟨g,hg,hg'⟩

theorem gamma_usim {p : ℕ} (hp : PrimeAt a (scaleOf a rem) p) :
    USim w L (lowered (.seq (s.invoke .gamma (s.text .gamma))
        (Image.whenLive (.seq (s.invoke .preprocess (s.text .preprocess))
          (Image.whenLive (.seq (s.invoke .root (s.text .grid))
            (Image.whenLive (.seq (s.invoke .firstTree (s.text .build))
              (Image.whenLive (.seq (s.invoke .secondTree (s.text .build))
                (Image.whenLive (s.invoke .terminal (s.text .terminal)))))))))))))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val) [(p : ℤ)] m)
      (opStage k.costs.gamma (gamma a.B p) gammaWords (Comp.pay 0 (Comp.pure best)) fun g =>
        opStage k.costs.prep (preprocess r a.S (scaleOf a rem) g) gammaWords
          (Comp.pay 0 (Comp.pure best)) fun g' =>
        opStage k.costs.root (root a.B g' (scaleOf a rem))
          (fun dz : GridData a.n × Vec a.n => gridWords dz.1 ++ wordsV dz.2)
          (Comp.pay 0 (Comp.pure best)) fun dz =>
        opStage k.costs.first (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure best)) fun xs =>
        opStage k.costs.second (build a.S dz.1 (treeDepth a.n) dz.2) listWords
          (Comp.pay 0 (Comp.pure best)) fun ys =>
            (Comp.pay k.costs.term (mapC termWords (terminal dz.1 dz.2 xs ys best))).bind fun y =>
              Comp.pure (pickBest (terminal dz.1 dz.2 xs ys best) best y))
      (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length best.val
  have cap : ([(p : ℤ)] : List ℤ).length ≤ logCap a := by
    unfold logCap
    simp
    omega
  have width : ∀ v ∈ wordsB a.B ++ [(p : ℤ)], bits v ≤ payloadBits a := by
    intro v hv
    simp only [List.mem_append,List.mem_singleton] at hv
    rcases hv with hB | hpw
    · exact seeded_bits a (mem_seeded_basis hB)
    · rw [hpw]
      exact prime_word he hp
  have h := x.gamma a w .basic (.gamma p) x.avail x.fit trivial ⟨_,he,hp⟩ width
    (by intro e; cases e) (savedWords a w (kid a w) rem (wordsV best.val) [(p : ℤ)])
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits_of_cap w (kid a w) rem bwLen cap)
    L x.limit
  refine tagged_stage x F (site := .gamma) rfl (fun _ _ => rfl) (by intro e; cases e) pos le inc
    rfl (Classical.choice (h.2 ())) h.1 rfl width cap (fun t => Nat.zero_le _) ?_ ?_
  · intro g hg
    exact ⟨x.gammaWords a _ he g ⟨p,hp,hg⟩,gammaWords_cap g⟩
  · intro g hg
    exact prep_usim x F pos le inc ⟨p,hp,hg⟩

/-- One whole trial from any home memory of the current scale. -/
theorem trial_usim {log : List ℤ} (cap : log.length ≤ logCap a) :
    USim w L (lowered s.scaleText)
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val) log m)
      (opTrial r a.B k.costs (scaleOf a rem) best) (Done a w F rem) := by
  have he := scaleOf_mem pos le
  have bwLen := wordsV_length best.val
  have width : ∀ v ∈ wordsB a.B ++ wordsQ (scaleOf a rem), bits v ≤ payloadBits a := by
    intro v hv
    rcases List.mem_append.mp hv with hB | hell
    · exact seeded_bits a (mem_seeded_basis hB)
    · exact seeded_bits a (mem_seeded_scale he hell)
  have h := x.prime a w .basic (.prime (scaleOf a rem)) x.avail x.fit trivial he width
    (by intro e; cases e) (savedWords a w (kid a w) rem (wordsV best.val) log)
    (by show _ ≤ 1*page a.n a.S; rw [Nat.one_mul]; exact fits_of_cap w (kid a w) rem bwLen cap)
    L x.limit
  have one : ∀ p : ℕ, ([(p : ℤ)] : List ℤ).length ≤ logCap a := by
    intro p
    unfold logCap
    simp
    omega
  refine tagged_stage x F (site := .prime) rfl (fun _ _ => rfl) (by intro e; cases e) pos le inc
    rfl (Classical.choice (h.2 ())) h.1 trivial width cap (fun t => Nat.zero_le _) ?_ ?_
  · intro p hp
    refine ⟨?_,one p⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact prime_word he hp
  · intro p hp
    exact gamma_usim x F pos le inc hp

end Stages

end LinftySVP.Layered.Main.Impl.Basic
