import LinftySVP.Layered.Main.Obligations

/-! The counted model of a basic run, read as a loop over scales and as a
chain of tagged stages. Glue charged by the machine at each stage is covered
by the one reservation `packetGlue` of the frozen model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model
open scoped Classical

/-- Same value law, and every count is covered by a larger count of the same value. -/
def Dominates {β : Type} (c d : Comp β) : Prop :=
  c.value = d.value ∧ ∀ y k, (y,k) ∈ c.dist.support → ∃ j, (y,j) ∈ d.dist.support ∧ k ≤ j

theorem Dominates.refl {β : Type} (c : Comp β) : Dominates c c :=
  ⟨rfl,fun _ k hk => ⟨k,hk,le_rfl⟩⟩

theorem Dominates.trans {β : Type} {c d e : Comp β} (h₁ : Dominates c d) (h₂ : Dominates d e) :
    Dominates c e := by
  refine ⟨h₁.1.trans h₂.1,fun y k hk => ?_⟩
  obtain ⟨j,hj,le₁⟩ := h₁.2 y k hk
  obtain ⟨i,hi,le₂⟩ := h₂.2 y j hj
  exact ⟨i,hi,le₁.trans le₂⟩

theorem mem_bind_dist {α β : Type} (c : Comp α) (f : α → Comp β) (y : β) (k : ℕ) :
    (y,k) ∈ (c.bind f).dist.support ↔
      ∃ x i j, (x,i) ∈ c.dist.support ∧ (y,j) ∈ (f x).dist.support ∧ k = i+j := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨x.1,x.2,z.2,hx,hz,rfl⟩
  · rintro ⟨x,i,j,hx,hy,rfl⟩
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨(x,i),hx,(PMF.mem_support_map_iff _ _ _).mpr ⟨(y,j),hy,rfl⟩⟩

theorem Dominates.bind {α β : Type} {c d : Comp α} {f g : α → Comp β} (h : Dominates c d)
    (hf : ∀ x ∈ c.value.support, Dominates (f x) (g x)) : Dominates (c.bind f) (d.bind g) := by
  constructor
  · rw [Comp.value_bind,Comp.value_bind,← h.1]
    exact bind_congr_support _ _ _ fun x hx => (hf x hx).1
  · intro y k hk
    obtain ⟨x,i,j,hx,hy,rfl⟩ := (mem_bind_dist ..).mp hk
    obtain ⟨i',hi',le₁⟩ := h.2 x i hx
    obtain ⟨j',hj',le₂⟩ := (hf x ((PMF.mem_support_map_iff _ _ _).mpr ⟨(x,i),hx,rfl⟩)).2 y j hy
    exact ⟨i'+j',(mem_bind_dist ..).mpr ⟨x,i',j',hi',hj',rfl⟩,Nat.add_le_add le₁ le₂⟩

theorem Dominates.pay {β : Type} {c d : Comp β} {k k' : ℕ} (le : k ≤ k') (h : Dominates c d) :
    Dominates (Comp.pay k c) (Comp.pay k' d) := by
  refine Dominates.bind (c := Comp.tick k) (d := Comp.tick k') ⟨?_,?_⟩ (fun _ _ => h)
  · simp [Comp.tick,Comp.value,PMF.pure_map]
  · intro y j hj
    exact ⟨k',by simp [Comp.tick],(by simpa [Comp.tick] using hj) ▸ le⟩

theorem comp_bind_congr {α β : Type} (c : Comp α) {f g : α → Comp β}
    (h : ∀ x ∈ c.value.support, f x = g x) : c.bind f = c.bind g := by
  unfold Comp.bind
  congr 1
  apply bind_congr_support
  intro x hx
  rw [h x.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩)]

theorem pay_bind {α β : Type} (k : ℕ) (c : Comp α) (f : α → Comp β) :
    (Comp.pay k c).bind f = Comp.pay k (c.bind f) := by
  simp [Comp.pay,Comp.bind_assoc]

theorem bind_pay {α β : Type} (c : Comp α) (k : ℕ) (f : α → Comp β) :
    (c.bind fun x => Comp.pay k (f x)) = Comp.pay k (c.bind f) := by
  simp only [Comp.pay,Comp.tick,Comp.bind,PMF.pure_bind,PMF.map_bind,PMF.bind_map,PMF.map_comp,
    Function.comp_def]
  congr 1
  apply bind_congr_support
  intro x _
  congr 1
  funext y
  simp only [Prod.mk.injEq,true_and]
  omega

theorem mapC_bind {α β γ : Type} (e : α → β) (c : Comp α) (f : β → Comp γ) :
    (mapC e c).bind f = c.bind fun x => f (e x) := by
  simp [mapC,Comp.bind_assoc]

theorem mapC_pay {α β : Type} (e : α → β) (k : ℕ) (c : Comp α) :
    mapC e (Comp.pay k c) = Comp.pay k (mapC e c) := pay_bind k c _

theorem mapC_mapC {α β γ : Type} (e : α → β) (g : β → γ) (c : Comp α) :
    mapC g (mapC e c) = mapC (fun x => g (e x)) c := by
  simp [mapC,Comp.bind_assoc]

/-- Reserve `g` of the budget before the stage and the rest on its outcome. -/
theorem stage_dom {α β : Type} {G c g : ℕ} (hc : c ≤ g) (hg : g ≤ G) (M : Comp α)
    (O F : α → Comp β)
    (h : ∀ x ∈ M.value.support, Dominates (O x) (Comp.pay (G-g) (F x))) :
    Dominates (Comp.pay c (M.bind O)) (Comp.pay G (M.bind F)) := by
  have e : Comp.pay G (M.bind F) = Comp.pay g (M.bind fun x => Comp.pay (G-g) (F x)) := by
    rw [bind_pay,Comp.pay_pay]
    congr 1
    omega
  rw [e]
  exact Dominates.pay hc (Dominates.bind (Dominates.refl _) h)

/-! ### Tagged stages at word level -/

theorem answerWords_injective {α : Type} {enc : α → List ℤ} (inj : Function.Injective enc) :
    Function.Injective (answerWords enc) := by
  intro x y h
  cases x with
  | ok x =>
    cases y with
    | ok y =>
      have := inj (by simpa [answerWords] using h)
      rw [this]
    | error e =>
      simp only [answerWords,List.cons.injEq] at h
      omega
  | error e =>
    cases y with
    | ok y =>
      simp only [answerWords,List.cons.injEq] at h
      omega
    | error f =>
      have idx : e.ctorIdx = f.ctorIdx := by
        simp only [answerWords,List.cons.injEq,and_true] at h
        omega
      cases e <;> cases f <;> first | rfl | exact absurd idx (by decide)

/-- Case split on a tagged answer, as one named function. -/
def onAnswer {α β : Type} (fail : β) (ok : α → β) : Answer α → β
  | .error _ => fail
  | .ok x => ok x

@[simp] theorem onAnswer_ok {α β : Type} (fail : β) (ok : α → β) (x : α) :
    onAnswer fail ok (.ok x) = ok x := rfl
@[simp] theorem onAnswer_error {α β : Type} (fail : β) (ok : α → β) (e : Stop) :
    onAnswer fail ok (.error e : Answer α) = fail := rfl

/-- A charged call returning tagged words, followed by the live test. The
continuation is selected by any supported value with those words. -/
def opStage {α β : Type} (k : ℕ) (M : Comp (Answer α)) (enc : α → List ℤ) (fail : Comp β)
    (ok : α → Comp β) : Comp β :=
  (Comp.pay k (mapC (answerWords enc) M)).bind fun y =>
    if h : ∃ v, v ∈ M.value.support ∧ answerWords enc v = y then
      onAnswer (Comp.pay 3 fail) (fun x => Comp.pay 1 (ok x)) (Classical.choose h)
    else fail

theorem opStage_eq {α β : Type} (k : ℕ) (M : Comp (Answer α)) {enc : α → List ℤ}
    (inj : Function.Injective enc) (fail : Comp β) (ok : α → Comp β) :
    opStage k M enc fail ok =
      Comp.pay k (M.bind (onAnswer (Comp.pay 3 fail) fun x => Comp.pay 1 (ok x))) := by
  unfold opStage
  rw [pay_bind,mapC_bind]
  congr 1
  apply comp_bind_congr
  intro v hv
  have h : ∃ v', v' ∈ M.value.support ∧ answerWords enc v' = answerWords enc v := ⟨v,hv,rfl⟩
  simp only [dite_eq_left h,(answerWords_injective inj (Classical.choose_spec h).2)]

/-- One stage of a trial against the frozen model, under a leading charge. -/
theorem level_dom {α β : Type} {G j k : ℕ} {M : Comp (Answer α)} {enc : α → List ℤ}
    (inj : Function.Injective enc) {best : β} {ok F : α → Comp β} (hG : j+k+3 ≤ G)
    (h : ∀ x, Except.ok x ∈ M.value.support →
      Dominates (Comp.pay 1 (ok x)) (Comp.pay (G-(j+k)) (F x))) :
    Dominates (Comp.pay j (opStage k M enc (Comp.pay 0 (Comp.pure best)) ok))
      (Comp.pay G (M.bind (onAnswer (Comp.pure best) F))) := by
  rw [opStage_eq k M inj,Comp.pay_pay]
  apply stage_dom le_rfl (by omega)
  intro v hv
  cases v with
  | ok x => exact h x hv
  | error e =>
    change Dominates (Comp.pay 3 (Comp.pay 0 (Comp.pure best))) (Comp.pay (G-(j+k)) (Comp.pure best))
    rw [Comp.pay_pay]
    exact Dominates.pay (by omega) (Dominates.refl _)

/-- The last stage returns a value whose words determine the kept projection. -/
theorem last_dom {α β : Type} {G k : ℕ} {M : Comp α} {enc : α → List ℤ} {proj : α → β}
    (same : ∀ x y, enc x = enc y → proj x = proj y) (fallback : β) (hG : 1+k ≤ G) :
    Dominates (Comp.pay 1 ((Comp.pay k (mapC enc M)).bind fun y => Comp.pure
        (if h : ∃ v, v ∈ M.value.support ∧ enc v = y then proj (Classical.choose h) else fallback)))
      (Comp.pay G (mapC proj M)) := by
  have eq : ((Comp.pay k (mapC enc M)).bind fun y => Comp.pure
      (if h : ∃ v, v ∈ M.value.support ∧ enc v = y then proj (Classical.choose h) else fallback)) =
      Comp.pay k (mapC proj M) := by
    rw [pay_bind,mapC_bind]
    congr 1
    apply comp_bind_congr
    intro v hv
    have h : ∃ v', v' ∈ M.value.support ∧ enc v' = enc v := ⟨v,hv,rfl⟩
    simp only [dite_eq_left h,same _ _ (Classical.choose_spec h).2]
  rw [eq,Comp.pay_pay]
  exact Dominates.pay hG (Dominates.refl _)

/-! ### The frozen model as a loop over scales -/

/-- The incumbent returned by one trial. -/
def trialBest (r : Reduction) {n : ℕ} {B : RationalBasis n} (ell : ℚ) (best : Candidate B) :
    Comp (Candidate B) := mapC Prod.fst (trial r ell best)

/-- Scales in order, each charged the reservation `G`. -/
def runScales (r : Reduction) {n : ℕ} (B : RationalBasis n) (G : ℕ) :
    List ℚ → Candidate B → Comp (Candidate B)
  | [], b => Comp.pure b
  | ell :: ls, b => (Comp.pay G (trialBest r ell b)).bind (runScales r B G ls)

theorem basic_best (r : Reduction) {n : ℕ} (B : RationalBasis n) (hB : ValidInput B) :
    mapC BasicResult.best (basic r B hB) =
      runScales r B (packetGlue n (inputSize B)) (scaleGrid B hB.1) (initial B hB) := by
  have fold : ∀ (ls : List ℚ) (acc : Comp (BasicResult B)),
      mapC BasicResult.best (ls.foldl (fun (acc : Comp (BasicResult B)) ell => acc.bind fun st =>
        Comp.pay (packetGlue n (inputSize B)) (mapC (fun (b,v) => ⟨b,v :: st.visits⟩)
          (trial r ell st.best))) acc) =
      (mapC BasicResult.best acc).bind (runScales r B (packetGlue n (inputSize B)) ls) := by
    intro ls
    induction ls with
    | nil =>
      intro acc
      simp only [List.foldl_nil]
      exact (Comp.bind_pure _).symm
    | cons ell ls ih =>
      intro acc
      rw [List.foldl_cons,ih]
      have step : mapC BasicResult.best (acc.bind fun st =>
          Comp.pay (packetGlue n (inputSize B)) (mapC (fun (b,v) => ⟨b,v :: st.visits⟩)
            (trial r ell st.best))) =
          acc.bind fun st => Comp.pay (packetGlue n (inputSize B)) (trialBest r ell st.best) := by
        unfold mapC
        rw [Comp.bind_assoc]
        congr 1
        funext st
        change mapC BasicResult.best (Comp.pay _ (mapC _ (trial r ell st.best))) = _
        rw [mapC_pay,mapC_mapC]
        rfl
      rw [step,Comp.bind_assoc,mapC_bind]
      rfl
  unfold basic
  rw [fold]
  simp [mapC]

/-! ### Wire encodings determine their values -/

theorem wordsQ_injective : Function.Injective wordsQ := by
  intro p q h
  simp only [wordsQ,List.cons.injEq,and_true] at h
  exact Rat.ext h.1 (by exact_mod_cast h.2)

theorem flatten_inj {c : ℕ} : ∀ {L L' : List (List ℤ)}, L.length = L'.length →
    (∀ l ∈ L, l.length = c) → (∀ l ∈ L', l.length = c) → L.flatten = L'.flatten → L = L'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: L, y :: L', h, hx, hy, e => by
    have lx : x.length = c := hx x (by simp)
    have ly : y.length = c := hy y (by simp)
    simp only [List.flatten_cons] at e
    obtain ⟨rfl,rest⟩ := List.append_inj e (lx.trans ly.symm)
    rw [flatten_inj (by simpa using h) (fun l hl => hx l (by simp [hl]))
      (fun l hl => hy l (by simp [hl])) rest]

theorem wordsV_length {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem wordsV_injective {n : ℕ} : Function.Injective (wordsV (n := n)) := by
  intro x y h
  have blocks : List.ofFn (fun i => wordsQ (x i)) = List.ofFn (fun i => wordsQ (y i)) := by
    apply flatten_inj (c := 2) (by simp) _ _ h
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      rfl
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      rfl
  funext i
  exact wordsQ_injective (congrFun (List.ofFn_injective blocks) i)

theorem wordsB_length {n : ℕ} (A : RationalBasis n) : (wordsB A).length = 1+2*n*n := by
  simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,wordsV_length,Nat.mul_comm,
    Nat.add_comm]

theorem wordsB_injective {n : ℕ} : Function.Injective (wordsB (n := n)) := by
  intro A A' h
  simp only [wordsB,List.cons.injEq,true_and] at h
  have blocks : List.ofFn (fun i => wordsV (A i)) = List.ofFn (fun i => wordsV (A' i)) := by
    apply flatten_inj (c := 2*n) (by simp) _ _ h
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact wordsV_length _
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact wordsV_length _
  funext i
  exact wordsV_injective (congrFun (List.ofFn_injective blocks) i)

theorem gammaWords_length {n : ℕ} (g : Gamma n) : (gammaWords g).length = 2+n+2*n*n := by
  simp only [gammaWords,List.length_cons,List.length_append,List.length_ofFn,wordsB_length]
  omega

theorem gammaWords_injective {n : ℕ} : Function.Injective (gammaWords (n := n)) := by
  rintro ⟨p,u,A⟩ ⟨p',u',A'⟩ h
  simp only [gammaWords,List.cons.injEq] at h
  obtain ⟨hp,rest⟩ := h
  obtain ⟨hu,hA⟩ := List.append_inj rest (by simp)
  have up : u = u' := by
    funext i
    exact_mod_cast congrFun (List.ofFn_injective hu) i
  have pp : p = p' := by exact_mod_cast hp
  rw [pp,up,wordsB_injective hA]

theorem gridWords_length {n : ℕ} (d : GridData n) : (gridWords d).length = 6+n+2*n*n := by
  simp only [gridWords,List.length_append,gammaWords_length,wordsQ,List.length_cons,
    List.length_nil]
  omega

theorem rootWords_injective {n : ℕ} :
    Function.Injective (fun dz : GridData n × Vec n => gridWords dz.1 ++ wordsV dz.2) := by
  rintro ⟨⟨g,ell,delta⟩,z⟩ ⟨⟨g',ell',delta'⟩,z'⟩ h
  obtain ⟨hd,hz⟩ := List.append_inj h (by rw [gridWords_length,gridWords_length])
  simp only [gridWords] at hd
  obtain ⟨hge,hdelta⟩ := List.append_inj hd (by simp [gammaWords_length,wordsQ])
  obtain ⟨hg,hell⟩ := List.append_inj hge (by simp [gammaWords_length])
  have hz' : wordsV z = wordsV z' := hz
  rw [gammaWords_injective hg,wordsQ_injective hell,wordsQ_injective hdelta,wordsV_injective hz']

theorem listWords_injective {n : ℕ} : Function.Injective (listWords (n := n)) := by
  intro xs ys h
  simp only [listWords,List.cons.injEq] at h
  obtain ⟨len,flat⟩ := h
  rw [List.flatMap_def,List.flatMap_def] at flat
  have blocks := flatten_inj (c := 2*n) (by simpa using (by exact_mod_cast len))
    (by intro l hl; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl; exact wordsV_length v)
    (by intro l hl; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl; exact wordsV_length v) flat
  exact List.map_injective_iff.mpr wordsV_injective blocks

/-- The wire words of a terminal return. -/
def termWords {n : ℕ} {B : RationalBasis n} (r : SearchResult B) : List ℤ :=
  answerWords (fun _ : Unit => []) (match r.stop with | none => .ok () | some e => .error e) ++
    wordsV r.best.val

theorem termTag_length (x : Answer Unit) : (answerWords (fun _ : Unit => []) x).length = 1 := by
  cases x <;> rfl

theorem termWords_best {n : ℕ} {B : RationalBasis n} (x y : SearchResult B)
    (h : termWords x = termWords y) : x.best = y.best := by
  obtain ⟨_,vec⟩ := List.append_inj h (by rw [termTag_length,termTag_length])
  exact Subtype.ext (wordsV_injective vec)

/-! ### One trial -/

theorem mapC_bind_out {α β γ : Type} (e : β → γ) (c : Comp α) (f : α → Comp β) :
    mapC e (c.bind f) = c.bind fun x => mapC e (f x) := by
  simp [mapC,Comp.bind_assoc]

theorem mapC_pure {α β : Type} (e : α → β) (x : α) : mapC e (Comp.pure x) = Comp.pure (e x) := by
  simp [mapC]

theorem trialBest_eq (r : Reduction) {n : ℕ} {B : RationalBasis n} (ell : ℚ) (best : Candidate B) :
    trialBest r ell best = (primeSearch B ell).bind (onAnswer (Comp.pure best) fun p =>
      (gamma B p).bind (onAnswer (Comp.pure best) fun g =>
      (preprocess r (inputSize B) ell g).bind (onAnswer (Comp.pure best) fun g' =>
      (root B g' ell).bind (onAnswer (Comp.pure best) fun dz =>
      (build (inputSize B) dz.1 (treeDepth n) dz.2).bind (onAnswer (Comp.pure best) fun xs =>
      (build (inputSize B) dz.1 (treeDepth n) dz.2).bind (onAnswer (Comp.pure best) fun ys =>
      mapC SearchResult.best (terminal dz.1 dz.2 xs ys best))))))) := by
  unfold trialBest trial
  rw [mapC_bind_out]
  refine congrArg _ (funext fun v => ?_)
  rcases v with e | p
  · exact mapC_pure _ _
  change mapC Prod.fst (Comp.bind _ _) = Comp.bind _ _
  rw [mapC_bind_out]
  refine congrArg _ (funext fun v => ?_)
  rcases v with e | g
  · exact mapC_pure _ _
  change mapC Prod.fst (Comp.bind _ _) = Comp.bind _ _
  rw [mapC_bind_out]
  refine congrArg _ (funext fun v => ?_)
  rcases v with e | g'
  · exact mapC_pure _ _
  change mapC Prod.fst (Comp.bind _ _) = Comp.bind _ _
  rw [mapC_bind_out]
  refine congrArg _ (funext fun v => ?_)
  rcases v with e | ⟨d,z⟩
  · exact mapC_pure _ _
  change mapC Prod.fst (Comp.bind _ _) = Comp.bind _ _
  rw [mapC_bind_out]
  refine congrArg _ (funext fun v => ?_)
  rcases v with e | xs
  · exact mapC_pure _ _
  change mapC Prod.fst (Comp.bind _ _) = Comp.bind _ _
  rw [mapC_bind_out]
  refine congrArg _ (funext fun v => ?_)
  rcases v with e | ys
  · exact mapC_pure _ _
  change mapC Prod.fst (mapC _ _) = mapC _ _
  rw [mapC_mapC]

/-- Glue operations of the seven wrapped calls of one trial. -/
structure Costs where
  prime : ℕ
  gamma : ℕ
  prep : ℕ
  root : ℕ
  first : ℕ
  second : ℕ
  term : ℕ

def Costs.total (k : Costs) : ℕ := k.prime+k.gamma+k.prep+k.root+k.first+k.second+k.term

/-- The incumbent of any supported terminal result with the returned words. -/
def pickBest {n : ℕ} {B : RationalBasis n} (T : Comp (SearchResult B)) (best : Candidate B)
    (y : List ℤ) : Candidate B :=
  if h : ∃ v, v ∈ T.value.support ∧ termWords v = y then (Classical.choose h).best else best

/-- One trial as the machine runs it: seven wrapped calls with their glue. -/
def opTrial (r : Reduction) {n : ℕ} (B : RationalBasis n) (k : Costs) (ell : ℚ)
    (best : Candidate B) : Comp (Candidate B) :=
  opStage k.prime (primeSearch B ell) (fun p : ℕ => [(p : ℤ)]) (Comp.pay 0 (Comp.pure best)) fun p =>
  opStage k.gamma (gamma B p) gammaWords (Comp.pay 0 (Comp.pure best)) fun g =>
  opStage k.prep (preprocess r (inputSize B) ell g) gammaWords (Comp.pay 0 (Comp.pure best)) fun g' =>
  opStage k.root (root B g' ell) (fun dz : GridData n × Vec n => gridWords dz.1 ++ wordsV dz.2)
    (Comp.pay 0 (Comp.pure best)) fun dz =>
  opStage k.first (build (inputSize B) dz.1 (treeDepth n) dz.2) listWords
    (Comp.pay 0 (Comp.pure best)) fun xs =>
  opStage k.second (build (inputSize B) dz.1 (treeDepth n) dz.2) listWords
    (Comp.pay 0 (Comp.pure best)) fun ys =>
  (Comp.pay k.term (mapC termWords (terminal dz.1 dz.2 xs ys best))).bind fun y =>
    Comp.pure (pickBest (terminal dz.1 dz.2 xs ys best) best y)

theorem opTrial_dom (r : Reduction) {n : ℕ} (B : RationalBasis n) (k : Costs) (ell : ℚ)
    (best : Candidate B) (j G : ℕ) (hG : j+k.total+9 ≤ G) :
    Dominates (Comp.pay j (opTrial r B k ell best)) (Comp.pay G (trialBest r ell best)) := by
  simp only [Costs.total] at hG
  rw [trialBest_eq]
  unfold opTrial
  apply level_dom (fun p q h => by simpa using h) (by omega)
  intro p _
  apply level_dom gammaWords_injective (by omega)
  intro g _
  apply level_dom gammaWords_injective (by omega)
  intro g' _
  apply level_dom rootWords_injective (by omega)
  intro dz _
  apply level_dom listWords_injective (by omega)
  intro xs _
  apply level_dom listWords_injective (by omega)
  intro ys _
  exact last_dom termWords_best best (by omega)

/-! ### The loop over scales -/

/-- The loop as the machine runs it: a test and a body per scale, then the exit. -/
def opLoop (r : Reduction) {n : ℕ} (B : RationalBasis n) (k : Costs) (next : ℕ) :
    List ℚ → Candidate B → Comp (Candidate B)
  | [], b => Comp.pay 3 (Comp.pure b)
  | ell :: ls, b => Comp.pay 3 ((Comp.pay next (opTrial r B k ell b)).bind (opLoop r B k next ls))

theorem runScales_mono (r : Reduction) {n : ℕ} (B : RationalBasis n) {g G : ℕ} (le : g ≤ G) :
    ∀ (ls : List ℚ) (b : Candidate B), Dominates (runScales r B g ls b) (runScales r B G ls b)
  | [], _ => Dominates.refl _
  | ell :: ls, b => Dominates.bind (Dominates.pay le (Dominates.refl _))
      (fun b' _ => runScales_mono r B le ls b')

theorem opLoop_dom (r : Reduction) {n : ℕ} (B : RationalBasis n) (k : Costs) (next g : ℕ)
    (hg : next+k.total+12 ≤ g) :
    ∀ (ls : List ℚ) (b : Candidate B),
      Dominates (opLoop r B k next ls b) (Comp.pay 3 (runScales r B g ls b))
  | [], _ => Dominates.refl _
  | ell :: ls, b => by
    have body := opTrial_dom r B k ell b next (g-3) (by omega)
    have step := Dominates.pay (le_refl 3) (Dominates.bind body
      (fun b' _ => opLoop_dom r B k next g hg ls b'))
    refine step.trans ?_
    change Dominates _ (Comp.pay 3 ((Comp.pay g (trialBest r ell b)).bind (runScales r B g ls)))
    rw [bind_pay,← pay_bind,Comp.pay_pay,show 3+(g-3) = g by omega]
    exact Dominates.refl _

/-- Start, loop and finish of the machine against the frozen basic model. -/
theorem basic_dom (r : Reduction) {n : ℕ} (B : RationalBasis n) (hB : ValidInput B) (k : Costs)
    (start next finish : ℕ)
    (budget : start+finish+next+k.total+18 ≤ packetGlue n (inputSize B)) :
    Dominates
      (((Comp.pay start (Comp.pure (initial B hB))).bind
        (opLoop r B k next (scaleGrid B hB.1))).bind fun b => Comp.pay finish (Comp.pure b))
      (mapC BasicResult.best (basic r B hB)) := by
  rw [basic_best,Comp.pay_pure_bind,bind_pay,Comp.bind_pure,Comp.pay_pay]
  obtain ⟨ell,rest,grid⟩ : ∃ ell rest, scaleGrid B hB.1 = ell :: rest := by
    obtain ⟨ell,member,_⟩ := scaleGrid_coverage B hB.1 hB.2
    cases h : scaleGrid B hB.1 with
    | nil => rw [h] at member; cases member
    | cons x xs => exact ⟨x,xs,rfl⟩
  rw [grid]
  let g := next+k.total+12
  have loop := opLoop_dom r B k next g le_rfl (ell :: rest) (initial B hB)
  refine (Dominates.pay (le_refl _) loop).trans ?_
  change Dominates (Comp.pay (finish+start) (Comp.pay 3
      ((Comp.pay g (trialBest r ell (initial B hB))).bind (runScales r B g rest))))
    ((Comp.pay (packetGlue n (inputSize B)) (trialBest r ell (initial B hB))).bind
      (runScales r B (packetGlue n (inputSize B)) rest))
  rw [Comp.pay_pay,← pay_bind,Comp.pay_pay]
  exact Dominates.bind (Dominates.pay (by omega) (Dominates.refl _))
    (fun b _ => runScales_mono r B (by omega) rest b)

end LinftySVP.Layered.Main.Impl.Basic
