import LinftySVP.Layered.Proofs.C5.WorkBitsInstall

namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open private ProfiledChange ProfiledChange.mk ProfiledChange.trace ProfiledChange.change ProfiledChange.basis
  LocalChange LocalChange.work LocalChange.calls LocalChange.change LocalChange.basis Profile.weaken Profile.bind profile_empty profile_query
  profile_arithmetic lll_no_calls from LinftySVP.Layered.Proofs.C5.Cost

/-- Only exponent variables enter the arithmetic check. Matrix and oracle
hypotheses can contain unrelated, much larger natural-number expressions. -/
macro "cwork_degree" : tactic => `(tactic| (clear * -; first | decide | (norm_num1; omega)))

macro "cwork_fixed " h:term : tactic => `(tactic| (
  apply power_raise $h
  · with_reducible cwork_monomial $h
  · cwork_degree))

theorem primal_at {x e m d k} (hx : Large x) (o : Oracle) (B : Mat m d) (h : FullColRank B)
    (hd : 0 < d) (dk : d ≤ k) (ex : ExactUpTo o k) (hm : m ≤ x) (dx : d ≤ x)
    (w : width B ≤ x^e) : ProfiledChange B (primal o B) o k (x^(10^10*(e+1))) := by
  let z := (o B).out
  obtain ⟨nz,zw⟩ := exact_digits_at hx o B h w hd dk ex
  change zwidth z ≤ _ at zw
  have fee : arithmeticFee (width B+zwidth z)+1 ≤ x^(3000*(e+1)) := by
    unfold arithmeticFee; cwork_bound hx
  have q := profile_query o B hd dk h fee (power_raise hx w (by omega))
  have ins := install_at (k := (e+1)*256) hx B h z nz hd hm dx (power_raise hx w (by omega)) zw
  let p := 3000*(e+1)
  let t := 10000000*((e+1)*256+1)
  have localProfile : Profile (install B z) o k (x^t) :=
    profile_empty o k (x^t) (LocalChange.calls ins) (LocalChange.work ins)
  have tr : Profile (primal o B) o k (x^p+x^t) :=
    Profile.bind (f := install B) q localProfile
  have admin : x^p+x^t ≤ x^(10^10*(e+1)) := by
    apply power_raise hx (power_add hx (Nat.le_refl (x^p)) (Nat.le_refl (x^t)))
    dsimp only [p,t]; cwork_degree
  have out : (primal o B).out = (install B z).out := rfl
  apply ProfiledChange.mk
  · exact Profile.weaken tr le_rfl admin
  · rw [out]; exact power_raise hx (LocalChange.change ins) (by cwork_degree)
  · rw [out]; exact power_raise hx (LocalChange.basis ins) (by cwork_degree)

end LinftySVP.Layered.Main.C5.WorkBits
