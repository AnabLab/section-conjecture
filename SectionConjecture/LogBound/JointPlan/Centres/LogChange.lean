import SectionConjecture.LogBound.JointPlan.Centres.LogSeries
import SectionConjecture.LogBound.Coding.JetUnit

/-!
# Logarithmic coordinates on the ambient jets

In §17.3 (trrank 220–227), a logarithmic displacement at a torus
coordinate with centre `y` is `log (1 + X / y) / τ`. An unmarked
slot is left alone. All substitutions are made in the quotient
by total degree, so the two composites have to agree on the generators
of the whole algebra, including its nilpotents.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- Pull a normalized logarithmic displacement back to ordinary coordinates.
A missing torus centre denotes an unchanged slot. -/
def logShift (n : ℕ) (τ : ℂˣ) (c : Option ℂˣ) (x : A) : A :=
  match c with
  | none => x
  | some y => τ⁻¹.val • jetLog n (y⁻¹.val • x)

/-- The ordinary displacement expressed in normalized logarithms. -/
def expShift (n : ℕ) (τ : ℂˣ) (c : Option ℂˣ) (x : A) : A :=
  match c with
  | none => x
  | some y => y.val • jetExp n (τ.val • x)

variable (n : ℕ) (τ : ℂˣ) (c : Option ℂˣ)

theorem map_logShift (f : A →ₐ[ℂ] B) (x : A) :
    f (logShift n τ c x) = logShift n τ c (f x) := by
  cases c with
  | none => rfl
  | some y =>
    simp only [logShift, jetLog, map_smul, ← Polynomial.aeval_algHom_apply]

theorem map_expShift (f : A →ₐ[ℂ] B) (x : A) :
    f (expShift n τ c x) = expShift n τ c (f x) := by
  cases c with
  | none => rfl
  | some y =>
    simp only [expShift, jetExp, map_smul, ← Polynomial.aeval_algHom_apply]

private theorem logShift_mem {I : Ideal A} {x : A} (hx : x ∈ I) :
    logShift n τ c x ∈ I := by
  have hz : Ideal.Quotient.mkₐ ℂ I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ I (logShift n τ c x) = 0
  rw [map_logShift, hz]
  cases c <;> simp [logShift, jetLog, ← Polynomial.coeff_zero_eq_aeval_zero',
    PowerSeries.coeff_trunc]

private theorem expShift_mem {I : Ideal A} {x : A} (hx : x ∈ I) :
    expShift n τ c x ∈ I := by
  have hz : Ideal.Quotient.mkₐ ℂ I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ I (expShift n τ c x) = 0
  rw [map_expShift, hz]
  cases c <;> simp [expShift, jetExp, ← Polynomial.coeff_zero_eq_aeval_zero',
    PowerSeries.coeff_trunc]

private theorem expShift_logShift {x : A} (hx : x ^ (n + 1) = 0) :
    expShift n τ c (logShift n τ c x) = x := by
  cases c with
  | none => rfl
  | some y =>
    have h : (y⁻¹.val • x) ^ (n + 1) = 0 := by rw [smul_pow, hx, smul_zero]
    simp only [expShift, logShift, smul_smul, Units.mul_inv, one_smul, jetExp_jetLog h]

private theorem logShift_expShift {x : A} (hx : x ^ (n + 1) = 0) :
    logShift n τ c (expShift n τ c x) = x := by
  cases c with
  | none => rfl
  | some y =>
    have h : (τ.val • x) ^ (n + 1) = 0 := by rw [smul_pow, hx, smul_zero]
    simp only [logShift, expShift, smul_smul, Units.inv_mul, one_smul, jetLog_jetExp h]

variable {σ : Type} (z : σ → Option ℂˣ)

private def substitute (v : σ → Ambient.Space ℂ σ (n + 1))
    (hv : ∀ j, v j ∈ Ambient.origin ℂ σ (n + 1)) :
    Ambient.Space ℂ σ (n + 1) →ₐ[ℂ] Ambient.Space ℂ σ (n + 1) :=
  Ideal.Quotient.liftₐ _ (aeval v)
    (Equations.Jet.vanish _ (Ambient.nilpotent ℂ σ (n + 1)) hv)

private theorem substitute_delta (v : σ → Ambient.Space ℂ σ (n + 1))
    (hv : ∀ j, v j ∈ Ambient.origin ℂ σ (n + 1)) (j : σ) :
    substitute n v hv (Ambient.delta ℂ σ (n + 1) j) = v j :=
  aeval_X v j

/-- The mutually inverse changes of chart through order `n` at a marked
centre, including all mixed monomials (trrank 220–227). -/
def logChange : Ambient.Space ℂ σ (n + 1) ≃ₐ[ℂ] Ambient.Space ℂ σ (n + 1) :=
  AlgEquiv.ofAlgHom
    (substitute n (fun j => logShift n τ (z j) (Ambient.delta ℂ σ (n + 1) j))
      fun j => logShift_mem n τ (z j) (Ambient.member ℂ σ (n + 1) j))
    (substitute n (fun j => expShift n τ (z j) (Ambient.delta ℂ σ (n + 1) j))
      fun j => expShift_mem n τ (z j) (Ambient.member ℂ σ (n + 1) j))
    (by
      apply AlgHom.ext_of_adjoin_eq_top (Ambient.generators ℂ σ (n + 1))
      rintro _ ⟨j, rfl⟩
      rw [AlgHom.comp_apply, substitute_delta, map_expShift, substitute_delta]
      exact expShift_logShift n τ (z j) (Coding.JetUnit.nil j))
    (by
      apply AlgHom.ext_of_adjoin_eq_top (Ambient.generators ℂ σ (n + 1))
      rintro _ ⟨j, rfl⟩
      rw [AlgHom.comp_apply, substitute_delta, map_logShift, substitute_delta]
      exact logShift_expShift n τ (z j) (Coding.JetUnit.nil j))

/-- The logarithmic change on a single generator. -/
theorem logChange_delta (j : σ) :
    logChange n τ z (Ambient.delta ℂ σ (n + 1) j) =
      logShift n τ (z j) (Ambient.delta ℂ σ (n + 1) j) :=
  aeval_X (fun k => logShift n τ (z k) (Ambient.delta ℂ σ (n + 1) k)) j

/-- The inverse change on a single generator. -/
theorem logChange_symm_delta (j : σ) :
    (logChange n τ z).symm (Ambient.delta ℂ σ (n + 1) j) =
      expShift n τ (z j) (Ambient.delta ℂ σ (n + 1) j) :=
  aeval_X (fun k => expShift n τ (z k) (Ambient.delta ℂ σ (n + 1) k)) j

/-- Restricting to a sublist of slots commutes with the change of chart. -/
theorem logChange_reindex {ρ : Type} (ι : ρ → σ)
    (f : Ambient.Space ℂ ρ (n + 1) →ₐ[ℂ] Ambient.Space ℂ σ (n + 1))
    (hf : ∀ j, f (Ambient.delta ℂ ρ (n + 1) j) = Ambient.delta ℂ σ (n + 1) (ι j))
    (x : Ambient.Space ℂ ρ (n + 1)) :
    f (logChange n τ (z ∘ ι) x) = logChange n τ z (f x) := by
  have he : f.comp (logChange n τ (z ∘ ι)).toAlgHom = (logChange n τ z).toAlgHom.comp f := by
    apply AlgHom.ext_of_adjoin_eq_top (Ambient.generators ℂ ρ (n + 1))
    rintro _ ⟨j, rfl⟩
    change f (logChange n τ (z ∘ ι) _) = logChange n τ z (f _)
    rw [logChange_delta, map_logShift, hf, logChange_delta]
    rfl
  exact DFunLike.congr_fun he x

end
end SectionConjecture.LogBound.JointPlan.Centres
