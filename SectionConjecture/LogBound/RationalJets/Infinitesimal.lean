import SectionConjecture.LogBound.Division.Realize

/-!
# Maps out of the truncated local ring

Lemma 12.2 (`lem:equations`). Keep an arbitrary polynomial list, including singular points.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}
variable {x : σ → ℂ} {f : κ → MvPolynomial σ ℂ}
  {y : τ → ℂ} {g : ρ → MvPolynomial τ ℂ}

/-- The displacement ideal in the quotient by the equations. -/
def idealAt (i : ℕ) (x : σ → ℂ) (f : κ → MvPolynomial σ ℂ) : Ideal (Ring i x f) :=
  (origin ℂ σ (i + 1)).map (project i x f)

/-- The bound on the nilpotence order is uniform in both the
centre and the chosen list of equations. -/
theorem nil (i : ℕ) (x : σ → ℂ) (f : κ → MvPolynomial σ ℂ) :
    idealAt i x f ^ (i + 1) = ⊥ := by
  rw [idealAt, ← Ideal.map_pow, nilpotent, Ideal.map_bot]

/-- Every element differs from its value by an infinitesimal. -/
theorem reduces (i : ℕ) (hf : ∀ j, aeval x (f j) = 0) (z : Ring i x f) :
    z - algebraMap ℂ _ (residue i hf z) ∈ idealAt i x f := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ z
  change project i x f v - algebraMap ℂ _ (constant σ i v) ∈ _
  rw [← AlgHom.commutes (project i x f), ← map_sub]
  exact Ideal.mem_map_of_mem _ ((centre σ i).reduce v)

/-- A homomorphism out of the jet ring is determined by the
values of the original input coordinates. -/
theorem ext {A : Type} [CommRing A] [Algebra ℂ A] {u v : Ring i x f →ₐ[ℂ] A}
    (h : ∀ j, u (input i x f j) = v (input i x f j)) : u = v := by
  apply AlgHom.ext_of_adjoin_eq_top
    (Pullback.generators (generators ℂ σ (i+1)) (Ideal.span (Set.range (rows i x f))))
  rintro _ ⟨j, rfl⟩
  specialize h j
  simp only [input, Function.comp_apply, coord, map_add, AlgHom.commutes,
    add_left_inj] at h
  exact h

variable (i : ℕ) (x : σ → ℂ) (hg : ∀ j, aeval y (g j) = 0)
  (z : σ → Ring i y g) (hc : residue i hg ∘ z = x)

/-- Substitution about x into a second truncated local ring,
with no choice of polynomial representatives. -/
def expand : Space ℂ σ (i + 1) →ₐ[ℂ] Ring i y g :=
  Ideal.Quotient.liftₐ _ (aeval (fun j => z j - algebraMap ℂ _ (x j)))
    (fun p hp => vanish _ (nil i y g) (fun j => by
      rw [← hc]
      exact reduces i hg (z j)) p hp)

/-- The old coordinates evaluate to the specified tuple. -/
theorem expand_coord (j : σ) : expand i x hg z hc (coord (i + 1) x j) = z j := by
  rw [coord, map_add, AlgHom.commutes]
  change aeval (fun j => z j - algebraMap ℂ _ (x j)) (X j : MvPolynomial σ ℂ) + _ = _
  rw [aeval_X, sub_add_cancel]

/-- Factor the substitution through all the input equations. -/
def substitution (f : κ → MvPolynomial σ ℂ) (hf : ∀ j, aeval z (f j) = 0) :
    Ring i x f →ₐ[ℂ] Ring i y g := by
  have h : Ideal.span (Set.range (rows i x f)) ≤ RingHom.ker (expand i x hg z hc) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change expand i x hg z hc (aeval (coord (i + 1) x) (f j)) = 0
    rw [comp_aeval_apply]
    simpa only [expand_coord] using hf j
  exact Ideal.Quotient.liftₐ _ (expand i x hg z hc) (fun _ he => h he)

/-- Substitution is computed on inputs without truncating
or modifying the target coordinates. -/
theorem subst_input (f : κ → MvPolynomial σ ℂ) (hf : ∀ j, aeval z (f j) = 0) (j : σ) :
    substitution i x hg z hc f hf (input i x f j) = z j :=
  expand_coord i x hg z hc j

end
end SectionConjecture.LogBound.RationalJets
