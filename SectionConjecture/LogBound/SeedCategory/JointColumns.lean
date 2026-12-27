import SectionConjecture.LogBound.SeedCategory.PlanColumns

/-!
# The marked arrow entries and the same specialized flag

For #2721 and #3672. The coordinates of the marked chart determine the
whole finite list of ordinary arrows as well as the vectors spanning
every step of the central flag. This uses the same homomorphism into
the scale field. The marking, the actual coordinate identities and
the comparison with the Betti frame are separate geometric inputs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open SectionConjecture.LogBound.SeedCategory.Pivot
open SectionConjecture.LogBound.Active.Stage (test)
open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open scoped LaurentSeries

variable {R P ι : Type} [CommRing R] [Tangent.Current] {n : FI}
  {φ : P → R →+* ℂ} {B : P → PointComparison n} {F : FlagFamily R n}

private theorem arrow_entries (d : Plan φ n B F) :
    ∃ A : Set R, A.Finite ∧ ∀ a ∈ d.arrows, ∀ i j, a.2.2.dr i j ∈ A := by
  let L (a : Σ i j, Arrow R i j) :=
    Set.range (fun ij : a.2.1.α × a.1.α => a.2.2.dr ij.1 ij.2)
  refine ⟨⋃ a ∈ {a | a ∈ d.arrows}, L a, ?_, ?_⟩
  · exact d.arrows.finite_toSet.biUnion fun a _ => Set.finite_range _
  · exact fun a ha i j => Set.mem_biUnion ha ⟨(i, j), rfl⟩

/-- Each mark sees all the arrow entries, including repeated uses of the same seed. -/
theorem Plan.lift [Finite ι] (d : Plan φ n B F)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale} [Nonempty S.Pick]
      (mark : S.Pick → ★ P) (x : ι → S.K),
      (∀ p j, S.twist p (x j) = ☆(φ ⬡(mark p) (π (MvPolynomial.X j)))) →
      ∃ ψ : R →+* S.K, (∀ j, ψ (π (MvPolynomial.X j)) = x j) ∧
        (Stage.mk ψ mark).entries d := by
  obtain ⟨A, hA, ha⟩ := arrow_entries d
  refine (lift_at_marks φ π hπ A hA).mono ?_
  intro M h _ _ _ _ S _ mark x hx
  obtain ⟨ψ, hv, he⟩ := h S.twist mark x hx
  exact ⟨ψ, hv, fun a hmem p i j => he p _ (ha a hmem i j)⟩

omit [Tangent.Current] in
private theorem map_id_flag {K : Type} [Field K] (ψ : R →+* K) (Y : ModuleFlag K⸨X⸩ n) :
    ModuleFlag.map (castL ((1 : Matrix n n R).map ψ)) Y = Y := by
  rw [Matrix.map_one ψ ψ.map_zero ψ.map_one, castL,
    Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat]

/-- Before choosing the world, fix finitely many lists of ordinary vectors.
At the stage, a single lift reads all the de Rham arrows, and works for every
step and every match with the given sequence of ordinary centres. -/
theorem Plan.spans [Finite ι] [IsNoetherianRing R] (d : Plan φ n B F)
    (h : ∀ s ∈ d.inputs, s.seed.OnChart)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π) (e : ℕ → R →+* ℂ) :
    ∃ (T : Type) (_ : Finite T) (k : T → ℕ) (v : ∀ a, ℕ → Fin (k a) → n.α → ℂ),
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale} [Nonempty S.Pick]
      (mark : S.Pick → ★ P) (x : ι → S.K),
      (∀ p j, S.twist p (x j) = ☆(φ ⬡(mark p) (π (MvPolynomial.X j)))) →
      ∃ ψ : R →+* S.K, (∀ j, ψ (π (MvPolynomial.X j)) = x j) ∧
        (Stage.mk ψ mark).entries d ∧
        ∀ (i : ★ ℕ) (p : S.Pick), (∀ b, S.twist p (x b) = ✧(e i (π (MvPolynomial.X b)))) →
        ∀ j : ℤ, ∃ a : T,
          test {l | (F ℂ (e l)).sp j = Submodule.span ℂ (Set.range (v a l))} i ∧
          (F S.K ψ).sp.vecScale (S.twist p) j = Submodule.span (★ ℂ)
            (Set.range fun t z => (✧(v a i t z) : ★ ℂ)) := by
  obtain ⟨steps, cols⟩ := d.columns h
  obtain ⟨T, ht, k, v, cmp⟩ := steps.spans cols π hπ (1 : Matrix n n R) e
  refine ⟨T, ht, k, v, ((d.lift π hπ).and cmp).mono ?_⟩
  intro M hm _ _ _ _ S _ mark x hx
  obtain ⟨ψ, hψ, read⟩ := hm.1 mark x hx
  refine ⟨ψ, hψ, read, fun i p agree => ?_⟩
  obtain ⟨θ, hθ, hsteps⟩ := hm.2 i (S.twist p) x agree
  have eq : θ = ψ := lift_at_centre_unique π hπ fun b => (hθ b).trans (hψ b).symm
  subst θ
  simpa only [map_id_flag] using hsteps

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
