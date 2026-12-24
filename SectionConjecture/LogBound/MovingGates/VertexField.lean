import SectionConjecture.LogBound.MovingGates.Route
import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# The markings along a path: one number field

The coefficients of all vertex markings of a route lie in one number field
(`exists_field_route`). This is the analogue of `MarkedChart.mixed_nf` for the vertices of a
path (`trchoice.tex` l.22–28: all coefficients lie in a number field fixed at `k`). It is the
number field over which the moving leaf gates are stored (`stored_gate`).

* Conjugating a vertex marking by a Galois automorphism conjugates the centre of the chart
  and the arc (`IsVertex.up_base`, `up_vertexLine`). Conjugates that agree on the field of the
  centre and on the coefficients of the arc are vertex markings with the same data, so they
  differ by an element of the group. The Galois orbit is therefore finite
  (`IsVertex.finite_orbit`).
* `nf_of_finite'` then puts the coefficients in one number field. Every other vertex marking
  at the same vertex is a push of this one, so it has the same coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison
open MarkedCharts

variable {S : Bottom} {M : MarkedChart S} {U : Coords S}

/-- A conjugate of a vertex marking on the base: the expansion at the conjugate centre. -/
theorem IsVertex.up_base {c : S.A} {u : Polynomial qbar} {χ : M.F.A →+* Puiseux U.Var qbar}
    (h : IsVertex M U c u χ) (τ : qbar →+* qbar) (x : S.A) :
    Puiseux.up τ (χ (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      U.baseSeries (τ.comp M.q) x := by
  rw [h.base, ← U.up_comp_baseSeries, RingHom.comp_apply]

variable (M U) in
/-- The conjugate of the line coordinate of a vertex: conjugate centre, conjugate arc. -/
theorem up_vertexLine (τ : qbar →+* qbar) (c : S.A) (u : Polynomial qbar) :
    Puiseux.up τ (vertexLine M U c u) =
      U.baseSeries (τ.comp M.q) c + (u.map τ).eval₂ HahnSeries.C (U.zRoot ^ (M.e : ℕ)) := by
  have hC : (Puiseux.up τ).comp (HahnSeries.C : qbar →+* Puiseux U.Var qbar) =
      HahnSeries.C.comp τ := RingHom.ext fun a => by
    simp only [RingHom.comp_apply, HahnSeries.C_apply, Puiseux.up_single]
  rw [vertexLine, map_add, ← U.up_comp_baseSeries, RingHom.comp_apply, Polynomial.hom_eval₂,
    hC, map_pow, U.up_zRoot, Polynomial.eval₂_map]

/-- The Galois orbit of a vertex marking is finite: conjugates agreeing on the field of the
centre and on the coefficients of the arc differ by an element of the group. -/
theorem IsVertex.finite_orbit {c : S.A} {u : Polynomial qbar}
    {χ : M.F.A →+* Puiseux U.Var qbar} (h : IsVertex M U c u χ) :
    (Set.range fun σ : Gal(qbar/ℚ) => (Puiseux.up σ.toRingEquiv.toRingHom).comp χ).Finite := by
  let f : S.A →ₐ[ℚ] qbar := M.q.toRatAlgHom
  have : Algebra.FiniteType ℚ f.range :=
    .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.IsIntegral ℚ f.range := .of_injective f.range.val Subtype.val_injective
  have : Module.Finite ℚ f.range := Algebra.IsIntegral.finite
  let key (σ : Gal(qbar/ℚ)) : (f.range →ₐ[ℚ] qbar) × (Fin (u.natDegree + 1) → qbar) :=
    (σ.toAlgHom.comp f.range.val, fun i => σ (u.coeff i))
  have hfin : (Set.range key).Finite := by
    refine ((Set.finite_univ (α := f.range →ₐ[ℚ] qbar)).prod (Set.Finite.pi (t := fun i : Fin (u.natDegree + 1) =>
      (minpoly ℚ (u.coeff i)).rootSet qbar) fun i => Polynomial.rootSet_finite _ _)).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨Set.mem_univ _, fun i _ => ?_⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral (u.coeff i)), ?_⟩
    show Polynomial.aeval (σ.toAlgHom (u.coeff i)) (minpoly ℚ (u.coeff i)) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have : Finite (Set.range key) := hfin.to_subtype
  let y (σ : Gal(qbar/ℚ)) := (Puiseux.up σ.toRingEquiv.toRingHom).comp χ
  choose lift hlift using Set.rangeFactorization_surjective (f := key)
  refine (Set.finite_range fun p : Set.range key × M.G =>
    M.F.push p.2 (y (lift p.1))).subset ?_
  rintro _ ⟨σ, rfl⟩
  let k := Set.rangeFactorization key σ
  have hk : key (lift k) = key σ := congrArg Subtype.val (hlift k)
  have hq : (lift k).toRingEquiv.toRingHom.comp M.q = σ.toRingEquiv.toRingHom.comp M.q :=
    RingHom.ext fun a => DFunLike.congr_fun (congrArg Prod.fst hk) ⟨f a, f.mem_range_self a⟩
  have hu : u.map (lift k).toRingEquiv.toRingHom = u.map σ.toRingEquiv.toRingHom := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_map]
    by_cases hn : n ≤ u.natDegree
    · exact congrFun (congrArg Prod.snd hk) ⟨n, Nat.lt_succ_of_le hn⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn), map_zero, map_zero]
  obtain ⟨g, hg⟩ := M.exists_push_eq_of U (y := y (lift k)) (z := y σ)
    (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, h.up_base, h.up_base, hq])
    (by rw [RingHom.comp_apply, RingHom.comp_apply, h.line, up_vertexLine,
      up_vertexLine, hq, hu])
  exact ⟨⟨k, g⟩, hg⟩

variable {L : Type}

/-- **One number field** (`trchoice.tex` l.22–28). All coefficients of all vertex markings of
a route lie in one number field. -/
theorem exists_field_route (r : Route S L) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
      ∀ (γ : r.Markings M U) (i : Fin (r.n + 1)) (y : M.F.A) (j : U.Var → ℤ),
        ((γ i).1 y).coeff j ∈ K := by
  classical
  have hv (i : Fin (r.n + 1)) : ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
      ∀ χ : M.F.A →+* Puiseux U.Var qbar, IsVertex M U (r.centre i) (r.arc i) χ →
        ∀ (y : M.F.A) (j : U.Var → ℤ), (χ y).coeff j ∈ K := by
    by_cases h : ∃ χ, IsVertex M U (r.centre i) (r.arc i) χ
    · obtain ⟨χ₀, h₀⟩ := h
      obtain ⟨K, hK, hχ₀⟩ := nf_of_finite' χ₀ h₀.finite_orbit
      refine ⟨K, hK, fun χ hχ y j => ?_⟩
      obtain ⟨g, hg⟩ := M.exists_push_eq_of U (y := χ₀) (z := χ)
        (fun x => by rw [h₀.base, hχ.base]) (by rw [h₀.line, hχ.line])
      rw [← hg, Torsor.push_apply]
      exact hχ₀ _ j
    · exact ⟨⊥, inferInstance, fun χ hχ => absurd ⟨χ, hχ⟩ h⟩
  choose K hK hKm using hv
  have : ∀ i, FiniteDimensional ℚ (K i) := hK
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite,
    fun γ i y j => le_iSup K i (hKm i (γ i).1 (γ i).2 y j)⟩

end

end SectionConjecture.LogBound.MovingGates
