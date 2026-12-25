import SectionConjecture.PartI.LevelChart
import SectionConjecture.PartI.JointLogs
import SectionConjecture.PartI.Omit
import SectionConjecture.Foundations.LogHom
import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.PartI.LevelLift
import SectionConjecture.PartI.LevelLogs

/-!
# The level `b` tuple and its logarithm condition (draft Theorem 7.5)

Two steps of the proof of Theorem 7.5 (`thm:cutoff`, layerfinite.tex l.240–246) for
`MarkDescent.exists_levelSpace_logInSpan` in `PartI/Main.lean`:

* `exists_levelChartRing_hom_of_mem_baseTuples` (**Lift**): a base tuple lifts to the cover
  space at a level, through the residue maps of its marks;
* `logInSpan_of_jointLogTest` (**Logarithms**): the simultaneous logarithm test at `ℓ`, with the
  trace to `E` (cutjoint.tex l.174–178), gives (7.lincut) for a point of `B(ℚ_ℓ)`,
  `B = Res_{E/ℚ} F_b`, made of the images of the local values.

The step between them (**Values**, `MarkDescent.exists_levelMap_eq_image`) identifies the image
of the lifted tuple with such a point. It uses the descent data, so it stays in
`PartI/Main.lean`.
-/

namespace SectionConjecture.PartI

open IsDedekindDomain SAV AV Weil
open scoped NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K}

open Classical in
/-- **Lift** (draft Theorem 7.5, layerfinite.tex l.234–236 and l.246–247: the level `b` tuple
over a base tuple). Let `x` be a base tuple at `ℓ` in the chart `s`, and let `U` contain the
values of the section. Then `x` lifts to the cover space: there is a map
`ψ : LevelChartRing U s → ℚ̄_ℓ` whose kernel lies over `x`, and at each coordinate `ι`, `ψ` is
the residue map `β ∘ r` of a mark `Z` at a place `w`, after some `g ∈ Gal(Ω/F)` with image in
`U`.

Proof. Write `x` as the kernel of the evaluation `χ` of a marked tuple. Its chart is `s`, since
the idempotents of `TowerRing` separate the charts. At `ι`, `χ` is `β ∘ r ∘ g₀` on
`geomChart K F (s ι)` for a mark `Z` and some `g₀ ∈ Gal(Ω/F)`. Choose `g` with image
`f(res g₀)` in `π₁(X)`: it lies over `U` (`hfU`), and it agrees with `g₀` on `K̄ · F`, since
`res g = res g₀` (`hres`). The valuation ring of `Z` contains `g(geomChart K F (s ι))` and is
integrally closed, so it contains `g(levelChart K F U (s ι))` (as in `chartBase_le_comap`). By the
constants condition of the tuple, the maps `β ∘ r ∘ g` are `K̄`-linear for the twisted structures
on `LevelRing` and the structure on `ℚ̄_ℓ` through the embedding of the tuple. Their tensor
product `ψ` restricts to `χ` on `ChartRing K F E s`.

Proof: from `exists_levelRing_hom_of_markedTuple` and `exists_piTensorProduct_algHom`. -/
theorem exists_levelChartRing_hom_of_mem_baseTuples {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} (hres : ∀ g, pi1Res K F (f g) = g) {U : Subgroup (Pi1 K F)}
    (hfU : ∀ g, f g ∈ U) (s : Coord K F E → Bool) (ℓ : Nat.Primes)
    {x : TowerSpace K F E} (hx : x ∈ baseTuples E φ f ℓ) (hxs : x ∈ Set.range (chartPoint s)) :
    ∃ ψ : LevelChartRing K F E U s →+* PadicAlgCl ℓ.val,
      levelProj U s ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ = x ∧
      ∀ ι : Coord K F E, ∃ (w : HeightOneSpectrum (𝓞 K))
        (Z : MarkedPlace φ f (Place.finite w)) (g : Gal(Ω F / F))
        (β : AlgebraicClosure (Place.finite w).Completion →+* PadicAlgCl ℓ.val),
        (g : Pi1 K F) ∈ U ∧ IsIntegralLocalEmbedding w β ∧
        ∀ a : levelChart K F U (s ι), ∃ h : g a ∈ Z.W,
          ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
            (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι a) = β (Z.r ⟨g a, h⟩) := by
  obtain ⟨e, -, t, s', χ, hχc, hχv, rfl⟩ := hx
  obtain ⟨η, hη⟩ := hxs
  -- the idempotents of `TowerRing` separate the charts
  obtain rfl : s = s' := chartPoint_specialization η _ (by rw [← hη]; exact subset_closure rfl)
  choose w Z g β ρ hgU hβ hρc hρ hρχ using
    fun ι ↦ exists_levelRing_hom_of_markedTuple (U := U) hres hfU t χ hχv ι
  let : Algebra (Kbar K F) (PadicAlgCl ℓ.val) := e.toAlgebra
  obtain ⟨ψ, hψ⟩ := exists_piTensorProduct_algHom fun ι ↦
    ({ ρ ι with commutes' := hρc ι } : LevelRing K F E U (s ι) ι →ₐ[Kbar K F] PadicAlgCl ℓ.val)
  let χA : ChartRing K F E s →ₐ[Kbar K F] PadicAlgCl ℓ.val := { χ with commutes' := hχc }
  have hcomp : ψ.comp (levelChartMap U s) = χA :=
    PiTensorProduct.algHom_ext fun ι ↦ AlgHom.ext fun a ↦ by
      change ψ (levelChartMap U s (chartCoord s ι a)) = χ (chartCoord s ι a)
      rw [levelChartMap_chartCoord, hψ]
      exact hρχ ι a
  refine ⟨ψ.toRingHom, ?_, fun ι ↦ ⟨w ι, Z ι, g ι, β ι, hgU ι, hβ ι, fun a ↦ ?_⟩⟩
  · have hker : (RingHom.ker ψ.toRingHom).comap (levelChartMap U s).toRingHom =
        RingHom.ker χ := by
      rw [RingHom.comap_ker]
      exact congrArg RingHom.ker (congrArg AlgHom.toRingHom hcomp)
    exact congrArg (chartPoint s) (PrimeSpectrum.ext hker)
  · obtain ⟨h, hh⟩ := hρ ι a
    exact ⟨h, (hψ ι a).trans hh⟩

open TauCeti.AlgebraicGeometry in
/-- **Logarithms** (draft Theorem 7.5, layerfinite.tex l.240–246; the trace to `E` as in
cutjoint.tex l.174–178). Let `J' = J_K` for an abelian variety `J` over `E`, and let local points
`y w ∈ J'(K_w)` pass the simultaneous logarithm test at `ℓ`. Let `a : J → F_b`, and let
`Q₀ ∈ B(ℚ_ℓ)`, for `B = Res_{E/ℚ} F_b`, have the images `a(y w)` as components: its image under
`E ⊗ ℚ_ℓ → K_w` is `a(y w)` for every `w ∣ ℓ` (`hQ₀`). Then, after base change to `ℚ̄` and
`ℚ̄_ℓ`, the logarithm of `Q₀` lies in the span of the logarithms of generators `P` of
`B(ℚ) = F_b(E)`: this is (7.lincut), `eq:lincut`.

Proof. The test gives `log_w y_w = Σ_P c_P log_w P` over points `P ∈ J(K)`, with `c_P ∈ ℚ_ℓ`
independent of `w`. Apply `a` (functoriality of logarithms,
`OriginChart.exists_log_coordinate_of_hom`). At a place `u ∣ ℓ` of `E`, the component
`z_u ∈ F_b(E_u)` of `Q₀` becomes `a(y w)` over `K_w` for every `w ∣ u`. Apply
`Σ_{w ∣ u} Tr_{K_w/E_u}`: on `log_w z_u` it gives `[K : E] log_u z_u`, and on `log_w a(P)` it
gives `log_u Tr_{K/E} a(P)`, since logarithms commute with the Galois action. (If `ℓ` splits in
`K`, this is the sum over the embeddings over `E` of cutjoint.tex l.174–176.) The trace
`Tr_{K/E} a(P) ∈ F_b(E) = B(ℚ)` is an integral combination of the `P i` (`hP`), with the same
coefficients at every `u`. Dividing by `[K : E]`, `log Q₀` is a `ℚ_ℓ`-combination of the
`log P i` in `Lie B(ℚ_ℓ) = ∏_{u ∣ ℓ} Lie F_b(E_u)`. Base change of the chart to `ℚ̄` and the
continuous map `ℚ_ℓ → ℚ̄_ℓ` (`OriginChart.HasLog.baseChange`, `OriginChart.HasLog.map`) give
the claim.

Proof: from `exists_coeff_of_jointLogTest`, `passes_of_forall_algHom`, `logInSpan_of_passes`. -/
theorem logInSpan_of_jointLogTest {J' : AbVar K}
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J'.Point (Place.finite w).Completion)
    {J : AbelianVariety E} (hJ : J' = (ofTC J).baseChange K) {Fb : AbelianVariety E}
    (a : J ⟶ Fb) (W : Restriction ℚ E (ofTC Fb)) {s' : ℕ} (P : Fin s' → W.abVar.Point ℚ)
    (hP : Submodule.span ℤ (Set.range P) = ⊤) (ℓ : ℕ) [Fact ℓ.Prime]
    (htest : JointLogTest J' y ℓ) (Q₀ : W.abVar.Point ℚ_[ℓ])
    (hQ₀ : ∀ w : HeightOneSpectrum (𝓞 K), ‖(ℓ : (Place.finite w).Completion)‖ < 1 →
      ∀ ι : ℚ_[ℓ] →+* (Place.finite w).Completion, Continuous ι →
        (ofTC Fb).map (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
            fun _ _ ↦ .all _ _) (W.pointEquiv ℚ_[ℓ] Q₀) =
          homPoint (ofTCHom a) _ (baseChangePointEquiv (ofTC J) _ (hJ ▸ y w)))
    [Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ)] :
    LogInSpan (fun i ↦ toBaseChange (k := AlgebraicClosure ℚ) W.abVar
        (W.abVar.map (Algebra.ofId ℚ (AlgebraicClosure ℚ)) (P i)))
      (toBaseChange (k := AlgebraicClosure ℚ) W.abVar
        (W.abVar.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toRatAlgHom Q₀)) := by
  obtain ⟨O⟩ := originChart_nonempty (ofTC Fb)
  let u (τ : E →+* ℂ_[ℓ]) : O.Logarithm (EmbCp ℓ τ) := (EmbCp.exists_logarithm τ O).some
  obtain ⟨c, hc⟩ := exists_coeff_of_jointLogTest y hJ a ℓ htest _ hQ₀ O u
  exact (logInSpan_of_passes W P hP ℓ Q₀ u
    (passes_of_forall_algHom ℓ u _ c hc)).baseChange_algebraicClosure

end SectionConjecture.PartI
