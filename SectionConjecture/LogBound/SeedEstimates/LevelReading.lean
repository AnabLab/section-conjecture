import SectionConjecture.LogBound.SeedEstimates.LevelJets
import SectionConjecture.LogBound.TorusCharts.SpreadLine

/-!
# Mark and jet coordinates on the first marking spread

For #2719 and #2721, trmark 95–119. The same ring map gives the generic
mark needed by the common towers, the chart units and all jet entries.
All nonzero tests on that desk are units at every subsequent evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DeskList

open SAV AV Vertical MvPolynomial TorusCharts GenericData PeriodFlags
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FormalFlags Groups

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K : Type} [Field K] [CharZero K]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K ℂ]
  {L F : IntermediateField ℚ ℂ} {D : Desk L} {d r : ℕ}

local notation "A" => MvPolynomial (Fin n) U.C.R
local notation "ρ" => algebraMap (MvPolynomial (Fin n) U.C.R) K

variable {ι J : Type} {T : FlagData L (n + (model G).dim)} {π : MvPolynomial ι ℚ →+* D.A}
    {t : FrameData T d r} {S : Set D.A} {xl : J → ℂ}

local notation "x₀" => genericList t L.val.toRingHom (values π L.val.toRingHom S) xl

/-- Read the spread chosen by `Setup.marking_spread` or
`Setup.separated_spread` without making another choice of its centre.
The ambient map is the finite model's generic point. -/
theorem at_centre (c : JetChart t D) (onto : Function.Surjective π)
    {t₀ : FlagData F (n + (model G).dim)} {s : FlagData K (n + (model G).dim)} {σ : F →+* K} {i : F ≤ L}
    (a : JetOver σ t₀ s) (b : JetOver (IntermediateField.inclusion i).toRingHom t₀ T)
    (hs : ∀ j, s.y j = ρ (U.z j)) (hσ : ∀ w : F, algebraMap K ℂ (σ w) = w.val)
    (B : Centre U N K (markingField K x₀)) {base : A →+* B.ring}
    (auxTests : Set (MvPolynomial J (MvPolynomial (Fin n) U.C.R)))
    (v : TorusCharts.GenericData.Reading ρ x₀ base B.M.e (genericTests d r (checks A ι S) auxTests)) :
    ∃ ψ : D.A →+* B.ring,
      D.eval D.zero = (TorusCharts.GenericData.Reading.ambient B.M.e).comp ψ ∧
      (∀ w, (B.M.e (ψ w) : ℂ) = (D.val w).val) ∧
      (∀ j, ψ (π (X j)) = v.coord (.inr (.inl (.inl j)))) ∧
      (∀ j, ψ (c.entry j) = v.coord (.inl j)) ∧
      (∀ j, ψ (c.entry (.inl j)) = B.spreadChart (X j)) ∧
      (∀ w ∈ S, w ≠ 0 → IsUnit (ψ w)) ∧
      c.target ((TorusCharts.GenericData.Reading.ambient B.M.e).comp ψ) =
        (flag s d r).vecScale (algebraMap K ℂ) := by
  let q := B.spreadChart.comp (C.comp (algebraMap ℚ k))
  obtain ⟨ψ, hp, gens, entry, units⟩ := on_spread c onto q v
  have mark := generic_mark D L.val.toRingHom (RingHom.id ℂ) (fun _ => rfl)
    (TorusCharts.GenericData.Reading.ambient B.M.e) ψ hp
  refine ⟨ψ, mark, hp, gens, entry, ?_, units, ?_⟩
  · intro j
    apply v.ambient_injective
    change (B.M.e (ψ _) : ℂ) = _
    rw [hp, c.value, FrameData.val, ← b.coord]
    change (t₀.y j).val = _
    rw [← hσ, a.coord, hs, Centre.spreadChart, RingHom.comp_apply, eval₂Hom_X']
    exact (congrArg Subtype.val (B.M.base (U.z j))).symm
  · have eq : (TorusCharts.GenericData.Reading.ambient B.M.e).comp ψ = L.val.toRingHom.comp D.val :=
      RingHom.ext hp
    rw [eq, ← level_flag a b (algebraMap K ℂ) hσ, ← c.generic, JetChart.target,
      JetChart.target, ModuleFlag.scale_frame]
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DeskList
