import SectionConjecture.LogBound.SeedEstimates.Scaled

/-!
# One format for the issued moving and scalar preparations

The menu and the pile of modes are fixed by the invoice. A change of
the probe height affects only the reference operand. The register
bound therefore needs no bound on that height.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Filter VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open scoped Alphabet

theorem large_of_probe_le {r : Recipe} {D : ℕ} {J B t t₀ : ℝ}
    (h : DiagramBounds.large D r J t₀ B) (ht : t ≤ t₀) :
    DiagramBounds.large D r J t B := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  refine ⟨ha, hb, hc, le_trans ?_ hd, he⟩
  have hx : |max (t + J) 0| ≤ |max (t₀ + J) 0| := by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (add_le_add ht le_rfl) le_rfl
  simp only [Recipe.refMenu, Menu.known, probeSide, shape, face, logo, Seed.Shape.bound]
  exact max_le_max (max_le_max (max_le_max (max_le_max le_rfl hx) le_rfl) le_rfl) le_rfl

/-- Choose the format after the finite invoices and before any scale,
marking, pattern, field, mode or gate. The register inequality is uniform
in the probe height. For the full job use any height below the chosen cap. -/
theorem uniform_invoice_formats [Digit] [OriginalSpaceLaws]
    {Z : Type} [Finite Z] {U : Z → Type} [∀ z, Fintype (U z)]
    (I : ∀ z, U z → Type) [∀ z q, Finite (I z q)]
    {N : ℕ} {T J ε : ℝ} {A : Z → ℝ}
    (bill : ∀ z, Budget (I z) N T J (A z) ε) (t₀ : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ z : Z,
      ∀ {k : ℝ} {R : U z → ℕ → Type} {p : Plan R N}
        {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {m : SampleProduct (I z) R Y},
      Ready k m p →
      let d := (bill z).invoice.order k m p
      d.meal.menu = (bill z).invoice.recipe.menu ∧
      d.anc.form = (bill z).invoice.recipe.side ∧
        ∀ {M : ℕ → Reg ℕ}, (∀ n, Capacity (counter k M n) n) →
        ∀ {K : Type} [Field K] (ℓ : PrescribedBranch K)
          (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf (I z)) (Fleet Bool K))
          (q : Probe Y) (t : ℝ) (n : ℕ),
          Crew VolumeComparison.tick atTop k (signal k n) D (job ℓ g d q J t n).X ∧
            (t ≤ t₀ → (job ℓ g d q J t n).Form k n D) := by
  refine eventually_all.mpr fun z => ?_
  filter_upwards [DiagramBounds.eventually_large (bill z).invoice.recipe J t₀
    (bill z).invoice.budget] with D hd
  intro k R p Y _ _ m hr d
  obtain ⟨hrec, hw⟩ := (bill z).issued.sign _ _ _ hr
  rw [← hrec] at hd
  refine ⟨congrArg Recipe.menu hrec, congrArg Recipe.side hrec, ?_⟩
  intro M hm K _ ℓ g q t n
  have hk := zero_lt_one.trans_le hr.one
  have h : (job ℓ g d q J t₀ n).Form k n D := render_form hk (hm n) hd hw
  exact ⟨h.crew, fun ht => render_form hk (hm n) (large_of_probe_le hd ht) hw⟩

end
end SectionConjecture.LogBound.SeedEstimates
