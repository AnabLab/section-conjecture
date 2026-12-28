import SectionConjecture.LogBound.SeedEstimates.FiniteDeskMarks
import SectionConjecture.LogBound.MarkedCharts.CompactPlaces
import SectionConjecture.LogBound.GeneratingLine.GroundLift
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A finite choice of desk evaluations for the retained complex place

The place in a retained row is allowed to vary. Each proposed desk has
only finitely many readings at each algebraic point. Compactness gives
a finite family of alternatives before selecting levels. A single one
works on the given ultrafilter, simultaneously for every origin lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Filter

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {K : IntermediateField ℚ ℂ} {D : Desk K}

private theorem open_reading {R : Type} [CommRing R] (u : R →+* k) (σ : k →+* ℂ)
    (finite : (Set.range fun ψ : k →+* ℂ => ψ.comp u).Finite) :
    IsOpen {ψ : Sol (algebraMap ℤ ℂ) k | ψ.toRingHom.comp u = σ.comp u} := by
  classical
  let read : Sol (algebraMap ℤ ℂ) k → R → ℂ := fun ψ a => ψ (u a)
  let target : R → ℂ := fun a => σ (u a)
  have hc : Continuous read := continuous_pi fun a => Sol.continuous_apply _
  have fin : (Set.range read).Finite := by
    refine (finite.image (fun f : R →+* ℂ => (f : R → ℂ))).subset ?_
    rintro _ ⟨ψ, rfl⟩
    exact ⟨ψ.toRingHom.comp u, ⟨ψ.toRingHom, rfl⟩, rfl⟩
  have eq : {ψ : Sol (algebraMap ℤ ℂ) k | ψ.toRingHom.comp u = σ.comp u} =
      read ⁻¹' (Set.range read \ {target})ᶜ := by
    ext ψ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_range_self, true_and, Set.mem_singleton_iff, not_not]
    exact ⟨fun e => funext fun a => RingHom.congr_fun e a, fun e => RingHom.ext (congrFun e)⟩
  rw [eq]
  exact fin.sdiff.isClosed.isOpen_compl.preimage hc

set_option maxHeartbeats 400000 in
private theorem finite_chart_copies (R : (k →+* ℂ) → Type) [∀ σ, CommRing (R σ)]
    (I : (k →+* ℂ) → Type) [∀ σ, Finite (I σ)] (u : ∀ σ, I σ → R σ →+* k)
    (finite : ∀ σ x, (Set.range fun ψ : k →+* ℂ => ψ.comp (u σ x)).Finite) :
    ∃ C : Finset (k →+* ℂ),
      (∀ ψ : k →+* ℂ, ∃ σ ∈ C, ∀ x, ψ.comp (u σ x) = σ.comp (u σ x)) ∧
      ∀ (ν : ℕ → k →+* ℂ) (L : Ultrafilter ℕ), ∃ σ ∈ C,
        ∀ᶠ i in L.toFilter, ∀ x, (ν i).comp (u σ x) = σ.comp (u σ x) := by
  classical
  let U (σ : k →+* ℂ) := ⋂ x : I σ,
    {ψ : Sol (algebraMap ℤ ℂ) k | ψ.toRingHom.comp (u σ x) = σ.comp (u σ x)}
  have op (σ) : IsOpen (U σ) :=
    isOpen_iInter_of_finite fun x => open_reading (u σ x) σ (finite σ x)
  have cover : (Set.univ : Set (Sol (algebraMap ℤ ℂ) k)) ⊆ ⋃ σ, U σ := by
    intro ψ _
    exact Set.mem_iUnion.mpr ⟨ψ.toRingHom, Set.mem_iInter.mpr fun _ => rfl⟩
  obtain ⟨C, all⟩ := (MarkedCharts.compact_places k).elim_finite_subcover U op cover
  have pick (ψ : k →+* ℂ) : ∃ σ ∈ C, ∀ x, ψ.comp (u σ x) = σ.comp (u σ x) := by
    obtain ⟨σ, hs, h⟩ := Set.mem_iUnion₂.mp (all (Set.mem_univ (MarkedCharts.complexPoint ψ)))
    exact ⟨σ, hs, Set.mem_iInter.mp h⟩
  refine ⟨C, pick, fun ν L => ?_⟩
  exact (Ultrafilter.eventually_exists_mem_iff (f := L) C.finite_toSet
    (P := fun σ i => ∀ x, (ν i).comp (u σ x) = σ.comp (u σ x))).mp
      (Eventually.of_forall fun i => pick (ν i))

/-- The family and all its finite lists are allowed to depend on the
proposed embedding. For an actual spread take I σ to be its origin fibre
and u σ x to be the restriction of x along the desk map. -/
theorem finite_desk_copies (F : (k →+* ℂ) → IntermediateField ℚ ℂ)
    (B : ∀ σ, Desk (F σ)) (I : (k →+* ℂ) → Type) [∀ σ, Finite (I σ)]
    (u : ∀ σ, I σ → (B σ).A →+* k) :
    ∃ C : Finset (k →+* ℂ),
      (∀ ψ : k →+* ℂ, ∃ σ ∈ C, ∀ x, ψ.comp (u σ x) = σ.comp (u σ x)) ∧
      ∀ (ν : ℕ → k →+* ℂ) (L : Ultrafilter ℕ), ∃ σ ∈ C,
        ∀ᶠ i in L.toFilter, ∀ x, (ν i).comp (u σ x) = σ.comp (u σ x) :=
  finite_chart_copies (fun σ => (B σ).A) I u
    (fun σ x => finite_desk_places (D := B σ) (u σ x))

set_option maxHeartbeats 400000 in
/-- The first finite family may be chosen even before the torsion point
or spread. Only the field of each proposed desk is needed here. -/
theorem finite_ground_copies [IsAlgClosed k]
    (F : (k →+* ℂ) → IntermediateField ℚ ℂ) [∀ σ, FiniteDimensional ℚ (F σ)] :
    ∃ j : ∀ σ, F σ →+* k, (∀ (σ : k →+* ℂ) (a : F σ), σ (j σ a) = a.val) ∧
      ∃ C : Finset (k →+* ℂ),
        (∀ ψ : k →+* ℂ, ∃ σ ∈ C, ψ.comp (j σ) = algebraMap (F σ) ℂ) ∧
        ∀ (ν : ℕ → k →+* ℂ) (L : Ultrafilter ℕ), ∃ σ ∈ C,
          ∀ᶠ i in L.toFilter, (ν i).comp (j σ) = algebraMap (F σ) ℂ := by
  choose j F₀ hF₀ val mem using fun σ => GeneratingLine.exists_ground_lift σ (F σ)
  have fin (σ : k →+* ℂ) (_ : Unit) :
      (Set.range fun ψ : k →+* ℂ => ψ.comp (j σ)).Finite := by
    refine (Set.finite_range (fun q : F σ →ₐ[ℚ] ℂ => q.toRingHom)).subset ?_
    rintro _ ⟨ψ, rfl⟩
    exact ⟨(ψ.comp (j σ)).toRatAlgHom, rfl⟩
  obtain ⟨C, pick, fix⟩ := finite_chart_copies (fun σ => ↥(F σ)) (fun _ => Unit)
    (fun σ _ => j σ) fin
  have eq (σ) : σ.comp (j σ) = algebraMap (F σ) ℂ := RingHom.ext (val σ)
  refine ⟨j, val, C, fun ψ => ?_, fun ν L => ?_⟩
  · obtain ⟨σ, hs, h⟩ := pick ψ
    exact ⟨σ, hs, (h ()).trans (eq σ)⟩
  · obtain ⟨σ, hs, h⟩ := fix ν L
    exact ⟨σ, hs, h.mono fun i hi => (hi ()).trans (eq σ)⟩

section Ground

variable [IsAlgClosed k] {R A : Type} [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A]

set_option maxHeartbeats 400000 in
/-- Over the proposed embedding this follows from the generic overlap
alone. The constants of the desk are algebraic numbers, so each has a
preimage in the algebraically closed scalar field. -/
theorem overGround_of_lift (ι : D.A →+* A) (χ : R →ₐ[k] k)
    (σ : k →+* ℂ) (g : R →+* ℂ) (constants : g.comp (algebraMap k R) = σ)
    (overlap : ∀ x y, g x = (D.val y).val → algebraMap R A x = ι y)
    (j : D.E →+* k) (val : ∀ a, σ (j a) = a.val) (ψ : k →+* ℂ)
    (agree : ψ.comp j = algebraMap D.E ℂ) (u : Sol χ.toRingHom A) :
    OverGround D (ψ.comp (u.toRingHom.comp ι)) := by
  intro a
  let c := j a
  let y := algebraMap D.E D.A a
  have eq : g (algebraMap k R c) = (D.val y).val := by
    rw [D.eq]
    exact (RingHom.congr_fun constants c).trans ((val a).trans (D.a.commutes a).symm)
  change ψ (u (ι y)) = a.val
  rw [← overlap _ _ eq, u.commutes]
  exact (congrArg ψ (χ.commutes c)).trans (RingHom.congr_fun agree a)

theorem scalar_overGround (ι : D.A →+* A) (χ : R →ₐ[k] k)
    (σ : k →+* ℂ) (g : R →+* ℂ) (constants : g.comp (algebraMap k R) = σ)
    (overlap : ∀ x y, g x = (D.val y).val → algebraMap R A x = ι y)
    (u : Sol χ.toRingHom A) :
    OverGround D (σ.comp (u.toRingHom.comp ι)) := by
  obtain ⟨j, _, _, val, _⟩ := GeneratingLine.exists_ground_lift σ D.E
  exact overGround_of_lift (D := D) ι χ σ g constants overlap j val σ (RingHom.ext val) u

/-- When the selected copy agrees on the desk, every projected origin
is read at exactly the same complex point as in the design. -/
theorem retained_overGround (ι : D.A →+* A) (χ : R →ₐ[k] k)
    (σ : k →+* ℂ) (g : R →+* ℂ) (constants : g.comp (algebraMap k R) = σ)
    (overlap : ∀ x y, g x = (D.val y).val → algebraMap R A x = ι y)
    (ν : ℕ → k →+* ℂ) (L : Ultrafilter ℕ)
    (agree : ∀ᶠ i in L.toFilter, ∀ u : Sol χ.toRingHom A,
      (ν i).comp (u.toRingHom.comp ι) = σ.comp (u.toRingHom.comp ι)) :
    ∀ᶠ i in L.toFilter, ∀ u : Sol χ.toRingHom A,
      OverGround D ((ν i).comp (u.toRingHom.comp ι)) ∧
      ∀ o : D.Mark, D.eval o = (ν i).comp (u.toRingHom.comp ι) →
        D.eval o = σ.comp (u.toRingHom.comp ι) := by
  filter_upwards [agree] with i hi
  intro u
  rw [hi u]
  exact ⟨scalar_overGround (D := D) ι χ σ g constants overlap u, fun _ h => h⟩

end Ground

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
