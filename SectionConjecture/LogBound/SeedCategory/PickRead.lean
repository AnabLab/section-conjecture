import SectionConjecture.LogBound.SeedCategory.PacketRay
import SectionConjecture.LogBound.SeedCategory.RayTests

/-!
# The common chart lift at a certified pick

Trmark 95–111. The same coefficient map reads both the parameters
and the ordinary field at the chosen return of the detector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot Transport Period Nonstandard

variable {R P : Type} [CommRing R] [Tangent.Current]
    {n : FI} {H : HodgeEstimate n} {φ : P → R →+* ℂ} {j : P → EmbeddingReturn H.B.D}
    {g : GaugeAt φ H j} (c : Formula g)

local notation "η" => (g.f ∘ H.B.face.X)

/-- The actual target coordinates of a certified step. -/
theorem lands : ∀ᵂ M, ∀ [AutWorld M] {l : Ix} [Finite l.E] {Y : EstimateFamily l}
    [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)
    {d} {v} (_h : Y.Cert S d y v) (p : S.Pick) (i : Ax Y),
    S.twist p (r.b i) = loc Y (Y.landing (v p)) i := by
  eventually M =>
  intro _ l _ Y _ S y r d v h p i
  change p.map (r.b i) = _
  rw [← r.here]
  have hr := (h.admits p).right
  generalize v p = w at hr ⊢
  transfer [hr]
  rw [← hr.1]
  exact (DFunLike.congr_fun hr.2 _).symm.trans (w.spec _)

private theorem read_constant (b : H.E) :
    ∀ᵂ M, ∀ [AutWorld M] {S : Scale} (p : S.Pick) (m : ★P), S.Over ☆H.E →
      ☆(φ m (FaceFormula.coeff g.f b)) = p.map ☆(algebraMap H.E ℂ b) := by
  eventually M =>
  rintro _ S ⟨i,q⟩ m ho
  unfold Scale.Over at ho
  transfer [ho]
  exact (DFunLike.congr_fun (constants (g := g) m) b).trans (ho.2 i q b).symm

private theorem read_coord (i : H.ι) :
    ∀ᵂ M, ∀ (m : ★P), ☆(φ m (η i)) = ☆(H.basePt (j m).y i) := by
  eventually M =>
  intro m
  transfer
  exact congrFun (coordinates (g := g) m) i

theorem pick_read (s t : R) :
    ∀ᵂ M, ∀ [AutWorld M] {S : Scale} (p : S.Pick) (m : ★P) (ψ : R →+* S.K),
      S.Over ☆H.E →
      (∀ a ∈ c.tests s t, S.twist p (ψ a) = ☆(φ m a)) →
      (∀ b, (S.K.subtype.comp ψ).comp (FaceFormula.coeff g.f) (Module.finBasis ℚ H.E b) =
        ☆(algebraMap H.E ℂ (Module.finBasis ℚ H.E b))) ∧
      ∀ i : H.ι, S.twist p (ψ (η i)) = ☆(H.basePt (j m).y i) := by
  have ec := Filter.eventually_all.mpr fun b =>
    read_constant (g := g) (Module.finBasis ℚ H.E b)
  have ex := Filter.eventually_all.mpr fun i => read_coord (g := g) i
  refine (ec.and ex).mono ?_
  intro M hs _ _ S p m ψ ho h
  have ht := (c.read_tests s t (l := fun a => S.twist p (ψ a)) (r := fun a => ☆(φ m a)) h).2.2.1
  constructor
  · intro b
    apply p.σ.injective
    change S.twist p (ψ _) = p.map _
    refine (ht _ (Or.inr ⟨b, rfl⟩)).trans ?_
    exact hs.1 b p m ho
  · intro i
    exact (ht _ (Or.inl ⟨i, rfl⟩)).trans (hs.2 i m)

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
