import SectionConjecture.LogBound.SeedCategory.ChartFuel
import SectionConjecture.LogBound.SeedEstimates.GeometricTree
import SectionConjecture.LogBound.SeedCategory.OrdinaryFuel
import SectionConjecture.LogBound.SeedCategory.InverseColumns
import SectionConjecture.LogBound.SeedCategory.OrdinarySpans

/-!
# Specializing the ordered diagram at all steps

For #2721. Use the very same Plan that fixes the occurrences on the
sample pages. At paired inputs both transports have an ordinary frame.
Sums, duals and tensors within an input preserve this property.
Thereafter only the columns on each stratum are needed, including
at the preimage of an arbitrary map of charts. The resulting lists of
spanning vectors precede the choice of all marked points in a world.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open scoped PowerSeries LaurentSeries

variable {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The direct sum of the two ordinary input frames in their original order. -/
theorem OrdinaryFuel.plus {F : FlagFamily R m} {G : FlagFamily R n}
    (h : OrdinaryFuel F) (g : OrdinaryFuel G) :
    OrdinaryFuel (fun K _ ψ => (F K ψ).plus (G K ψ)) := by
  obtain ⟨A, e, he⟩ := h
  obtain ⟨B, d, hd⟩ := g
  refine ⟨glSum (A, B), Sum.elim e d, ?_⟩
  intro K _ ψ
  change (F K ψ).plus (G K ψ) = _
  rw [he ψ, hd ψ]
  let σ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
  let a := Units.map (σ.mapMatrix.toMonoidHom) A
  let b := Units.map (σ.mapMatrix.toMonoidHom) B
  have eq : (glSum (a, b)).val = spec ψ (glSum (A, B)).val := by
    change Matrix.fromBlocks (spec ψ A.val) 0 0 (spec ψ B.val) =
      spec ψ (Matrix.fromBlocks A.val 0 0 B.val)
    ext (i | i) (j | j) <;> simp [spec]
  rw [← eq]
  exact plus_framed a b e d

theorem OrdinaryFuel.steps {F : FlagFamily R n} (h : OrdinaryFuel F) :
    FiniteSteps F ∧ ∀ j, HasColumns F j := by
  obtain ⟨A, d, hd⟩ := h
  have eq : F = (fun (K : Type) [Field K] (ψ : R →+* K) => framed (spec ψ A.val) d) := by
    funext K _ ψ
    exact hd ψ
  rw [eq]
  exact ⟨FiniteSteps.of_frame _ _, HasColumns.of_frame _ _⟩

end SectionConjecture.LogBound.SeedCategory.Pivot

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open SectionConjecture.LogBound.SeedCategory.Pivot
open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open scoped PowerSeries LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {n : FI}
  {B : P → PointComparison n} {F : FlagFamily R n}

/-- The only chart hypotheses below the powered inputs concern the individual rays. -/
def Seed.OnChart (d : Seed R P n B F) : Prop := by
  induction d with
  | pair _ _ _ W V =>
    exact OrdinaryFuel (fun K _ ψ => (W K ψ).F) ∧ OrdinaryFuel (fun K _ ψ => (V K ψ).F)
  | unit => exact True
  | plus _ _ a b | tensor _ _ a b => exact a ∧ b
  | dual _ a => exact a

open SectionConjecture.LogBound.SeedCategory.GenericArcs
open FlagGeneration.GeometricDetection

/-- The individual ray tests on a detector use one adapted chart, the same
coefficient map and the given marks. One frame determinant works for both
slopes, including when the second one is zero. -/
theorem Seed.pair_on_chart [Algebra ℚ R] (Y : HodgeEstimate n) [DecidableEq Y.ι]
    (j : P → EmbeddingReturn Y.B.D) (i : Y.ι) (g : Matrix n n Y.B.A) (e : n → ℤ)
    (a : FaceFormula Y.B.face (sheet g)) (b : FaceFormula Y.B.face (form Y.V i))
    (f : Y.B.D.A →+* R) (s t : R) (hu : IsUnit ((sheet g).map f)) :
    (Seed.pair n Y j (faceArc a b f i s e) (faceArc a b f i t e)).OnChart :=
  ⟨OrdinaryFuel.of_face _ _ _ _ _ _ hu, OrdinaryFuel.of_face _ _ _ _ _ _ hu⟩

theorem Seed.ordinary (d : Seed R P n B F) (h : d.OnChart) : OrdinaryFuel F := by
  induction d with
  | pair _ _ _ W V =>
    change OrdinaryFuel (fun K _ ψ => (W K ψ).F) ∧ OrdinaryFuel (fun K _ ψ => (V K ψ).F) at h
    exact h.1.tensor h.2.dual
  | unit => exact OrdinaryFuel.unit _
  | plus a b ha hb =>
    change a.OnChart ∧ b.OnChart at h
    exact (ha h.1).plus (hb h.2)
  | tensor a b ha hb =>
    change a.OnChart ∧ b.OnChart at h
    exact (ha h.1).tensor (hb h.2)
  | dual a ha => exact (ha h).dual

variable {φ : P → R →+* ℂ}

theorem Plan.columns [IsNoetherianRing R] (d : Plan φ n B F)
    (h : ∀ s ∈ d.inputs, s.seed.OnChart) : FiniteSteps F ∧ ∀ j, HasColumns F j := by
  induction d with
  | fuel s => exact (s.seed.ordinary (h s (List.mem_singleton_self s))).steps
  | plus a b ha hb =>
    change ∀ s ∈ a.inputs ++ b.inputs, _ at h
    obtain ⟨u, hu⟩ := ha (fun s hs => h s (List.mem_append_left _ hs))
    obtain ⟨v, hv⟩ := hb (fun s hs => h s (List.mem_append_right _ hs))
    exact ⟨u.plus v, fun j => (hu j).plus (hv j)⟩
  | map a f _ _ ha =>
    obtain ⟨u, hu⟩ := ha h
    exact ⟨u.map f.dr, fun j => (hu j).map f.dr⟩
  | comap a f _ _ ha =>
    obtain ⟨u, hu⟩ := ha h
    exact ⟨u.comap f.dr, fun j => (hu j).comap f.dr⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
