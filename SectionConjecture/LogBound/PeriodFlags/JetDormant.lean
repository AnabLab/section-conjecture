import SectionConjecture.LogBound.PeriodFlags.JetKummerFlag
import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.JointPlan.Centres.MatrixDisplay
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn
import OAI.AlgebraicGeometry.ZilberPink.Availability.HodgeCocharacter

/-!
# The dormant flag of a jet sum

The unit tensor factor labels independent polynomial rows. The common
Tate shift is applied to both summands only when reading the display.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Availability
open JointPlan.Centres

variable {G H : Hall} {h d R : ℕ}

/-- Tensoring with a direct sum of units takes the same Hodge step in each row. -/
theorem mem_copies_F {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (V : Panel 2 H J) (v : H.Mark) (k : ℤ) (x : I × J → ℂ) :
    x ∈ (((Panel.powers 2 H I 0).tensor V).fiber v).F k ↔
      ∀ i, (fun j => x (i, j)) ∈ (V.fiber v).F k := by
  change x ∈ convSub vecTensor (stepF (I → ℂ) (-0)) (V.fiber v).F k ↔ _
  constructor
  · intro hx i
    let ev : (I × J → ℂ) →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j => LinearMap.proj (i, j)
    have sub : convSub vecTensor (stepF (I → ℂ) (-0)) (V.fiber v).F k ≤
        ((V.fiber v).F k).comap ev := by
      apply convSub_le
      intro a b hab
      rw [Submodule.map₂_le]
      intro u hu y hy
      by_cases ha : a ≤ -0
      · change u i • y ∈ (V.fiber v).F k
        exact Submodule.smul_mem _ _ ((V.fiber v).opposed.antiF (show k ≤ b by omega) hy)
      · rw [stepF, if_neg ha, Submodule.mem_bot] at hu
        simp [hu]
    exact sub hx
  · intro hx
    have dec : x = ∑ i, vecTensor (Pi.single i (1 : ℂ)) (fun j => x (i, j)) := by
      funext p
      simp [Finset.sum_apply, Pi.single_apply, ite_mul]
    rw [dec]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine le_convSub vecTensor (stepF (I → ℂ) (-0)) (V.fiber v).F (zero_add k) ?_
    exact Submodule.apply_mem_map₂ vecTensor (by simp [stepF]) (hx i)

variable {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}

/-- The shot uses the target mark. No choice of Hodge basis is needed to read the sum. -/
theorem jetSum_quiescent (r : Pass G H) (z : EmbeddingReturn G)
    (k : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    Sum.elim P D ∈ quiescent (z.shot ((jetSum (R := R) U V).pull r)).H k ↔
      P ∈ (U.fiber (r.lift z.y)).F k ∧
        ∀ i, (fun ν => D (i, ν)) ∈ (V.fiber (r.lift z.y)).F k := by
  rw [PointComparison.H, quiescent_mu]
  change Sum.elim P D ∈ sumSub ((U.fiber (r.lift z.y)).F k)
    ((((Panel.powers 2 H (Request h d) 0).tensor V).fiber (r.lift z.y)).F k) ↔ _
  rw [mem_sumSub]
  exact and_congr Iff.rfl (mem_copies_F V (r.lift z.y) k D)

/-- The two local geometric identifications suffice for the displayed dormant flag. -/
theorem jetSum_movingDormant {S : MarkedWires.Shape} {L : Ranks.Hodge h d R}
    {A : HodgeData S L} {arc : Bool} {b : Location A arc} (E : Extension b)
    (r : Pass G H) (z : EmbeddingReturn G)
    (left : (U.fiber (r.lift z.y)).F = (A.coefficient arc).F)
    (right : ∀ (k : ℤ) (x : Request h (R - 1) → ℂ),
      x ∈ (V.fiber (r.lift z.y)).F k ↔ ∀ ν : Request h (R - 1), (ν.degree : ℤ) < k →
        (Extension.shift E.endpoint (polynomial x)).coeff (Finsupp.equivFunOnFinite.symm ν.exp) = 0)
    (t : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    Sum.elim P D ∈ quiescent (z.shot ((jetSum (R := R) U V).pull r)).H (t - R) ↔
      E.movingDormant t P D := by
  rw [jetSum_quiescent, left, Extension.movingDormant]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [right]
  refine forall_congr' fun ν => imp_congr ?_ Iff.rfl
  omega

open KummerPanel

/-- The duplicate block needs only the normalization of the chosen
logarithms. Its full filtration is forced by the polynomial power. -/
theorem CommonBoundary.movingDormant
    {B : Panel 2 H (Unit ⊕ Fin h)} {y : Fin h → H.Aˣ}
    {logs : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (logs j v) = H.eval v (y j)}
    (e : CommonBoundary hz B) (pow : PolynomialPower B (R - 1) V)
    {S : MarkedWires.Shape} {L : Ranks.Hodge h d R} {A : HodgeData S L}
    {arc : Bool} {b : Location A arc} (E : Extension b)
    (r : Pass G H) (z : EmbeddingReturn G)
    (left : (U.fiber (r.lift z.y)).F = (A.coefficient arc).F)
    (ha : ∀ j, E.endpoint j = logs j (r.lift z.y) / tatePeriod)
    (t : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    Sum.elim P D ∈ quiescent (z.shot ((jetSum (R := R) U V).pull r)).H (t - R) ↔
      E.movingDormant t P D :=
  jetSum_movingDormant E r z left
    (e.mem_polynomial_F pow (r.lift z.y) E.endpoint ha) t P D

end SectionConjecture.LogBound.PeriodFlags
