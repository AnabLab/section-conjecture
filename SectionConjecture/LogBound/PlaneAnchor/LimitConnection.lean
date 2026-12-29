import SectionConjecture.LogBound.PlaneAnchor.LimitFrame
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.AdaptedFrame
import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalTensorOperations

/-!
# The tangential connection on the Hom quotient

On the face the Legendre factor, pulled back by the time coordinate alone,
has zero tangential connection. Inserting the second Hom column therefore
intertwines the two connections. We can test the period equation locally
on each plot, with the Betti quotient constant in that plot's frame.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.LimitConnection

open Matrix Filter Topology
open scoped KaehlerDifferential
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero tensorConnection)
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open LimitFrame

variable {S : Hall} {n : Type} [Fintype n] [DecidableEq n]
  {Y : Panel 2 S n} {ω : Matrix n n Ω[S.A⁄ℚ]}

/-- The smooth coefficient connection in tensor indices, after restriction
to the tangential directions and contraction along a plot. -/
def hit (ω : Matrix n n Ω[S.A⁄ℚ]) (g : Plot S) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  (tensorConnection ω (0 : Matrix (Fin 2) (Fin 2) Ω[S.A⁄ℚ])).map g.hit

theorem hit_put (ω : Matrix n n Ω[S.A⁄ℚ]) (g : Plot S) (t : Fin 2) :
    hit ω g * put ℂ n t = put ℂ n t * ω.map g.hit := by
  ext ⟨i,r⟩ j
  rw [mul_put, put_mul]
  by_cases h : r = t <;> simp [hit, tensorConnection, h]

/-- One local flat frame near the center of each plot suffices. Its
comparison on the rest of the disk may be extended arbitrarily. -/
theorem fits_local (h : ∀ g : Plot S,
    ∃ (q : Matrix n (n × Fin 2) ℂ) (U : ℂ → Matrix (n × Fin 2) (n × Fin 2) ℂ),
      (∀ᶠ z in 𝓝 (0 : ℂ), (Y.P (g.pt z)).val = q * U z * put ℂ n 1) ∧
      HasMatrixDerivAtZero U (U 0 * hit ω g)) : Y.Fits ω := by
  intro g
  obtain ⟨q, U, hp, hu⟩ := h g
  change HasMatrixDerivAtZero (fun z => (Y.P (g.pt z)).val)
    ((Y.P (g.pt 0)).val * ω.map g.hit)
  refine (((HasMatrixDerivAtZero.const q).mul hu).mul_const (put ℂ n 1)).congr hp ?_
  rw [hp.self_of_nhds, Matrix.zero_mul, zero_add]
  simp only [Matrix.mul_assoc, hit_put]

variable {q : Matrix n (n × Fin 2) ℂ} {U : S.Mark → Matrix (n × Fin 2) (n × Fin 2) ℂ}
  {d : n → ℤ}

/-- Plot equation for the untwisted Hom comparison on the marking space. -/
def Tangential (U : S.Mark → Matrix (n × Fin 2) (n × Fin 2) ℂ)
    (ω : Matrix n n Ω[S.A⁄ℚ]) : Prop :=
  ∀ g : Plot S, HasMatrixDerivAtZero (fun z => U (g.pt z)) (U (g.pt 0) * hit ω g)

theorem fits (hu : Tangential U ω)
    (hp : ∀ s, (Y.P s).val = q * U s * put ℂ n 1) : Y.Fits ω :=
  fits_local fun g => ⟨q, fun z => U (g.pt z), Eventually.of_forall fun z => hp (g.pt z), hu g⟩

/-- In the two plane grades the sparsity condition is automatic.
The plot equation already implies continuity of the comparison. -/
theorem sound (hu : Tangential U ω)
    (hp : ∀ s, (Y.P s).val = q * U s * put ℂ n 1)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (hf : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d)) : Y.Sound := by
  refine sound_of_adapted (fits hu hp) ?_ hf
  intro i j hij
  exact (not_lt_of_ge ((sub_nonpos.mpr (hd j).2).trans (hd i).1) hij).elim

/-- The induced Hom filtration supplies the adapted flag in the
very same columns as the comparison. -/
theorem flag (R : Matrix n n S.A) (b : ℂ)
    (hp : ∀ s, (Y.P s).val = q * U s * put ℂ n 1)
    (hr : ∀ s, q * U s * res (R.map (S.eval s)) b = 0)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (hf : ∀ s, (Y.fiber s).F = push (q * U s) (std (grades d))) :
    ∀ s, (Y.fiber s).F = push (Y.P s).val (std d) := by
  intro s
  have eq : q * U s = (Y.P s).val * project (R.map (S.eval s)) b := by
    rw [hp s]
    exact (factor _ _ _ (hr s)).symm
  rw [hf s, eq, push_mul, project_std _ _ _ hd]

theorem sound_of_quotient (R : Matrix n n S.A) (b : ℂ) (hu : Tangential U ω)
    (hp : ∀ s, (Y.P s).val = q * U s * put ℂ n 1)
    (hr : ∀ s, q * U s * res (R.map (S.eval s)) b = 0)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (hf : ∀ s, (Y.fiber s).F = push (q * U s) (std (grades d))) : Y.Sound :=
  sound hu hp hd (flag R b hp hr hd hf)

end SectionConjecture.LogBound.PlaneAnchor.LimitConnection
