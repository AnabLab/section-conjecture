import SectionConjecture.LogBound.PlaneAnchor.LocalIntegrals
import SectionConjecture.LogBound.PlaneAnchor.Subdivision
import SectionConjecture.LogBound.PlaneAnchor.NilpotentFactor

/-!
# The logarithmic factor of the matrix of individual integrals

One marked path per row, with the same cuts and changes of speed for every
column. These cuts can vary with the smoothing parameters and the sheet.
The local contributions give a holomorphic finite part and a logarithmic
coefficient before the columns are known to be a basis. The actual turn
identifies the latter with left multiplication of the former by N.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Filter Topology Set MeasureTheory

variable {n : Type} {k : ℕ}

/-- The densities of all columns on one subdivided, reparametrized loop. -/
structure Pieces (G : n → ℝ → ℂ) (H : n → Fin k → ℝ → ℂ) where
  cuts : Fin (k + 1) → ℝ
  start : cuts 0 = 0
  finish : cuts (Fin.last k) = 1
  param : Fin k → ℝ → ℝ
  speed : Fin k → ℝ → ℝ
  left : ∀ r, param r 0 = 0
  right : ∀ r, param r 1 = 1
  maps : ∀ r, MapsTo (param r) (Icc 0 1) (Icc 0 1)
  continuous : ∀ r, ContinuousOn (speed r) (Icc 0 1)
  deriv : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (param r) (speed r t) t
  agree : ∀ j r, ∀ t ∈ Ioo (0 : ℝ) 1,
    speed r t • H j r (param r t) =
      (cuts r.succ - cuts r.castSucc) • G j (cuts r.castSucc + (cuts r.succ - cuts r.castSucc) * t)

/-- Read each column of the loop by adding its oriented pieces. -/
theorem Pieces.integral {G : n → ℝ → ℂ} {H : n → Fin k → ℝ → ℂ}
    (d : Pieces G H) (j : n) (hc : ∀ r, ContinuousOn (H j r) (Icc 0 1)) :
    (∫ t in (0:ℝ)..1, G j t) = ∑ r, ∫ t in (0:ℝ)..1, H j r t :=
  (PlaneTest.integral_subdivision_reparam d.cuts d.start d.finish (H j) d.param d.speed
    d.left d.right d.maps d.continuous d.deriv hc (d.agree j)).2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {w : X → ℂ}
    [Fintype n] [DecidableEq n]

/-- Assemble the local entries in the original marking, before choosing a basis. -/
def assemble {k : n → ℕ} (U : ∀ i, n → Fin (k i) → X → ℂ) (y : X) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑ r, U i j r y

omit [Fintype n] [DecidableEq n] in
/-- Holomorphy of each term gives holomorphy of the assembled entries. -/
theorem analytic_assemble {k : n → ℕ} {U : ∀ i, n → Fin (k i) → X → ℂ}
    (h : ∀ i j r, AnalyticAt ℂ (U i j r) x) (i j : n) :
    AnalyticAt ℂ (fun y => assemble U y i j) x := by
  change AnalyticAt ℂ (fun y => ∑ r, U i j r y) x
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ (fun f => AnalyticAt ℂ f x)
    (fun _ _ hf hg => hf.add hg) analyticAt_const (fun r _ => h i j r)

variable {k : n → ℕ} {P : X → ℂ → Matrix n n ℂ}
    {H : ∀ i, n → Fin (k i) → X → ℂ → ℝ → ℂ}
    {U B : ∀ i, n → Fin (k i) → X → ℂ}

/-- Read the marked matrix itself using the geometric densities on each sheet. -/
def ReadsPieces (w : X → ℂ) (P : X → ℂ → Matrix n n ℂ)
    (H : ∀ i, n → Fin (k i) → X → ℂ → ℝ → ℂ) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
    ∃ G : n → n → ℝ → ℂ, ∀ i,
      Nonempty (Pieces (G i) (fun j r => H i j r y τ)) ∧
        ∀ j, P y τ i j = ∫ t in (0:ℝ)..1, G i j t

omit [DecidableEq n] in
/-- Sum the finite terms and the coefficients of logarithmic time separately. -/
theorem period_expansion (h : ∀ i j r, Expansion x w (H i j r) (U i j r) (B i j r))
    (read : ReadsPieces w P H x) :
    ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P y τ = assemble U y + τ • assemble B y := by
  have hall := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun r => (h i j r).formula
  filter_upwards [read, hall] with y hy hu
  intro τ hτ
  obtain ⟨G, hG⟩ := hy τ hτ
  ext i j
  obtain ⟨⟨d⟩, he⟩ := hG i
  rw [he j, d.integral j (fun r => (hu i j r τ hτ).1)]
  change (∑ r, ∫ t in (0:ℝ)..1, H i j r y τ t) =
    (∑ r, U i j r y) + τ * ∑ r, B i j r y
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => (hu i j r τ hτ).2

/-- The untwisted period on every logarithmic sheet near the face. -/
theorem period_factor {N : Matrix n n ℂ} (hN : N * N = 0)
    (h : ∀ i j r, Expansion x w (H i j r) (U i j r) (B i j r))
    (read : ReadsPieces w P H x) (unit : IsUnit (assemble U x))
    (turn : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P y (τ + 1) = (1 + N) * P y τ) :
    ∀ᶠ y in 𝓝 x, IsUnit (assemble U y) ∧ ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P y τ = (1 + τ • N) * assemble U y ∧ IsUnit (P y τ) := by
  refine eventually_factor_of_turn (B := assemble B) hN
    (analytic_assemble fun i j r => (h i j r).regular) unit ?_
  filter_upwards [turn, period_expansion h read] with y ht he
  exact fun τ hτ => ⟨he τ hτ, ht τ hτ⟩

end SectionConjecture.LogBound.PlaneAnchor
