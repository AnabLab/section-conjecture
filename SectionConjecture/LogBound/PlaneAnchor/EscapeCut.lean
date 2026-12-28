import Mathlib.Topology.Subpath
import SectionConjecture.LogBound.PlaneAnchor.EscapeArms
import SectionConjecture.LogBound.PlaneAnchor.LastCut
import SectionConjecture.LogBound.PlaneAnchor.SignedCoordinate

/-!
# An exterior return between the two ends of the neck

The two arms in the central fibre have the same local radius and exchange
coordinates. Truncate them at their last simultaneous hit on a small
coordinate sphere and join at the other endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology
open scoped unitInterval

/-- In the order of the alternating square the first coordinate is
`v + i u`, so it makes a positive turn. -/
def neckChange : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun z := (z.2 + Complex.I * z.1, z.2 - Complex.I * z.1)
  invFun z := (Complex.I * (z.2 - z.1) / 2, (z.1 + z.2) / 2)
  left_inv := by
    rintro ⟨x,y⟩
    ext1 <;> dsimp
    · linear_combination -x * Complex.I_sq
    · ring
  right_inv := by
    rintro ⟨x,y⟩
    ext1 <;> dsimp
    · linear_combination ((y - x) / 2) * Complex.I_sq
    · linear_combination ((x - y) / 2) * Complex.I_sq
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def neck (u : OpenPartialHomeomorph ℂ ℂ) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  (u.prod u).transHomeomorph neckChange

variable {u : OpenPartialHomeomorph ℂ ℂ} {d : ℕ} {a : ℂ}

theorem neck_apply (u : OpenPartialHomeomorph ℂ ℂ) (z : ℂ × ℂ) :
    neck u z = (u z.2 + Complex.I * u z.1, u z.2 - Complex.I * u z.1) := rfl

theorem neck_eq (hs : ∀ x ∈ u.source, (u x) ^ 2 = deform d a x)
    {z : ℂ × ℂ} (hz : z ∈ (neck u).source) :
    (neck u z).1 * (neck u z).2 = deform d a z.1 + deform d a z.2 := by
  change z.1 ∈ u.source ∧ z.2 ∈ u.source at hz
  rw [neck_apply, ← hs _ hz.1, ← hs _ hz.2]
  dsimp
  linear_combination -(u z.1) ^ 2 * Complex.I_sq

/-- A path in the central fibre, from the V-axis to the U-axis in the
chosen coordinates. The whole path stays outside the open bidisk. -/
structure ExteriorReturn (d : ℕ) (a : ℂ) (u : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) where
  left : ℂ × ℂ
  right : ℂ × ℂ
  path : Path left right
  initial : left ∈ (neck u).source ∧ (neck u left).1 = 0 ∧ ‖(neck u left).2‖ = r
  final : right ∈ (neck u).source ∧ (neck u right).2 = 0 ∧ ‖(neck u right).1‖ = r
  fibre : ∀ t : I, deform d a (path t).1 + deform d a (path t).2 = 0
  outside : ∀ t : I, path t ∈ (neck u).source → r ≤ ‖neck u (path t)‖

/-- The opposite orientation of the two arms requires only reversing
the path. -/
theorem EscapeArms.cut (A : EscapeArms d a u) (hu : a ∈ u.source) (h₀ : u a = 0)
    (hs : ∀ x ∈ u.source, (u x) ^ 2 = deform d a x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (ExteriorReturn d a u r) := by
  let e := neck u
  let good := { t | e (A.minus t) = (e (A.plus t)).swap }
  have near : ∀ᶠ t in 𝓝 (0 : I), t ∈ good ∧ A.plus t ∈ e.source ∧
      A.minus t ∈ e.source ∧ ‖e (A.plus t)‖ = ‖e (A.minus t)‖ := by
    filter_upwards [A.near] with t ht
    obtain ⟨hx, hx', hy, hy', hx₁⟩ := ht
    have sw : e (A.minus t) = (e (A.plus t)).swap := by
      simp only [e, neck_apply, hx₁, hy', Prod.swap_prod_mk, mul_neg, neg_neg,
        sub_eq_add_neg]
    exact ⟨sw, ⟨hx, hy⟩, ⟨hx', hy'.symm ▸ hy⟩, by
      rw [sw, Prod.norm_def, Prod.norm_def, max_comm]; rfl⟩
  have hz : e (a, a) = 0 := by simp [e, neck_apply, h₀]
  filter_upwards [last_cut e (show (a,a) ∈ e.source from ⟨hu,hu⟩) hz A.plus A.minus
    A.initial.1 A.initial.2 A.away good near] with r cut
  obtain ⟨t, ht, hp, hq, hr, _, hstay⟩ := cut
  have sw : e (A.minus t) = (e (A.plus t)).swap := ht
  let P : Path (A.plus 0) (A.plus 1) := ⟨A.plus, rfl, rfl⟩
  let Q : Path (A.minus 0) (A.minus 1) := ⟨A.minus, rfl, rfl⟩
  let γ : Path (A.plus t) (A.minus t) :=
    (P.subpath t 1).trans ((Q.subpath t 1).symm.cast A.ends rfl)
  have hγ (s : I) : deform d a (γ s).1 + deform d a (γ s).2 = 0 ∧
      (γ s ∈ e.source → r ≤ ‖e (γ s)‖) := by
    have mem : γ s ∈ Set.range γ := Set.mem_range_self s
    have rng : Set.range γ = A.plus '' Set.Icc t 1 ∪ A.minus '' Set.Icc t 1 := by
      rw [show Set.range γ = Set.range (P.subpath t 1) ∪ Set.range (Q.subpath t 1).symm from
        Path.trans_range _ _, Path.symm_range, Path.range_subpath_of_le P t 1 t.2.2,
        Path.range_subpath_of_le Q t 1 t.2.2]
      rfl
    rw [rng] at mem
    rcases mem with ⟨b, hb, eq⟩ | ⟨b, hb, eq⟩
    · rw [← eq]
      exact ⟨(A.fibre b).1, (hstay b hb.1).1⟩
    · rw [← eq]
      exact ⟨(A.fibre b).2, (hstay b hb.1).2⟩
  have mul : (e (A.plus t)).1 * (e (A.plus t)).2 = 0 :=
    (neck_eq hs hp).trans (A.fibre t).1
  rw [Prod.norm_def] at hr
  rcases mul_eq_zero.mp mul with h | h
  · have hv : ‖(e (A.plus t)).2‖ = r := by simpa [h] using hr
    exact ⟨⟨_, _, γ, ⟨hp, h, hv⟩,
      ⟨hq, by change (e _).2 = 0; rw [sw]; exact h,
        by change ‖(e _).1‖ = r; rw [sw]; exact hv⟩,
      fun s => (hγ s).1, fun s => (hγ s).2⟩⟩
  · have hv : ‖(e (A.plus t)).1‖ = r := by simpa [h] using hr
    exact ⟨⟨_, _, γ.symm,
      ⟨hq, by change (e _).1 = 0; rw [sw]; exact h,
        by change ‖(e _).2‖ = r; rw [sw]; exact hv⟩, ⟨hp, h, hv⟩,
      fun s => (hγ (unitInterval.symm s)).1, fun s => (hγ (unitInterval.symm s)).2⟩⟩

/-- The coordinate keeps the given real parametrization of the vanishing
circle. The choice of chart precedes the radius of the exterior path. -/
theorem neck_and_return (hd : 3 ≤ d) (ha : a ^ d = -1)
    (p : ℝ → ℂ) (hc : Continuous p) (hi : Function.Injective p) (hp : p 0 = a)
    (he : ∀ t, deform d a (p t) = (t : ℂ) ^ 2) :
    ∃ u : OpenPartialHomeomorph ℂ ℂ, a ∈ u.source ∧ u a = 0 ∧
      (∀ x ∈ u.source, (u x) ^ 2 = deform d a x) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ u.source ∧ u (p t) = (t : ℂ)) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (ExteriorReturn d a u r)) := by
  obtain ⟨v, hv, h₀, hs, hsign⟩ := signed_coordinate hd ha p hc hi hp he
  obtain ⟨A⟩ := escape_arms hd ha v hv h₀ hs
  refine ⟨v, hv, h₀, hs, ?_, A.cut hv h₀ hs⟩
  exact (hc.continuousAt.eventually
    (v.open_source.eventually_mem (hp.symm ▸ hv))).and hsign

end SectionConjecture.LogBound.PlaneAnchor.Fermat
