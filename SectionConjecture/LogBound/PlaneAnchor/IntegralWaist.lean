import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
import OAI.NumberTheory.Transcendence.Geo.Betti.Trace
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Integral extensions of the waist readings

Compare the connecting maps of the same pinch square over the integers and
the rationals. The only coefficient injectivity needed is in degree two on
the central fibre. The normalization square detects this degree on the
normalization, where one can apply the compact trace on each component.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Analytic

variable {X Y E W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] [TopologicalSpace W]
    {i : C(E, X)} {f : C(Y, X)} {g : C(W, E)} {j : C(W, Y)}

/-- Every integral class on the waists that extends rationally across the
smooth fibre extends integrally. Only the restriction to the waists is
prescribed. The given rational extension can have denominators. -/
theorem integral_waist_lift
    (m : Cx.IsCart (pull ℤ i) (pull ℤ f) (pull ℤ g) (pull ℤ j))
    (m' : Cx.IsCart (pull ℚ i) (pull ℚ f) (pull ℚ g) (pull ℚ j))
    (hE : Subsingleton (cohom ℤ E 1))
    (hX : Function.Injective (extendH ℤ ℚ X 2))
    (u : cohom ℤ W 1)
    (hu : ∃ v, (pull ℚ j).H 1 v = extendH ℤ ℚ W 1 u) :
    ∃ v, (pull ℤ j).H 1 v = u := by
  obtain ⟨v, hv⟩ := hu
  have step : (1 : ℤ) + 1 = 2 := by decide
  have hz : m'.δ step (extendH ℤ ℚ W 1 u) = 0 := by
    refine (m'.right_exact step _).mpr ⟨0, -v, ?_⟩
    rw [map_zero, map_neg, zero_sub, neg_neg, hv]
  let q := (algebraMap ℤ ℚ).toAddMonoidHom
  have hnat : m'.δ step (extendH ℤ ℚ W 1 u) = extendH ℤ ℚ X 2 (m.δ step u) :=
    m.naturality m' (post X q) (post E q) (post Y q) (post W q)
      (post_pull q i) (post_pull q f) (post_pull q g) (post_pull q j) step u
  have hδ : m.δ step u = 0 := by
    apply hX
    rw [map_zero, ← hnat, hz]
  obtain ⟨a, b, hab⟩ := (m.right_exact step u).mp hδ
  rw [hE.elim a 0, map_zero, zero_sub] at hab
  exact ⟨-b, by rw [map_neg, hab]⟩

/-- The branches contribute no degree-one class and the nodes no degree-two
class. Thus pullback to the normalization detects degree two integrally. -/
theorem post_two_of_normalization
    (m : Cx.IsCart (pull ℤ i) (pull ℤ f) (pull ℤ g) (pull ℤ j))
    (hW : Subsingleton (cohom ℤ W 1)) (hE : Subsingleton (cohom ℤ E 2))
    (hY : Function.Injective (extendH ℤ ℚ Y 2)) :
    Function.Injective (extendH ℤ ℚ X 2) := by
  intro a b h
  refine m.joint_inj (show (1 : ℤ) + 1 = 2 by decide) hW (hE.elim _ _) ?_
  apply hY
  change extendH ℤ ℚ Y 2 (pullH ℤ f 2 a) = extendH ℤ ℚ Y 2 (pullH ℤ f 2 b)
  rw [extendH_pullH, extendH_pullH, h]

/-- The integral top class of a connected compact complex manifold is
detected by its integral trace, and trace commutes with coefficient change. -/
theorem post_top_injective [TracePurity] [Plots Y] [CompactSpace Y] [ConnectedSpace Y]
    {d : ℕ} (hY : BettiRegular Y) (dim : PureDim Y d) :
    Function.Injective (extendH ℤ ℚ Y (2 * d)) := by
  intro a b h
  have he := congrArg (compactTrace ℚ Y d) h
  rw [extendH_eq, extendH_eq, compactTrace_postH hY dim, compactTrace_postH hY dim] at he
  exact (compactTrace_bijective ℤ hY dim).injective (Int.cast_injective (α := ℚ) he)

/-- Apply the two traces on the normalized components separately. A general
index type also allows the normalization to have a single component. -/
theorem post_two_of_components [TracePurity] {ι : Type} {D : ι → Type}
    [∀ k, TopologicalSpace (D k)] [∀ k, Plots (D k)]
    [∀ k, CompactSpace (D k)] [∀ k, ConnectedSpace (D k)]
    (inclusion : ∀ k, C(D k, Y))
    (cover : IsHomeomorph (fun x : Sigma D => inclusion x.1 x.2))
    (reg : ∀ k, BettiRegular (D k)) (dim : ∀ k, PureDim (D k) 1) :
    Function.Injective (extendH ℤ ℚ Y 2) := by
  intro a b h
  apply (bijective_pull_H_of_sigma ℤ inclusion cover 2).injective
  funext k
  apply post_top_injective (reg k) (dim k)
  change extendH ℤ ℚ (D k) 2 (pullH ℤ (inclusion k) 2 a) =
    extendH ℤ ℚ (D k) 2 (pullH ℤ (inclusion k) 2 b)
  rw [extendH_pullH, extendH_pullH, h]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
