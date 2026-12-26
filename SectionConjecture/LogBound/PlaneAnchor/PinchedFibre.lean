import SectionConjecture.LogBound.PlaneAnchor.JointCylinders
import SectionConjecture.LogBound.PlaneAnchor.CollarCollapse
import SectionConjecture.LogBound.PlaneAnchor.CollarCharacter
import SectionConjecture.LogBound.PlaneAnchor.WaistExcision
import SectionConjecture.LogBound.PlaneAnchor.WaistRegular
import SectionConjecture.LogBound.PlaneAnchor.WaistGenerators
import SectionConjecture.LogBound.PlaneAnchor.WaistExtension
import SectionConjecture.LogBound.PlaneAnchor.NeckMatrix

/-!
# The pinch map and the integral tests from a common set of cylinders

Use one collapse over all coefficients. Its restrictions on the exterior
and on the central circles give the two equations used for the component
columns. The same closed cover gives transverse characters for all necks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti Module
open scoped unitInterval

variable {E O X Y : Type} [TopologicalSpace E] [TopologicalSpace O]
    [TopologicalSpace X] [TopologicalSpace Y]
    {old : C(O, X)} {near : C(O, Y)} {node : C(E, X)}
    {cone : C(E × I × Circle, X)} {neck : C(E × I × Circle, Y)} {t : I}

/-- A pinch with all its coefficient comparisons. -/
structure Pinch (old : C(O, X)) (near : C(O, Y)) (cone : C(E × I × Circle, X))
    (neck : C(E × I × Circle, Y)) (node : C(E, X)) (t : I) where
  f : C(Y, X)
  outside : ∀ o, f (near o) = old o
  inside : ∀ r, f (neck r) = cone r
  centre : ∀ e z, f (neck (e, t, z)) = node e
  sq : Excises Prod.fst (neck.comp (middle t)) node f
  cart : ∀ A : Type, ∀ [AddCommGroup A], Cx.IsCart (pull A node) (pull A f)
    (pull A (ContinuousMap.fst : C(E × Circle, E))) (pull A (neck.comp (middle t)))
  exactness : ∀ A : Type, ∀ [AddCommGroup A],
    Function.Injective ((pull A f).H 1) ∧
      ∀ u : cohom A Y 1, (∃ v, (pull A f).H 1 v = u) ↔
        (pull A (neck.comp (middle t))).H 1 u = 0

/-- The exterior complementary to any one neck supplies its transverse test. -/
theorem CollarInputs.tests [Finite E] [CompactSpace O] [T2Space Y]
    (h : CollarInputs old near cone neck node t) :
    Nonempty (∀ e, Test near neck e) := by
  refine ⟨fun e => Classical.choice ?_⟩
  obtain ⟨hi, hc, hy, edge⟩ := collar_data h.hn h.hy h.edge e
  obtain ⟨c, cycle, away, across⟩ := collar_character _ hi _ hc hy edge
  exact ⟨⟨c, cycle, away, across, edge⟩⟩

/-- Identify the same collapsed circles both in proper excision and in the
explicit image test on the pullback. -/
theorem CollarInputs.pinch [Finite E] [DiscreteTopology E] [CompactSpace O] [CompactSpace Y]
    (h : CollarInputs old near cone neck node t) (hx : BettiRegular X) (hy : BettiRegular Y) :
    Nonempty (Pinch old near cone neck node t) := by
  have := hx.t2
  have := hy.t2
  obtain ⟨f, h₀, h₁, sq⟩ := collapse_of_collars old near cone neck node t h.ht h.ht'
    h.hi h.ho h.ha h.hn h.hmid h.hf h.seam h.hx h.hy
  let j := neck.comp (middle t)
  let g : C(E × Circle, E) := ContinuousMap.fst
  have hcart (A : Type) [AddCommGroup A] :
      Cx.IsCart (pull A node) (pull A f) (pull A g) (pull A j) :=
    pull_proper_excision A hx .discrete hy (waist_regular E) sq
      node.continuous.isProperMap j.continuous.isProperMap f.continuous.isProperMap
      (T2Space.isSeparatedMap f)
  let z := fun _ : E => (1 : Circle)
  obtain ⟨hs, hc⟩ := waistSection_spec z g (fun _ => rfl)
  exact ⟨⟨f, h₀, h₁, fun e a => (h₁ _).trans (h.hmid e a), sq, hcart,
    fun A _ => pull_eq_waist_kernel hx hy .discrete (waist_regular E)
      g j node f sq (waistSection z) hs hc A⟩⟩

/-- The collapse is constant along each of the marked waists. -/
theorem Pinch.constant (P : Pinch old near cone neck node t) {e : E}
    {z : Circle} (u : Path z z) (r : I) :
    P.f (neck (e, t, u r)) = node e := P.centre _ _

variable {G : Type} [TopologicalSpace (Option G)] [DiscreteTopology (Option G)] [Fintype G]
    {node : C(Option G, X)} {cone : C(Option G × I × Circle, X)}
    {neck : C(Option G × I × Circle, Y)}

/-- The first columns and the exact rank defect, for the actual pinch
and the very inclusion appearing in its kernel test. -/
theorem Pinch.readings (P : Pinch old near cone neck node t)
    (hX : Function.Injective (extendH ℤ ℚ X 2))
    (hx : finrank ℚ (cohom ℚ X 2) = 2) (hy : finrank ℚ (cohom ℚ Y 2) = 1)
    {z : Option G → Circle} (u : ∀ e, Path (z e) (z e))
    (hu : ∀ e (r : I), u e r = z e * Circle.exp (2 * Real.pi * (r : ℝ)))
    (a : G → ℤ)
    (rel : ∀ y : cohom ℚ Y 1, loopValue (latitude neck none t (u none)) y =
      -∑ i, (a i : ℚ) * loopValue (latitude neck (some i) t (u (some i))) y) :
    let j := neck.comp (middle t)
    (finrank ℚ (LinearMap.range (pullH ℚ j 1)) + 1 =
      finrank ℚ (cohom ℚ (Option G × Circle) 1)) ∧
      ∀ v : G → ℤ, ∃ d : cohom ℤ Y 1, ∀ i,
        loopValue (((u (some i)).map (waistIn (some i)).continuous).map j.continuous) d = v i := by
  have : FiniteDimensional ℚ (cohom ℚ (Option G × Circle) 1) :=
    Module.Finite.equiv (waistReadEquiv u hu).symm
  exact ⟨waist_rank (P.cart ℚ) (waist_two _) hx hy,
    prescribe_waists (P.cart ℤ) (P.cart ℚ) (discrete_integral _ (by decide)) hX hx hy u hu a rel⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
