import SectionConjecture.LogBound.PlaneAnchor.FrameNeighborhood
import SectionConjecture.LogBound.AbelianPanel.FormTransport

/-!
# Two inputs of the central incidence panel

C2.16a–19 of #2721, piece I of input 1 (`Prefix`, #2920). Both statements are
independent of the construction of the spread; their callers supply it.

* `incidence_frames` (I.5): one principal open on which the incidence source
  (degree zero), the reduced cone and the pointed cone (degree one) all have
  Betti and de Rham bases of the same rank. The caller inverts `r` once and
  feeds the bases of the cartesian pullbacks to `reduced_span`.
* `pullD_pairForm` (I.7): the class of a relative form with an arbitrary
  boundary component on the marked pair, read on the cone. It generalizes
  `pullD_pairForm_zero`; the caller is the corrected representative of
  `joining_period` (its hypotheses `rep` and `hb`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {O A C : SchFT H.A}
    [Smooth O.π] [IsProjective O.π] [Smooth A.π] [IsProjective A.π]
    [Smooth C.π] [IsProjective C.π]

local notation "T" => SFT.base (Sp H.A)
local notation "K₀" => Cell.plus (single O) (single A)
local notation "K" => Cell.plus K₀ (single T)

/-- Apply `frame_neighborhood` to the incidence source `K` in degree zero and to
the reduced and pointed cones in degree one, and invert the product of the three
denominators (oai-miner on #3672). The Betti bases are at the base mark of `J`;
the cartesian legs must be those of the actual spread. -/
theorem incidence_frames (g : K ⟶ single C) (P Q : T ⟶ C) :
    ∃ (n₀ n₁ n₂ : ℕ) (r : H.A), H.eval H.zero r ≠ 0 ∧
      ∀ {J : Hall} (f : Pass J H), IsUnit (f.ψ r) →
        (∀ {Y : Cell (SchFT J.A)} (u : Along Y K (Sp.map f.ψ)), u.IsCart →
          Nonempty (Basis (Fin n₀) ℚ (Y.HB (J.seat (J.loc J.zero)) ℚ 0)) ∧
          Nonempty (Basis (Fin n₀) J.A (Y.HN 0))) ∧
        (∀ {Y : Cell (SchFT J.A)} (u : Along Y (cone g) (Sp.map f.ψ)), u.IsCart →
          Nonempty (Basis (Fin n₁) ℚ (Y.HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
          Nonempty (Basis (Fin n₁) J.A (Y.HN 1))) ∧
        (∀ {Y : Cell (SchFT J.A)} (u : Along Y (pointsCell P Q) (Sp.map f.ψ)), u.IsCart →
          Nonempty (Basis (Fin n₂) ℚ (Y.HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
          Nonempty (Basis (Fin n₂) J.A (Y.HN 1))) := by
  have smK : ∀ j, Smooth ((K).X j).π := by
    rintro ((j | j) | j)
    · exact inferInstanceAs (Smooth O.π)
    · exact inferInstanceAs (Smooth A.π)
    · exact inferInstanceAs (Smooth (𝟙 (Sp H.A)))
  have prK : ∀ j, IsProjective ((K).X j).π := by
    rintro ((j | j) | j)
    · exact inferInstanceAs (IsProjective O.π)
    · exact inferInstanceAs (IsProjective A.π)
    · exact inferInstanceAs (IsProjective (𝟙 (Sp H.A)))
  have smC : ∀ j, Smooth ((cone g).X j).π := by
    rintro (j | j)
    · exact smK j
    · exact inferInstanceAs (Smooth C.π)
  have prC : ∀ j, IsProjective ((cone g).X j).π := by
    rintro (j | j)
    · exact prK j
    · exact inferInstanceAs (IsProjective C.π)
  have smP : ∀ j, Smooth ((pointsCell P Q).X j).π := by
    rintro (j | j)
    · exact inferInstanceAs (Smooth (𝟙 (Sp H.A)))
    · exact inferInstanceAs (Smooth C.π)
  have prP : ∀ j, IsProjective ((pointsCell P Q).X j).π := by
    rintro (j | j)
    · exact inferInstanceAs (IsProjective (𝟙 (Sp H.A)))
    · exact inferInstanceAs (IsProjective C.π)
  obtain ⟨n₀, r₀, h₀, b₀⟩ := frame_neighborhood (K) 0 smK prK
  obtain ⟨n₁, r₁, h₁, b₁⟩ := frame_neighborhood (cone g) 1 smC prC
  obtain ⟨n₂, r₂, h₂, b₂⟩ := frame_neighborhood (pointsCell P Q) 1 smP prP
  refine ⟨n₀, n₁, n₂, r₀ * r₁ * r₂, ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero h₀ h₁) h₂
  · intro J f hu
    rw [map_mul, map_mul] at hu
    obtain ⟨hu01, hu2⟩ := IsUnit.mul_iff.mp hu
    obtain ⟨hu0, hu1⟩ := IsUnit.mul_iff.mp hu01
    exact ⟨fun u cart => b₀ f hu0 u cart, fun u cart => b₁ f hu1 u cart,
      fun u cart => b₂ f hu2 u cart⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative

namespace SectionConjecture.LogBound.AbelianPanel

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Cx

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

variable {K : Type} [Field K] {X D : SchFT K} {A : Cell (SchFT K)}
    {f : A ⟶ single X} {g : D ⟶ X} {i : A ⟶ single D}

/-- The class of a form `x` on `X` with boundary component `b` on the markers,
pulled back from the marked pair to the cone of `f`, is the class of the cone
cochain `(x, i^* b)`. With `b = 0` this is `pullD_pairForm_zero`. In the
application (C2.16a of #2721, the corrected representative for
`joining_period`) `f` is the difference of the two sections, `i` the two marker
inclusions, and `b` reads `y_Q − y_P + F(j_Q) − F(j_P)` from `contraction_period`. -/
lemma pullD_pairForm (e : i ≫ singleMap g = f ≫ 𝟙 _)
    {x : ((NΓ K).obj (op X)).E 1} {b : ((NΓ K).obj (op D)).E (1 - 1)}
    (hx : PairFormCycle g x b) :
    pullD 1 (coneMap f (singleMap g) i (𝟙 _) e) (pairForm g 1 x b) =
      (cone f).fromN 1 (intoN _ ((cohConeIso (NΓ K) f).inv.H 1
        ((fiber (pull (NΓ K) f)).cl (fiber.mk ((cohSingleIso (NΓ K) X).inv.f 1 x)
          ((pull (NΓ K) i).f (1 - 1) ((cohSingleIso (NΓ K) D).inv.f (1 - 1) b)))))) := by
  rw [intoN, ← fromForms_eq, pairForm, pullD_fromForms]
  apply congrArg
  apply (iso_qiso (cohConeIso (NΓ K) f) 1).1
  rw [iso_inv_hom_H_apply, square_H_apply (cohConeIso_naturality _ _ _ _ _ _),
    cohPairIso, Iso.trans_inv, Cx.comp_H, AddMonoidHom.comp_apply, iso_inv_hom_H_apply,
    Cx.Hom.H_cl _ hx.cycle_mk, Cx.Hom.H_cl _ (hx.cycle_mk.map _)]
  apply congrArg
  apply fiber.ext
  · rw [fiber.fst_map, fiber.mapIso_inv, fiber.fst_map, fiber.fst_mk, fiber.fst_mk, pull_id]
    rfl
  · rw [fiber.snd_map, fiber.mapIso_inv, fiber.snd_map, fiber.snd_mk, fiber.snd_mk]

end SectionConjecture.LogBound.AbelianPanel
