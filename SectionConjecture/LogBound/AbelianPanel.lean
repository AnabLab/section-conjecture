import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-!
# The panel of `E∨ = H¹(B′, {0, Y′})` (generator of `lem:gen` (b), #2721)

`E∨` is the relative cohomology of an abelian variety `B′` over the number field of a Hall `H`
with respect to the two sections `0` and `Y′`, where `Y′` is an `H.A`-point. This file gives
its panel by OAI's geometric families, and the analytic logarithm of `Y′`.

* `exists_panel`: every compatible cell, with a rational Betti basis at the base marking and an
  `H.A`-basis of its de Rham cohomology, carries a sound panel in these frames together with its
  `p`-adic transport. It follows from OAI's proved `BettiMarkingLaws`, `MarkedGeneratorLaws` and
  `GriffithsVariation`.
* `pointsCell s₀ s₁`: the cone of `s₁ − s₀` from the base; its cohomology is `H^*(B, {s₀, s₁})`.
  `compatible_pointsCell`: it is compatible when `B` is smooth and projective.
* `overHall`, `sectionOf`, `compatible_eCell`: the cell of `E∨` and its compatibility.
* `exists_log`: a continuous logarithm `ℓ` of `Y′` on the marking space (a lift through the
  covering `exp`, since the marking space is simply connected); `sub_mem_lattice`: over one
  point its values differ by periods.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall}

/-! ### Panels of compatible cells -/

/-- **The panel of a compatible cell.** A rational Betti basis of `H^i(X)` at the base marking
and an `H.A`-basis of its de Rham cohomology give a sound panel in these frames, with its
`p`-adic transport. -/
theorem exists_panel (p : ℕ) [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
    {X : Cell (SchFT H.A)} (hX : Compatible X) (i : ℤ)
    (b : Module.Basis n ℚ (X.HB (H.seat (H.loc H.zero)) ℚ i))
    (d : Module.Basis n H.A (X.HN i)) :
    ∃ (m : Marking H n X i) (P : Panel p H n),
      m.b H.zero = b ∧ m.DefinesPeriodFrame d P ∧ P.Sound := by
  have hB := BettiMarkingLaws.holds
  have hG := MarkedGeneratorLaws.holds
  have hV := GriffithsVariation.holds
  obtain ⟨m, hm, -⟩ := BettiMarkingLaws.marking (BettiMarkingLaws.solid hX) H.zero b
  obtain ⟨P, hP, -⟩ := MarkedGeneratorLaws.panel p hX m d
  exact ⟨m, P, hm, hP, GriffithsVariation.sound hX hP⟩

open scoped OAI.NumberTheory.Transcendence in
/-- The cone of a formal combination between singles, after applying a functor. -/
def mapConeZIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C} (g : X ⟶ℤ Y) :
    (Cell.cone (Cell.singleZ g)).map F ≅ Cell.cone (Cell.singleZ (ZArrow.mapZ F g)) :=
  Cell.mapConeIso F _ ≪≫ Cell.coneIso _ _ (Cell.mapSingleIso F X) (Cell.mapSingleIso F Y)
    (Cell.mapSingleIso_naturalityZ F g).symm

variable {B : SchFT H.A} [Smooth B.π] [IsProjective B.π]

/-- The cell of `H^*(B, {s₀, s₁})`: the cone of `s₁ − s₀` from the base. -/
abbrev pointsCell (s₀ s₁ : SFT.base (Sp H.A) ⟶ B) : Cell (SchFT H.A) :=
  Cell.cone (Cell.singleZ (FreeAbelianGroup.of s₁ - FreeAbelianGroup.of s₀))

/-- The cell of two sections of a smooth projective scheme is compatible. -/
theorem compatible_pointsCell (s₀ s₁ : SFT.base (Sp H.A) ⟶ B) :
    Compatible (pointsCell s₀ s₁) := by
  refine ⟨Cell.cone (Cell.singleZ (FreeAbelianGroup.of (SnPair.compactMap s₁) -
    FreeAbelianGroup.of (SnPair.compactMap s₀))), ⟨mapConeZIso _ _ ≪≫ eqToIso ?_⟩⟩
  simp [ZArrow.mapZ_of]
  rfl

/-! ### The cell of `E∨` -/

section Abelian

variable (G : AGp (Sp H.E))

/-- The structure map of the Hall over its number field. -/
abbrev toE (H : Hall) : Sp H.A ⟶ Sp H.E := Sp.map (algebraMap H.E H.A)

/-- `G` over the Hall. -/
abbrev overHall : SchFT H.A := G.alg.baseChange (toE H)

/-- `G` over the Hall is smooth if `G` is. -/
theorem smooth_overHall (h : G.Good) : Smooth (overHall G).π := by
  have := h.smooth
  change Smooth (pullback.snd _ _)
  infer_instance

/-- An abelian variety over the Hall is projective. -/
theorem projective_overHall (h : G.AbVar) : IsProjective (overHall G).π :=
  have := h.projective
  .of_isPullback (G.alg.cart (toE H)).pb inferInstance

/-- The section of `G` over the Hall given by an `H.A`-point. -/
def sectionOf (Y : G.pt (Sp.pt (algebraMap H.E H.A))) : SFT.base (Sp H.A) ⟶ overHall G :=
  ⟨pullback.lift (AGp.pt.val Y).hom (𝟙 _) (by
    rw [Category.id_comp]
    exact congrArg Scheme.pt.hom (AGp.pt.property Y)), pullback.lift_snd _ _ _⟩

/-- **The cell of `E∨ = H¹(B′, {0, Y′})` is compatible**, so `exists_panel` applies to it. -/
theorem compatible_eCell (h : G.AbVar) (Y : G.pt (Sp.pt (algebraMap H.E H.A))) :
    Compatible (pointsCell (sectionOf G 0) (sectionOf G Y)) :=
  have := smooth_overHall G h.toGood
  have := projective_overHall G h
  compatible_pointsCell _ _

end Abelian

/-! ### The logarithm of `Y′` -/

variable (G : AGp (Sp H.E))

/-- The complex base point: the given embedding of the number field. -/
abbrev base (H : Hall) : (Sp H.E).pt ℂ := Sp.pt (algebraMap H.E ℂ)

/-- Evaluating the structure point at a marking gives the complex base point. -/
lemma map_eval (s : H.Mark) : (Sp.pt (algebraMap H.E H.A)).map (H.eval s) = base H := by
  rw [Sp.pt_map]
  congr 1
  ext r
  exact (H.loc s).commutes' r

/-- The complex point of an `H.A`-valued point at a marking. -/
def atMark (Y : G.pt (Sp.pt (algebraMap H.E H.A))) (s : H.Mark) : G.pt (base H) :=
  AGp.transferPt G.alg (H.eval s) (map_eval s) Y

/-- The complex point at a marking depends continuously on the marking. -/
theorem continuous_atMark (Y : G.pt (Sp.pt (algebraMap H.E H.A))) :
    Continuous (atMark G Y) := by
  rw [AGp.isEmbedding_val.continuous_iff]
  have e : (AGp.pt.val ∘ atMark G Y) = fun s => Y.val.hom.pt (Sp.pt (H.eval s)) := rfl
  rw [e]
  exact Y.val.hom.continuous_pt.comp
    (Sp.continuous_pt fun r => (Sol.continuous_apply r).comp H.loc.continuous)

/-- **A continuous logarithm** of an `H.A`-valued point on the marking space, with a given
value at the base marking. -/
theorem exists_log [PreconnectedSpace (G.pt (base H))] (Y : G.pt (Sp.pt (algebraMap H.E H.A)))
    (c : G.Lie (base H)) (hc : G.exp (base H) c = atMark G Y H.zero) :
    ∃ ℓ : C(H.Mark, G.Lie (base H)), ℓ H.zero = c ∧
      ∀ s, G.exp (base H) (ℓ s) = atMark G Y s := by
  have := AGp.ExpTheory.assembled
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := (AGp.isCoveringMap_exp G (base H)).existsUnique_continuousMap_lifts
    ⟨atMark G Y, continuous_atMark G Y⟩ H.zero c hc
  exact ⟨F, h0, fun s => congrFun hF s⟩

variable {G}

/-- Over one point, two values of a logarithm differ by a period. -/
theorem sub_mem_lattice {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {ℓ : C(H.Mark, G.Lie (base H))}
    (hℓ : ∀ s, G.exp (base H) (ℓ s) = atMark G Y s) (s t : H.Mark) (e : H.loc s = H.loc t) :
    ℓ t - ℓ s ∈ G.lattice (base H) := by
  have he : H.eval s = H.eval t := by simp only [Hall.eval, e]
  have hY : atMark G Y s = atMark G Y t := by
    unfold atMark
    congr 1
  rw [AGp.mem_lattice, map_sub, hℓ, hℓ, hY, sub_self]

end SectionConjecture.LogBound.AbelianPanel
