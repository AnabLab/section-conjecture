import SectionConjecture.Foundations.JacobianPullback
import SectionConjecture.Foundations.AbVarBridge
import OAI.NumberTheory.ShaAV.Pow.Etale
import OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothComponents

/-!
# Clopen subschemes of division covers

For §2 (intnorms.tex, l.13–16), the pullback of multiplication by a positive integer on
an abelian variety is finite étale over the curve. A nonempty clopen subscheme still
covers the curve. Its fiber at a rational point embeds as a closed subscheme of the
abelian variety.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.Standard

variable {k : Type} [Field k] {X : SmoothProjCurve k} {A : AbelianVariety k}
  {a : X.toOver ⟶ A.toOver} {N : ℕ} {C U : Over (Spec (.of k))}
  {c : C ⟶ X.toOver} {d : C ⟶ A.toOver}

local notation "m" => AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy A N)
local notation "star" => 𝟙_ (Over (Spec (CommRingCat.of k)))

/-- The pullback of multiplication by `N > 0` from an abelian variety to a smooth proper
curve is finite étale over the curve, proper over the base field, and reduced. -/
theorem divisionPullback_properties [CharZero k] (hc : IsPullback c d a m) (hN : 0 < N) :
    IsFinite c.left ∧ Etale c.left ∧ IsProper C.hom ∧ IsReduced C.left := by
  have hm : m = (ofTC A).times N := by
    rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast, SmoothProjCurve.toOverHom_pow,
      AbelianVariety.Hom.toOverHom_id]
    rfl
  have hEt : Etale (m).left := hm ▸ SAV.AbVar.times_etale (ofTC A) hN
  have hPr : IsProper (m).left := hm ▸ SAV.AbVar.times_proper (ofTC A) N
  have hp := hc.map (Over.forget (Spec (.of k)))
  have : Etale c.left := MorphismProperty.of_isPullback hp.flip hEt
  have : IsProper c.left := MorphismProperty.of_isPullback hp.flip hPr
  have : LocallyQuasiFinite c.left := by
    refine ⟨fun {V} hV {W} hW hVW ↦ ?_⟩
    let _ := (c.left.appLE V W hVW).hom.toAlgebra
    have := (Etale.etale_appLE (f := c.left) hV hW hVW).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(X.toOver.left, V) Γ(C.left, W))
  have : IsFinite c.left := IsFinite.of_isProper_of_locallyQuasiFinite _
  have : IsProper C.hom := by rw [← Over.w c]; infer_instance
  have : Smooth C.hom := by rw [← Over.w c]; infer_instance
  exact ⟨‹_›, ‹_›, ‹_›,
    OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothComponents.Construction.smooth_scheme_reduced
      C.hom⟩

/-- A clopen subscheme of a finite étale cover of a smooth projective curve still covers
the curve if the subscheme contains a rational point. -/
theorem clopen_divisionPullback_properties [IsFinite c.left] [Etale c.left]
    (e : U ⟶ C) [IsOpenImmersion e.left] (he : IsClosed (Set.range e.left)) (x : star ⟶ U) :
    IsFinite (e ≫ c).left ∧ Etale (e ≫ c).left ∧ Surjective (e ≫ c).left := by
  let p := (e ≫ c).left
  have : IsClosedImmersion e.left := IsClosedImmersion.of_isPreimmersion e.left he
  have hfin : IsFinite p := inferInstanceAs (IsFinite (e.left ≫ c.left))
  have het : Etale p := inferInstanceAs (Etale (e.left ≫ c.left))
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have hr : IsClopen (Set.range p) :=
    ⟨p.isClosedMap.isClosed_range, p.isOpenMap.isOpen_range⟩
  let x' : U.left := x.left (IsLocalRing.closedPoint k)
  exact ⟨hfin, het, ⟨Set.range_eq_univ.mp (hr.eq_univ ⟨p x', x', rfl⟩)⟩⟩

/-- The fiber of the restricted division cover at a rational point is finite étale and
its second coordinate embeds it as a closed subscheme of the abelian variety. -/
theorem clopen_divisionFiber_properties (hc : IsPullback c d a m) (e : U ⟶ C)
    [IsOpenImmersion e.left] [IsFinite (e ≫ c).left] [Etale (e ≫ c).left]
    (x₀ : star ⟶ X.toOver) :
    let H := pullback x₀ (e ≫ c)
    let j := pullback.snd x₀ (e ≫ c) ≫ e ≫ d
    IsFinite H.hom ∧ Etale H.hom ∧ IsClosedImmersion j.left ∧ Mono j := by
  dsimp only
  let p := e ≫ c
  let H := pullback x₀ p
  let f : H ⟶ star := pullback.fst x₀ p
  let g : H ⟶ U := pullback.snd x₀ p
  let j := g ≫ e ≫ d
  change IsFinite H.hom ∧ Etale H.hom ∧ IsClosedImmersion j.left ∧ Mono j
  have hp := IsPullback.of_hasPullback x₀ p
  have hleft := hp.map (Over.forget (Spec (.of k)))
  have hf : IsFinite f.left := MorphismProperty.of_isPullback hleft.flip
    (inferInstanceAs (IsFinite p.left))
  have hf' : Etale f.left := MorphismProperty.of_isPullback hleft.flip
    (inferInstanceAs (Etale p.left))
  have : IsIso (star).hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hfin : IsFinite H.hom := by rw [← Over.w f]; infer_instance
  have het : Etale H.hom := by rw [← Over.w f]; infer_instance
  have : Mono e := Over.mono_of_mono_left e
  have hj : Mono j := by
    constructor
    intro V r s hrs
    have hfst : r ≫ f = s ≫ f := Subsingleton.elim _ _
    apply hp.hom_ext hfst
    apply (cancel_mono e).mp
    apply hc.hom_ext
    · change (r ≫ g) ≫ p = (s ≫ g) ≫ p
      rw [Category.assoc, Category.assoc, ← (show f ≫ x₀ = g ≫ p from hp.w)]
      simp only [← Category.assoc, hfst]
    · simpa only [j, Category.assoc] using hrs
  have : IsFinite (j.left ≫ A.toOver.hom) := by rw [Over.w]; exact hfin
  have hfinj : IsFinite j.left := IsFinite.of_comp j.left A.toOver.hom
  exact ⟨hfin, het, (IsClosedImmersion.iff_isFinite_and_mono j.left).mpr
    ⟨hfinj, inferInstance⟩, hj⟩





end SectionConjecture.Standard
