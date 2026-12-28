import SectionConjecture.LogBound.PlaneAnchor.PointedModel
import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# Injectivity on H¹ of the abelian map at the base mark

I.4 of piece I of input 1 (`Prefix`, #2920; description on #3672). The field-level pointed model
gives injectivity on `H¹` along `M.f` on the complex fibre at `σ` (`PointedModel.fibres`). Two
pairs of cartesian squares identify this fibre and the fibre of the spread `j : C ⟶ overHall G`
at the base mark with the same complex varieties `D` and `DX`, compatibly with one map
`k : D ⟶ DX`. We transport the injectivity along them. The curve fibre is path connected for
the same reason. The squares are the fibre link of the spread step; `reduced_span` consumes the
result as its `inj` and its instance `PathConnectedSpace (C.pt x₀)`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

section Transport

variable {S T T' : Scheme.{0}} {u : S ⟶ T} {u' : S ⟶ T'}
  {s : S.pt ℂ} {t : T.pt ℂ} {t' : T'.pt ℂ}
  {C Y : SFT T} {C' Y' : SFT T'} {D DY : SFT S}

/-- Injectivity of a pullback in Betti cohomology moves across two cartesian squares with the
same upper map `k`. -/
theorem injective_pullH_of_carts (h : u.pt s = t) (h' : u'.pt s = t')
    {j : C ⟶ Y} {f : C' ⟶ Y'} {k : D ⟶ DY}
    {a : SFT.Cart u D C} {aY : SFT.Cart u DY Y} {b : SFT.Cart u' D C'}
    {bY : SFT.Cart u' DY Y'} (ha : a.Comm aY k j) (hb : b.Comm bY k f)
    (R : Type) [CommRing R] (i : ℤ)
    (hf : Function.Injective (Betti.pullH R (f.an t') i)) :
    Function.Injective (Betti.pullH R (j.an t) i) := by
  have kb (x) : Betti.pullH R (k.an s) i (Betti.pullH R (bY.an h') i x) =
      Betti.pullH R (b.an h') i (Betti.pullH R (f.an t') i x) := by
    rw [← Betti.pullH_comp_apply, hb.an h', Betti.pullH_comp_apply]
  have ka (x) : Betti.pullH R (k.an s) i (Betti.pullH R (aY.an h) i x) =
      Betti.pullH R (a.an h) i (Betti.pullH R (j.an t) i x) := by
    rw [← Betti.pullH_comp_apply, ha.an h, Betti.pullH_comp_apply]
  have hk : Function.Injective (Betti.pullH R (k.an s) i) := by
    intro x y e
    obtain ⟨x, rfl⟩ := (Betti.pullH_bijective R _ (bY.isHomeomorph_an h') i).surjective x
    obtain ⟨y, rfl⟩ := (Betti.pullH_bijective R _ (bY.isHomeomorph_an h') i).surjective y
    rw [kb, kb] at e
    rw [hf ((Betti.pullH_bijective R _ (b.isHomeomorph_an h') i).injective e)]
  intro x y e
  have e' := congrArg (Betti.pullH R (a.an h) i) e
  rw [← ka, ← ka] at e'
  exact (Betti.pullH_bijective R _ (aY.isHomeomorph_an h) i).injective (hk e')

/-- Path connectedness moves across two cartesian squares with the same upper variety. -/
theorem pathConnected_of_carts (h : u.pt s = t) (h' : u'.pt s = t')
    (a : SFT.Cart u D C) (b : SFT.Cart u' D C') [PathConnectedSpace (C'.pt t')] :
    PathConnectedSpace (C.pt t) :=
  have := (b.ptHomeo h').symm.pathConnectedSpace
  (a.ptHomeo h).pathConnectedSpace

end Transport

namespace PointedModel

variable {K A : Type} [Field K] [CommRing A] {X : SchFT K} {p q : X.ratPt} {n : ℕ}

/-- **I.4.** The abelian map `j` of the spread is injective on `H¹` at the base mark `x₀`, and
the curve fibre there is path connected. The input is the fibre link of the spread: cartesian
squares over `φ` (the base mark) and over `σ` (the complex embedding of the field of the pointed
model) with the same complex varieties `D` and `DX` and the same map `k` between them. -/
theorem mark_injective (M : PointedModel X p q n) (σ : K →+* ℂ) (φ : A →+* ℂ)
    {x₀ : (Sp A).pt ℂ} (hx : Sp.pt φ = x₀) {C Y : SchFT A} (j : C ⟶ Y) {D DX : SchFT ℂ}
    (a : SFT.Cart (Sp.map φ) D C) (b : SFT.Cart (Sp.map σ) D M.C)
    (aX : SFT.Cart (Sp.map φ) DX Y) (bX : SFT.Cart (Sp.map σ) DX X) (k : D ⟶ DX)
    (ha : a.Comm aX k j) (hb : b.Comm bX k M.f) :
    Function.Injective (Betti.pullH ℚ (j.an x₀) 1) ∧
      (PathConnectedSpace (X.pt (Sp.pt σ)) → PathConnectedSpace (C.pt x₀)) := by
  have h : (Sp.map φ).pt (Sp.pt (RingHom.id ℂ)) = x₀ := by
    rw [← hx, Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  have h' : (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt σ := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  refine ⟨injective_pullH_of_carts h h' ha hb ℚ 1 (M.fibres σ).2.1, fun hX => ?_⟩
  have := (M.fibres σ).1 hX
  exact pathConnected_of_carts h h' a b

end PointedModel

end SectionConjecture.LogBound.PlaneAnchor
