import SectionConjecture.LogBound.AbelianPanel.OpenSection
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# The marked abelian section over the whole spread

Trmark 45–62 and 163–220. The final desk can lie over a nontrivial
extension of the generic field. Only the two sections agree. The
coordinate ring of the abelian chart need not map to the original
localization.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence MvPolynomial
open CategoryTheory AlgebraicGeometry AGp PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

open Vertical TorusCharts

/-- A point of an affine scheme is determined by its image along an injective ring map. -/
private theorem sp_pt_eq_of_map_injective {F R : Type} [CommRing F] [CommRing R]
    {p q : (Sp F).pt R} (x : R →+* ℂ) (hx : Function.Injective x) (h : p.map x = q.map x) :
    p = q := by
  have h' := congrArg Scheme.pt.toRingHom h
  rw [Sp.toRingHom_map, Sp.toRingHom_map] at h'
  rw [← Sp.pt_toRingHom p, ← Sp.pt_toRingHom q]
  congr 1
  ext a
  exact hx (RingHom.congr_fun h' a)

/-- Two points of a group scheme over `Spec R` agree if they agree at an injective complex point
of `R`: that point is schematically dense and the group is separated. -/
private theorem pt_eq_of_map_injective {F R : Type} [CommRing F] [CommRing R] {Y : AGp (Sp F)}
    {t : (Sp F).pt R} {c : (Sp F).pt ℂ} (x : R →+* ℂ) (hx : Function.Injective x)
    (ht : t.map x = c) {z w : Y.pt t} (h : Y.map x ht z = Y.map x ht w) : z = w := by
  apply AGp.pt.ext
  apply Scheme.pt.ext
  have : IsSchemeTheoreticallyDominant (Sp.map x) := dense_specMap (CommRingCat.ofHom x) hx
  refine ext_of_dense Y.alg.π ?_ (Sp.map x) ?_
  · exact (congrArg Scheme.pt.hom (AGp.pt.property z)).trans
      (congrArg Scheme.pt.hom (AGp.pt.property w)).symm
  · exact congrArg Scheme.pt.hom (congrArg AGp.pt.val h)

/-- `section_at_spread` for an arbitrary group with a cartesian arrow and arbitrary points. -/
private theorem spread_pt_eq {k F A B C R : Type} [Field k] [CommRing F] [CommRing A]
    [CommRing B] [CommRing C] [CommRing R]
    {G : AGp (Sp k)} {Y : AGp (Sp F)} {u : Sp k ⟶ Sp F} (b : Cart u G Y)
    {σ : (Sp k).pt B} {τ : (Sp k).pt C} {ρ : (Sp k).pt ℂ} {c : (Sp F).pt ℂ} {t₁ : (Sp F).pt A}
    (e : u.pt ρ = c) {φ : B →+* C} (hφ : σ.map φ = τ) {ι : C →+* ℂ} (hι : τ.map ι = ρ)
    {P : G.pt σ} {Q : G.pt τ} (hPQ : G.map φ hφ P = Q)
    {ev : A →+* ℂ} (hev : t₁.map ev = c) {Z : Y.pt t₁}
    (hz : Y.map ev hev Z = b.pt e (G.map ι hι Q))
    (f : A →+* R) (g : B →+* R) (x : R →+* ℂ) (hx : Function.Injective x)
    (hs : x.comp f = ev) (hg : x.comp g = ι.comp φ) :
    ∃ h : t₁.map f = u.pt (σ.map g), Y.map f h Z = b.pt rfl (G.map g rfl P) := by
  have hσ : (σ.map g).map x = ρ := by
    rw [Scheme.pt.map_map, hg, ← Scheme.pt.map_map, hφ, hι]
  have hc : (u.pt (σ.map g)).map x = c := by
    rw [← Scheme.pt.pt_map, hσ, e]
  have h : t₁.map f = u.pt (σ.map g) := by
    refine sp_pt_eq_of_map_injective x hx ?_
    rw [Scheme.pt.map_map, hs, hev, hc]
  refine ⟨h, pt_eq_of_map_injective x hx hc ?_⟩
  rw [← Cart.pt_map b rfl e x hσ hc, AGp.map_map, map_congr (G := Y) (h' := hev) hs, hz,
    ← hPQ, AGp.map_map, AGp.map_map]
  exact congrArg (b.pt e) (DFunLike.congr_fun (map_congr (G := G) hg.symm) P)

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Universal G n}
    (U : ScalarOpen V.family)
    {E : Type} [Field E] [Algebra k E] [Algebra (MvPolynomial (Fin n) U.C.R) E]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]
    [Algebra E ℂ] [Algebra k ℂ] [IsScalarTower k E ℂ]

local notation "R₀" => MvPolynomial (Fin n) U.C.R
local notation "B₀" => Localization.Away U.h

/-- Compare the section on an injectively marked spread.
Here `f` comes from the desk map and `g` from localization.
At the generic mark the input is the equality of `SectorInputs.hgen`. -/
theorem section_at_spread {H : Hall} {Y : AGp (Sp H.E)}
    {u : Sp k ⟶ Sp H.E} (b : Cart u V.E.total Y)
    (e : u.pt (Vertical.base k ℂ) = base H)
    (Z : Y.pt (Sp.pt (algebraMap H.E H.A)))
    (s : H.Mark)
    (hz : atMark Y Z s = b.pt e (V.E.total.map (algebraMap E ℂ)
      (by simp [Vertical.base, IsScalarTower.algebraMap_eq k E ℂ]) (U.generic E)))
    (hh : U.h ≠ 0) (hf : Function.Injective (algebraMap R₀ E))
    {R : Type} [CommRing R] (f : H.A →+* R) (g : B₀ →+* R)
    (x : R →+* ℂ) (hx : Function.Injective x)
    (hs : x.comp f = H.eval s)
    (hg : x.comp g = (algebraMap E ℂ).comp (U.toField hh hf)) :
    ∃ h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt ((Vertical.base k B₀).map g),
      Y.map f h Z = b.pt rfl (V.E.total.map g rfl U.openSection) := by
  obtain ⟨hφ, hgen⟩ := U.openSection_generic hh hf
  exact spread_pt_eq b e hφ _ hgen (map_eval s) hz f g x hx hs hg

end SectionConjecture.LogBound.AbelianPanel
