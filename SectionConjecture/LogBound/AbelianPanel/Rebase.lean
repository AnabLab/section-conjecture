import SectionConjecture.LogBound.AbelianPanel.SectionSpread
import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-!
# Comparison after enlarging the constant field

For #2719 and #2721. Factor a Cartesian identification through the given
intermediate base. Retain its point equation and its compatibility with
the projection of the extension.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {S T U : Scheme} {u : S ⟶ T} {v : T ⟶ U}
  {A B : AGp S} {G H : AGp U}

/-- The identification with the chosen base change over T. -/
def viaBase (a : Cart (u ≫ v) A G) : Cart u A (G.baseChange v) :=
  let b := (G.baseChange v).cart u
  let i := a.iso (b.comp (G.cart v))
  ((Cart.ofIso i).comp b).cast (Category.id_comp _)

theorem viaBase_pt (a : Cart (u ≫ v) A G)
    {R : Type} [CommRing R] {s : S.pt R} {t : T.pt R} {r : U.pt R}
    (e : u.pt s = t) (f : v.pt t = r) (x : A.pt s) :
    (G.cart v).pt f ((viaBase a).pt e x) =
      a.pt (by rw [Scheme.pt.pt_comp, e, f]) x := by
  unfold viaBase
  rw [Cart.cast_pt, Cart.comp_pt _ _ (Scheme.pt.pt_id s) e, Cart.ofIso_pt,
    ← Cart.comp_pt _ _ e f, Cart.pt_iso]

theorem viaBase_comm {a : Cart (u ≫ v) A G} {b : Cart (u ≫ v) B H}
    {f : A ⟶ B} {g : G ⟶ H} (q : a.Comm b f g) :
    (viaBase a).Comm (viaBase b) f (g.baseChange v) := by
  apply Cart.comm_of_pt
  intro R _ s x
  apply ((H.cart v).pt (rfl : v.pt (u.pt s) = _)).injective
  rw [viaBase_pt, pt_baseChange, viaBase_pt, q.pt]

/-- Before choosing the larger field and the chart model over it, retain
a finite list of chart functions. This suffices for the section even if
the larger field is chosen using that very list. -/
theorem rebase_retained {K R : Type} [Field K] [CommRing R]
    {G : AGp (Sp K)} {w : S ⟶ Sp K} (a : Cart w A G)
    {s : S.pt R} (x : A.pt s) :
    ∃ l : Finset R, ∀ {T : Scheme} {u : S ⟶ T} {v : T ⟶ Sp K}
      (e : w = u ≫ v) {F : Type} [CommRing F] (t : T.pt F) (f : F →+* R)
      (_ : Function.Injective f) (h : t.map f = u.pt s),
      (∀ r ∈ l, r ∈ Set.range f) →
      ∃ z : (G.baseChange v).pt t,
        (G.baseChange v).map f h z = (viaBase (a.cast e)).pt rfl x := by
  let := (w.pt s).toRingHom.toAlgebra
  have hw : w.pt s = Sp.pt (algebraMap K R) := (Sp.pt_toRingHom _).symm
  obtain ⟨l, hl⟩ := section_retained (a.pt hw x)
  refine ⟨l, ?_⟩
  intro T u v e F _ t f hf h hhit
  have hv : v.pt t = Sp.pt (v.pt t).toRingHom := (Sp.pt_toRingHom _).symm
  have hc : f.comp (v.pt t).toRingHom = algebraMap K R := by
    change _ = (w.pt s).toRingHom
    rw [← Sp.toRingHom_map, ← Scheme.pt.pt_map, h, e, Scheme.pt.pt_comp]
  obtain ⟨y, hy⟩ := hl _ f hf hc hhit
  refine ⟨((G.cart v).pt hv).symm y, ?_⟩
  have ht : v.pt (u.pt s) = Sp.pt (algebraMap K R) := by
    rw [← Scheme.pt.pt_comp, ← e, hw]
  apply ((G.cart v).pt ht).injective
  rw [Cart.pt_map _ hv ht _ h (by rw [Sp.pt_map, hc]), AddEquiv.apply_symm_apply,
    viaBase_pt, Cart.cast_pt, hy]

end SectionConjecture.LogBound.AbelianPanel
