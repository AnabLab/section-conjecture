import SectionConjecture.LogBound.SeedEstimates.FiniteDiagram

/-!
# Carrying a comparison of finite relations through a diagram

Trmark 298–318 and basischange 70–105. Two finite relations agree after a
change of coordinates at each end. The row, the column and the sum keep
this agreement. The extra input of a row or a column is changed by the
same map as the output.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5.FiniteDiagram

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open DigitWindows
open scoped Grid Alphabet

variable {A B C D E : PairedData}

/-- The relation `r` is the relation `s` read after the changes `f` of the
input and `g` of the output. -/
def Along (r s : FiniteDiagram A B) (f : A.W →+ A.W) (g : B.W →+ B.W) : Prop :=
  ∀ x y, r.holds x y ↔ s.holds (f x) (g y)

variable {r s : FiniteDiagram A B} {f : A.W →+ A.W} {g : B.W →+ B.W}

/-- At a quotient the cold anchor is changed by the map of the target. -/
theorem Along.row (e : r.Along s f g) (hg : Function.Surjective g)
    {h : C.W →+ C.W} (hh : Function.Injective h)
    {u v : B.W →+ C.W} (sq : h.comp u = v.comp g) :
    (r.row (C := C) u).Along (s.row (C := C) v) (f.prodMap h) h := by
  intro x z
  have comm (w) : h (u w + x.2) = v (g w) + h x.2 := by
    rw [map_add, ← AddMonoidHom.comp_apply, sq, AddMonoidHom.comp_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨g w, (e _ _).mp hw, (comm w).symm⟩
  · rintro ⟨w, hw, hz⟩
    obtain ⟨w, rfl⟩ := hg w
    exact ⟨w, (e _ _).mpr hw, hh ((comm w).trans hz)⟩

/-- At a pullback the hot anchor is changed by the map of the source. -/
theorem Along.col (e : r.Along s f g)
    {h : C.W →+ C.W} (hh : Function.Injective h)
    {u v : C.W →+ B.W} (sq : g.comp u = v.comp h) :
    (r.col (C := C) u).Along (s.col (C := C) v) (h.prodMap f) h := by
  intro x z
  change x.1 = z ∧ r.holds x.2 (u z) ↔ h x.1 = h z ∧ s.holds (f x.2) (v (h z))
  rw [hh.eq_iff, e, ← AddMonoidHom.comp_apply, sq, AddMonoidHom.comp_apply]

/-- In a sum the two children are compared separately, and `m` puts their
outputs in the prescribed order. -/
theorem Along.sum (e : r.Along s f g) {r' s' : FiniteDiagram C D}
    {f' : C.W →+ C.W} {g' : D.W →+ D.W} (e' : r'.Along s' f' g')
    (hg : Function.Surjective g) (hg' : Function.Surjective g')
    {h : E.W →+ E.W} (hh : Function.Injective h)
    {m : B.W × D.W →+ E.W} (hm : Function.Surjective m)
    (sq : h.comp m = m.comp (g.prodMap g')) :
    (r.sum (E := E) r' m hm).Along (s.sum (E := E) s' m hm) (f.prodMap f') h := by
  intro x z
  have comm (v w) : h (m (v, w)) = m (g v, g' w) := DFunLike.congr_fun sq (v, w)
  constructor
  · rintro ⟨v, w, hv, hw, rfl⟩
    exact ⟨g v, g' w, (e _ _).mp hv, (e' _ _).mp hw, (comm v w).symm⟩
  · rintro ⟨v, w, hv, hw, hz⟩
    obtain ⟨v, rfl⟩ := hg v
    obtain ⟨w, rfl⟩ := hg' w
    exact ⟨v, w, (e _ _).mpr hv, (e' _ _).mpr hw, hh ((comm v w).trans hz)⟩

end SectionConjecture.LogBound.SeedEstimates.M5.FiniteDiagram
