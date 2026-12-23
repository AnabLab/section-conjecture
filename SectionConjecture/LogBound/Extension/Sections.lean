import SectionConjecture.LogBound.Extension.Change

/-!
# Coordinates from affine sections of a vector extension

We need the extension on k-algebras, including the coordinate ring of
an affine chart and a localization of its tensor square. A lift on the
chart through the given point and a section at zero serve different
purposes. Only the latter is normalized to carry zero to zero.
-/

open SAV CategoryTheory

namespace SectionConjecture.LogBound.Vertical

open AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ}

/-- The point data used from a vector extension in §§10 and 12.
Affine lifting is only requested for affine opens in G. -/
structure Family (G : AbVar k) (n : ℕ) where
  B (R : Type) [CommRing R] [Algebra k R] : Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (B R)]
  π (R : Type) [CommRing R] [Algebra k R] : B R →+ G.Point R
  ι (R : Type) [CommRing R] [Algebra k R] : (Fin n → R) →+ B R
  map {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) : B R →+ B S
  comp {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] (g : S →ₐ[k] T) (f : R →ₐ[k] S) (x : B R) :
    map g (map f x) = map (g.comp f) x
  identity {R : Type} [CommRing R] [Algebra k R] (x : B R) : map (AlgHom.id k R) x = x
  project {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (x : B R) : π S (map f x) = G.map f (π R x)
  vector {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (z : Fin n → R) : map f (ι R z) = ι S (f ∘ z)
  injective (R : Type) [CommRing R] [Algebra k R] : Function.Injective (ι R)
  kernel {R : Type} [CommRing R] [Algebra k R] (x : B R) : π R x = 0 ↔ ∃ z, ι R z = x
  affine (C : Chart G) : ∃ x : B C.R, π C.R x = Additive.ofMul C.inclusion

attribute [instance] Family.group

namespace Family

variable (V : Family G n) {C : Chart G} {O : OriginChart G}
  {R : Type} [CommRing R] [Algebra k R] {L : Type} [Field L] [Algebra k L]

theorem project_vector (z : Fin n → R) : V.π R (V.ι R z) = 0 :=
  (V.kernel _).mpr ⟨_, rfl⟩

/-- A section over an affine chart, as one point over its coordinate
algebra. -/
structure Section (C : Chart G) where
  val : V.B C.R
  proj : V.π C.R val = Additive.ofMul C.inclusion

theorem exists_section (C : Chart G) : Nonempty (V.Section C) := by
  obtain ⟨v, hv⟩ := V.affine C
  exact ⟨⟨v, hv⟩⟩

variable {V}

namespace Section

variable (s : V.Section C)

theorem at_point (x : C.R →ₐ[k] L) : V.π L (V.map x s.val) = C.point x := by
  rw [V.project, s.proj]
  rfl

open scoped Classical in
/-- Coordinates on the inverse image of the chart. Only this inverse
image is ever read in the logarithm limit. -/
def values (P : V.B L) : Fin n → L :=
  if h : ∃ z : Fin n → L, ∃ x : C.R →ₐ[k] L, V.map x s.val + V.ι L z = P then
    h.choose
  else 0

theorem decompose (P : V.B L) (x : C.R →ₐ[k] L) (hx : C.point x = V.π L P) :
    V.map x s.val + V.ι L (s.values P) = P := by
  obtain ⟨z, hz⟩ := (V.kernel (P - V.map x s.val)).mp
    (by rw [map_sub, s.at_point, hx, sub_self])
  have h : ∃ z : Fin n → L, ∃ y : C.R →ₐ[k] L, V.map y s.val + V.ι L z = P :=
    ⟨z, x, by rw [hz, add_sub_cancel]⟩
  rw [values, dite_eq_left h]
  obtain ⟨y, hy⟩ := h.choose_spec
  have he : x = y := by
    apply C.point_injective
    rw [hx, ← hy, map_add, s.at_point, V.project_vector, add_zero]
  exact he.symm ▸ hy

theorem read (x : C.R →ₐ[k] L) (z : Fin n → L) :
    s.values (V.map x s.val + V.ι L z) = z :=
  V.injective L (add_left_cancel (s.decompose _ x
    (by rw [map_add, s.at_point, V.project_vector, add_zero])))

end Section

/-- A section through the identity, for computing the local cocycle. -/
structure Normalized (V : Family G n) (O : OriginChart G) extends V.Section O.toChart where
  zero : V.map O.origin val = 0

theorem normalized (V : Family G n) (O : OriginChart G) : Nonempty (V.Normalized O) := by
  obtain ⟨s⟩ := V.exists_section O.toChart
  let P := V.map O.origin s.val
  have hp : V.π k P = 0 := (s.at_point _).trans O.point_origin
  refine ⟨⟨⟨s.val - V.map (Algebra.ofId k O.R) P, ?_⟩, ?_⟩⟩
  · rw [map_sub, V.project, hp, map_zero, sub_zero, s.proj]
  · have he : O.origin.comp (Algebra.ofId k O.R) = AlgHom.id k k := by
      ext
    rw [map_sub, V.comp, he, V.identity]
    exact sub_self P

variable (s : V.Normalized O)

theorem Normalized.at_zero (L : Type) [Field L] [Algebra k L] : V.map (O.atZero L) s.val = 0 := by
  rw [OriginChart.atZero, ← V.comp, s.zero, map_zero]

theorem Normalized.on_kernel (z : Fin n → L) : s.values (V.ι L z) = z := by
  have h := s.read (O.atZero L) z
  rwa [s.at_zero, zero_add] at h

theorem Normalized.values_zero (L : Type) [Field L] [Algebra k L] :
    s.values (0 : V.B L) = 0 := by
  simpa only [map_zero] using s.on_kernel (0 : Fin n → L)

end Family
end
end SectionConjecture.LogBound.Vertical
