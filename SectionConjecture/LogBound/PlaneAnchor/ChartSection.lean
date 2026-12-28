import SectionConjecture.LogBound.PlaneAnchor.EtaleEdgeChart

/-!
# Varying the face of one étale chart

The point and a short path in the face are both read on the same
punctured chart. Only the map to the ring of the face changes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ZilberPink Tangent

variable {R W B K : Type} [CommRing R] [CommRing W] [CommRing B] [CommRing K]
    {F : Edge R W}

/-- A chart of the smoothing with a section above a map out of the face. -/
structure ChartSection (F : Edge R W) (f : F.A →+* B) (K : Type) [CommRing K] where
  V : Type
  [ring : CommRing V]
  edge : Edge K V
  i : B →+* edge.A
  square : edge.Square F
  ambient : square.ambient = i.comp f
  strict : square.e = 1
  etale : Etale (Sp.map square.ambient)

attribute [instance] ChartSection.ring ChartSection.etale

variable {f : F.A →+* B} {x : R →+* ℂ} {u : B →+* ℂ}

namespace EtaleEdgeChart

variable (C : EtaleEdgeChart F f x u)

/-- Retain the complex face itself for conjugation. -/
def atOrigin : ChartSection F f ℂ :=
  ⟨C.V, C.edge, C.i, C.square, C.ambient, C.strict, C.etale⟩

/-- Read the same chart along a lifted family in the face. -/
def along (w : R →+* K) (v : C.edge.A →+* K)
    (h : v.comp C.square.ambient = w.comp F.base) : ChartSection F f K where
  V := C.V
  edge := { C.edge with
    base := v
    zero := by
      have e := DFunLike.congr_fun h F.t
      rwa [RingHom.comp_apply, RingHom.comp_apply, C.square.power, C.strict, pow_one, F.zero,
        map_zero] at e }
  i := C.i
  square := { C.square with face := w, onFace := h.symm }
  ambient := C.ambient
  strict := C.strict
  etale := C.etale

end EtaleEdgeChart

namespace ChartSection

variable (C : ChartSection F f K)

/-- Mark the section at a point of its parameter space. -/
def atPoint (τ : K →+* ℂ) :
    EtaleEdgeChart F f (τ.comp C.square.face) (τ.comp (C.edge.base.comp C.i)) where
  V := C.V
  edge := { C.edge with base := τ.comp C.edge.base, zero := by simp [C.edge.zero] }
  i := C.i
  square := { C.square with
    face := τ.comp C.square.face
    onFace := by simp only [RingHom.comp_assoc, C.square.onFace] }
  point := rfl
  ambient := C.ambient
  face := rfl
  strict := C.strict
  etale := C.etale

end ChartSection
end SectionConjecture.LogBound.PlaneAnchor.Transport
