import SectionConjecture.LogBound.LocalSplitting.PairedCharts
import SectionConjecture.LogBound.LocalSplitting.ComparePair

/-!
# Perturbation data on the right chart

Trperiod 981–1013. The two right charts give the same point over the
origin. Record the independent mixed parameters for Taylor expansion.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

noncomputable section

open SAV AV Vertical.Family InverseChart OAI.NumberTheory.Transcendence

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {X I : Type}
  {den : O.R} {slot : X → O.R} {delta : I → O.R} (B : PairPatch O den slot delta)

/-- Coordinates for the independent perturbation on the pair chart.
Its origin must also give the original right point. -/
structure RightData where
  R : Type
  [ring : CommRing R]
  [alg : Algebra k R]
  r : R →ₐ[k] B.A
  q : R →ₐ[k] k
  coord : I → R
  point : B.atOrigin.comp r = q
  zero : ∀ i, q (coord i) = 0
  etale : (MvPolynomial.aeval (R := k)
    (Sum.elim (B.left ∘ slot) (r ∘ coord))).toRingHom.Etale
  principal : ∃ h : R, IsUnit (r h) ∧
    (MvPolynomial.aeval (R := k)
      (algebraMap R (Localization.Away h) ∘ coord)).toRingHom.Etale
  original : ∀ (χ : k →+* qbar) (v : B.A →+* qbar),
    v.comp r.toRingHom = χ.comp q.toRingHom →
    v.comp B.right.toRingHom = χ.comp O.origin.toRingHom

attribute [local instance] RightData.ring RightData.alg

/-- The designated slots on the left and independent coordinates on the right. -/
abbrev RightData.args {B : PairPatch O den slot delta} (D : RightData B) : X ⊕ I → B.A :=
  Sum.elim (B.left ∘ slot) (D.r ∘ D.coord)

/-- Reuse the original right coordinates on their principal neighbourhood. -/
def standardRight (hzero : ∀ i, O.origin (delta i) = 0)
    (hB : ∃ h : O.R, IsUnit (B.right h) ∧
      (MvPolynomial.aeval (R := k)
        (algebraMap O.R (Localization.Away h) ∘ delta)).toRingHom.Etale) : RightData B where
  R := O.R
  r := B.right
  q := O.origin
  coord := delta
  point := B.pointR
  zero := hzero
  etale := B.etale
  principal := hB
  original _ _ h := h

/-- A second origin chart as supplied by `exists_paired_charts`. -/
def chartRight [Finite I] (W : OriginChart G) (δ : I → W.R)
    (hδ : (algebraMap k W.R).FormalChart δ) (hzero : ∀ i, W.origin (δ i) = 0)
    (r : W.R →ₐ[k] B.A) (hr : B.atOrigin.comp r = W.origin)
    (hpoint : G.map r (chartPoint W) = G.map B.right (chartPoint O))
    (het : (MvPolynomial.aeval (R := k)
      (Sum.elim (B.left ∘ slot) (r ∘ δ))).toRingHom.Etale) : RightData B where
  R := W.R
  r := r
  q := W.origin
  coord := δ
  point := hr
  zero := hzero
  etale := het
  principal := by
    have := smooth W
    have : Algebra.FinitePresentation k (Localization.Away (1 : W.R)) := .trans k W.R _
    refine ⟨1, by simp, etale_aeval ?_⟩
    have h := hδ.postcomp (.localization (A := Localization.Away (1 : W.R)) (.powers 1))
    rwa [← IsScalarTower.algebraMap_eq] at h
  original := same_chart_origin r B.right hpoint

end
end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
