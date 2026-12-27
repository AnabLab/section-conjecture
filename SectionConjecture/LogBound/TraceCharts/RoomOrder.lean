import SectionConjecture.LogBound.TraceCharts.SelectedMarkings
import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# Align the wire names once with the sampled sheets

The fitted route uses a chosen reference at each vertex. To give it
the sampled sheet as its reference, change the name once per vertex.
This is a permutation of the full set of assignments, valid even for
an omitted vertex or for visits in different walks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.OverSpread

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts MovingGates
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {M : MarkedChart S} {Y : Type} {l : ℕ}

open VolumeComparison

/-- The assignment `g` on the sampled sheets has the very same
markings as the issued assignment `relabel g`, on every route. -/
theorem sampled_order (x : C.P.Cover B.ring →+* ℂ) (τ : qbar →+* ℂ)
    (hq : τ.comp M.q = x.comp X.base)
    (χ : ∀ v, {φ : M.F.A →+* Puiseux W.Var qbar //
      IsVertex M W (X.centre v) (if X.centre v ∈ S.C.holes then Polynomial.X else 0) φ}) :
    ∃ relabel : Equiv.Perm (J → M.G), ∀ (g : J → M.G) {Y : Type} {l : ℕ}
      (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
      (hr : (X.route j shear).Fit M) (i : Fin (l + 1)),
      (X.selected (relabel g) j shear hr i).1 = M.F.push (g (j i)) (χ (j i)).1 := by
  let fit (v : J) := X.route_fit x τ hq (l := 0) (fun _ => v) (fun _ => Equiv.refl Unit)
  let ref (v : J) := ((fit v).markings W 0).1
  have at_ref (v : J) : ∃ t, M.F.push t (ref v) = (χ v).1 := by
    apply M.exists_push_eq_of W
    · exact fun y => (((fit v).markings W 0).2.base y).trans ((χ v).2.base y).symm
    · exact ((fit v).markings W 0).2.line.trans (χ v).2.line.symm
  choose t ht using at_ref
  refine ⟨Equiv.mulRight t, ?_⟩
  intro g Y l j shear hr i
  have eq : (hr.markings W i).1 = ref (j i) :=
    hr.markings_eq W (fit (j i)) (j := 0) rfl rfl
  change M.F.push (g (j i) * t (j i)) (hr.markings W i).1 = _
  rw [eq, Torsor.push_mul, ht]

end SectionConjecture.LogBound.TraceCharts.OverSpread
