import SectionConjecture.LogBound.TraceCharts.FittedRoutes
import SectionConjecture.LogBound.TorusCharts.AuxiliaryRoutes

/-!
# Evaluating a fitted route at the working parameter

For the auxiliary paths of the spread the symbolic route reads
exactly the polygon used in the subdivision. Only the moving source
gets the cusp increment. This holds on every lift of the centre.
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
  {B : Centre U N K L} {Q J A : Type} [Finite Q]
  {D : B.LineData Q J} {σ : k →+* ℂ} {c : ℂ} {target : A → J}
  {P : D.Paths σ c target} {ε : ℝ} {m : ℕ}
  {b : PathBoxes P.routes.path P.routes.patches ε (m + 2)}
  {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  {C : (P.routes.diagram b).OnCover s z σ} {S : Bottom} {W : Coords S}
  (X : OverSpread S W C) {M : MarkedChart S} {Y : Type}

variable (x : Sol C.P.zeroPoint (C.P.Cover B.ring)) (τ : qbar →+* ℂ)
  (hq : τ.comp M.q = (σ.comp x.toRingHom).comp X.base)
  (hh : S.c ∈ S.C.holes) (hc : X.toSpread S.c = D.holes D.cusp)

include hq in
private theorem read_centre (j : Centre.Routes.Vertex (Option J) A m) :
    τ (M.q (X.centre j)) = σ (x (C.P.fromSpread B.ring (C.w j))) := by
  change (τ.comp M.q) _ = _
  rw [hq, RingHom.comp_apply, X.base_centre]
  rfl

include hq hc in
private theorem read_cusp :
    τ (M.q S.c) = σ (x (C.P.fromSpread B.ring (D.holes D.cusp))) := by
  change (τ.comp M.q) _ = _
  rw [hq, RingHom.comp_apply, base, RingHom.comp_apply, RingHom.comp_apply, hc]
  rfl

include hq hh hc in
/-- At the common source, the section is the cusp on the bottom
itself, before passing to the spread. -/
theorem source_centre : X.centre (.inl none) = S.c := by
  by_contra ne
  have eq := C.endpoint x (.inl none) (by rintro ⟨_, e⟩; cases e)
  exact X.clear_at _ τ hq _ _ hh ne (τ.injective (by
    rw [X.read_centre x τ hq, X.read_cusp x τ hq hc, eq]
    rfl))

include hq hh hc in
/-- Evaluation of every vertex, including both ends and every
intermediate node, on the actual subdivided path. -/
theorem route_polygon (a : A) (shear : Fin (m + 2 + 1) → Equiv.Perm Y)
    (i : Fin (m + 2 + 1)) :
    let r := X.route (P.routes.node a) shear
    τ (M.q (r.centre i)) + (r.arc i).eval₂ τ c = P.routes.polygon b C x a i := by
  change τ (M.q (X.centre (P.routes.node a i))) +
    (if X.centre (P.routes.node a i) ∈ S.C.holes then Polynomial.X else 0).eval₂ τ c = _
  unfold Centre.Routes.polygon
  rw [X.read_centre x τ hq]
  cases P.routes.node a i with
  | inl e =>
    rw [C.endpoint x (.inl e) (by rintro ⟨_, h⟩; cases h)]
    cases e with
    | none =>
      rw [X.source_centre x τ hq hh hc, ite_eq_left hh, Polynomial.eval₂_X]
      rfl
    | some j =>
      have hn : X.centre (.inl (some j)) ∉ S.C.holes := by
        intro h
        have h' := X.read_centre x τ hq (.inl (some j))
        rw [X.centre_eq_cusp _ h, X.read_cusp x τ hq hc,
          C.endpoint x _ (by rintro ⟨_, e⟩; cases e)] at h'
        exact D.aux_mem_line σ (C.P.fibreEquiv B.ring x) j D.cusp h'.symm
      rw [ite_eq_right hn, Polynomial.eval₂_zero, add_zero]
      rfl
  | inr v =>
    have hn : X.centre (.inr v) ∉ S.C.holes := by
      intro h
      have hp := (C.puncture (.inl (v, D.cusp))).map x.toRingHom
      change IsUnit (x.toRingHom (C.P.fromSpread B.ring (C.w (.inr v) - D.holes D.cusp))) at hp
      have he := X.read_centre x τ hq (.inr v)
      rw [X.centre_eq_cusp _ h, X.read_cusp x τ hq hc] at he
      exact hp.ne_zero (by rw [map_sub, map_sub, Sol.coe_toRingHom, σ.injective he, sub_self])
    rw [ite_eq_right hn, Polynomial.eval₂_zero, add_zero]
    rfl

end SectionConjecture.LogBound.TraceCharts.OverSpread
