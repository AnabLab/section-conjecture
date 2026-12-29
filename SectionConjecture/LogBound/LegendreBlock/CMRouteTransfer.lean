import SectionConjecture.LogBound.LegendreBlock.Marked
import SectionConjecture.LogBound.TorusCharts.PolygonTransport
import Mathlib.GroupTheory.Index

/-!
# Transferring auxiliary generators to a different marking cover

Trmark 163–209. Choose the generating paths on the central punctured
line before the vertices are interpolated. After descent, the placement
of the moving cage can have a different marking cover. On each fibre
one integral change of basis, computed at the start, takes the transported
sections on the first cover to those on the second. Thus the same paths
work on the second cover and after interpolation.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.Lines

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Groups Matrix
open TorusCharts.Centre

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E} {a : Pair c}
    {T : Type} [TopologicalSpace T] {P Q : MarkedLines T}

/-- Trace the lift used by the actual transport at its two endpoints. -/
private theorem trace_lift (P : MarkedLines T) (u : ∀ t, P.aux t = 1)
    (x : P.Y) {γ : unitInterval → ℂ} (h : Liftable P x γ) (fin : γ 1 = 1) :
    liftEnd P x γ ∈ P.landing ∧
      ∃ p : C(unitInterval, P.Y), p 0 = x ∧ p 1 = liftEnd P x γ ∧
        ∀ t, P.co (p t) = (P.base x, γ t) := by
  let p := (P.cover.exists_path_lifts (domPath P h) x (domPath_zero P h)).choose
  obtain ⟨hp, h₀⟩ := (P.cover.exists_path_lifts (domPath P h) x (domPath_zero P h)).choose_spec
  have loc (t) : P.co (p t) = (P.base x, γ t) := congrArg Subtype.val (congrFun hp t)
  have done : liftEnd P x γ = p 1 := by simp only [liftEnd, h, ↓reduceDIte, p]
  rw [done]
  refine ⟨?_, p, h₀, rfl, loc⟩
  change P.z (p 1) = P.aux (P.base (p 1))
  rw [u]
  exact (congrArg Prod.snd (loc 1)).trans fin

variable (l : Lines P a) (m : Lines Q a) (same : l.y = m.y)

include same in
private theorem across_loc (x : P.Y) (y : Q.Y) (e : P.co x = Q.co y) :
    (chart c).U.loc (l.mark x) = (chart c).U.loc (m.mark y) := by
  apply (chart c).open.injective_coord
  rw [l.agrees, m.agrees, l.place, m.place]
  change splice (fun _ : Unit => l.y (P.co x).1) (P.co x).2 =
    splice (fun _ : Unit => m.y (Q.co y).1) (Q.co y).2
  rw [same, e]

/-- Change of marking between two covers carrying the same coordinate. -/
def across (x : P.Y) (y : Q.Y) (e : P.co x = Q.co y) : GL (Ix × Ix) ℤ :=
  changeZ (hom_good _ a.x₁ a.x₂ a.model.ok) _ _ (across_loc l m same x y e)

private theorem across_congr {x x' : P.Y} {y y' : Q.Y}
    (e : P.co x = Q.co y) (e' : P.co x' = Q.co y') (hx : x = x') (hy : y = y') :
    across l m same x y e = across l m same x' y' e' := by
  subst x' y'
  rfl

/-- Along two lifts of one path the change of marking is constant. -/
theorem across_path (u : C(unitInterval, P.Y)) (v : C(unitInterval, Q.Y))
    (e : ∀ t, P.co (u t) = Q.co (v t)) :
    across l m same (u 1) (v 1) (e 1) = across l m same (u 0) (v 0) (e 0) := by
  let M := fun t => across l m same (u t) (v t) (e t)
  have flat : IsLocallyConstant M := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have h := change_local (hom_good _ a.x₁ a.x₂ a.model.ok) (l.mark.comp u) (m.mark.comp v)
      Set.univ (fun s _ => across_loc l m same _ _ (e s)) t (Set.mem_univ t)
    exact h.mono fun s hs => hs (Set.mem_univ s)
  exact flat.apply_eq_of_preconnectedSpace 1 0

variable (up : ∀ t, P.aux t = 1) (uq : ∀ t, Q.aux t = 1)

/-- Identity and trace transform through the same change on the Hom
coefficient, with the dual change for the trace. -/
theorem across_note (hot : Bool) (x : P.Y) (y : Q.Y) (e : P.co x = Q.co y)
    (hx : x ∈ P.landing) (hy : y ∈ Q.landing) :
    m.note uq hot y hy = (orient hot (across l m same x y e)).val *ᵥ l.note up hot x hx := by
  let M (f : Pass (chart c).U (line E).H) :=
    changeZ a.model.ok _ _ (f.overlaps (across_loc l m same x y e))
  have eq : m.sectionZ uq y hy = M a.x₂ * l.sectionZ up x hx * (M a.x₁)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    unfold sectionZ M
    rw [← change_trans, ← change_trans]
  have fact : across l m same x y e = glTens (M a.x₂, glDual (M a.x₁)) := by
    apply injectiveQ
    unfold across M
    rw [changeQ, map_glTens, map_glDual, changeQ, changeQ]
    rfl
  have change : orient hot (across l m same x y e) =
      glTens (orient hot (M a.x₂), glDual (orient hot (M a.x₁))) := by
    rw [fact]
    cases hot <;> rfl
  unfold note
  rw [change, acting, eq]
  cases hot
  · rfl
  · simp only [orient, ite_true, map_mul, map_inv]

/-- The matrix depends only on the two starting markings. In particular
it works simultaneously for all the paths of (R4). -/
theorem across_lift (hot : Bool) (x : P.Y) (y : Q.Y) (e : P.co x = Q.co y)
    (γ : unitInterval → ℂ) (hx : Liftable P x γ) (hy : Liftable Q y γ) (fin : γ 1 = 1) :
    (m.bell uq hot).note () (liftEnd Q y γ) =
      (orient hot (across l m same x y e)).val *ᵥ (l.bell up hot).note () (liftEnd P x γ) := by
  obtain ⟨hx', p, p₀, p₁, hp⟩ := trace_lift P up x hx fin
  obtain ⟨hy', q, q₀, q₁, hq⟩ := trace_lift Q uq y hy fin
  have agree (t) : P.co (p t) = Q.co (q t) := by
    rw [hp, hq, show P.base x = Q.base y from congrArg Prod.fst e]
  have endpt : P.co (liftEnd P x γ) = Q.co (liftEnd Q y γ) := by
    rw [← p₁, ← q₁]
    exact agree 1
  have move : across l m same (liftEnd P x γ) (liftEnd Q y γ) endpt =
      across l m same x y e :=
    (across_congr l m same endpt (agree 1) p₁.symm q₁.symm).trans
      ((across_path l m same p q agree).trans (across_congr l m same (agree 0) e p₀ q₀))
  rw [m.bell_note uq hot _ hy', l.bell_note up hot _ hx', ← move]
  exact across_note l m same up uq hot _ _ endpt hx' hy'

private theorem index_change {I J : Type} [Fintype I] [DecidableEq I] (g : GL I ℤ)
    {v w : J → I → ℤ} (eq : ∀ j, w j = g.val *ᵥ v j)
    (fin : (AddSubgroup.closure (Set.range v)).FiniteIndex) :
    (AddSubgroup.closure (Set.range w)).FiniteIndex := by
  let f := g.val.mulVecLin.toAddMonoidHom
  have onto : Function.Surjective f := by
    intro z
    refine ⟨g.inv *ᵥ z, ?_⟩
    change g.val *ᵥ (g.inv *ᵥ z) = z
    rw [mulVec_mulVec, g.val_inv, one_mulVec]
  let := fin
  have got := AddSubgroup.FiniteIndex.map_of_surjective (AddSubgroup.closure (Set.range v)) onto
  have he : f ∘ v = w := funext fun j => (eq j).symm
  rw [AddMonoidHom.map_closure, ← Set.range_comp, he] at got
  exact got

section Fibre

open SAV AV Vertical TorusCharts

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
    {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {P₀ P₁ : MarkedLines B.Fibre}
    (l₀ : Lines P₀ a) (l₁ : Lines P₁ a) (sameY : l₀.y = l₁.y)
    (u₀ : ∀ t, P₀.aux t = 1) (u₁ : ∀ t, P₁.aux t = 1)
    {Q' : Type} [Finite Q'] {D : B.LineData Q' Unit} {σ : k →+* ℂ} {w : ℂ}
    (h₀ : ∀ x, (P₀.U x : Set ℂ) = D.line σ x)
    (h₁ : ∀ x, (P₁.U x : Set ℂ) = D.line σ x)
    (aux : D.aux () = 1)
    (y₀ : B.Fibre → P₀.Y) (y₁ : B.Fibre → P₁.Y)
    (hy₀ : ∀ x, P₀.co (y₀ x) = (x, D.basePoint σ w x))
    (hy₁ : ∀ x, P₁.co (y₁ x) = (x, D.basePoint σ w x))

omit [Finite Q'] in
include sameY h₀ h₁ aux hy₀ hy₁ in
/-- Transfer the original auxiliary generators across the two covers.
No compatibility between the arbitrary initial marks is required. -/
theorem generates_across (hot : Bool)
    (d : D.Paths σ w (fun _ : Fin (Fintype.card (Ix × Ix)) × Unit => ()))
    (gen : LineData.Generates (LineData.noteTransport P₀ (l₀.bell u₀ hot) y₀) d.γ) :
    LineData.Generates (LineData.noteTransport P₁ (l₁.bell u₁ hot) y₁) d.γ := by
  intro x
  have e := (hy₀ x).trans (hy₁ x).symm
  refine index_change (orient hot (across l₀ l₁ sameY _ _ e)) ?_ (gen x)
  rintro ⟨i, ⟨⟩⟩
  let j := (i, ())
  have can {P : MarkedLines B.Fibre} (t : P.Y)
      (ht : P.co t = (x, D.basePoint σ w x)) (hU : (P.U x : Set ℂ) = D.line σ x) :
      Liftable P t (d.γ x j) := by
    refine ⟨d.cont x j, (d.source x j).trans (congrArg Prod.snd ht).symm, fun s => ?_⟩
    rw [show P.base t = x from congrArg Prod.fst ht]
    have mem := d.mem x j s
    rw [← hU] at mem
    exact P.mem_U.mp mem
  have fin : d.γ x j 1 = 1 := by
    rw [d.finish]
    rw [aux, map_one, map_one]
  exact across_lift l₀ l₁ sameY u₀ u₁ hot _ _ e (d.γ x j)
    (can _ (hy₀ x) (h₀ x)) (can _ (hy₁ x) (h₁ x)) fin

include sameY h₀ h₁ aux hy₀ hy₁ in
/-- The pre-descent paths can be chosen once. Their interpolated
polygons generate on the later placement over the same central line. -/
theorem generates_across_interpolated (hot : Bool)
    (d : D.Paths σ w (fun _ : Fin (Fintype.card (Ix × Ix)) × Unit => ()))
    {m : ℕ} {ε : ℝ} {O : OriginChart G} {s : V.family.Normalized O}
    {ι : Type} {z : ι → O.R}
    (b : PathBoxes d.routes.path d.routes.patches ε (m + 2))
    (r : (d.routes.diagram b).OnCover s z σ)
    (gen : LineData.Generates (LineData.noteTransport P₀ (l₀.bell u₀ hot) y₀) d.γ) :
    LineData.Generates (LineData.noteTransport P₁ (l₁.bell u₁ hot) y₁)
      (d.interpolated b r).γ := by
  have hg := generates_across l₀ l₁ sameY u₀ u₁ h₀ h₁ aux y₀ y₁ hy₀ hy₁ hot d gen
  intro x
  have eq : (fun j => LineData.noteTransport P₁ (l₁.bell u₁ hot) y₁ x j
      ((d.interpolated b r).γ x j)) =
      (fun j => LineData.noteTransport P₁ (l₁.bell u₁ hot) y₁ x j (d.γ x j)) := by
    funext j
    exact congrArg ((l₁.bell u₁ hot).note j.2)
      (d.liftEnd_interpolated b r P₁ y₁ h₁ hy₁ x j)
  rw [eq]
  exact hg x

end Fibre

end SectionConjecture.LogBound.LegendreBlock.Lines
end
