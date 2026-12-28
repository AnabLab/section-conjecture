import SectionConjecture.LogBound.TorusExpansion.TranslatedLog
import SectionConjecture.LogBound.TorusExpansion.DigitArc
import SectionConjecture.LogBound.MarkedCentres.Conjugate

/-!
# The formal logarithm on every interpolated arc

Trperiod 946–969. Keep the expansion of the original assembled series
when choosing the tower. Transport the inverse chart logarithm through
the scale and the coefficient embedding. It works for every subsequent
interpolation rule, multiple and level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

section

variable (hv : V.Fits B) (hw : Nested W B) (z : ρ → l.T.R)
  (b : Parameters l.T.origin u) (a : ℕ)

variable [Fintype σ] [Finite ρ] [Finite τ] {b} {a}
  {f : l.T.R →ₐ[k] b.Series} (hf : b.IsInverse f)
  {r : ℕ} {e : b.J ⊕ Fin P.a ≃ Fin r}
  (A : Law l.sectionAtZero ℂ_[p]) (R : Primitive l.sectionAtZero e)
  (U₀ : V.Presentation u)

include A U₀ in
/-- Preserve the series identity when assembling the tower. -/
theorem of_series_eq (hu : Algebra.adjoin k (Set.range u) = ⊤) (hs : ∀ i, u i ∈ W.ball.s)
    (ha : 0 < a) {L M : ℝ} (hL : 0 ≤ L) {g : σ ⊕ τ → MvPowerSeries b.J D.F}
    {h : ρ ⊕ Fin P.a → MvPowerSeries b.J D.F}
    (hg : ∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
      ∀ w, Ground.Bounded D.φ w (g i) L)
    (hh : ∀ i, MvPowerSeries.map D.F.val.toRingHom (h i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries R z i) ∧ Ground.Bounded D.φ 1 (h i) M) :
    ∃ Q : OnTower D hv hw z b (a ^ 2), Q.expansion.series = assemble g h := by
  obtain ⟨H, hH, hval⟩ := tower_values D hv hw hf A R U₀ hu hs ha
    (fun i => ⟨(hg i).1, (hg i).2 0⟩) (fun i => (hh i).1)
  obtain ⟨m, C, hm, hC, E, hE⟩ := Ground.exists_expansion
    (assembled_bounds (fun i => (hg i).2) (fun i => (hh i).2))
  refine ⟨⟨m, C, _, hm, hC, add_nonneg (by positivity) (hL.trans (le_max_left ..)),
    E, H, hH, fun s h d n i => ?_⟩, hE⟩
  rw [hE]
  exact hval s h d n i

end

open OAI.NumberTheory.Transcendence.Groups
attribute [local instance] FixedField.number

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  {A : OnTower Q.ground hv hw z b (a ^ 2)} {s : l.Multiple} {d : LocalData W z I s}
  {f : l.T.R →ₐ[k] b.Series} {r : ℕ} {e : b.J ⊕ Fin P.a ≃ Fin r}

open MvPowerSeries

/-- The formal logarithm in the translated chart, with its value at the
torsion point removed. The input is on the unscaled inverse of the base.
It does not involve a level, an interpolation rule or a marked lift. -/
theorem Interpolation.arc_inputs (Y : Interpolation A c d) (U₀ : V.Presentation u)
    (hf : b.IsInverse f) (W₀ : Primitive l.sectionAtZero e)
    {g : σ ⊕ τ → MvPowerSeries b.J Q.ground.F}
    {z₀ : ρ ⊕ Fin P.a → MvPowerSeries b.J Q.ground.F}
    (he : A.expansion.series = assemble g z₀)
    (hg : ∀ i, MvPowerSeries.map Q.ground.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i)
    (hz : ∀ i, MvPowerSeries.map Q.ground.F.val.toRingHom (z₀ i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries W₀ z i))
    {h : ℕ} (tor : Fin h ↪ τ) (lie : Fin h ↪ ρ ⊕ Fin P.a)
    (hV : IsUnit (f V.den)) (log : Fin h → MvPowerSeries (Fin h) k)
    (hlog : ∀ j, subst (fun i => V.atPoint f hV (tor i) - C (V.atOrigin (tor i))) (log j) =
      RegularForms.entries W₀ z (lie j)) (ψ : k →+* ℂ) (n : ℕ) :
    let α := ψ.comp Q.ground.F.val.toRingHom
    (∀ j, arcPoint α (Y.arc n) (.inl (.inr (lie j))) = 1) ∧
      ∀ j, subst (fun i => displacement α (Y.arc n) (.inr (tor i))) (MvPowerSeries.map ψ (log j)) =
        displacement α (Y.arc n) (.inl (.inr (lie j))) := by
  have hz₀ (i) : constantCoeff (z₀ i) = 0 := by
    apply Q.ground.F.val.toRingHom.injective
    rw [← constantCoeff_map, hz, scale_constant, RegularForms.entries_zero, map_zero]
  refine assembled_arc (ψ.comp Q.ground.F.val.toRingHom) Q.rule c (Y.targets n) tor
    A.expansion he hz₀ lie (fun j => MvPowerSeries.map ψ (log j)) ?_
  intro j
  let ct : b.Series →ₐ[k] k :=
    { MvPowerSeries.constantCoeff with commutes' := fun x => constantCoeff_C x }
  have hct : ct.comp f = l.T.origin := AlgHom.ext hf.origin
  have hc (i : τ) : constantCoeff (V.atPoint f hV i) = V.atOrigin i := by
    have heq := congrFun (U₀.transport f hV ct) i
    simp only [hct] at heq
    exact heq
  let t : k := a ^ 2
  let v (i) := V.atPoint f hV (tor i) - C (V.atOrigin (tor i))
  have hv₀ (i) : constantCoeff (v i) = 0 := by simp [v, hc]
  have hv₁ (i) : constantCoeff (scale b.J t (v i)) = 0 := (scale_constant _ _).trans (hv₀ i)
  have htor (i) : scale b.J t (V.atPoint f hV (tor i)) =
      MvPowerSeries.map Q.ground.F.val.toRingHom (g (.inr (tor i))) := by
    rw [hg]
    exact congrFun (U₀.transport f hV (scale b.J t)) (tor i)
  have hdelta (i) :
      MvPowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (g (.inr (tor i))) -
          C ((ψ.comp Q.ground.F.val.toRingHom) (constantCoeff (g (.inr (tor i))))) =
        MvPowerSeries.map ψ (scale b.J t (v i)) := by
    have hC : scale b.J t (C (V.atOrigin (tor i))) = C (V.atOrigin (tor i)) :=
      (scale b.J t).commutes _
    have h0 := congrArg constantCoeff (htor i)
    rw [scale_constant, hc, constantCoeff_map] at h0
    dsimp only [v]
    rw [map_sub, hC, htor, map_sub, map_C, MvPowerSeries.map_map, h0]
    rfl
  simp_rw [hdelta]
  rw [← map_subst (hasSubst_of_constantCoeff_zero hv₁), ← scale_subst hv₀,
    show subst v (log j) = _ from hlog j, ← MvPowerSeries.map_map, hz]

/-- The same logarithm works at every level of every interpolant on the tower. -/
theorem arc_log_on_tower (U₀ : V.Presentation u)
    (hf : b.IsInverse f) (W₀ : Primitive l.sectionAtZero e)
    {g : σ ⊕ τ → MvPowerSeries b.J Q.ground.F}
    {z₀ : ρ ⊕ Fin P.a → MvPowerSeries b.J Q.ground.F}
    (he : A.expansion.series = assemble g z₀)
    (hg : ∀ i, MvPowerSeries.map Q.ground.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i)
    (hz : ∀ i, MvPowerSeries.map Q.ground.F.val.toRingHom (z₀ i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries W₀ z i))
    {h : ℕ} (tor : Fin h ↪ τ) (lie : Fin h ↪ ρ ⊕ Fin P.a)
    {T₀ : l.φ.W.family.B k} {U₁ : ScalarChart (V := l.φ.W.family) T₀ τ}
    (M : U₁.Pullback l.sectionAtZero) (hM : V = M.values)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U₁.h))
      (fun i => (U₁.y (tor i)).val)).Etale) :
    ∃ log : Fin h → MvPowerSeries (Fin h) k, ∀ {s : l.Multiple} {d : LocalData W z I s}
      {c : ℕ} (Y : Interpolation A c d) (ψ : k →+* ℂ) (n : ℕ),
    let α := ψ.comp Q.ground.F.val.toRingHom
    (∀ j, arcPoint α (Y.arc n) (.inl (.inr (lie j))) = 1) ∧
      ∀ j, subst (fun i => displacement α (Y.arc n) (.inr (tor i))) (MvPowerSeries.map ψ (log j)) =
        displacement α (Y.arc n) (.inl (.inr (lie j))) := by
  subst V
  have hd : IsUnit (f M.d) := by
    rw [isUnit_iff_constantCoeff, hf.origin]
    exact isUnit_iff_ne_zero.mpr M.regular
  obtain ⟨log, hlog⟩ := M.section_log tor het hf hd W₀ z
  exact ⟨log ∘ lie, fun {_ _ _} Y ψ n => Y.arc_inputs U₀ hf W₀ he hg hz tor lie hd
    (log ∘ lie) (fun i => hlog (lie i)) ψ n⟩

end
end SectionConjecture.LogBound.TorusExpansion

namespace SectionConjecture.LogBound.MarkedCentres

noncomputable section

open IntermediateField OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable {P : Packet r E D B W t i q} (C : ∀ a : P.Label, Centre P a H)
  {K₀ : IntermediateField ℚ k} (hK : TorusCharts.Contains E K₀)
  (s₀ : qbar →+* ℂ)

include hK in
omit [IsAlgClosed k] in
/-- Once the full tape field is included, the arc and its starting point
are independent of the marked lift at a fixed ordinary embedding. -/
theorem same_arc {S : Type} (X : S → PowerSeries K₀) (a a' : P.Label) :
    let α := fun j => (s₀.comp (C j).ext.toQ).comp K₀.val.toRingHom
    TorusExpansion.arcPoint (α a) X = TorusExpansion.arcPoint (α a') X ∧
      TorusExpansion.displacement (α a) X = TorusExpansion.displacement (α a') X := by
  intro α
  have h : α a = α a' := RingHom.ext fun x => congrArg s₀ (common_image C a a' x hK)
  rw [h]
  exact ⟨rfl, rfl⟩

end
end SectionConjecture.LogBound.MarkedCentres
