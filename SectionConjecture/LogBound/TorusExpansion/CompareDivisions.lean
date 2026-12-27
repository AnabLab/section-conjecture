import SectionConjecture.LogBound.LocalSplitting.DivisionPairing
import SectionConjecture.LogBound.TorusExpansion.CompareTape

/-!
# The corrected tape pairs the full fibres

Trperiod 982–1013 and trmark 119–160. One tuple determines both
readings for every lift over the pair origin. The comparison gives
a bijection to the division fibre, with the actual two centres on
the marked base.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {P : Projector G p} {l : o.Charts P}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c : ℕ}
  (Y : Interpolation A c d)

attribute [local instance] PairPatch.ring PairPatch.alg

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
    (E : Type) [CommRing E] [Algebra (Localization.Away den) E]
    [Algebra.Etale (Localization.Away den) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) (B.right ∘ ν.coord)
local notation "vars" => ν.J ⊕ ν.J

variable [IsAlgClosed k] [Module.Free (Localization.Away den) E]
    [Module.Finite (Localization.Away den) E] [Nontrivial E]
    (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)

local notation "incl" => fromCover B.plus.toRingHom E

/-- Compare the divisions using any independent right chart. The
pairing still uses the same underlying two points of the target. -/
theorem compare_divisions_at (D : PairPatch.RightData B)
    (hc : A.Centered) (n : ℕ) (v : l.T.R →ₐ[k] k)
    (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar) (hg : ∀ x : Q.ground.F, g (Q.ground.φ x) = φ x.val)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ}
    {S : Bottom} (W : Coords S) (π₀ : S.A →+* E) (hπ : π₀ (W.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
    {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
    (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (ht : t ∉ Set.range err)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b.free) (E₁ : IntermediateField ℚ qbar)
    (z₀ : J → ℂ_[p]) :
    let χ := g.symm.toRingEquiv.toRingHom.comp φ
    let ω := (localPlace ξ).cHom
    Y.Corrects n R₀ h ε ω (fun i => χ (v (u (ν.index i)))) →
    (∀ x : l.T.R →+* qbar, x.comp (algebraMap k l.T.R) = χ →
      (∀ i, ‖ω (x (u i)) - ω (χ (l.T.origin (u i)))‖ ≤ η) →
      (∀ i, x (u (ν.index i)) = χ (v (u (ν.index i)))) → x = χ.comp v.toRingHom) →
    letI := coordinates (k := k) B.plus.toRingHom E D.args
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
    let f := Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E₀ eJ e t err ⌊h ^ 2⌋₊ slot Δ hE hd
    let b₁ := Axes.common E₁ e Δ hd
    let π := (incl).comp π₀
    let qa (x : Sol p₀.toRingHom E) :=
      origin B.plus.toRingHom B.atOrigin χ ((fibre B.plus.toRingHom B.atOrigin hp₀).symm x)
    ∃ z' : J → ℂ_[p], (∀ j, j ≠ t → j ∉ Set.range err → z' j = z₀ j) ∧
      Corrected ⟨p, Fact.out⟩ c ⌊h ^ 2⌋₊ R₀ h ε (ω.comp Q.ground.φ) (Y.arc n ∘ slot)
        t err eJ (algebraMap k ℂ_[p] Q.rule.t.val) (fun i => ω (χ (v (u (ν.index i))))) z' ∧
      ((∀ (x : Sol p₀.toRingHom E) (f₀ : Lift k (qa x) (some : vars → Option vars)),
        Locates f₀ (fun i => inc (B.left (u i))) η R₀ ∧
        Locates f₀ (incl ∘ Receiver.indicator p₀) (1 / 3) R₀ ∧
        ∃ (C : Control f₀.map (π ∘ W.u)) (C' : Control (marked W ((qa x).comp π)) W.u)
          (r : ℝ), 0 ≤ r ∧ chartDepth W.Var (C'.slope (localPlace ξ)) 0 ≤ r ∧
          chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀) →
      ∃ hdv : IsUnit (v den),
      ∃ pair : Sol p₀.toRingHom E ≃ Sol (Fractions.lift den v hdv).toRingHom E,
      ∀ x, ∃ (qb : ringC →+* qbar) (f₀ : Lift k (qa x) (some : vars → Option vars))
          (f₁ : Lift k qb (freeze : vars → Option ν.J)),
        qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
        qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
        qb.comp incl = χ.comp (pair x).toRingHom ∧
        (qa x).comp π = (χ.comp x.toRingHom).comp π₀ ∧
        qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ ∧
        (∀ y, spec ω z' (f₀.read f y) = up ω (f₁.read b₁ y)) ∧
        (∀ y, spec ω z' ((f.plug (f₀.increments W π)).run (W.baseSeries ((qa x).comp π) y)) =
          up ω ((b₁.plug (f₁.increments W π)).run (W.baseSeries (qb.comp π) y)))) := by
  intro χ ω hc₀ hsep slot f b₁ π qa
  let := coordinates (k := k) B.plus.toRingHom E D.args
  have := cover_etale B.plus.toRingHom E D.args D.etale
  refine (Y.compare_tape_at (R₀ := R₀) (h := h) (ε := ε) (η := η) (b := b) (E₀ := E₀)
    B E D hc n v g φ hg ξ W π (sigma B.plus.toRingHom W π₀ hπ)
    hE eJ e t err ht Δ hd E₁ z₀ hc₀ hsep).elim fun z' hz' =>
      ⟨z', hz'.1, hz'.2.1, fun price => ?_⟩
  let Good (x : Sol p₀.toRingHom E) (qb : ringC →+* qbar) :=
    ∃ (f₀ : Lift k (qa x) (some : vars → Option vars))
      (f₁ : Lift k qb (freeze : vars → Option ν.J)),
      qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
      qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
      (∀ y, spec ω z' (f₀.read f y) = up ω (f₁.read b₁ y)) ∧
      (∀ y, spec ω z' ((f.plug (f₀.increments W π)).run (W.baseSeries ((qa x).comp π) y)) =
        up ω ((b₁.plug (f₁.increments W π)).run (W.baseSeries (qb.comp π) y)))
  refine (B.division_pairing E p₀ hp₀ v χ ω Good ?_).elim fun hdv hdiv =>
    hdiv.elim fun pair hp => ⟨hdv, pair, fun x => ?_⟩
  · intro x
    let a := (fibre B.plus.toRingHom B.atOrigin hp₀ (E := E)).symm x
    obtain ⟨f₀⟩ := Receiver.exists_lift (k := k) (qa x) (some : vars → Option vars)
    obtain ⟨h₀, h₁, C, C', r, hr, hr', hd₀⟩ := price x f₀
    refine (hz'.2.2 a f₀ C C' r hr hr' hd₀ h₀).elim fun qb hh =>
      hh.elim fun f₁ hh => ⟨qb, hh.1, hh.2.1, ?_, f₀, f₁, hh⟩
    exact Corrected.near f₀ f₁ (localPlace ξ) Q.rule (RationalRows.weight Complexity.lie) c
      A.expansion.chart (Y.targets n) hE eJ e t err ⌊h ^ 2⌋₊ slot Δ hd _
      (fun i => χ (v (u (ν.index i)))) E₁ A.growth_nonneg rfl h₁ hz'.2.1 hh.2.2.1
  · obtain ⟨qb, heq, f₀, f₁, hl, hr, hh⟩ := hp x
    exact ⟨qb, f₀, f₁, hl, hr, heq, origin_comp B.plus.toRingHom B.atOrigin χ π₀ hp₀ x,
      congrArg (fun q : E →+* qbar => q.comp π₀) heq, hh⟩

/-- The comparison and the pairing use the same Taylor lifts
and require two controls on each arc lift at the chosen depth. -/
theorem compare_divisions
    (hB : ∃ h : l.T.R, IsUnit (B.right h) ∧
      (MvPolynomial.aeval (R := k)
        (algebraMap l.T.R (Localization.Away h) ∘ ν.coord)).toRingHom.Etale)
    (hc : A.Centered) (n : ℕ) (v : l.T.R →ₐ[k] k)
    (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar) (hg : ∀ x : Q.ground.F, g (Q.ground.φ x) = φ x.val)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ}
    {S : Bottom} (W : Coords S) (π₀ : S.A →+* E) (hπ : π₀ (W.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
    {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
    (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (ht : t ∉ Set.range err)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b.free) (E₁ : IntermediateField ℚ qbar)
    (z₀ : J → ℂ_[p]) :
    let χ := g.symm.toRingEquiv.toRingHom.comp φ
    let ω := (localPlace ξ).cHom
    Y.Corrects n R₀ h ε ω (fun i => χ (v (u (ν.index i)))) →
    (∀ x : l.T.R →+* qbar, x.comp (algebraMap k l.T.R) = χ →
      (∀ i, ‖ω (x (u i)) - ω (χ (l.T.origin (u i)))‖ ≤ η) →
      (∀ i, x (u (ν.index i)) = χ (v (u (ν.index i)))) → x = χ.comp v.toRingHom) →
    letI := coordinates (k := k) B.plus.toRingHom E args
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
    let f := Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E₀ eJ e t err ⌊h ^ 2⌋₊ slot Δ hE hd
    let b₁ := Axes.common E₁ e Δ hd
    let π := (incl).comp π₀
    let qa (x : Sol p₀.toRingHom E) :=
      origin B.plus.toRingHom B.atOrigin χ ((fibre B.plus.toRingHom B.atOrigin hp₀).symm x)
    ∃ z' : J → ℂ_[p], (∀ j, j ≠ t → j ∉ Set.range err → z' j = z₀ j) ∧
      Corrected ⟨p, Fact.out⟩ c ⌊h ^ 2⌋₊ R₀ h ε (ω.comp Q.ground.φ) (Y.arc n ∘ slot)
        t err eJ (algebraMap k ℂ_[p] Q.rule.t.val) (fun i => ω (χ (v (u (ν.index i))))) z' ∧
      ((∀ (x : Sol p₀.toRingHom E) (f₀ : Lift k (qa x) (some : vars → Option vars)),
        Locates f₀ (fun i => inc (B.left (u i))) η R₀ ∧
        Locates f₀ (incl ∘ Receiver.indicator p₀) (1 / 3) R₀ ∧
        ∃ (C : Control f₀.map (π ∘ W.u)) (C' : Control (marked W ((qa x).comp π)) W.u)
          (r : ℝ), 0 ≤ r ∧ chartDepth W.Var (C'.slope (localPlace ξ)) 0 ≤ r ∧
          chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀) →
      ∃ hdv : IsUnit (v den),
      ∃ pair : Sol p₀.toRingHom E ≃ Sol (Fractions.lift den v hdv).toRingHom E,
      ∀ x, ∃ (qb : ringC →+* qbar) (f₀ : Lift k (qa x) (some : vars → Option vars))
          (f₁ : Lift k qb (freeze : vars → Option ν.J)),
        qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
        qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
        qb.comp incl = χ.comp (pair x).toRingHom ∧
        (qa x).comp π = (χ.comp x.toRingHom).comp π₀ ∧
        qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ ∧
        (∀ y, spec ω z' (f₀.read f y) = up ω (f₁.read b₁ y)) ∧
        (∀ y, spec ω z' ((f.plug (f₀.increments W π)).run (W.baseSeries ((qa x).comp π) y)) =
          up ω ((b₁.plug (f₁.increments W π)).run (W.baseSeries (qb.comp π) y)))) :=
  Y.compare_divisions_at (R₀ := R₀) (h := h) (ε := ε) (η := η) (b := b) (E₀ := E₀)
    B E p₀ hp₀ (B.standardRight ν.coord_zero hB) hc n v g φ hg ξ W π₀ hπ hE eJ e t err ht Δ hd E₁ z₀

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
