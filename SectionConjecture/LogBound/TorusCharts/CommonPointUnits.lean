import SectionConjecture.LogBound.SmallDivision.DividedUnits
import SectionConjecture.LogBound.TorusCharts.Marked
import SectionConjecture.LogBound.SpecializedProjection.Uniform

/-! The nonzero ordinary slots at the common marked point. -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry RationalJets MarkedJets

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {σ ρ τ : Type} [Finite ρ] {u : σ → l.T.R} {V : Values l.T τ}
  {B : Disk l.T ℂ_[p]}

/-- All ordinary coordinates at every marked representative, uniformly
in the depth of division and in the working opens. -/
def NonzeroEntries (T : Tower l.sectionAtZero u) (z : ρ → l.T.R)
    (hv : V.Fits B) (s : l.Multiple) : Prop :=
  ∀ (D : s.Ring c)
      {C₁ : ℕ} (r : Stages f C₁), ∀ᶠ i in atTop,
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t : ℕ}
        (S : r.Selected E D B W t i) {j : S.C.sample.R.reps}
        {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ} {H : D.ListOnOpen z α K e}
        {v : MarkedJets.Point H S j} (g : MarkedJets.Roots v)
        (N : ℕ) (a : Slots σ ρ f.π.a ⊕ τ), entries hv g N a ≠ 0

/-- Impose just one extra neighborhood at the choice of the multiple. The working
opens, representatives and division levels can all be chosen afterwards. -/
theorem eventually_entries_ne_zero (T : Tower l.sectionAtZero u) (z : ρ → l.T.R)
    (hv : V.Fits B) (hu : ∀ i, u i ∈ B.s) (hnorm : ∀ i, l.T.origin (u i) = 1)
    {κ : ℝ} (hκ : 0 < κ) (hden : ∀ y : B.Point, κ ≤ ‖MvPolynomial.aeval (y.val ∘ u) T.law.den‖) :
    ∃ J ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ J → NonzeroEntries T z hv s := by
  obtain ⟨t, ht, hslots⟩ := B.entries_nonzero_near B.of_complete x.odd
    (Approximation.p_lt_one p) l.sectionAtZero T hu hnorm hκ hden
  let proj : l.Space → (l.T.R → ℂ_[p]) × (ρ → ℂ_[p]) × (Fin f.π.a → ℂ_[p]) :=
    fun w => (completion k p ∘ w.1, completion k p ∘ w.2.1 ∘ z, completion k p ∘ w.2.2)
  have cp : Continuous (completion k p) := UniformSpace.Completion.continuous_coe _
  have cont : Continuous proj := by
    exact (continuous_pi fun a => cp.comp ((continuous_apply a).comp continuous_fst)).prodMk
      ((continuous_pi fun i => cp.comp ((continuous_apply (z i)).comp
        (continuous_fst.comp continuous_snd))).prodMk
      (continuous_pi fun i => cp.comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_snd))))
  have h₀ : proj l.zero ∈ B.slotWindow ρ f.π.a t := by
    have he : proj l.zero =
        ((l.T.atZero ℂ_[p] : l.T.R → ℂ_[p]), (0 : ρ → ℂ_[p]), (0 : Fin f.π.a → ℂ_[p])) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext a
        exact (completion k p).commutes (l.T.origin a)
      · funext i
        exact map_zero (completion k p)
      · funext i
        exact map_zero (completion k p)
    rw [he]
    exact B.zero_mem_slotWindow ρ f.π.a ht
  have hop := B.isOpen_slotWindow ρ f.π.a t
  refine ⟨proj ⁻¹' B.slotWindow ρ f.π.a t, (hop.preimage cont).mem_nhds h₀, ?_⟩
  intro s hs D C₁ r
  let read : (D.S → ℂ_[p]) → (l.T.R → ℂ_[p]) × (ρ → ℂ_[p]) × (Fin f.π.a → ℂ_[p]) :=
    fun g => (g ∘ D.projected, g ∘ D.z ∘ z, g ∘ D.v)
  have hc : Continuous read := by
    exact (continuous_pi fun a => continuous_apply (D.projected a)).prodMk
      ((continuous_pi fun i => continuous_apply (D.z (z i))).prodMk
        (continuous_pi fun i => continuous_apply (D.v i)))
  have hW : read ⁻¹' B.slotWindow ρ f.π.a t ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]) :=
    (hop.preimage hc).mem_nhds (show read (D.localPoint : D.S → ℂ_[p]) ∈
      B.slotWindow ρ f.π.a t from hs)
  have hgap : Tendsto (fun i => Real.exp (-r.accuracy i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp r.accuracy_grows)
  filter_upwards [D.inside hW hgap] with i hi
  intro E W t' S j α K e H v g N a
  rcases a with a | a
  · have he := hslots (D.evaluate (S.lifted.eval j) z) (S.lifted.base S.admissible j)
      rfl (hi _ (S.lifted.close j)) N a
    change MarkedJets.entries g N a ≠ 0
    intro hz
    exact he ((congrFun (MarkedJets.realizes g N) a).symm.trans
      ((congrArg (Algebra.ofId k ℂ_[p]) hz).trans (map_zero _)))
  · exact (V.unit (g.q N) (marked_unit hv g N) a).ne_zero

/-- The finite labels and radius can be reserved before the disk is chosen.
These quantifiers fit the local step of torus selection. -/
theorem nonzero_entries_disks [Finite σ] (T : Tower l.sectionAtZero u) (z : ρ → l.T.R)
    (V : Values l.T τ) (hnorm : ∀ i, l.T.origin (u i) = 1) :
    ∃ (X : Finset l.T.R) (η : ℝ), 0 < η ∧
      ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η → ∀ hv : V.Fits B,
      ∃ J ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ J → NonzeroEntries T z hv s := by
  classical
  let d := MvPolynomial.aeval u T.law.den
  have h : l.T.origin d ≠ 0 := by
    unfold d
    rw [MvPolynomial.comp_aeval_apply]
    exact T.computes.zero
  have hd : 0 < ‖l.T.atZero ℂ_[p] d‖ := by
    rw [OriginChart.atZero, AlgHom.comp_apply, norm_pos_iff, ne_eq,
      map_eq_zero_iff (Algebra.ofId k ℂ_[p]) (Algebra.ofId k ℂ_[p]).injective]
    exact h
  let X := (Set.finite_range u).toFinset
  refine ⟨insert d X, _, hd, ?_⟩
  intro B hX hr hv
  have hu (i) : u i ∈ B.s := hX (Finset.mem_insert_of_mem (by simp [X]))
  apply eventually_entries_ne_zero T z hv hu hnorm hd
  intro y
  have he : y.val d = MvPolynomial.aeval (y.val ∘ u) T.law.den := by
    unfold d
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [← he]
  have hm : ‖l.T.atZero ℂ_[p] d - y.val d‖ < ‖l.T.atZero ℂ_[p] d‖ := by
    rw [norm_sub_rev]
    exact (y.property d (hX (Finset.mem_insert_self _ _))).trans_lt hr
  have hh := IsUltrametricDist.norm_add_le_max (y.val d) (l.T.atZero ℂ_[p] d - y.val d)
  rw [add_sub_cancel] at hh
  exact (le_max_iff.mp hh).resolve_right hm.not_ge

end

end SectionConjecture.LogBound.TorusCharts
