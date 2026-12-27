import SectionConjecture.LogBound.TraceCharts.PeriodParameter
import SectionConjecture.LogBound.TraceCharts.PeriodRestriction
import SectionConjecture.LogBound.TraceCharts.ReadPoint

/-!
# A local period representative of the paired Taylor point

Trmean 243–250. Start with an algebraic reading over the selected
endpoint. Lift the projection into period space and recover its
restriction on the whole principal chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical Trace TraceRows AV PeriodBoxes

variable {F k : Type} [Field F] [Field k] {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {O : OriginChart G} {s : V.family.Normalized O} {τ : Type} {z : τ → O.R}
  {σ : k →+* ℂ} (C : D.OnCover s z σ)
  [Algebra F ℂ] {g : ℕ} (q : Origin A g)
  [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

open Filter Topology
open MovingGates LocalSplitting Receiver VolumeComparison Puiseux

variable {Λ : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ S)
  {v₀ : Space g} (hv₀ : v₀ ∈ S) (hS : IsOpen S)
  (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl a q.lie v))
  (hin : (schemePt (pointAt hincl a q.lie v₀)).support ∈ O.emb.opensRange)

include hS hE hin in
/-- Lift a moving point of the translated cover into the period
domain through the prescribed representative. -/
theorem exists_period_coordinates {Y : Type} [TopologicalSpace Y] {y₀ : Y} {U₀ : Set Y}
    (hU : U₀ ∈ 𝓝 y₀) (χ : Y → N₁ →+* ℂ)
    (hχ : ∀ x, ContinuousOn (fun y => χ y x) U₀)
    (hg : ∀ y ∈ U₀, ∀ t : k, χ y (algebraMap R₁ N₁ (algebraMap k R₁ t)) =
      χ y₀ (algebraMap R₁ N₁ (algebraMap k R₁ t)))
    (h₀ : ∀ r, χ y₀ (algebraMap R₁ N₁ r) = ev.ρ hv₀ v₀ r) :
    ∃ (v : Y → Space g) (W : Set Y), W ∈ 𝓝 y₀ ∧ W ⊆ U₀ ∧ v y₀ = v₀ ∧ ContinuousOn v W ∧
      ∀ y ∈ W, v y ∈ S ∧ ∀ r, χ y (algebraMap R₁ N₁ r) = ev.ρ hv₀ (v y) r := by
  have ht (t : O.R) : χ y₀ (algebraMap R₁ N₁ (algebraMap O.R R₁ t)) =
      chartValue O (pointAt hincl a q.lie v₀) t := by
    rw [h₀, ev.ρ_algebraMap, ev.site_of_mem hv₀, hE v₀ hv₀]
  have he := periodProjection_pt a C q hincl (χ y₀) v₀ ht hin
  obtain ⟨v, W, hw, hw', hv₀', hv, hp⟩ :=
    exists_cover_period_parameter q a C hU χ hχ (fun y hy t => by
      rw [← IsScalarTower.algebraMap_apply k O.R R₁]
      exact hg y hy t) he
  have hmem : v ⁻¹' S ∈ 𝓝 y₀ := (hv.continuousAt hw) (hS.mem_nhds (hv₀'.symm ▸ hv₀))
  refine ⟨v, W ∩ v ⁻¹' S, inter_mem hw hmem, fun y h => hw' h.1, hv₀',
    hv.mono Set.inter_subset_left, fun y h => ⟨h.2, ?_⟩⟩
  refine restriction_of_periodProjection_pt a C q hincl ev hv₀ h.2 (hE (v y) h.2) _
    (fun t => ?_) (hp y h.1)
  rw [hg y (hw' h.1), IsScalarTower.algebraMap_apply k O.R R₁, ht]
  exact RingHom.congr_fun (chartValue_comp O _) t

variable {R X Z J₁ : Type} [CommRing R] [Algebra (MvPolynomial X k) R]
  [Algebra.Etale (MvPolynomial X k) R] [Fintype Z] [Fintype J₁]
  {p : R →+* qbar} {η : X → Option Z} (l : Receiver.Lift k p η)
  {d : Axes J₁} {E : IntermediateField ℚ qbar} (u : Axes.Inputs d E Z)
  (ι : qbar →+* ℂ) (π : C.P.Cover B.ring →+* R)

include hS hE hin in
/-- Period coordinates for the ordinary lift with all free variables
initially zero. The ground square is a ring identity before evaluation. -/
theorem exists_read_period (hf : ∀ i, (u.val i).support.Finite)
    {z₀ : J₁ → ℂ} (hz : ∀ j ∈ d.free, z₀ j = 0)
    (hπ : ∀ t : k, π (algebraMap R₁ N₁ (algebraMap k R₁ t)) =
      algebraMap (MvPolynomial X k) R (MvPolynomial.C t))
    (h₀ : ∀ r, ι (p (π (algebraMap R₁ N₁ r))) = ev.ρ hv₀ v₀ r) :
    ∃ (v : (J₁ → ℂ) → Space g) (W : Set (J₁ → ℂ)), W ∈ 𝓝 z₀ ∧ v z₀ = v₀ ∧
      ContinuousOn v W ∧ (∀ x, ContinuousOn (fun z => readPoint l u ι z x) W) ∧
      ∀ z ∈ W, v z ∈ S ∧ (∀ x, Absolute ι z (l.read u x)) ∧
        ∀ r, readPoint l u ι z (π (algebraMap R₁ N₁ r)) = ev.ρ hv₀ (v z) r := by
  obtain ⟨D, ho, hd, hc, ha⟩ := readPoint_near l u ι hf hz
  let χ := fun z => (readPoint l u ι z).comp π
  have hg (z) (_ : z ∈ D) (t : k) :
      χ z (algebraMap R₁ N₁ (algebraMap k R₁ t)) =
        χ z₀ (algebraMap R₁ N₁ (algebraMap k R₁ t)) := by
    simp only [χ, RingHom.comp_apply, hπ, readPoint_ground]
  obtain ⟨v, W, hw, hsub, hv, hv', he⟩ := exists_period_coordinates a C q hincl ev hv₀ hS
    hE hin (ho.mem_nhds hd) χ (fun x => (hc (π x)).continuousOn) hg (fun r => by
      unfold χ
      rw [readPoint_zero l u ι hz]
      exact h₀ r)
  exact ⟨v, W, hw, hv, hv', fun x => (hc x).continuousOn.mono hsub,
    fun z h => ⟨(he z h).1, ha z (hsub h), (he z h).2⟩⟩

end SectionConjecture.LogBound.TraceCharts
