import SectionConjecture.LogBound.SeedEstimates.Window
import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import SectionConjecture.LogBound.JointPlan.Centres.RawSource
import OAI.AlgebraicGeometry.ZilberPink.Availability.HodgeCocharacter
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Read the two moving tapes of the ordinary display

Part 4 of #2721, trmark 7–18, 49–58, 95–161 and Addendum, Proposition `prop:moving`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std Shows Fits)
open SectionConjecture.LogBound.JointPlan.Centres
open Filter Topology

variable {R P ι : Type} [CommRing R] [Tangent.Current]
variable [Finite ι] {D : Bare R P ι}
    {d : Plan D.φ D.root.n D.root.shot D.root.flag}

namespace Bare.Window

open SectionConjecture.LogBound.JointPlan.Centres.WireSide
open SectionConjecture.LogBound.JointPlan.Centres.Restriction
open FlagInterpolation (push_mul)
open MatrixApprox (basisMap)
open scoped LaurentSeries

variable (w : D.Window d)

/-- The fixed change to the table is a bijection, also when the moving list is empty. -/
theorem change_bijective : Function.Bijective w.change.mulVecLin :=
  mbij_mul (mbij_gl w.b) (mbij_basisMap w.order)

private theorem unit_zero {p : P} (hp : p ∈ w.W) : IsUnit (w.Ψ p 0) :=
  (w.bounds p hp 0 (by simpa using w.hr)).2.1

private theorem active_unit {p : P} (hp : p ∈ w.W) :
    IsUnit ((w.change * w.Ψ p 0).submatrix id w.order.symm) := by
  rw [← MatrixApprox.mul_basisMap]
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact msurj_mul (msurj_mul w.change_bijective.surjective
    (Matrix.mulVec_surjective_iff_isUnit.mpr (w.unit_zero hp)))
    (mbij_basisMap w.order.symm).surjective

/-- Choose the moving basis of the saturated analytic frame and the dormant basis
of the Hodge grading. Keep the scalar bases, markers and allowance unchanged. -/
theorem makeSource : w.MakeSource := by
  intro I X O h t r p hp A G moving allowance
  obtain ⟨g, k, hg, _⟩ := exists_hue_mu (D.root.shot p).M
  let Q : BlockBases (systems D.root.n h t r I X O) :=
    ⟨⟨w.deg ∘ w.order.symm, (w.change * w.Ψ p 0).submatrix id w.order.symm,
        w.active_unit hp⟩, A,
      ⟨k, w.b.val * g.val, w.b.isUnit.mul g.isUnit⟩, G⟩
  exact ⟨Q, rfl, rfl, hp, Q, g, Q.presents_matrices moving allowance, rfl, rfl, hg, rfl⟩

omit [Tangent.Current] in
private theorem numbered_std {I J : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) (k : J → ℤ) :
    push (basisMap ℂ e.symm) (std (k ∘ e.symm)) = std k := by
  funext j
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Matrix.mulVecLin_apply, basisMap_mulVec_equiv, FlagInterpolation.mem_std]
    intro a ha
    apply (FlagInterpolation.mem_std.mp hv) (e a)
    simpa using ha
  · intro hx
    refine ⟨x ∘ e.symm, ?_, ?_⟩
    · exact FlagInterpolation.mem_std.mpr fun a ha => FlagInterpolation.mem_std.mp hx _ ha
    · rw [Matrix.mulVecLin_apply, basisMap_mulVec_equiv]
      ext a
      simp

private theorem active_tape {p : P} {U : BlockFrame D.root.n.α}
    (hd : U.degree = w.deg ∘ w.order.symm)
    (hm : U.mat = (w.change * w.Ψ p 0).submatrix id w.order.symm) :
    push w.change (push (w.Ψ p 0) (std w.deg)) = U.tape := by
  rw [BlockFrame.tape, hm, hd, ← MatrixApprox.mul_basisMap, push_mul, numbered_std,
    push_mul]

private theorem sections {p : P} (hp : p ∈ w.W) {F : Tape ℂ D.root.n}
    (h : push w.change (push (w.Ψ p 0) (std w.deg)) = F) (j : ℤ) (x : Fin w.m → ℂ) :
    x ∈ pull w.change F j ↔
      ∃ u : ℂ → Fin w.m → ℂ, AnalyticAt ℂ u 0 ∧
        (∀ᶠ z in 𝓝[≠] (0 : ℂ), u z ∈ w.F p z j) ∧ u 0 = x := by
  have h0 := ((Matrix.isUnit_iff_isUnit_det _).mp (w.unit_zero hp)).ne_zero
  rw [← h, pull, push, Submodule.comap_map_eq_of_injective w.change_bijective.injective]
  exact NodeFrame.saturation_iff w.hr (fun s hs => (w.bounds p hp s hs).1)
    h0 (w.shows p hp) j x

/-- Both tapes on any nomination of these matrices agree with the ordinary
comparisons. The section test uses precisely the same active tape. -/
theorem ordinary (hs : w.Specializes) {I X O : FI} {h t r : ℕ} {p : P}
    {M : WireSide.Matrices D.root.n I X O h t r} (hm : w.Source p M)
    (q : WireSide.RawBlocks M) : w.Ordinary p q.activeMoving q.dormantMoving := by
  obtain ⟨hp, Q, g, hQ, hd, ha, hg, hG⟩ := hm
  rw [q.eq (BlockBases.raw hQ)]
  change w.Ordinary p Q.moving.tape Q.dormantMoving.tape
  have hA := w.active_tape hd ha
  obtain ⟨anti, spec⟩ := hs p hp
  refine ⟨hp, anti, ?_, ?_, hA, w.sections hp hA⟩
  · rw [← hA, Window.change, push_mul, push_mul w.b.val _ (D.atZero p), spec]
  · rw [BlockFrame.tape, hG, push_mul, hg.read]
    rfl

section Comparison

variable
  (hcolumns : ∀ {p : P} {G : ℂ → Tape ℂ D.root.n}, Puncture p d G →
    ∀ j : ℤ, CommonColumns (D.root.shot p).P (D.root.flag ℂ (D.φ p)) G j)
  (hstep : ∀ (L : GL D.root.n ℂ) (Y : ModuleFlag ℂ⸨X⸩ D.root.n)
    (G : ℂ → Tape ℂ D.root.n) (j : ℤ), CommonColumns L Y G j →
    ∀ (e : Fin w.m ≃ D.root.n.α) (k : Fin w.m → ℤ) (Ψ : ℂ → Matrix (Fin w.m) (Fin w.m) ℂ),
    (∀ a b, AnalyticAt ℂ (fun z => Ψ z a b) 0) → IsUnit (Ψ 0) →
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), G z j = push (basisMap ℂ e) (push (Ψ z) (std k)) j) →
    push L.val Y.sp j = push (basisMap ℂ e) (push (Ψ 0) (std k)) j)

include hcolumns hstep

/-- Identify the root specialization with the analytic frame at zero.
The chart agreement is needed only on a punctured neighbourhood. -/
theorem specializes : w.Specializes := by
  intro p hp
  obtain ⟨G, hG, hpunct⟩ := w.branch p hp
  have eq : push (D.root.shot p).P.val (D.atZero p) =
      push (basisMap ℂ w.order) (push (w.Ψ p 0) (std w.deg)) := by
    funext j
    refine hstep _ _ _ _ (hcolumns hG j) w.order w.deg (w.Ψ p)
      (w.bounds.analyticAt hp (by simpa using w.hr)) (w.unit_zero hp) ?_
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) w.r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 w.hr)
    filter_upwards [hpunct, hball, self_mem_nhdsWithin] with z hz hb hn
    rw [hz, (w.shows p hp z hn (by simpa using hb)).eq]
  refine ⟨?_, eq⟩
  rw [← FlagInterpolation.push_left (D.root.shot p).P.isUnit (D.atZero p), eq]
  exact fun _ _ hij => Submodule.map_mono (Submodule.map_mono (Submodule.map_mono
    (FlagInterpolation.anti_std hij)))

/-- The ordinary centre comparison on the same exhibited diagram as the input charts. -/
theorem sourceGoal : w.SourceGoal := by
  intro _
  have hs := w.specializes hcolumns hstep
  exact ⟨w.makeSource, hs, fun _ _ hm q => w.ordinary hs hm q⟩

end Comparison
end Bare.Window
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
