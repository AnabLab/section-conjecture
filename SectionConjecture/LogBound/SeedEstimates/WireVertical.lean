import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.SeedEstimates.Loss
import SectionConjecture.LogBound.MovingGates.Vertical.ShortGate

/-!
# Vertical slices on the full moving signal

Trcal 289–312. The short steps and both endpoint lifts are compared
with the evaluations of the given wire. Its action and shears are
specified on every page, so we use the same signal there as in the
loop comparisons, including the entries outside the sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open AnnularComparison Rect DiagramBounds HodgeBounds.FourierGates MarkedCharts
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Exterior Matrix Real Filter MovingGates MovingGates.Vertical
open scoped Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {S : Bottom} {P : MarkedChart S} {a : S.A →+* ℂ} {L : TensorBand}

/-- One comparison of the evaluated lifts, independent of the number
of modes. The action and shears are those on the actual page. -/
inductive VerticalRead (F : Patches P a) (c p : ℂ) (halo : CircleQuotient)
    {X : Type} [Fintype X] [DecidableEq X] (ρ : P.G →* Equiv.Perm (X × X))
    (ideal : ∀ d : ℕ, Equiv.Perm ((X × X) × Fin d)) :
    {m : ℕ} → (Fin (m + 1) → Equiv.Perm (X × X)) →
      (Circle → Fin (m + 1) → P.F.A →+* ℂ) → Prop where
  | mk {n : ℕ} {shear : Fin (n + 3) → Equiv.Perm (X × X)}
      {δ : Circle → Fin (n + 3) → P.F.A →+* ℂ}
      (v : Fin (n + 1) → P.F.A →+* ℂ) (γ : Fin (n + 3) → P.F.A →+* ℂ)
      (g : Fin (n + 2) → P.G)
      (action : ∀ h, ∃ q : Equiv.Perm X, ρ h = q.prodCongr (.refl X))
      (base : ∀ i, (v i).comp (Jet.origin S.C P.F) = a)
      (first : shear 0 = 1) (last : shear (Fin.last (n + 2)) = 1)
      (mid : fixedMiddle v γ) (fixed : ∀ θ, fixedMiddle v (δ θ))
      (center : fibreLit P a c 1 (γ 0))
      (rim : ∀ θ, fibreLit P a c (p / (halo.turn θ : ℂ)) (δ θ 0))
      (along : ∀ j, F.Along (γ j.castSucc) (γ j.succ) (g j))
      (perm : ∀ d, idealPermutation d shear (fun j => modeAction ρ d (g j)) = ideal d) :
      VerticalRead F c p halo ρ ideal (m := n + 2) shear δ

theorem VerticalRead.short {F : Patches P a} {c p : ℂ} {halo : CircleQuotient}
    {X : Type} [Fintype X] [DecidableEq X] {ρ : P.G →* Equiv.Perm (X × X)}
    {ideal : ∀ d : ℕ, Equiv.Perm ((X × X) × Fin d)}
    {m : ℕ} {shear : Fin (m + 1) → Equiv.Perm (X × X)}
    {δ : Circle → Fin (m + 1) → P.F.A →+* ℂ} (h : VerticalRead F c p halo ρ ideal shear δ)
    (σ : qbar →+* ℂ) (C d : ℕ) :
    ShortPage F m c p halo σ C X d (ideal d)
      (fun θ => (gate σ ρ d (C * d) shear (δ θ)).val) := by
  cases h with
  | mk v γ g action base first last mid fixed center rim along perm =>
    exact ⟨_, _, _, v, γ, _, g, action, base, first, last, mid, fixed, center, rim,
      le_rfl, along, perm d, rfl⟩

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

/-- The same main relabelling on both sectors. If the change to the
issued labels is b, use its inverse for τ. -/
def Wire.placedIdeal (L : TensorBand) (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X)
    (rev : Bool) : PeriodCalibration.Token L :=
  (PeriodCalibration.left L τ)⁻¹ * PeriodCalibration.pocket L A rev *
    PeriodCalibration.left L τ

/-- The transported reverse sector is still the inverse of the forward one. -/
theorem Wire.placedIdeal_flip (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X) :
    placedIdeal L A τ true = (placedIdeal L A τ false)⁻¹ := by
  simp only [placedIdeal, PeriodCalibration.pocket_flip, _root_.mul_inv_rev, inv_inv,
    mul_assoc]

/-- The entry bound precedes the angular choices. On each horizontal
fibre choose the integral matrix in a Betti chart and a single change
of main labels before varying pages, modes or vertical angle. -/
def Wire.Vertical (w : Wire L ℓ σ) (wet : w.Wet) (r : ℕ) : Prop :=
  ∃ (a : Circle → w.S.A →+* ℂ) (c p : Circle → ℂ) (halo : CircleQuotient),
    (∀ x, ‖p x‖ = exp (-ℓ.S false)) ∧ 4 * exp (-ℓ.S false) ≤ 1 ∧
    (∀ x, ∀ i ∈ w.S.C.holes, a x i = c x ∨ 4 * ‖p x‖ ≤ ‖a x i - c x‖) ∧
    (∀ x, ∀ i ∈ w.S.C.holes, 4 * ‖p x‖ ≤ ‖a x i - c x - 1‖) ∧
    ∀ x, ∃ (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X),
      A.det ≠ 0 ∧ (∀ i j, (A i j).natAbs ≤ r) ∧
      ∃ F : Patches w.M (a x), ∀ l i,
        VerticalRead F (c x) (p x) halo (w.ρ l i)
          (fun d => Transit.stamp L l i d (placedIdeal L A τ false)) (w.shear l i)
          (fun θ => evalMarkings σ (w.palette (pair x θ)) (wet _))

/-- The comparison needs a short path on every page of the actual
signal, with one sheet and length bound across that vertical circle.
This applies both to a moving wire and to a restricted cusp route. -/
theorem Wire.slices_of_pages : ∀ᶠ C : ℕ in atTop,
    ∀ {S : Bottom} {L : TensorBand} (M : MarkedChart S) (σ : qbar →+* ℂ)
      (R : Bool → ℝ) (w : L.Signal) (r : ℕ)
      (a : Circle → S.A →+* ℂ) (c p : Circle → ℂ) (halo : CircleQuotient),
    (∀ x, ‖p x‖ = exp (-R false)) → 4 * exp (-R false) ≤ 1 →
    (∀ x, ∀ i ∈ S.C.holes, a x i = c x ∨ 4 * ‖p x‖ ≤ ‖a x i - c x‖) →
    (∀ x, ∀ i ∈ S.C.holes, 4 * ‖p x‖ ≤ ‖a x i - c x - 1‖) →
    (∀ x, ∃ (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X),
      A.det ≠ 0 ∧ (∀ i j, (A i j).natAbs ≤ r) ∧
      ∃ (F : Patches M (a x)) (N : ℕ), ∀ l i d,
        ShortPage F N (c x) (p x) halo σ C (L.row l i) d
          (Transit.stamp L l i d (placedIdeal L A τ false))
          (fun θ => w (pair x θ) l i d)) →
    Transit.UniformSlices S.C.holes.card (100 * C) r R w := by
  filter_upwards [exists_marked_step_close, eventually_ge_atTop 1] with C estimate hC
  intro S L M σ R w r a c p halo hp hs hc hu h x
  obtain ⟨B, he, hh, dark, nz, free⟩ :=
    exists_disk S.C (a x) (c x) (p x) halo (R false) (hp x)
      (by rw [hp x]; exact hs) (hc x) (hu x)
  obtain ⟨A, τ, hdet, hsize, F, N, samples⟩ := h x
  obtain ⟨K, hK, bound⟩ := estimate F σ
  obtain ⟨H, accurate⟩ := page_accuracy_of_flip K hK (N + (N + 1))
  obtain ⟨W, ends⟩ := exists_ends M (a x) C hC
  have page (l : ℕ → ℕ) (i d : ℕ) :
      ∃ u : GL (L.box l i d) ℂ,
        Sky B (L.row l i) (L.row l i) (Bool × Fin d) (6 * (100 * C) * d + (6 * W + 3))
          u.val (fun θ => w (pair x θ) l i d) ∧
        ‖u.val - (pm ℂ (pageSector l (Fin d) (placedIdeal L A τ) i)).val‖ ≤
          exp (H - d) := by
    obtain ⟨ρ, m, shear, v, γ, δ, g, hρ, base, first, last, hγ, hδ, h0, rim, len, along,
      perm, hrim⟩ := samples l i d
    refine ⟨gate σ ρ d (C * d) shear γ, ?_, ?_⟩
    · rw [hrim]
      exact sky_gate σ ρ _ _ v shear first last
        (ends σ ρ _ v B (c x) hρ base nz free) γ δ hγ hδ h0 (by rw [he, hh]; exact rim)
    · have E j := bound ρ d (along j)
      obtain ⟨f, b⟩ := forward_backward_trail σ ρ d (C * d) shear γ
        (fun j => modeAction ρ d (g j)) hK (fun j => (E j).1) (fun j => (E j).2)
      exact accurate _ (placedIdeal_flip A τ) l i d perm
        (f.mono (by omega)) (b.mono (by omega))
  choose cp hc using page
  refine ⟨B, he ▸ hp x, dark, ⟨⟨cp, τ, placedIdeal L A τ, ?_, 6 * W + 3,
    fun l i d => (hc l i d).1, 1, one_pos, H, ?_⟩⟩⟩
  · intro rev
    unfold Transit.glass
    exact PeriodCalibration.ready L A r hdet hsize τ rev
  · intro l i d
    rw [div_one]
    exact (hc l i d).2

/-- One jet threshold before all wire choices. The centre error is
bounded on every page, with no completion of the moving signal. -/
theorem Wire.vertical_slices : ∀ᶠ C : ℕ in atTop,
    ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
      (w : Wire L ℓ σ) (_ : w.C = C) (wet : w.Wet)
      (r : ℕ) (_ : w.Vertical wet r),
    Transit.UniformSlices w.S.C.holes.card (100 * w.C) r ℓ.S w.actual := by
  filter_upwards [Wire.slices_of_pages] with C compare
  intro L ℓ σ w hj wet r hv
  subst C
  obtain ⟨a, c, p, halo, hp, hs, hc, hu, h⟩ := hv
  refine compare w.M σ ℓ.S w.actual r a c p halo hp hs hc hu ?_
  intro x
  obtain ⟨A, τ, hdet, hsize, F, samples⟩ := h x
  refine ⟨A, τ, hdet, hsize, F, w.r.n, fun l i d => ?_⟩
  simp_rw [w.reads wet]
  exact (samples l i).short σ w.C d

/-- Feed the vertical comparison at the cusp depth to the uniform loss
estimate for the very same signal as in the circuit comparison. -/
theorem Wire.vertical : ∀ᶠ C : ℕ in atTop,
    ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
      (w : Wire L ℓ σ) (_ : w.C = C) (wet : w.Wet)
      (r : ℕ) (_ : w.Vertical wet r)
      {d : ℕ} {k η J T D H δ : ℝ},
    0 < k → 0 ≤ η → 0 ≤ J + T → Adapter.volume L J T k ≤ H → L.rank ≤ d →
    ℓ.S false ≤ D * k →
    allowance d (Transit.glass L r) (6 * (100 * w.C)) H (J+T)
      ((w.S.C.holes.card+1:ℝ) * (2*D)) k η (ℓ.S false) ≤ δ →
    Adapter.Sight L (k := k) η J T w.actual δ := by
  filter_upwards [Wire.vertical_slices] with C h
  intro L ℓ σ w hj wet r hv d k η J T D H δ hk hη hJ hH hd hD small
  exact sight_of_uniform hk hη hJ hH hd hD small (h w hj wet r hv)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
