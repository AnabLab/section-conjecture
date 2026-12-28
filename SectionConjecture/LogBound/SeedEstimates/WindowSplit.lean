import SectionConjecture.LogBound.SeedEstimates.MinorData
import SectionConjecture.LogBound.SeedEstimates.FinSplit
import SectionConjecture.LogBound.SeedEstimates.FrameTable
import SectionConjecture.LogBound.SeedEstimates.RenumberSplit

/-!
# Graded splittings on the actual marked columns

The two occurrences of a vertex are read with the same labels, even
when the numbered frames used at its two incident arrows differ. The
smallness of the sampling parameter relative to fixed radii is separate
from the cost class allowed for the inverse determinant.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push std)
open ScalarCopy.Labels (columns)

variable {I J : FI} {P : Type} {t : MinorData I J}
    {W : Set P} {G : P → ℂ → Tape ℂ I} {H : P → ℂ → Tape ℂ J}

private theorem fixed_radius {r : ℝ} (hr : 0 < r) :
    ∀ᵂ M, ∀ [IndexWorld M] (z : ★ℂ), InSmallDisc Limited z → ☆(‖z‖ < r) := by
  eventually M =>
  intro _ z h
  have h' := h (show (0 : ★ℝ) ≤ ☆(r⁻¹) by transfer; exact (inv_pos.2 hr).le)
    (‡(limited_fixed r⁻¹))
  rw [abv_cnorm] at h'
  unfold cnorm at h'
  transfer +merge [h']
  rwa [mul_inv_lt_iff₀ hr, one_mul] at h'

set_option maxHeartbeats 400000 in
private theorem window_splits {f : Matrix J I ℚ} {m n b : ℕ} (a : Fin m ≃ I.α)
    (q : Fin n ≃ J.α) {d : Fin m → ℤ} {e : Fin n → ℤ} {r c C D : ℝ}
    {Φ : P → ℂ → Matrix (Fin m) (Fin m) ℂ} {Ψ : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hr : 0 < r) (hc : 0 < c) (hΦ : FrameFamilyBounds W d Φ r C)
    (hΨ : FrameFamilyBounds W e Ψ r D)
    (bound : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      G y z = push (basisMap ℂ a) (push (Φ y z) (std d)) ∧
      H y z = push (basisMap ℂ q) (push (Ψ y z) (std e)))
    (maps : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 →
      FlagInterpolation.Maps (G y z) (H y z) (f.map (algebraMap ℚ ℂ))) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M]
      [Fintype (columns I).E] [Fintype (columns J).E]
      (i : I.α ≃ (columns I).E) (j : J.α ≃ (columns J).E),
      (∀ u, ☆(⬡(i u) = u)) → (∀ u, ☆(⬡(j u) = u)) →
      ∀ {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ (y : ★P) (z : ★ℂ), ☆(y ∈ W) → z ≠ 0 → InSmallDisc Limited z → Holds p z⁻¹ →
      let U := ☆((Ψ y z)⁻¹ * (f.submatrix q a).map (algebraMap ℚ ℂ) * Φ y z)
      let U₀ := asFlt ℂ (columns I).E ✧(G y z)
      let U₁ := asFlt ℂ (columns J).E ✧(H y z)
      let g := (f.submatrix j.symm i.symm).map (Rat.castHom (★ℂ))
      (∀ [DecidableEq (columns J).E] (s : Fin n → Fin m), (∀ k, d (s k) = e k) →
        ☆(c * ‖z‖ ^ b ≤ ‖(U.submatrix id s).det‖) → SplitEpi p U₀ U₁ g) ∧
      (∀ [DecidableEq (columns I).E] (s : Fin m → Fin n), (∀ k, e (s k) = d k) →
        ☆(c * ‖z‖ ^ b ≤ ‖(U.submatrix s id).det‖) → SplitMono p U₀ U₁ g) := by
  have step (y : P) (hy : y ∈ W) (z : ℂ) (hz : z ≠ 0) (hs : ‖z‖ < r) :
      let g := (f.submatrix q a).map (algebraMap ℚ ℂ)
      FrameAt C (Φ y z) ∧ FrameAt D (Ψ y z) ∧ ShiftGE e d 0 ((Ψ y z)⁻¹ * g * Φ y z) := by
    obtain ⟨_, ha, h₁, h₂, _⟩ := hΦ y hy z hs
    obtain ⟨_, hb, h₃, h₄, _⟩ := hΨ y hy z hs
    have hm := maps y hy z hz
    obtain ⟨u, v⟩ := bound y hy z hz hs
    rw [u, v] at hm
    have hq := shiftGE_of_numbered_maps a q (d := d) (e := e)
      (g := f.map (algebraMap ℚ ℂ)) ha hb hm
    rw [submatrix_map] at hq
    exact ⟨⟨ha, h₁, h₂⟩, ⟨hb, h₃, h₄⟩, hq⟩
  eventually M =>
  intro _ _ _ _ i j hi hj p _ low y z hy hz small hp U U₀ U₁ g
  have hs := ‡(fixed_radius hr) z small
  have hG : asFlt ℂ (columns I).E ✧(G y z) =
      push (basisMap (★ℂ) (a.trans i)) (push (atFin ☆(Φ y z)) (std d)) := by
    refine Eq.trans ?_ (‡(fin_table_star (Z := I) a d) i hi ☆(Φ y z))
    congr 1
    lin_transfer [hy, hz, hs]
    intros
    exact (bound _ (by assumption) _ (by assumption) (by assumption)).1
  have hH : asFlt ℂ (columns J).E ✧(H y z) =
      push (basisMap (★ℂ) (q.trans j)) (push (atFin ☆(Ψ y z)) (std e)) := by
    refine Eq.trans ?_ (‡(fin_table_star (Z := J) q e) j hj ☆(Ψ y z))
    congr 1
    lin_transfer [hy, hz, hs]
    intros
    exact (bound _ (by assumption) _ (by assumption) (by assumption)).2
  have eq : g.submatrix (q.trans j) (a.trans i) = (f.submatrix q a).map (Rat.castHom (★ℂ)) := by
    ext v w
    simp [g]
  let B := ☆(Ψ y z)
  have hu : U = ☆(B⁻¹ * ⬡(☆((f.submatrix q a).map (algebraMap ℚ ℂ))) * ⬡(☆(Φ y z))) := by
    unfold U B
    transfer +merge
    rfl
  have pair := ‡(atFin_split d e C D (f.submatrix q a) hc b) low
    ☆(Φ y z) ☆(Ψ y z) ☆((f.submatrix q a).map (algebraMap ℚ ℂ)) z
    (by transfer; rfl)
    (by transfer +merge [hy, hz, hs]; exact (step _ hy _ hz hs).1)
    (by transfer +merge [hy, hz, hs]; exact (step _ hy _ hz hs).2.1)
    (by transfer +merge [hy, hz, hs]; exact (step _ hy _ hz hs).2.2) hz hp
  unfold U₀ U₁
  rw [hG, hH, hu]
  constructor
  · intro _ s degree lower
    apply splitEpi_renumber
    rw [eq]
    exact pair.1 s degree lower
  · intro _ s degree lower
    apply splitMono_renumber
    rw [eq]
    exact pair.2 s degree lower

/-- The column minor splits the actual quotient on the puncture. -/
theorem MinorData.Onto.split {f : Matrix J I ℚ}
    (h : t.Onto W G H (fun _ => f.map (algebraMap ℚ ℂ)))
    (maps : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 →
      FlagInterpolation.Maps (G y z) (H y z) (f.map (algebraMap ℚ ℂ))) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M]
      [Fintype (columns I).E] [Fintype (columns J).E] [DecidableEq (columns J).E]
      (i : I.α ≃ (columns I).E) (j : J.α ≃ (columns J).E),
      (∀ a, ☆(⬡(i a) = a)) → (∀ a, ☆(⬡(j a) = a)) →
      ∀ {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ (y : ★P) (z : ★ℂ), ☆(y ∈ W) → z ≠ 0 → InSmallDisc Limited z → Holds p z⁻¹ →
      SplitEpi p (asFlt ℂ (columns I).E ✧(G y z)) (asFlt ℂ (columns J).E ✧(H y z))
        ((f.submatrix j.symm i.symm).map (Rat.castHom (★ℂ))) := by
  obtain ⟨r, C, D, c, Φ, Ψ, hr, _, _, hc, hΦ, hΨ, bound⟩ := h
  have hgeom := window_splits (b := t.b) t.i t.j hr hc hΦ hΨ
    (G := G) (H := H) (fun y hy z hz hs =>
      ⟨(bound y hy z hz hs).1, (bound y hy z hz hs).2.1⟩) maps
  eventually M =>
  intro _ _ _ _ _ i j hi hj p _ low y z hy hz small hp
  have hs := ‡(fixed_radius hr) z small
  refine (‡hgeom i j hi hj low y z hy hz small hp).1 t.σ t.degree ?_
  transfer +merge [hy, hz, hs]
  have hb := (bound _ hy _ hz hs).2.2
  rw [submatrix_map] at hb
  exact hb

/-- The row minor retracts the actual subobject on the puncture. -/
theorem MinorData.Into.split {f : Matrix I J ℚ}
    (h : t.Into W G H (fun _ => f.map (algebraMap ℚ ℂ)))
    (maps : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 →
      FlagInterpolation.Maps (H y z) (G y z) (f.map (algebraMap ℚ ℂ))) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M]
      [Fintype (columns I).E] [Fintype (columns J).E] [DecidableEq (columns J).E]
      (i : I.α ≃ (columns I).E) (j : J.α ≃ (columns J).E),
      (∀ a, ☆(⬡(i a) = a)) → (∀ a, ☆(⬡(j a) = a)) →
      ∀ {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ (y : ★P) (z : ★ℂ), ☆(y ∈ W) → z ≠ 0 → InSmallDisc Limited z → Holds p z⁻¹ →
      SplitMono p (asFlt ℂ (columns J).E ✧(H y z)) (asFlt ℂ (columns I).E ✧(G y z))
        ((f.submatrix i.symm j.symm).map (Rat.castHom (★ℂ))) := by
  obtain ⟨r, C, D, c, Φ, Ψ, hr, _, _, hc, hΦ, hΨ, bound⟩ := h
  have hgeom := window_splits (b := t.b) t.j t.i hr hc hΨ hΦ
    (G := H) (H := G) (fun y hy z hz hs =>
      ⟨(bound y hy z hz hs).2.1, (bound y hy z hz hs).1⟩) maps
  eventually M =>
  intro _ _ _ _ _ i j hi hj p _ low y z hy hz small hp
  have hs := ‡(fixed_radius hr) z small
  refine (‡hgeom j i hj hi low y z hy hz small hp).2 t.σ t.degree ?_
  transfer +merge [hy, hz, hs]
  have hb := (bound _ hy _ hz hs).2.2
  rw [submatrix_map] at hb
  exact hb

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
