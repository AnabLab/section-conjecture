import SectionConjecture.LogBound.SeedEstimates.ArchSlice

/-!
# Two-angle restriction of a marked Laurent gate

Freeze the passive phases as in `trcal.tex`, lines 60–63. Group the terms of each
entry by their two active exponents. Doubling the two restricted products gives
one invertible matrix whose evaluation agrees in both directions at every angle.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds HodgeBounds Puiseux
open HodgeBounds.FourierGates Transport Adapter MovingGates

/-- The factor on the two active axes accounts for the change of a term
between the two palettes, with the other phases fixed (`trcal.tex`, lines 60–63). -/
theorem term_active_mul {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire L ℓ σ) (f : Puiseux p.A qbar) (θ φ : Spin) (a : p.A → ℤ) :
    term σ (p.palette θ) f a * mon (Puiseux.tint ℓ.e ℓ.S φ) (a ∘ p.axis) =
      term σ (p.palette φ) f a * mon (Puiseux.tint ℓ.e ℓ.S θ) (a ∘ p.axis) := by
  let s : Finset p.A := Finset.univ.map p.axis
  have hsplit (ψ : Spin) :
      mon (p.palette ψ) a =
        mon (Puiseux.tint ℓ.e ℓ.S ψ) (a ∘ p.axis) * ∏ j ∈ sᶜ, p.palette ψ j ^ a j := by
    have hactive : (∏ j ∈ s, p.palette ψ j ^ a j) =
        mon (Puiseux.tint ℓ.e ℓ.S ψ) (a ∘ p.axis) := by
      simp only [s, Finset.prod_map, Puiseux.mon, p.active, Function.comp_apply]
    change (∏ j, p.palette ψ j ^ a j) =
      mon (Puiseux.tint ℓ.e ℓ.S ψ) (a ∘ p.axis) * ∏ j ∈ sᶜ, p.palette ψ j ^ a j
    rw [← Finset.prod_mul_prod_compl s, hactive]
  have hpassive : (∏ j ∈ sᶜ, p.palette θ j ^ a j) = ∏ j ∈ sᶜ, p.palette φ j ^ a j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne (b : Bool) : j ≠ p.axis b := fun he =>
      Finset.mem_compl.mp hj (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, he.symm⟩)
    simp only [palette, Puiseux.tint, Function.update_of_ne (hne true),
      Function.update_of_ne (hne false)]
  simp only [Puiseux.term, hsplit θ, hsplit φ, hpassive]
  ac_rfl

/-- The two Laurent arguments are on positive-radius circles, so the
monomial used to recover the restricted coefficient is nonzero (`trcal.tex`, lines 60–63). -/
theorem tint_mon_ne (ℓ : PrescribedBranch ℂ) (θ : Spin) (m : Bool → ℤ) :
    mon (Puiseux.tint ℓ.e ℓ.S θ) m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (norm_ne_zero_iff.mp ?_)
  rw [Puiseux.norm_tint]
  exact (Puiseux.rad_pos ℓ.e ℓ.S b).ne'

/-- Freeze the passive arguments of one scalar Laurent series. Its coefficients
are obtained by summing over the fibres of the active exponent projection, giving
a single series over `ℂ` valid at all pairs of active angles (`trcal.tex`, lines 60–63). -/
theorem restrict_scalar {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire L ℓ σ) (f : Puiseux p.A qbar) (hf : ∀ θ, Absolute σ (p.palette θ) f) :
    ∃ g : Puiseux Bool ℂ, ∀ θ : Spin,
      Absolute (RingHom.id ℂ) (Puiseux.tint ℓ.e ℓ.S θ) g ∧
      Puiseux.eval (RingHom.id ℂ) (Puiseux.tint ℓ.e ℓ.S θ) g =
        Puiseux.eval σ (p.palette θ) f := by
  let project : (p.A → ℤ) → (Bool → ℤ) := fun a => a ∘ p.axis
  let y (θ : Spin) := Puiseux.tint ℓ.e ℓ.S θ
  let θ₀ : Spin := fun _ => 1
  let sumAt (θ : Spin) (m : Bool → ℤ) :=
    ∑' a : project ⁻¹' ({m} : Set (Bool → ℤ)), term σ (p.palette θ) f a.val
  let coeff (m : Bool → ℤ) : ℂ := sumAt θ₀ m / mon (y θ₀) m
  have fibreEq {m : Bool → ℤ} (a : project ⁻¹' ({m} : Set (Bool → ℤ))) :
      (a.val ∘ p.axis) = m := by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using a.property
  obtain ⟨minimum, hminimum⟩ := Puiseux.bddBelow f
  have hcoeff : BddBelow (Function.support coeff) := by
    refine ⟨minimum ∘ p.axis, ?_⟩
    intro m hm
    by_contra h
    have hzero (a : project ⁻¹' ({m} : Set (Bool → ℤ))) : f.coeff a.val = 0 := by
      by_contra hne
      apply h
      rw [← fibreEq a]
      exact fun j => hminimum ((HahnSeries.mem_support f a.val).2 hne) (p.axis j)
    have hs : sumAt θ₀ m = 0 := by
      simp only [sumAt, term, hzero, map_zero, zero_mul, tsum_zero]
    exact hm (by simp [coeff, hs])
  let g := Puiseux.ofCoeff coeff hcoeff
  have hterm (θ : Spin) (m : Bool → ℤ) :
      term (RingHom.id ℂ) (y θ) g m = sumAt θ m := by
    have h₀ : mon (y θ₀) m ≠ 0 := tint_mon_ne ℓ θ₀ m
    have hs : sumAt θ₀ m * mon (y θ) m = sumAt θ m * mon (y θ₀) m := by
      unfold sumAt
      rw [← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simpa only [fibreEq a] using term_active_mul p f θ₀ θ a.val
    change coeff m * mon (y θ) m = sumAt θ m
    apply mul_right_cancel₀ h₀
    calc
      (coeff m * mon (y θ) m) * mon (y θ₀) m =
          (coeff m * mon (y θ₀) m) * mon (y θ) m := mul_right_comm _ _ _
      _ = sumAt θ₀ m * mon (y θ) m := by
        unfold coeff
        rw [div_mul_cancel₀ _ h₀]
      _ = sumAt θ m * mon (y θ₀) m := hs
  refine ⟨g, fun θ => ⟨?_, ?_⟩⟩
  · constructor
    · intro _ _ j hj
      rw [← norm_eq_zero, Puiseux.norm_tint] at hj
      exact ((rad_pos ℓ.e ℓ.S j).ne' hj).elim
    · have hn := ((hf θ).summable.hasSum.tsum_fiberwise project).summable
      refine hn.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
      rw [hterm θ m]
      exact norm_tsum_le_tsum_norm ((hf θ).summable.subtype _)
  · have hs : HasSum (sumAt θ) (Puiseux.eval σ (p.palette θ) f) :=
      (hf θ).hasSum.tsum_fiberwise project
    change (∑' m, term (RingHom.id ℂ) (y θ) g m) = Puiseux.eval σ (p.palette θ) f
    simp_rw [hterm θ]
    exact hs.tsum_eq

/-- Convert membership before instantiating the products of a full route. -/
private theorem abs_of_inside {J K X : Type} [Fintype J] [Field K]
    (τ : K →+* ℂ) (z : J → ℂ) (A : Matrix X X (Puiseux J K))
    (h : Inside (absoluteRing τ z) A) : AbsoluteM τ z A := h

/-- Doubling and inversion commute with evaluation on the absolute subring. -/
private theorem evaluate_double {J K X Y : Type} [Fintype J] [Field K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (τ : K →+* ℂ) (z : J → ℂ) (A B : Matrix (X × Y) (X × Y) (Puiseux J K))
    (hA : AbsoluteM τ z A) (hB : AbsoluteM τ z B) :
    AbsoluteM τ z (CompositeHeights.double A B).val ∧
      AbsoluteM τ z (CompositeHeights.double A B)⁻¹.val ∧
      evalM τ z (CompositeHeights.double A B).val =
        (CompositeHeights.double (evalM τ z A) (evalM τ z B)).val ∧
      evalM τ z (CompositeHeights.double A B)⁻¹.val =
        (CompositeHeights.double (evalM τ z A) (evalM τ z B))⁻¹.val := by
  let A' : Matrix (X × Y) (X × Y) (absoluteRing τ z) :=
    Matrix.of fun x y => ⟨A x y, hA x y⟩
  let B' : Matrix (X × Y) (X × Y) (absoluteRing τ z) :=
    Matrix.of fun x y => ⟨B x y, hB x y⟩
  have hval : (CompositeHeights.double A' B').val.map (absoluteRing τ z).subtype =
      (CompositeHeights.double A B).val :=
    CompositeHeights.double_map A' B' (absoluteRing τ z).subtype
  have hinv : (CompositeHeights.double A' B')⁻¹.val.map (absoluteRing τ z).subtype =
      (CompositeHeights.double A B)⁻¹.val :=
    CompositeHeights.double_inv_map A' B' (absoluteRing τ z).subtype
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hval]
    exact fun x y => ((CompositeHeights.double A' B').val x y).property
  · rw [← hinv]
    exact fun x y => ((CompositeHeights.double A' B')⁻¹.val x y).property
  · rw [← hval]
    exact CompositeHeights.double_map A' B' (evalRingHom τ z)
  · rw [← hinv]
    exact CompositeHeights.double_inv_map A' B' (evalRingHom τ z)

/-- Freeze the passive complex arguments once, as in `trcal.tex` lines 60–63. The same
two-variable unit realizes the full gate and its inverse at every pair of active angles. -/
theorem restriction {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire L ℓ σ) : p.RestrictionGoal := by
  intro wet
  have restrictMatrix {X Y : Type} (A : Matrix X Y (Puiseux p.A qbar))
      (hA : ∀ θ : Spin, AbsoluteM σ (p.palette θ) A) :
      ∃ B : Matrix X Y (Puiseux Bool ℂ), ∀ θ : Spin,
        AbsoluteM (RingHom.id ℂ) (Puiseux.tint ℓ.e ℓ.S θ) B ∧
          evalM (RingHom.id ℂ) (Puiseux.tint ℓ.e ℓ.S θ) B = evalM σ (p.palette θ) A := by
    have entry (x : X) (y : Y) := restrict_scalar p (A x y) (fun θ => hA θ x y)
    choose B hB using entry
    exact ⟨Matrix.of B, fun θ =>
      ⟨fun x y => (hB x y θ).1, Matrix.ext fun x y => (hB x y θ).2⟩⟩
  have realize (l : ℕ → ℕ) (i D : ℕ) : ∃ U : Air Bool ℂ (L.box l i D), ∀ θ : Spin,
      (ℓ.port (RingHom.id ℂ) θ).Qualified U ∧
        (ℓ.port (RingHom.id ℂ) θ).evalM U.val = p.actual θ l i D ∧
        (ℓ.port (RingHom.id ℂ) θ).evalM U⁻¹.val =
          evalM σ (p.palette θ) (p.full l i D)⁻¹.val := by
    let F := MovingGates.forward (M := p.M) HahnSeries.C (p.ρ l i) D (p.C * D)
      (p.shear l i) p.marks
    let B := MovingGates.backward (M := p.M) HahnSeries.C (p.ρ l i) D (p.C * D)
      (p.shear l i) p.marks
    have hw (θ : Spin) : ∀ j f, p.marks j f ∈ absoluteRing σ (p.palette θ) := wet θ
    have hF (θ : Spin) := MovingGates.inside_forward (M := p.M) HahnSeries.C (p.ρ l i)
      D (p.C * D) (shear := p.shear l i) (hw θ)
    have hB (θ : Spin) := MovingGates.inside_backward (M := p.M) HahnSeries.C (p.ρ l i)
      D (p.C * D) (shear := p.shear l i) (hw θ)
    have fAbs (θ : Spin) := abs_of_inside σ (p.palette θ) F (hF θ)
    have bAbs (θ : Spin) := abs_of_inside σ (p.palette θ) B (hB θ)
    obtain ⟨F', hF'⟩ := restrictMatrix F fAbs
    obtain ⟨B', hB'⟩ := restrictMatrix B bAbs
    refine ⟨CompositeHeights.double F' B', fun θ => ?_⟩
    let z := Puiseux.tint ℓ.e ℓ.S θ
    obtain ⟨hf, hb, hef, heb⟩ :=
      evaluate_double (RingHom.id ℂ) z F' B' (hF' θ).1 (hB' θ).1
    obtain ⟨_, _, heF, heB⟩ := evaluate_double σ (p.palette θ) F B (fAbs θ) (bAbs θ)
    refine ⟨⟨⟨hf, .top⟩, ⟨hb, .top⟩⟩, ?_, ?_⟩
    · change evalM (RingHom.id ℂ) z (CompositeHeights.double F' B').val =
        evalM σ (p.palette θ) (CompositeHeights.double F B).val
      rw [hef, heF, (hF' θ).2, (hB' θ).2]
    · change evalM (RingHom.id ℂ) z (CompositeHeights.double F' B')⁻¹.val =
        evalM σ (p.palette θ) (CompositeHeights.double F B)⁻¹.val
      rw [heb, heB, (hF' θ).2, (hB' θ).2]
  choose g hg using realize
  exact ⟨{ g := g
           ok := fun θ l i D => (hg l i D θ).1
           fwd := fun θ l i D => (hg l i D θ).2.1
           rev := fun θ l i D => (hg l i D θ).2.2 }⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
