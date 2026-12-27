module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Logarithms
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coinvariants
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.QuotientTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs

/-!
# Ordinary quotient by the residue

Fix the common open after choosing a free de Rham cokernel of the residue.
We use one rational quotient for the whole marked panel. Its periods are
forced by the comparison square, and the original projection factors as a
panel map. The connection on the quotient is taken over the generic field.

For #2721, #3672 and trperiod 1129–1155. Compare OAI FormalDetection,
`ResidueCompatibility.quotient` and `RealizationRules.route`.
-/

public section

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Matrix Function

attribute [local instance] Clarity.holds

variable {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] {H : Hall} {Z : LogPanel H I} {X : Panel 2 H L}

local notation "η" => algebraMap ℚ ℂ

/-- The Tate-twisted logarithm exhibits the residue image as a subobject. -/
theorem residue_isSub {T : LogPanel H (Unit × I)} {C : Matrix I I H.A}
    (h : T.LogPanelMap Z (Z.N * basisMap ℚ (Equiv.punitProd I))
      (C * basisMap H.A (Equiv.punitProd I))) :
    Z.V.toHodgeSystem.IsSub (Z.N.map η).mulVecLin.range := by
  obtain ⟨g, hb, _⟩ := h.panel
  have hr := g.toMap.range
  change Z.V.toHodgeSystem.IsSub (g.β.map η).mulVecLin.range at hr
  rw [hb, Matrix.map_mul, mat_range_mul_of_surjective
    ((surjective_mulVec_map_iff _ η).mpr (mbij_basisMap (Equiv.punitProd I)).2)] at hr
  exact hr

section
variable {A B : Type} [CommRing A] [CommRing B]

/-- Exactness of a free quotient survives every specialization. -/
private lemma specialize_quotient {C : Matrix I I A} {R : Matrix J I A}
    (sur : Surjective R.mulVec) (ex : Exact C.mulVec R.mulVec) (ρ : A →+* B) :
    Surjective (R.map ρ).mulVec ∧ Exact (C.map ρ).mulVec (R.map ρ).mulVec := by
  obtain ⟨s, hs⟩ := mulVec_surjective_iff_exists_right_inverse.mp sur
  have h : (1 - s * R).mulVecLin.range ≤ C.mulVecLin.range := by
    rw [← mat_exact_iff.mp ex, mat_range_le_ker, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hs, Matrix.one_mul, sub_self]
  obtain ⟨u, hu⟩ := mat_range_lift h
  have hs' : R.map ρ * s.map ρ = 1 := by rw [← Matrix.map_mul, hs]; simp
  have hu' : C.map ρ * u.map ρ = 1 - s.map ρ * R.map ρ := by
    rw [← Matrix.map_mul, hu, Matrix.map_sub ρ ρ.map_sub, Matrix.map_mul]
    simp
  refine ⟨msurj_of_rightInverse hs', mat_exact_iff.mpr (le_antisymm ?_ ?_)⟩
  · intro x hx
    change R.map ρ *ᵥ x = 0 at hx
    refine ⟨u.map ρ *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, hu', sub_mulVec, one_mulVec, ← mulVec_mulVec,
      hx, mulVec_zero, sub_zero]
  · rw [mat_range_le_ker, ← Matrix.map_mul, mat_exact_mul ex]
    simp

end

variable {C : Matrix I I H.A} {R : Matrix J I H.A}

/-- The same logarithm is used at every mark. -/
def ResidueComparison (Z : LogPanel H I) (C : Matrix I I H.A) : Prop :=
  ∀ y : H.Mark, ∃ t : ℂ, t ≠ 0 ∧ (Z.V.P y).val * C.map (H.eval y) =
    (t • Z.N.map η) * (Z.V.P y).val

private lemma quotient_card (spin : ResidueComparison Z C)
    (sur : Surjective R.mulVec) (ex : Exact C.mulVec R.mulVec) :
    Fintype.card I - Z.N.rank = Fintype.card J := by
  obtain ⟨t, ht, e⟩ := spin H.zero
  rw [Matrix.smul_mul, ← Matrix.mul_smul] at e
  have g := (Matrix.isUnit_iff_isUnit_det _).mp (Z.V.P H.zero).isUnit
  have r := congrArg Matrix.rank e
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ g,
    Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_map] at r
  · obtain ⟨s, e'⟩ := specialize_quotient sur ex (H.eval H.zero)
    have a := ((mat_exact_rank _ _).mp e').2
    rw [r, (surjective_mulVec_iff_rank _).mp s] at a
    omega
  · rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr ht).pow _).mul g

private lemma quotient_panel (spin : ResidueComparison Z C)
    (sur : Surjective R.mulVec) (ex : Exact C.mulVec R.mulVec)
    {Y : HodgeSystem 2 H J} (b : Z.V.toHodgeSystem.Map Y)
    (epi : b.Epi) (betti : Exact Z.N.mulVec b.β.mulVec) :
    ∃ (Q : Panel 2 H J) (q : Z.V.Map Q), q.β = b.β ∧ q.dR = R := by
  have h (y : H.Mark) : ∃ P : GL J ℂ,
      P.val * R.map (H.eval y) = b.β.map η * (Z.V.P y).val := by
    obtain ⟨s, e⟩ := specialize_quotient sur ex (H.eval y)
    have hker : (R.map (H.eval y)).mulVecLin.ker ≤
        (b.β.map η * (Z.V.P y).val).mulVecLin.ker := by
      obtain ⟨t, _, h⟩ := spin y
      rw [mat_exact_iff.mp e, mat_range_le_ker, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
        Matrix.mul_smul, ← Matrix.map_mul, mat_exact_mul betti]
      simp
    obtain ⟨P, hp⟩ := mat_ker_desc s hker
    have u : IsUnit P := mulVec_surjective_iff_isUnit.mp
      (msurj_of_mul (B := R.map (H.eval y)) (by
        rw [hp]
        exact msurj_mul (epi.map η) (msurj_gl _)))
    exact ⟨u.unit, hp⟩
  choose P hP using h
  have eq (s t : H.Mark) (e : H.loc s = H.loc t) :
      P t = GeneralLinearGroup.map η (Y.shift s t e) * P s := by
    apply Units.ext
    change (P t).val = (Y.shift s t e).val.map η * (P s).val
    apply mat_cancel_right (specialize_quotient sur ex (H.eval t)).1
    have ev : H.eval t = H.eval s := congrArg (fun a => a.toRingHom) e.symm
    rw [hP, ev, Matrix.mul_assoc, hP, Z.V.P_eq _ _ e]
    change b.β.map η * ((Z.V.shift s t e).val.map η * (Z.V.P s).val) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
      b.shift_intertwines]
  exact ⟨⟨Y, P, eq⟩, ⟨b, R, hP⟩, rfl, rfl⟩

/-- The ordinary horizontal quotient and the factorization of the detector.
Both panel maps retain their Betti and de Rham matrices on the entire
open. Applying `LogPanelMap.agree` to them gives all four squares at every
embedding return. The generic field may be chosen after the two maps. -/
theorem ordinaryQuotient (π : Z.V.Map X) (epi : π.Epi) (kills : π.β * Z.N = 0)
    (stable : Z.V.toHodgeSystem.IsSub (Z.N.map η).mulVecLin.range)
    (spin : ResidueComparison Z C)
    (sur : Surjective R.mulVec) (ex : Exact C.mulVec R.mulVec) :
    ∃ (Q : Panel 2 H J) (q : Z.V.Map Q) (f : Q.Map X),
      q.dR = R ∧ q.Epi ∧ f.Epi ∧ f.comp q = π ∧ Exact Z.N.mulVec q.β.mulVec ∧
      Z.LogPanelMap (.plain Q) q.β R ∧
      (LogPanel.plain Q).LogPanelMap (.plain X) f.β f.dR ∧
      ∀ {K : Type} [Field K] [CharZero K] (ρ : H.A →+* K),
        Surjective (R.map ρ).mulVec ∧ Exact (C.map ρ).mulVec (R.map ρ).mulVec ∧
        f.dR.map ρ * R.map ρ = π.dR.map ρ ∧
        ∀ (A : Coeff K I) (B : Coeff K L),
          Horizontal A A (C.map ρ) → Horizontal A B (π.dR.map ρ) →
          ∃ D : Coeff K J, Horizontal A D (R.map ρ) ∧ Horizontal D B (f.dR.map ρ) := by
  obtain ⟨b, eb, sb⟩ := cok Z.N (quotient_card spin sur ex)
  have hs : Z.V.toHodgeSystem.IsSub (b.map η).mulVecLin.ker := by
    rw [mat_exact_iff.mp ((mat_exact_scalar η _ _).mpr eb)]
    exact stable
  obtain ⟨Y, g, rfl⟩ := hs.lift_epi sb
  obtain ⟨Q, q, hb, hd⟩ := quotient_panel spin sur ex g sb eb
  have eq : Exact Z.N.mulVec q.β.mulVec := by rw [hb]; exact eb
  have sq : q.Epi := by change Surjective q.β.mulVec; rw [hb]; exact sb
  have le : q.β.mulVecLin.ker ≤ π.β.mulVecLin.ker := by
    rw [mat_exact_iff.mp eq, mat_range_le_ker]
    exact kills
  obtain ⟨f, hf⟩ := q.exists_desc sq π le
  have sf : f.Epi := msurj_of_mul (B := q.β) (by
    rw [← Panel.Map.comp_β, hf]
    exact epi)
  refine ⟨Q, q, f, hd, sq, sf, hf, eq, ⟨⟨q, rfl, hd⟩, ?_⟩, ⟨⟨f, rfl, rfl⟩, ?_⟩, ?_⟩
  · change q.β * Z.N = 0 * q.β
    rw [Matrix.zero_mul, mat_exact_mul eq]
  · change f.β * 0 = 0 * f.β
    rw [Matrix.zero_mul, Matrix.mul_zero]
  intro K _ _ ρ
  obtain ⟨s, e⟩ := specialize_quotient sur ex ρ
  have fac : f.dR.map ρ * R.map ρ = π.dR.map ρ := by
    rw [← hd, ← Matrix.map_mul, ← Panel.Map.comp_dR, hf]
  refine ⟨s, e, fac, ?_⟩
  intro A B hc hp
  obtain ⟨D, hD⟩ := horizontal_cok hc e
  exact ⟨D, hD, horizontal_of_epi hD s (fac.symm ▸ hp)⟩

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

end
