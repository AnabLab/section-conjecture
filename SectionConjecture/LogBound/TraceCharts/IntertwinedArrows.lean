import SectionConjecture.LogBound.TraceCharts.CentralArrows

/-!
# Central arrows from two frame comparisons

(P1) of the H certificate (#2120, oai-miner #530406): every cleared arrow of the generating
construction joins two framed vertices and is read in the frames at both ends. On the actual
desk of two vertices `v₁`, `v₂`, a comparison of each point with the reference frame of `v₁`
(resp. `v₂`) is moved only by the change of frame at its own end, as `cmp (x.comp (deck g)) =
cmp x * g⁻¹` (section-worker-3's `FrameComparison`, #530505), and the loops of the desk act
on it from the left through the actual monodromy `ρ₁` (resp. `ρ₂`).

* `SeedLines.PairComparison`: the two comparisons on one actual desk.
* `SeedLines.PairComparison.arrow`: a matrix `M₀` between the two reference frames that
  intertwines `ρ₁` and `ρ₂` gives the central arrow `x ↦ (cmp₂ x)⁻¹ * M₀ * cmp₁ x`. It is
  horizontal by the intertwining and changes by `frameChange` (`M ↦ g₂ * M * g₁⁻¹`).
* `SeedLines.PairComparison.arrowOfIntegral`: the same from an intertwiner over `ℤ_[2]` of
  integral transports (`intertwines_reduce`), as the cleared arrows of the plan give.
* `SeedLines.PairComparison.identityArrow`: the identity arrow of a system with itself. Its
  matrix is invertible, so it is not zero once `K ≥ 1` (`identityArrow_matrix_ne_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

section Relative

variable {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  {K n₁ n₂ : ℕ} (le₁ : K ≤ n₁) (le₂ : K ≤ n₂)

/-- A matrix between two reference frames that intertwines their monodromies is unchanged
by a loop that moves both comparisons. -/
theorem relative_transport (c₁ ρ₁ : GL I₁ (ZMod (2 ^ n₁))) (c₂ ρ₂ : GL I₂ (ZMod (2 ^ n₂)))
    (M₀ : Matrix I₂ I₁ (ZMod (2 ^ K)))
    (h : M₀ * (reduce le₁ ρ₁).val = (reduce le₂ ρ₂).val * M₀) :
    (reduce le₂ (ρ₂ * c₂)⁻¹).val * M₀ * (reduce le₁ (ρ₁ * c₁)).val =
      (reduce le₂ c₂⁻¹).val * M₀ * (reduce le₁ c₁).val := by
  have key : (reduce le₂ ρ₂⁻¹).val * (M₀ * (reduce le₁ ρ₁).val) = M₀ := by
    rw [h, ← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mul]
  simp only [_root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M₀, ← Matrix.mul_assoc (reduce le₂ ρ₂⁻¹).val, key]

/-- Changing the frames at the two ends moves the relative matrix by `frameChange`. -/
theorem relative_deck (c₁ g₁ : GL I₁ (ZMod (2 ^ n₁))) (c₂ g₂ : GL I₂ (ZMod (2 ^ n₂)))
    (M₀ : Matrix I₂ I₁ (ZMod (2 ^ K))) :
    (reduce le₂ (c₂ * g₂⁻¹)⁻¹).val * M₀ * (reduce le₁ (c₁ * g₁⁻¹)).val =
      frameChange le₁ le₂ g₁ g₂ ((reduce le₂ c₂⁻¹).val * M₀ * (reduce le₁ c₁).val) := by
  simp only [frameChange, _root_.mul_inv_rev, inv_inv, map_mul, Units.val_mul, Matrix.mul_assoc]

omit [DecidableEq I₂] in
/-- Reducing frames over `ℤ_[2]` to level `2 ^ n` and then to `2 ^ K` is reducing them to
`2 ^ K`. -/
theorem reduce_map_toZModPow {n : ℕ} (le : K ≤ n) (g : GL I₁ ℤ_[2]) :
    reduce le (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) g) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K) g := by
  ext i j
  simp [reduce, Matrix.GeneralLinearGroup.map_apply, PadicInt.cast_toZModPow _ _ le]

/-- **An integral intertwiner reduces to an intertwiner** at every precision below the two
levels. -/
theorem intertwines_reduce (C : Matrix I₂ I₁ ℤ_[2]) (A : GL I₁ ℤ_[2]) (B : GL I₂ ℤ_[2])
    (h : C * A.val = B.val * C) :
    C.map (PadicInt.toZModPow K) *
        (reduce le₁ (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n₁) A)).val =
      (reduce le₂ (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n₂) B)).val *
        C.map (PadicInt.toZModPow K) := by
  rw [reduce_map_toZModPow, reduce_map_toZModPow]
  change C.map _ * A.val.map _ = B.val.map _ * C.map _
  rw [← Matrix.map_mul, h, Matrix.map_mul]

end Relative

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

/-- **Frame comparisons at both ends of an actual desk.** `cmp₁ x` compares the frame of the
point `x` at `v₁` with the reference frame of `v₁`. It is moved only by the change of frame at
`v₁`, as `cmp₁ x * g₁⁻¹`, and a loop `γ` of the desk moves it by the monodromy `ρ₁ γ` on the
left. Likewise `cmp₂` at `v₂`. -/
structure PairComparison (v₁ v₂ : Σ t, J t)
    (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt) where
  /-- The comparison at the source. -/
  cmp₁ : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg →
    GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))
  /-- The comparison at the target. -/
  cmp₂ : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg →
    GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))
  /-- The monodromy of the source along the loops of the desk. -/
  ρ₁ : EtPath base base → GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))
  /-- The monodromy of the target along the loops of the desk. -/
  ρ₂ : EtPath base base → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))
  /-- Only the change of frame at the source moves the source comparison. -/
  equivariant₁ : ∀ g₁ g₂ x,
    cmp₁ (x.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).deck g₁ g₂)) = cmp₁ x * g₁⁻¹
  /-- Only the change of frame at the target moves the target comparison. -/
  equivariant₂ : ∀ g₁ g₂ x,
    cmp₂ (x.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).deck g₁ g₂)) = cmp₂ x * g₂⁻¹
  /-- Loops of the desk move the source comparison by its monodromy. -/
  transport₁ : ∀ (γ : EtPath base base) x, cmp₁ (γ.trSol x) = ρ₁ γ * cmp₁ x
  /-- Loops of the desk move the target comparison by its monodromy. -/
  transport₂ : ∀ (γ : EtPath base base) x, cmp₂ (γ.trSol x) = ρ₂ γ * cmp₂ x

variable {a F levels e₀ he₀}

/-- **The central arrow of an intertwiner.** A matrix `M₀` from the reference frame of `v₁`
to that of `v₂` with `M₀ * ρ₁ γ = ρ₂ γ * M₀` for every loop `γ` of the desk, read at the
point `x` in its own frames: `(cmp₂ x)⁻¹ * M₀ * cmp₁ x`, at the precision `K`. -/
def PairComparison.arrow {v₁ v₂ : Σ t, J t}
    {base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt}
    (P : a.PairComparison F levels e₀ he₀ v₁ v₂ base) {K : ℕ} (le₁ : K ≤ levels v₁.1)
    (le₂ : K ≤ levels v₂.1) (M₀ : Matrix (F v₂.1).I (F v₁.1).I (ZMod (2 ^ K)))
    (hM₀ : ∀ γ, M₀ * (reduce le₁ (P.ρ₁ γ)).val = (reduce le₂ (P.ρ₂ γ)).val * M₀) :
    a.CentralArrow F levels e₀ he₀ v₁ v₂ where
  K := K
  le₁ := le₁
  le₂ := le₂
  base := base
  matrix x := (reduce le₂ (P.cmp₂ x)⁻¹).val * M₀ * (reduce le₁ (P.cmp₁ x)).val
  horizontal γ x := by
    rw [P.transport₁, P.transport₂]
    exact relative_transport le₁ le₂ _ _ _ _ M₀ (hM₀ γ)
  equivariant g₁ g₂ x := by
    rw [P.equivariant₁, P.equivariant₂]
    exact relative_deck le₁ le₂ _ _ _ _ M₀

/-- **The central arrow of an integral intertwiner.** When the monodromies at the two ends
are the reductions of integral transports `A γ`, `B γ` (as for `FrameComparison.ofFrame`),
a matrix `C` over `ℤ_[2]` with `C * A γ = B γ * C` (as `Arrow.cleared_route` gives for a
cleared arrow of the plan) is read modulo `2 ^ K`. -/
def PairComparison.arrowOfIntegral {v₁ v₂ : Σ t, J t}
    {base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt}
    (P : a.PairComparison F levels e₀ he₀ v₁ v₂ base) {K : ℕ} (le₁ : K ≤ levels v₁.1)
    (le₂ : K ≤ levels v₂.1) (A : EtPath base base → GL (F v₁.1).I ℤ_[2])
    (B : EtPath base base → GL (F v₂.1).I ℤ_[2])
    (hA : ∀ γ, P.ρ₁ γ = Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (levels v₁.1)) (A γ))
    (hB : ∀ γ, P.ρ₂ γ = Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (levels v₂.1)) (B γ))
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2]) (hC : ∀ γ, C * (A γ).val = (B γ).val * C) :
    a.CentralArrow F levels e₀ he₀ v₁ v₂ :=
  P.arrow le₁ le₂ (C.map (PadicInt.toZModPow K)) fun γ => by
    rw [hA, hB]
    exact intertwines_reduce le₁ le₂ C (A γ) (B γ) (hC γ)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The matrix of the arrow of an intertwiner. -/
theorem PairComparison.arrow_matrix {v₁ v₂ : Σ t, J t}
    {base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt}
    (P : a.PairComparison F levels e₀ he₀ v₁ v₂ base) {K : ℕ} (le₁ : K ≤ levels v₁.1)
    (le₂ : K ≤ levels v₂.1) (M₀ : Matrix (F v₂.1).I (F v₁.1).I (ZMod (2 ^ K))) (hM₀) (x) :
    (P.arrow le₁ le₂ M₀ hM₀).matrix x =
      (reduce le₂ (P.cmp₂ x)⁻¹).val * M₀ * (reduce le₁ (P.cmp₁ x)).val :=
  rfl

/-- **The identity arrow of a system with itself.** Both ends carry the same monodromy, so the
identity intertwines them. -/
def PairComparison.identityArrow {v : Σ t, J t}
    {base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v v).R₀)).pt}
    (P : a.PairComparison F levels e₀ he₀ v v base) (hρ : P.ρ₁ = P.ρ₂) {K : ℕ}
    (le : K ≤ levels v.1) : a.CentralArrow F levels e₀ he₀ v v :=
  P.arrow le le 1 fun γ => by rw [hρ, Matrix.one_mul, Matrix.mul_one]

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The identity arrow is not zero: its matrix at every point is the relative position of
the two frames, an invertible matrix. -/
theorem PairComparison.identityArrow_matrix_ne_zero {v : Σ t, J t}
    {base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v v).R₀)).pt}
    (P : a.PairComparison F levels e₀ he₀ v v base) (hρ : P.ρ₁ = P.ρ₂) {K : ℕ}
    (le : K ≤ levels v.1) (hK : 1 ≤ K) [Nonempty (F v.1).I] (x) :
    (P.identityArrow hρ le).matrix x ≠ 0 := by
  have : Fact (1 < 2 ^ K) := ⟨Nat.one_lt_two_pow (by omega)⟩
  intro h
  have e : (P.identityArrow hρ le).matrix x =
      (reduce le ((P.cmp₂ x)⁻¹ * P.cmp₁ x)).val := by
    show (reduce le (P.cmp₂ x)⁻¹).val * 1 * (reduce le (P.cmp₁ x)).val = _
    rw [Matrix.mul_one, map_mul, Units.val_mul]
  rw [e] at h
  exact Units.ne_zero (reduce le ((P.cmp₂ x)⁻¹ * P.cmp₁ x)) h

end SeedLines
end SectionConjecture.LogBound.TraceCharts
