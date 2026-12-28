import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Logarithms
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TangentResidue
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.ResidueLine
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Cyclotomic
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The two highest nonzero residue powers in ordinary coordinates

Trperiod 1129–1155, #2721 and #3672. For the speed coordinate of an
ordinary detector, work on the chosen chart before the scale. The Tate
columns are maps of panels compatible with the period, the full Hodge
torus, the arithmetic transport at every route and the logarithm.
The period identity uses the pullback of the algebraic residue. The
logarithm on endomorphisms is a commutator.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.Tate

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open HodgeMetric Transport MatrixApprox ResidueLines Function
open scoped Kronecker

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]

/-- Both factors are the same logarithmic panel. -/
def endomorphisms (Z : LogPanel H I) : LogPanel H (I × I) :=
  ⟨Z.V.tensor Z.V.dual, Z.N ⊗ₖ 1 + 1 ⊗ₖ (-Z.Nᵀ),
    (nilExp_tensor Z.nil (nil_transpose Z.nil).neg).1⟩

/-- The Tate twist of the entire source for the single residue morphism. -/
def twist (Z : LogPanel H I) : LogPanel H (Unit × I) :=
  ⟨(Panel.tate 2 H 1).tensor Z.V, 0 ⊗ₖ 1 + 1 ⊗ₖ Z.N,
    (nilExp_tensor (A := (0 : Matrix Unit Unit ℚ)) .zero Z.nil).1⟩

/-- Two consecutive Tate lines in their prescribed order. -/
def source (H : Hall) (n : ℕ) : LogPanel H (Unit ⊕ Unit) :=
  .plain ((Panel.tate 2 H n).sum (Panel.tate 2 H (n+1)))

/-- The formula of ResidueLines.pair over the coefficient ring. -/
def columns {A : Type} [CommRing A] (C : Matrix I I A) (n : ℕ) :
    Matrix (I × I) (Unit ⊕ Unit) A :=
  line (C^n) * matFst _ _ _ + line (C^(n+1)) * matSnd _ _ _

variable [Tangent.Current] (Y : HodgeEstimate I) (j : Pass H Y.B.D)

/-- The boundary system pulled to this same chart. -/
def boundary (Y : HodgeEstimate I) (j : Pass H Y.B.D) : LogPanel H I :=
  ⟨Y.c.panel.pull j, Y.c.N, Y.c.nil⟩

/-- The residue as a morphism from the Tate twist, for the quotient by NZ. -/
def ResidueMap : Prop :=
  (twist (boundary Y j)).LogPanelMap (boundary Y j)
    (Y.c.N * basisMap ℚ (Equiv.punitProd I))
    (pulledResidue j Y.V * basisMap H.A (Equiv.punitProd I))

/-- Every power gives a map from the indicated Tate line. -/
def Column (n : ℕ) : Prop :=
  (LogPanel.plain (Panel.tate 2 H n)).LogPanelMap (endomorphisms (boundary Y j))
    (line (Y.c.N ^ n)) (line ((pulledResidue j Y.V) ^ n))

/-- The same two columns and their actual top powers, on the original
spread and at all field specializations. -/
def TopPair : Prop :=
  Y.c.N ≠ 0 → ∃ n : ℕ, Y.c.N ^ (n+1) ≠ 0 ∧ Y.c.N ^ (n+1+1) = 0 ∧
    (source H n).LogPanelMap (endomorphisms (boundary Y j))
      (pair Y.c.N n) (columns (pulledResidue j Y.V) n) ∧
    Injective (pair Y.c.N n).mulVec ∧
    ∀ (K : Type) [Field K] (ψ : H.A →+* K),
      let C := (pulledResidue j Y.V).map ψ
      (columns (pulledResidue j Y.V) n).map ψ = pair C n ∧
      C ^ (n+1) ≠ 0 ∧ C ^ (n+1+1) = 0 ∧ Injective (pair C n).mulVec

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

omit [Tangent.Current] in
private lemma tate_ar (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) (m : ℕ) :
    ((Panel.tate 2 H m).tr x y r).val =
      ((H.chi 2 r).val : ℚ_[2]) ^ m • (1 : Matrix Unit Unit ℚ_[2]) := by
  change ((GeneralLinearGroup.scalar Unit ((H.chi 2 r) ^ (m : ℤ))).val.map
    (algebraMap ℤ_[2] ℚ_[2])) = _
  rw [scalar_val, zpow_natCast, Units.val_pow_eq_pow_val]
  ext ⟨⟩ ⟨⟩
  simp

omit [Tangent.Current] in
private lemma tate_period (s : H.Mark) (m : ℕ) :
    ((Panel.tate 2 H m).P s).val = tatePeriod⁻¹ ^ m • (1 : Matrix Unit Unit ℂ) := by
  rw [Panel.tate, Panel.powers_P, scalar_val, _root_.zpow_neg, zpow_natCast,
    Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, val_tatePeriodUnit, inv_pow]

omit [Tangent.Current] in
private lemma tate_action (s : H.Mark) (m : ℕ) (t : HT) :
    (((Panel.tate 2 H m).fiber s).action t).val =
      hodgeChar (-1,-1) t ^ m • (1 : Matrix Unit Unit ℂ) := by
  change ((MHS.step Unit (-(m : ℤ))).action t).val = _
  rw [MHS.step_action]
  simp [hodgeChar_apply, _root_.zpow_neg, mul_pow, inv_pow]

private lemma transport (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    ((boundary Y j).V.tr x y r).val * Y.c.N.map (algebraMap ℚ ℚ_[2]) =
    ((H.chi 2 r).val : ℚ_[2]) •
      (Y.c.N.map (algebraMap ℚ ℚ_[2]) * ((boundary Y j).V.tr x y r).val) := by
  have e := Y.c.cyclo_eq _ _ (j.sendLift x y r)
  rw [j.chi_sendLift] at e
  exact e

private lemma periods (s : H.Mark) :
    ((boundary Y j).V.P s).val * (pulledResidue j Y.V).map (H.eval s) =
    tatePeriod⁻¹ • (Y.c.nc * ((boundary Y j).V.P s).val) := by
  rw [← Matrix.smul_mul]
  exact pulledResidue_spin j Y.c s

-- Both characters are needed, unlike the one-coordinate action in
-- OAI FlagRealization/NilpotentAction.lean, mu_low.
omit [Tangent.Current] in
private lemma action_lower (M : MHS I) (N : Matrix I I ℂ)
    (rat : IsRationalPoint ℚ N)
    (w : ∀ m, (M.W m).map N.mulVecLin ≤ M.W (m-2))
    (f : ∀ p, (M.F p).map N.mulVecLin ≤ M.F (p-1)) (t : HT) :
    (M.action t).val * N = hodgeChar (-1,-1) t • (N * (M.action t).val) := by
  refine M.matrix_ext fun i x hx => ?_
  have d : (M.piece i).map N.mulVecLin ≤ M.piece (i - (1,1)) := by
    unfold MHS.piece
    rw [← delignePiece_shift]
    refine map_delignePiece_le _ w f (fun q => ?_) i
    rw [← rat.conjSub_map]
    exact conjSub.monotone (f q)
  have h : N *ᵥ x ∈ M.piece (i - (1,1)) := d ⟨x,hx,rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, M.action_mulVec t h,
    M.action_mulVec t hx, mulVec_smul, smul_smul, sub_eq_neg_add, hodgeChar_add]
  rfl

private lemma hodge (s : H.Mark) (t : HT) :
    (((boundary Y j).V.fiber s).action t).val * Y.c.nc =
    hodgeChar (-1,-1) t • (Y.c.nc * (((boundary Y j).V.fiber s).action t).val) := by
  apply action_lower (Y.c.fiber (j.lift s)) Y.c.nc
  · exact isRationalPoint_matrix_iff_range.mpr ⟨Y.c.N, rfl⟩
  · intro m
    rw [Y.c.W, Y.c.W, show m - 2 - Y.V.w = m - Y.V.w - 2 by omega]
    rintro _ ⟨x,hx,rfl⟩
    exact mw_lower hx
  · rintro i _ ⟨x,hx,rfl⟩
    exact Y.c.lowers _ _ _ hx

omit [Tangent.Current] in
private lemma commutator (N : Matrix I I ℚ) (n : ℕ) :
    (N ⊗ₖ 1 + 1 ⊗ₖ (-Nᵀ)) * line (N ^ n) = 0 := by
  rw [Matrix.add_mul, mul_line, mul_line, transpose_one, transpose_neg,
    transpose_transpose, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, ← pow_succ,
    ← pow_succ']
  ext i _
  simp [line]

/-- Every rational residue power is an ordinary morphism from the
corresponding Tate line, with precisely the pulled-back de Rham power. -/
theorem column (n : ℕ) : Column Y j n := by
  let Z := boundary Y j
  let f : (Panel.tate 2 H n).Map (Z.V.tensor Z.V.dual) :=
    { β := line (Y.c.N ^ n)
      dR := line ((pulledResidue j Y.V) ^ n)
      ar := by
        intro x y r
        rw [map_line, Matrix.map_pow, tate_ar]
        exact (square n (transport Y j x y r)).symm
      morph := by
        intro s
        apply isHom_of_intertwine
        intro t
        simp only [Panel.tensor_toRail, HodgeSystem.tensor_fiber, Panel.dual_toRail,
          HodgeSystem.dual_fiber]
        rw [map_line, Matrix.map_pow, tate_action, MHS.tens_action, MHS.dual_action]
        exact square n (hodge Y j s t)
      comm := by
        intro s
        rw [map_line, map_line, Matrix.map_pow, Matrix.map_pow, tate_period]
        exact (square n (periods Y j s)).symm }
  refine ⟨⟨f, rfl, rfl⟩, ?_⟩
  change line (Y.c.N ^ n) * 0 = _
  rw [Matrix.mul_zero]
  exact (commutator Y.c.N n).symm

omit [Tangent.Current] [DecidableEq I] in
private lemma leftUnit {K : Type} [Field K] (t : K) (P : Matrix I I K) :
    basisMap K (Equiv.punitProd I) * ((t • (1 : Matrix Unit Unit K)) ⊗ₖ P) =
      t • (P * basisMap K (Equiv.punitProd I)) := by
  rw [basisMap_mul, mul_basisMap]
  ext x ⟨⟨⟩,y⟩
  simp [kroneckerMap_apply]

omit [Tangent.Current] [DecidableEq I] in
private lemma twist_square {K : Type} [Field K] {t : K} {P A B : Matrix I I K}
    (h : P * A = t • (B * P)) :
    P * (A * basisMap K (Equiv.punitProd I)) =
      (B * basisMap K (Equiv.punitProd I)) * ((t • (1 : Matrix Unit Unit K)) ⊗ₖ P) := by
  rw [Matrix.mul_assoc B, leftUnit, Matrix.mul_smul, ← Matrix.mul_assoc P,
    h, Matrix.smul_mul, Matrix.mul_assoc]

/-- The single twisted residue arrow for forming the quotient by NZ. -/
theorem residueMap : ResidueMap Y j := by
  let Z := boundary Y j
  let e := Equiv.punitProd I
  let f : ((Panel.tate 2 H ((1 : ℕ) : ℤ)).tensor Z.V).Map Z.V :=
    { β := Y.c.N * basisMap ℚ e
      dR := pulledResidue j Y.V * basisMap H.A e
      ar := by
        intro x y r
        simp only [Panel.tensor_toRail, HodgeSystem.tensor_toArithmeticSystem,
          ArithmeticSystem.tensor_tr, glTens_val]
        rw [Matrix.map_mul, basisMap_map, tate_ar x y r 1, pow_one]
        exact twist_square (transport Y j x y r)
      morph := by
        intro s
        apply isHom_of_intertwine
        intro t
        simp only [Panel.tensor_toRail, HodgeSystem.tensor_fiber, MHS.tens_action, glTens_val]
        rw [Matrix.map_mul, basisMap_map]
        rw [tate_action s 1 t, pow_one]
        exact (twist_square (hodge Y j s t)).symm
      comm := by
        intro s
        simp only [Panel.tensor_P, glTens_val]
        rw [Matrix.map_mul, Matrix.map_mul, basisMap_map, basisMap_map, tate_period s 1, pow_one]
        exact twist_square (periods Y j s) }
  refine ⟨⟨f, rfl, rfl⟩, ?_⟩
  change _ * (0 ⊗ₖ 1 + 1 ⊗ₖ Y.c.N) = Y.c.N * _
  rw [zero_kronecker, zero_add]
  have u := leftUnit 1 Y.c.N
  rw [one_smul, one_smul] at u
  rw [Matrix.mul_assoc, u]

omit [Tangent.Current] [Fintype I] [DecidableEq I] in
private lemma line_zero {A : Type} [Zero A] (M : Matrix I I A) :
    line M = 0 ↔ M = 0 := by
  refine ⟨fun h => Matrix.ext fun u v => ?_, fun h => h ▸ rfl⟩
  exact congrFun (congrFun h (u,v)) ()

attribute [local instance] Clarity.holds

/-- Vanishing of any residue power agrees in the Betti and de Rham
coordinates over every field specialization of the chart. -/
theorem power_zero_iff {K : Type} [Field K] (ψ : H.A →+* K) (m : ℕ) :
    ((pulledResidue j Y.V).map ψ) ^ m = 0 ↔ Y.c.N ^ m = 0 := by
  obtain ⟨f,hb,hd⟩ := (column Y j m).panel
  have e : f.dR.map ψ = line (((pulledResidue j Y.V).map ψ) ^ m) := by
    rw [hd, map_line, Matrix.map_pow]
  rw [← line_zero, ← line_zero (Y.c.N ^ m), ← hb, ← e]
  constructor
  · intro h
    have z : f = 0 := f.rankFacts.ext_dR ψ 0
      (by rw [h, Panel.Map.zero_dR, Matrix.map_zero _ (map_zero _)])
    rw [z, Panel.Map.zero_β]
  · intro h
    have z : f = 0 := f.rankFacts.ext 0 h
    rw [z, Panel.Map.zero_dR, Matrix.map_zero _ (map_zero _)]

/-- Sum the two arrows using the two ordered projections. -/
theorem paired (n : ℕ) :
    (source H n).LogPanelMap (endomorphisms (boundary Y j))
      (pair Y.c.N n) (columns (pulledResidue j Y.V) n) := by
  obtain ⟨f,hf,df⟩ := (column Y j n).panel
  obtain ⟨g,hg,dg⟩ := (column Y j (n+1)).panel
  let A := Panel.tate 2 H (n : ℤ)
  let B := Panel.tate 2 H ((n+1 : ℕ) : ℤ)
  refine ⟨⟨f.comp (.fst A B) + g.comp (.snd A B), ?_, ?_⟩, ?_⟩
  · rw [pair, ← hf, ← hg]
    rfl
  · rw [columns, ← df, ← dg]
    rfl
  · change pair Y.c.N n * 0 =
      (Y.c.N ⊗ₖ 1 + 1 ⊗ₖ (-Y.c.Nᵀ)) * pair Y.c.N n
    rw [Matrix.mul_zero, pair, Matrix.mul_add, ← Matrix.mul_assoc, commutator,
      ← Matrix.mul_assoc, commutator, Matrix.zero_mul, Matrix.zero_mul, add_zero]

omit [Tangent.Current] in
private lemma highest (N : Matrix I I ℚ) (nz : N ≠ 0) (nil : IsNilpotent N) :
    ∃ n : ℕ, N^(n+1) ≠ 0 ∧ N^(n+1+1) = 0 := by
  by_contra! h
  obtain ⟨m,e⟩ := nil
  have g (r : ℕ) : N^(r+1) ≠ 0 := by
    induction r with
    | zero => rwa [pow_one]
    | succ r ih => exact h r ih
  exact g m (pow_eq_zero_of_le (by omega) e)

/-- The two highest nonzero powers of the actual detector residue give
a single injective pair, valid at every field specialization. -/
theorem topPair : TopPair Y j := by
  intro nz
  obtain ⟨n,h,z⟩ := highest _ nz Y.c.nil
  refine ⟨n,h,z,paired Y j n,pair_injective h z,?_⟩
  intro K _ ψ
  have nh := mt (power_zero_iff Y j ψ (n+1)).mp h
  have zh := (power_zero_iff Y j ψ (n+1+1)).mpr z
  refine ⟨?_, nh, zh, pair_injective nh zh⟩
  simp only [columns, pair, Matrix.map_add _ (_root_.map_add ψ), Matrix.map_mul,
    map_line, Matrix.map_pow, map_matFst, map_matSnd]

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.Tate
