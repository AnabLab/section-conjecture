import SectionConjecture.LogBound.SeedEstimates.DetectorFactor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Rescaling
import OAI.NumberTheory.Transcendence.Groups.Hodge.WeightGrading
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison
import SectionConjecture.LogBound.SeedCategory.DetectorPair
import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Logarithms

/-!
# Recovering one ordinary detector from its paired input

For #2721, #3672, trperiod 1129–1155. Use the three arrows of OAI
FormalDetection/DualFactor.lean, `RealizationRules.peelF`, in the actual
Betti and de Rham coordinates of the detector. This recovers its active arm
before specialization. Its logarithm can still be nonzero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization MatrixApprox
open scoped LaurentSeries Kronecker

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
  {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H) (i : Starts X)

/-- The logarithmic panel at this pullback, before taking coinvariants. -/
def panel (w : DetectorData X Y) (f : Pass H X.X.H) : LogPanel H n :=
  ⟨(Y.c.panel.pull w.j).pull f, Y.c.N, Y.c.nil⟩

/-- Pull back along the dual of the detector's central quotient. -/
def restrict (w : DetectorData X Y) (f : Pass H X.X.H) :
    Arrow H.A (FI.of (n.α × X.X.n.α)) (FI.of (n.α × n.α)) :=
  ⟨(1 : Matrix n n H.A) ⊗ₖ (w.π.dR.map f.ψ)ᵀ, (1 : Matrix n n ℚ) ⊗ₖ w.π.βᵀ⟩

/-- Project by the dual of the unit inclusion. -/
def project (n : FI) (f : Pass H X.X.H) (i : Starts X) :
    Arrow H.A (FI.of (n.α × X.X.n.α)) (FI.of (n.α × Unit)) :=
  ⟨(1 : Matrix n n H.A) ⊗ₖ (i.dR.map f.ψ)ᵀ, (1 : Matrix n n ℚ) ⊗ₖ i.βᵀ⟩

/-- The last arrow returns to the original ordered coordinates. -/
def unitor (H : Hall) (n : FI) : Arrow H.A (FI.of (n.α × Unit)) n :=
  ⟨basisMap H.A (Equiv.prodPUnit n.α), basisMap ℚ (Equiv.prodPUnit n.α)⟩

/-- Both factors use the return of the same detector on the same chart. -/
def shot (w : DetectorData X Y) (f : Pass H X.X.H) (p : EmbeddingReturn H) :
    PointComparison n :=
  Y.shot (w.give (p.pass f))

/-- The actual intermediate comparison after restricting the second factor. -/
def middle (w : DetectorData X Y) (f : Pass H X.X.H) (p : EmbeddingReturn H) :
    PointComparison (n.α × X.X.n.α) :=
  (shot w f p).tensor (p.shot (X.X.V.pull f)).dual

/-- The comparison before applying the right unitor. -/
def last (w : DetectorData X Y) (f : Pass H X.X.H) (p : EmbeddingReturn H) :
    PointComparison (n.α × Unit) :=
  (shot w f p).tensor PointComparison.unit.dual

/-- Agreement in the actual panels. The three arrows must commute with
the period matrices, dyadic transport, mixed Hodge structures and logarithms
at every marked return, with the stated ranks over the rationals. -/
structure Actions (w : DetectorData X Y) (f : Pass H X.X.H) (i : Starts X) : Prop where
  at_return (p : EmbeddingReturn H) : (panel w f).shot p = shot w f p
  projection : (panel w f).LogPanelMap (.plain (X.X.V.pull f)) w.π.β (w.π.dR.map f.ψ)
  inclusion : (LogPanel.plain (Panel.tate 2 H 0)).LogPanelMap
    (.plain (X.X.V.pull f)) i.β (i.dR.map f.ψ)
  first : (restrict w f).agrees (fun p => H.eval p.y) (middle w f)
    (fun p => (shot w f p).tensor (shot w f p).dual)
  mono : Function.Injective (restrict w f).betti.mulVec
  second : (project n f i).agrees (fun p => H.eval p.y) (middle w f) (last w f)
  epi : Function.Surjective (project n f i).betti.mulVec
  third : (unitor H n).agrees (fun p => H.eval p.y) (last w f) (shot w f)
  onto : Function.Surjective (unitor H n).betti.mulVec

variable {w f i} {a : Y.ι} {c : H.A}

/-- The actual family obtained by the three operations, in their prescribed order. -/
def Ray.recovered (r : Ray w f a c) (i : Starts X) (K : Type) [Field K] (ψ : H.A →+* K) :
    ModuleFlag K⸨X⸩ n :=
  let F := r.input.flag K ψ
  let D := F.comap (castL ((restrict w f).dr.map ψ))
  let E := D.map (castL ((project n f i).dr.map ψ))
  E.map (castL ((unitor H n).dr.map ψ))

/-- The plan is specified down to its one paired occurrence and its three matrices. -/
def Ray.plan (r : Ray w f a c) (h : Actions w f i) :
    Plan (fun p : EmbeddingReturn H => H.eval p.y) n (shot w f) (r.recovered i) :=
  let A := Plan.fuel (φ := fun p : EmbeddingReturn H => H.eval p.y) r.input
  let B := Plan.comap A (restrict w f) h.first h.mono
  let C := Plan.map B (project n f i) h.second h.epi
  Plan.map C (unitor H n) h.third h.onto

/-- Second target. For the selected detector and unit inclusion, recover
the active flag at every marked specialization and at the embedded generic
field, with strict rational weights on this plan. A plain quotient by the
residue and scalar detection are further steps. -/
def peel (w : DetectorData X Y) (f : Pass H X.X.H) (i : Starts X) : Prop :=
  w.π.Epi → w.π.β * Y.c.N = 0 → i.Mono → Y.V.Adapts Y.g Y.e →
  ∃ h : Actions w f i, ∀ {a : Y.ι} {c : H.A} (r : Ray w f a c), r.Regular →
    (∃ W : ModuleFlag ℚ n, (r.plan h).Strict W) ∧
    ∀ (K : Type) [Field K] (ψ : H.A →+* K) (σ : K →+* ℂ) (z : H.Mark),
      σ.comp ψ = H.eval z → r.recovered i K ψ = (r.active K ψ).F

private theorem shot_eq (w : DetectorData X Y) (f : Pass H X.X.H) (p : EmbeddingReturn H) :
    (panel w f).shot p = shot w f p := by
  unfold panel LogPanel.shot shot DetectorData.give HodgeEstimate.shot
  rw [EmbeddingReturn.pass_shot, p.pass_shot]

private theorem projection (kill : w.π.β * Y.c.N = 0) (f : Pass H X.X.H) :
    (panel w f).LogPanelMap (.plain (X.X.V.pull f)) w.π.β (w.π.dR.map f.ψ) :=
  ⟨⟨w.π.pull f, rfl, rfl⟩, kill.trans (Matrix.zero_mul _).symm⟩

omit [Tangent.Current] in
private theorem inclusion (i : Starts X) (f : Pass H X.X.H) :
    (LogPanel.plain (Panel.tate 2 H 0)).LogPanelMap
      (.plain (X.X.V.pull f)) i.β (i.dR.map f.ψ) := by
  have hi : ∃ u : ((Panel.tate 2 X.X.H 0).pull f).Map (X.X.V.pull f),
      u.β = i.β ∧ u.dR = i.dR.map f.ψ := ⟨i.pull f, rfl, rfl⟩
  have e : (Panel.tate 2 X.X.H 0).pull f = Panel.tate 2 H 0 := by
    simp only [Panel.tate, Panel.pull_powers]
  rw [e] at hi
  exact ⟨hi, (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm⟩

private abbrev target (X : SystemData) (f : Pass H X.X.H) :=
  LogPanel.plain (X.X.V.pull f)

private abbrev one (H : Hall) := LogPanel.plain (Panel.tate 2 H 0)

omit [Tangent.Current] in
private theorem one_shot (p : EmbeddingReturn H) :
    (one H).shot p = PointComparison.unit := by
  unfold one LogPanel.plain LogPanel.shot
  rw [p.shot_unit]
  rfl

/-- The marked maps of the active test on any common refinement.
Only the two Betti ranks and the equation killing the residue enter. -/
theorem actions (f : Pass H X.X.H) (epi : w.π.Epi)
    (kill : w.π.β * Y.c.N = 0) (mono : i.Mono) : Actions w f i := by
  have hp := projection kill f
  have hi := inclusion i f
  let Z := panel w f
  refine ⟨shot_eq w f, hp, hi, ?_, minj_kronecker minj_one (minj_transpose.mpr epi),
    ?_, msurj_kronecker msurj_one (msurj_transpose.mpr mono),
    ?_, (mbij_basisMap _).2⟩
  · intro p
    have h := (pairedPanel_map Z hp).agree p
    rw [pairedPanel_shot, pairedPanel_shot] at h
    dsimp only
    unfold middle
    rw [← shot_eq]
    exact h
  · intro p
    have h := (pairedPanel_map Z hi).agree p
    rw [pairedPanel_shot, pairedPanel_shot, one_shot] at h
    unfold middle last
    rw [← shot_eq]
    exact h
  · intro p
    have h := (pairedPanel_unit Z).agree p
    rw [pairedPanel_shot, one_shot] at h
    unfold last
    rw [← shot_eq]
    exact h

/-- The actual intermediate weight flags come from the three Betti maps.
All three strictness identities hold on the whole set of marked returns. -/
theorem Ray.strict (r : Ray w f a c) (h : Actions w f i) :
    ∃ W : ModuleFlag ℚ n, (r.plan h).Strict W := by
  let Z := panel w f
  let D := pairedPanel Z Z
  let B := pairedPanel Z (target X f)
  let C := pairedPanel Z (one H)
  let W₀ : ModuleFlag ℚ (n.α × n.α) := fun k => (D.V.fiber H.zero).rationalWeight (-k)
  let W₁ := W₀.comap (restrict w f).betti
  let W₂ := W₁.map (project n f i).betti
  let W₃ := W₂.map (unitor H n).betti
  have e₀ (s : H.Mark) : W₀.vecScale (Rat.castHom ℂ) = D.weight s := by
    funext k
    exact ((D.V.fiber H.zero).vecSpan_rationalWeight (-k)).trans
      (congrFun (D.V.weight H.zero s) (-k))
  have e₁ (s : H.Mark) : W₁.vecScale (Rat.castHom ℂ) = B.weight s := by
    dsimp only [W₁]
    rw [ModuleFlag.scale_comap, e₀]
    exact ((pairedPanel_map Z h.projection).mono h.mono s).2
  have e₂ (s : H.Mark) : W₂.vecScale (Rat.castHom ℂ) = C.weight s := by
    dsimp only [W₂]
    rw [ModuleFlag.scale_map, e₁]
    exact ((pairedPanel_map Z h.inclusion).epi h.epi s).2
  have e₃ (s : H.Mark) : W₃.vecScale (Rat.castHom ℂ) = Z.weight s := by
    dsimp only [W₃]
    rw [ModuleFlag.scale_map, e₂]
    exact ((pairedPanel_unit Z).epi h.onto s).2
  refine ⟨W₃, ?_, W₂, ⟨?_, W₁, ⟨?_, W₀, ?_, rfl⟩, rfl⟩, rfl⟩
  · intro p k
    rw [← h.at_return]
    exact congrFun (e₃ p.y) k
  · intro p k
    have eq : C.shot p = last w f p := by
      rw [show C = pairedPanel Z (one H) from rfl, pairedPanel_shot, one_shot, last, ← h.at_return]
    rw [← eq]
    exact congrFun (e₂ p.y) k
  · intro p k
    have eq : B.shot p = middle w f p := by
      rw [show B = pairedPanel Z (target X f) from rfl, pairedPanel_shot, middle, ← h.at_return]
      rfl
    rw [← eq]
    exact congrFun (e₁ p.y) k
  · intro p k
    have eq : D.shot p = r.input.shot p := by
      rw [show D = pairedPanel Z Z from rfl, pairedPanel_shot]
      change ((panel w f).shot p).tensor ((panel w f).shot p).dual = _
      rw [h.at_return]
      rfl
    rw [← eq]
    exact congrFun (e₀ p.y) k

omit [Tangent.Current] in
private theorem one_flag (s : H.Mark) : (one H).panelFlag s = ModuleFlag.jump 0 := by
  funext j
  simp only [one, LogPanel.plain, LogPanel.panelFlag, Panel.drape, Panel.tate, Panel.powers_P,
    neg_zero, zpow_zero, map_one, inv_one, glSub_eq_map, Units.val_one, Panel.powers_toRail,
    HodgeSystem.powers_fiber, MHS.step_F]
  simp [stepF, ModuleFlag.jump]

private def center (w : DetectorData X Y) (f : Pass H X.X.H) : Matrix n n H.A :=
  Y.g.map (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ))

private theorem panel_center (ad : Y.V.Adapts Y.g Y.e) (s : H.Mark)
    (hu : IsUnit ((center w f).map (H.eval s))) :
    (panel w f).panelFlag s = framed ((center w f).map (H.eval s)) Y.e := by
  let z := w.j.lift (f.lift s)
  have e : (center w f).map (H.eval s) = Y.g.map (Y.B.base.pt (Y.B.D.loc z)) := by
    ext a b
    change _ = Y.B.D.eval (w.j.lift (f.lift s)) (Y.B.base.ψ (Y.g a b))
    rw [Pass.eval_lift, Pass.eval_lift]
    rfl
  rw [e] at hu ⊢
  funext j
  change glSub (Y.c.P z)⁻¹ ((Y.c.fiber z).F j) = _
  rw [Y.c.F, ad _ hu, glSub_inv, OrderIso.symm_apply_eq, glSub_eq_map]
  rfl

variable {K : Type} [Field K] (ψ : H.A →+* K)

private theorem center_jump (r : Ray w f a c) (reg : r.Regular)
    (h : Actions w f i) (ad : Y.V.Adapts Y.g Y.e) (epi : w.π.Epi) (mono : i.Mono)
    (σ : K →+* ℂ) (s : H.Mark) (hs : σ.comp ψ = H.eval s) :
    ((framed ((center w f).map ψ) Y.e).map ((w.π.dR.map f.ψ).map ψ)).comap
      ((i.dR.map f.ψ).map ψ) = ModuleFlag.jump 0 := by
  have co : (idle w f ℂ (H.eval s)).G.map PowerSeries.constantCoeff =
      (center w f).map (H.eval s) := by
    ext
    simp only [idle, center, Matrix.map_apply, RingHom.comp_apply, PowerSeries.constantCoeff_C]
  have reg₀ : IsUnit ((center w f).map (H.eval s)) := by
    rw [← co]
    exact (reg ℂ (H.eval s)).2.unit.map PowerSeries.constantCoeff.mapMatrix
  have spec {J L : Type} (A : Matrix J L H.A) : (A.map ψ).map σ = A.map (H.eval s) := by
    rw [← hs]
    rfl
  apply ModuleFlag.scale_injective σ
  rw [ModuleFlag.scale_comap, ModuleFlag.scale_map, ModuleFlag.scale_frame, spec, spec, spec,
    ← panel_center ad s reg₀, (h.projection.epi epi s).1, (h.inclusion.mono mono s).1,
    one_flag, scale_jump]

attribute [local instance] Clarity.holds

/-- On any field embedding giving a marked evaluation the three specified
arrows recover exactly the active Laurent flag. -/
theorem Ray.recovered_eq (r : Ray w f a c) (reg : r.Regular)
    (h : Actions w f i) (ad : Y.V.Adapts Y.g Y.e) (epi : w.π.Epi) (mono : i.Mono)
    (σ : K →+* ℂ) (s : H.Mark) (hs : σ.comp ψ = H.eval s) :
    r.recovered i K ψ = (r.active K ψ).F := by
  let : CharZero K := charZero_of_injective_ringHom (ψ.comp (algebraMap ℚ H.A)).injective
  have surj : Function.Surjective ((w.π.dR.map f.ψ).map ψ).mulVec :=
    (w.π.dR_surj (ψ.comp f.ψ)).mp epi
  have eq : ((idle w f K ψ).F.map (castL ((w.π.dR.map f.ψ).map ψ))).comap
      (castL ((i.dR.map f.ψ).map ψ)) = ModuleFlag.jump 0 := by
    have ce : (idle w f K ψ).F =
        (framed ((center w f).map ψ) Y.e).vecScale (algebraMap K K⸨X⸩) :=
      (idle w f K ψ).idle rfl (g := (center w f).map ψ) rfl
    rw [ce, castL, castL, ← ModuleFlag.scale_map, ← ModuleFlag.scale_comap,
      center_jump ψ r reg h ad epi mono σ s hs, scale_jump]
  change (((((r.active K ψ).F.tensor (dualF (idle w f K ψ).F)).comap
    (castL ((restrict w f).dr.map ψ))).map (castL ((project n f i).dr.map ψ))).map
      (castL ((unitor H n).dr.map ψ))) = _
  simp only [restrict, project, unitor, castL, map_kron, basisMap_map, transpose_map,
    Matrix.map_one _ (map_zero _) (map_one _)]
  exact remove_dual (reg K ψ).2.good (reg K ψ).1.good.anti
    ((surjective_mulVec_map_iff ..).mpr surj) eq

/-- Recovery on the actual common chart, using no additional choice of frames. -/
theorem peel_detector (w : DetectorData X Y) (f : Pass H X.X.H) (i : Starts X) :
    peel w f i := by
  intro epi kill mono ad
  have h := actions f epi kill mono
  refine ⟨h, fun r reg => ⟨r.strict h, ?_⟩⟩
  intro K _ ψ σ s hs
  exact r.recovered_eq ψ reg h ad epi mono σ s hs

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
