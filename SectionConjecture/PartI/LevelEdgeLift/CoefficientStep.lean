import SectionConjecture.PartI.LevelPoitouTate
import SectionConjecture.PartI.LevelShapiro
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact

/-! Multiplication by `p` on the finite coefficients in draft §5, `splitglobal.tex` lines 362–369. -/

namespace SectionConjecture.LevelEdgeLim

open CategoryTheory TauCeti Foundations.HochschildSerre
open TauCeti.ContCohomology
open scoped Semidirect

noncomputable section

private abbrev zmodStep (p m : ℕ) : ZMod (p ^ m) →+ ZMod (p ^ (m + 1)) :=
  ZMod.mulCastHom p (pow_succ p m).symm

private theorem zmodStep_exact (p m : ℕ) (b : ZMod (p ^ (m + 1))) :
    ZMod.castHom (pow_dvd_pow p (show 1 ≤ m + 1 by omega)) (ZMod (p ^ 1)) b = 0 ↔
      ∃ a : ZMod (p ^ m), zmodStep p m a = b := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective b
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
  have he := ZMod.exact_mulCastHom_castHom p (pow_succ p m).symm (a : ZMod (p ^ (m + 1)))
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  exact he

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))

/-- The injection of the level `m` coefficients into level `m + 1` multiplies each lift by `p`. -/
def levelModStep (m : ℕ) : LevelMod p s χ H m →+[OuterPullback ρ] LevelMod p s χ H (m + 1) where
  toFun x := LevelMod.mk p s χ H (m + 1) fun y ↦ zmodStep p m (LevelMod.toFun p s χ H m x y)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' x x' := funext fun y ↦ map_add (zmodStep p m) (x y) (x' y)
  map_smul' g x := funext fun y ↦ by
    let t : ℤ_[p] := ((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p])
    let a := x ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • y)
    change zmodStep p m (PadicInt.toZModPow m t * a) =
      PadicInt.toZModPow (m + 1) t * zmodStep p m a
    rw [← PadicInt.cast_toZModPow m (m + 1) (Nat.le_succ m) t,
      ← ZMod.castHom_apply (h := pow_dvd_pow p (Nat.le_succ m))]
    exact ZMod.mulCastHom_castHom_mul p (pow_succ p m).symm (PadicInt.toZModPow (m + 1) t) a

omit [IsTopologicalGroup G] in
/-- Multiplication by `p` on the finite coefficients is injective into the next level. -/
theorem levelModStep_injective (m : ℕ) : Function.Injective (levelModStep p s χ H m) := by
  intro x y he
  exact funext fun a ↦ ZMod.mulCastHom_injective p (pow_succ p m).symm
    (Fact.out : p.Prime).ne_zero (congrFun he a)

omit [IsTopologicalGroup G] in
/-- The image of multiplication by `p` is the kernel of reduction modulo `p`. -/
theorem levelModStep_exact (m : ℕ) :
    Function.Exact (levelModStep p s χ H m)
      (levelModCastHom p s χ H (show 1 ≤ m + 1 by omega)) := by
  classical
  intro x
  constructor
  · intro hx
    have hy (a : Gamma ρ ⧸ H) : ∃ t : ZMod (p ^ m), zmodStep p m t = x a :=
      (zmodStep_exact p m (x a)).mp (congrFun hx a)
    choose y hy using hy
    exact ⟨LevelMod.mk p s χ H m y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun a ↦ (zmodStep_exact p m _).mpr ⟨y a, rfl⟩

omit [IsTopologicalGroup G] in
/-- Multiplication by `p` commutes with reduction of the exponent. -/
theorem levelModStep_cast {m n : ℕ} (h : m ≤ n) (x : LevelMod p s χ H n) :
    levelModCastHom p s χ H (Nat.succ_le_succ h) (levelModStep p s χ H n x) =
      levelModStep p s χ H m (levelModCastHom p s χ H h x) := by
  funext y
  change ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) (ZMod (p ^ (m + 1)))
      (zmodStep p n (x y)) =
    zmodStep p m (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (x y))
  exact ZMod.castHom_mulCastHom_eq_mulCastHom_castHom p (pow_succ p n).symm
    (pow_succ p m).symm (pow_dvd_pow p h) (pow_dvd_pow p (Nat.succ_le_succ h)) (x y)

end

noncomputable section

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- Invariants of the permutation module lift along every reduction. The twist is
trivial on the geometric kernel, so any section of the reduction on values preserves
invariance. This gives injectivity on geometric `H¹` for the step map in §5. -/
theorem lift_levelMod_invariant {m n : ℕ} (h : m ≤ n) (c : LevelMod p s χ H m)
    (hc : ∀ g : geomKernel ρ, g • c = c) :
    ∃ b : LevelMod p s χ H n, levelModCastHom p s χ H h b = c ∧
      ∀ g : geomKernel ρ, g • b = b := by
  obtain ⟨σ, hσ⟩ := (ZMod.castHom_surjective (pow_dvd_pow p h)).hasRightInverse
  let b := LevelMod.mk p s χ H n fun y ↦ σ (LevelMod.toFun p s χ H m c y)
  refine ⟨b, funext fun y ↦ hσ (LevelMod.toFun p s χ H m c y), ?_⟩
  intro g
  funext y
  have he := congrArg (fun z ↦ LevelMod.toFun p s χ H m z y) (hc g)
  change LevelMod.toFun p s χ H m ((g : OuterPullback ρ) • c) y = _ at he
  change LevelMod.toFun p s χ H n ((g : OuterPullback ρ) • b) y =
    LevelMod.toFun p s χ H n b y
  rw [LevelMod.smul_apply, proj_eq_one_of_mem_geomKernel, map_one, Units.val_one,
    map_one, one_mul] at he ⊢
  exact congrArg σ he

end

/-- A short exact sequence of discrete coefficients induces a left-exact sequence in degree one
when the projection is onto on invariants. This is the degree-one coefficient argument used for
the finite-level systems in draft §5, `splitglobal.tex` l.362–369. -/
theorem exact_explicitCoeff1 {G A B C : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C]
    (i : A →+[G] B) (r : B →+[G] C) (hi : Function.Injective i) (hr : Function.Surjective r)
    (hex : Function.Exact i r)
    (hlift : ∀ c : C, (∀ g : G, g • c = c) → ∃ b : B, r b = c ∧ ∀ g : G, g • b = b) :
    Function.Injective (explicitCoeff1 G A i continuous_of_discreteTopology) ∧
      Function.Exact (explicitCoeff1 G A i continuous_of_discreteTopology)
        (explicitCoeff1 G B r continuous_of_discreteTopology) := by
  let S : DiscreteShortExact G A B C :=
    { incl := i.toAddMonoidHom
      proj := r.toAddMonoidHom
      incl_equivariant := i.map_smul
      proj_equivariant := r.map_smul
      incl_injective := hi
      proj_surjective := hr
      exact := hex }
  have hδ (c : H0 G C) : S.explicitDelta0 c = 0 := by
    obtain ⟨b, hb, hfixed⟩ := hlift c ((FixedPoints.mem_addSubgroup G C (c : C)).mp c.2)
    apply AddMonoidHom.mem_ker.mp
    rw [← S.explicitLongExact_H0C]
    refine ⟨⟨b, (FixedPoints.mem_addSubgroup G B b).mpr hfixed⟩, Subtype.ext ?_⟩
    exact hb
  change Function.Injective (explicitCoeff1 G A S.inclDistribMulActionHom
      continuous_of_discreteTopology) ∧
    Function.Exact (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology)
      (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hm : x ∈ S.explicitDelta0.range := by
      rw [S.explicitLongExact_H1A]
      exact AddMonoidHom.mem_ker.mpr hx
    obtain ⟨c, hc⟩ := hm
    exact hc.symm.trans (hδ c)
  · intro b
    change b ∈ (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker ↔
      b ∈ (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range
    rw [S.explicitLongExact_H1B]

noncomputable section

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (H : Set (Gamma ρ)))

/-- Multiplication by `p` on the geometric coefficients, with codomain one level higher. -/
def edgeStep (m : ℕ) :
    (levelEdgeCoeffs p s χ H m hρ hχ hH).Hom (levelEdgeCoeffs p s χ H (m + 1) hρ hχ hH) :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := LevelMod.continuousSMul p s χ H (m + 1) hρ hχ hH
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonicalHom (geomKernel ρ) (levelModStep p s χ H m)

/-- The step map identifies the preceding geometric cohomology group with the kernel of
reduction to level one. Indeed, the projection on geometric invariants is onto. -/
theorem edgeStep_exact (m : ℕ) :
    Function.Injective (edgeStep p s χ H hρ hχ hH m).u ∧
    Function.Exact (edgeStep p s χ H hρ hχ hH m).u
      (levelEdgeCoeffsCast p s χ H hρ hχ hH (show 1 ≤ m + 1 by omega)).u := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := LevelMod.continuousSMul p s χ H (m + 1) hρ hχ hH
  have := LevelMod.continuousSMul p s χ H 1 hρ hχ hH
  let le : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le _)
  exact exact_explicitCoeff1
    (restrictHom (geomKernel ρ) (levelModStep p s χ H m))
    (restrictHom (geomKernel ρ) (levelModCastHom p s χ H le))
    (levelModStep_injective p s χ H m) (levelModCast_surjective p s χ H le)
    (levelModStep_exact p s χ H m) (lift_levelMod_invariant p s χ H le)

/-- The step maps on geometric cohomology commute with reduction. -/
theorem edgeStep_cast {m n : ℕ} (h : m ≤ n) (x : (levelEdgeCoeffs p s χ H n hρ hχ hH).V) :
    (levelEdgeCoeffsCast p s χ H hρ hχ hH (Nat.succ_le_succ h)).u
        ((edgeStep p s χ H hρ hχ hH n).u x) =
      (edgeStep p s χ H hρ hχ hH m).u ((levelEdgeCoeffsCast p s χ H hρ hχ hH h).u x) := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    exact congrArg QuotientAddGroup.mk
      (Subtype.ext (funext fun g ↦ levelModStep_cast p s χ H h (c.val g)))

end

end SectionConjecture.LevelEdgeLim
