import SectionConjecture.LogBound.Equations.Slice
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Central jets for Lemma 17.1 (`lem:table`)

The arc substitution on point and time jets uses the Taylor series of
one arc. The polynomial coefficient lift is computed with separate
Lie variables before evaluating those variables in the point jets.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial
open scoped BigOperators

noncomputable section

/-- The order `< n + 1` jet algebra in the time displacement. -/
abbrev TimeJet (n : ℕ) :=
  PowerSeries ℂ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ (n + 1)}

namespace TimeJet

/-- Truncate the formal time series. -/
abbrev project (n : ℕ) : PowerSeries ℂ →ₐ[ℂ] TimeJet n := Ideal.Quotient.mkₐ ℂ _

/-- Coefficients strictly below the truncation order descend to time jets. -/
def coeff (n : ℕ) (j : Fin (n + 1)) : TimeJet n →ₗ[ℂ] ℂ :=
  ((Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ (n + 1)}).restrictScalars ℂ).liftQ
    (PowerSeries.coeff j.val) fun _ hx =>
      PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hx) j.val j.isLt

@[simp] theorem coeff_project (n : ℕ) (j : Fin (n + 1)) (f : PowerSeries ℂ) :
    coeff n j (project n f) = PowerSeries.coeff j.val f := rfl

/-- Include a time jet in the joint space, with its constant in the point factor. -/
def inJoint (σ : Type) (n : ℕ) : TimeJet n →ₗ[ℂ] Ambient.Joint σ n where
  toFun f := (coeff n 0 f • (1 : Ambient.Space ℂ σ (n + 1)), fun j => coeff n j.succ f)
  map_add' f g := by
    apply Prod.ext
    · simp [add_smul]
    · funext j
      exact (coeff n j.succ).map_add f g
  map_smul' c f := by
    apply Prod.ext
    · simp [smul_smul]
    · funext j
      exact (coeff n j.succ).map_smul c f

@[simp] theorem inJoint_constant (σ : Type) (n : ℕ) (c : ℂ) :
    inJoint σ n (algebraMap ℂ (TimeJet n) c) =
      (c • (1 : Ambient.Space ℂ σ (n + 1)), 0) := by
  apply Prod.ext
  · change coeff n 0 (project n (PowerSeries.C c)) • _ = _
    simp only [coeff_project, PowerSeries.coeff_C, Fin.val_zero, ite_true]
  · funext j
    change coeff n j.succ (project n (PowerSeries.C c)) = 0
    rw [coeff_project]
    exact PowerSeries.coeff_C_of_ne_zero j.val.succ_ne_zero

/-- All time columns lie in the time summand of the joint space. -/
theorem inJoint_mem_time (σ : Type) (n : ℕ) (f : TimeJet n) :
    inJoint σ n f ∈ Ambient.time σ n := by
  apply Submodule.mem_prod.mpr
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), trivial⟩

end TimeJet

/-- Substitution by the arc on the genuine jet algebra; the residue
condition means that the arc passes through the specified centre. -/
structure JetArc (σ : Type) (n : ℕ) where
  project : Ambient.Space ℂ σ (n + 1) →ₐ[ℂ] TimeJet n
  centered : (TimeJet.coeff n 0).comp project.toLinearMap = (Ambient.constant σ n).toLinearMap

namespace JetArc

variable {σ : Type} {n : ℕ}

private theorem series_kills (n : ℕ) (f : σ → PowerSeries ℂ)
    (hf : ∀ j, PowerSeries.constantCoeff (f j) = 0) (p : MvPolynomial σ ℂ)
    (hp : p ∈ (idealOfVars σ ℂ) ^ (n + 1)) :
    TimeJet.project n (aeval f p) = 0 := by
  let ev : MvPolynomial σ ℂ →+* PowerSeries ℂ := (aeval f).toRingHom
  have hbase : Ideal.map ev (idealOfVars σ ℂ) ≤
      Ideal.span {(PowerSeries.X : PowerSeries ℂ)} :=
    Equations.Jet.map_variables _ f fun j =>
      Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr (hf j))
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono hbase
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem ev hp

/-- A single formal arc through the centre gives the substitution at every order. -/
def ofSeries (n : ℕ) (f : σ → PowerSeries ℂ)
    (hf : ∀ j, PowerSeries.constantCoeff (f j) = 0) : JetArc σ n where
  project := Ideal.Quotient.liftₐ _ ((TimeJet.project n).comp (aeval f)) (series_kills n f hf)
  centered := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ ((idealOfVars σ ℂ) ^ (n + 1)) x
    change PowerSeries.coeff 0 (aeval f p) = aeval (0 : σ → ℂ) p
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    let ct : PowerSeries ℂ →ₐ[ℂ] ℂ :=
      { PowerSeries.constantCoeff with
        commutes' := fun c => by simp }
    change ct (aeval f p) = _
    rw [comp_aeval_apply]
    exact congrArg (fun u : σ → ℂ => aeval u p) (funext hf)

/-- The point-to-time substitution used by `Ranks.Smooth`. -/
def arc (a : JetArc σ n) : Ambient.Arc σ n where
  positive := LinearMap.pi fun j => (TimeJet.coeff n j.succ).comp a.project.toLinearMap
  constants := by
    ext j
    change TimeJet.coeff n j.succ (a.project 1) = 0
    rw [map_one]
    change TimeJet.coeff n j.succ (TimeJet.project n 1) = 0
    simp only [TimeJet.coeff_project, PowerSeries.coeff_one, Fin.val_succ, Nat.succ_ne_zero,
      ite_false]

/-- The positive coefficients of the time jet are the actual Taylor coefficients. -/
theorem ofSeries_positive (n : ℕ) (f : σ → PowerSeries ℂ)
    (hf : ∀ j, PowerSeries.constantCoeff (f j) = 0) (p : MvPolynomial σ ℂ) (j : Fin n) :
    (ofSeries n f hf).arc.positive (Ambient.proj ℂ σ (n + 1) p) j =
      PowerSeries.coeff (j.val + 1) (aeval f p) := rfl

/-- The common point column, with no positive time coefficients. -/
def pointColumn (x : Ambient.Space ℂ σ (n + 1)) : Ambient.Joint σ n := (x, 0)

theorem pointColumn_mem (x : Ambient.Space ℂ σ (n + 1)) :
    pointColumn x ∈ Ambient.point σ n :=
  Submodule.mem_prod.mpr ⟨trivial, Submodule.zero_mem _⟩

/-- The `Joint` representation consists of the two indicated summands. -/
theorem point_sup_time (σ : Type) (n : ℕ) :
    Ambient.point σ n ⊔ Ambient.time σ n = ⊤ := by
  simp [Ambient.point, Ambient.time]

/-- An equation or point monomial on the common list. -/
def polynomialColumn (center : σ → ℂ) (p : MvPolynomial σ ℂ) : Ambient.Joint σ n :=
  pointColumn (Ambient.taylor (n + 1) center p)

/-- A time power at the specified time centre. -/
def timePower (σ : Type) (n : ℕ) (θ : ℂ) (j : ℕ) : Ambient.Joint σ n :=
  TimeJet.inJoint σ n (TimeJet.project n ((PowerSeries.X + PowerSeries.C θ) ^ j))

/-- The extra constant input C. It shares the constant column with P. -/
def constantColumn (σ : Type) (n : ℕ) (c : ℂ) : Ambient.Joint σ n :=
  pointColumn (algebraMap ℂ (Ambient.Space ℂ σ (n + 1)) c)

/-- The time correction of any joint column, obtained by substituting the arc. -/
def timeCorrection (a : JetArc σ n) : Ambient.Joint σ n →ₗ[ℂ] Ambient.Joint σ n :=
  (Ambient.time σ n).subtype.comp a.arc.substitute

@[simp] theorem timeCorrection_point (a : JetArc σ n) (x : Ambient.Space ℂ σ (n + 1)) :
    a.timeCorrection (pointColumn x) = TimeJet.inJoint σ n (a.project x) := by
  have hc := LinearMap.congr_fun a.centered x
  change (Ambient.constant σ n x • (1 : Ambient.Space ℂ σ (n + 1)),
    a.arc.positive x + 0) = _
  rw [add_zero]
  exact Prod.ext (congrArg (fun c : ℂ => c • (1 : Ambient.Space ℂ σ (n + 1))) hc.symm) rfl

@[simp] theorem timeCorrection_time (a : JetArc σ n) (f : TimeJet n) :
    a.timeCorrection (TimeJet.inJoint σ n f) = TimeJet.inJoint σ n f :=
  congrArg Subtype.val (a.arc.fixed ⟨_, TimeJet.inJoint_mem_time σ n f⟩)

/-- The corrected equation or input column on the arc. The correction
is the effect of N with coefficient minus the coefficient on X. -/
def graphColumn (a : JetArc σ n) : Ambient.Joint σ n →ₗ[ℂ] Ambient.Joint σ n :=
  LinearMap.id - a.timeCorrection

/-- The cancellation in G occurs before counting the rank. -/
theorem graphColumn_vanish (a : JetArc σ n) (x : Ambient.Joint σ n) :
    a.timeCorrection (a.graphColumn x) = 0 := by
  change a.timeCorrection (x - a.timeCorrection x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val (a.arc.fixed (a.arc.substitute x))).symm

/-- At each smooth jet order, these corrected columns belong to the
kernel whose dimension in Lemma 17.1 is xᵢ − 1. -/
theorem graphColumn_mem_vanish (a : JetArc σ n) {ι τ : Type} [Fintype ι] [Finite σ]
    {h R : ℕ} {c : σ → ℂ} {g : τ → MvPolynomial σ ℂ}
    {E : Equations.Relations.System ℂ ι h} {z : ι → ℂ}
    (F : Ambient.Change (n + 1) c g E z) (he : E.At z) (hr : n + 1 ≤ R)
    (x : Ambient.Joint σ n) :
    a.graphColumn x ∈ (Ambient.smooth a.arc F he hr).slice.vanish := by
  change a.graphColumn x ∈ (Ambient.point σ n ⊔ Ambient.time σ n) ⊓ a.timeCorrection.ker
  rw [point_sup_time, top_inf_eq]
  exact LinearMap.mem_ker.mpr (a.graphColumn_vanish x)

end JetArc

/-- The logarithm and Lie coordinates of `eq:relative`, in the given
horizontal frame. The logarithm uses only the independent endpoint
coordinates, while the Lie entries are part of the full point tuple. -/
structure RelativeLog (σ ρ : Type) (n h : ℕ) where
  endpoint : Ambient.Space ℂ ρ (n + 1) →ₐ[ℂ] Ambient.Space ℂ σ (n + 1)
  log : Fin h → Ambient.Space ℂ ρ (n + 1)
  lie : Fin h → Ambient.Space ℂ σ (n + 1)
  inversePeriods : Matrix (Fin h) (Fin h) ℂ

namespace RelativeLog

variable {σ ρ : Type} {n h : ℕ}

/-- Include the endpoint jet algebra using the selected torus slots.
The selected Lie slots store 1 + Z, so the scalar Lie effect is Z. -/
def ofCoordinates (slots : (Fin h ⊕ Fin h) ↪ σ) (center : σ → ℂ)
    (log : Fin h → Ambient.Space ℂ (Fin h) (n + 1))
    (inversePeriods : Matrix (Fin h) (Fin h) ℂ) : RelativeLog σ (Fin h) n h where
  endpoint := Ideal.Quotient.liftₐ _
    (aeval fun j => Ambient.delta ℂ σ (n + 1) (slots (.inl j)))
    (Equations.Jet.vanish _ (Ambient.nilpotent ℂ σ (n + 1))
      fun j => Ambient.member ℂ σ (n + 1) (slots (.inl j)))
  log := log
  lie j := Ambient.coord (n + 1) center (slots (.inr j)) - 1
  inversePeriods := inversePeriods

variable (a : RelativeLog σ ρ n h)

/-- The entries of Ω⁻¹(log Y' − Z) in the point jet algebra. -/
def argument (j : Fin h) : Ambient.Space ℂ σ (n + 1) :=
  ∑ l, a.inversePeriods j l • (a.endpoint (a.log l) - a.lie l)

/-- Keep the Lie variables formal when taking the coefficient rows c_μ. -/
def rows : MvPolynomial (Fin h) ℂ →ₐ[ℂ]
    MvPolynomial (Fin h) (Ambient.Space ℂ ρ (n + 1)) :=
  aeval fun j => ∑ l, a.inversePeriods j l • (C (a.log l) - X l)

/-- `eq:substitute`: identifying the two coefficient systems and
multiplying their jets by the Lie monomials gives P evaluated at the
relative logarithm. -/
theorem substitute_rows (P : MvPolynomial (Fin h) ℂ) :
    aevalTower a.endpoint a.lie (a.rows P) = aeval a.argument P := by
  rw [rows, comp_aeval_apply]
  simp only [map_sum, map_smul, map_sub, aevalTower_C, aevalTower_X]
  rfl

/-- The sum of the coefficient jets with their Lie monomials is the
same expression after the invertible output row operation. -/
theorem substitute_sum (P : MvPolynomial (Fin h) ℂ) :
    ∑ μ ∈ (a.rows P).support,
      a.endpoint ((a.rows P).coeff μ) * ∏ j, a.lie j ^ μ j = aeval a.argument P :=
  (MvPolynomial.eval₂_eq' a.endpoint.toRingHom a.lie (a.rows P)).symm.trans
    (a.substitute_rows P)

/-- The degree-zero coefficient lifts in D_M,μ with every other entry zero. -/
theorem constant_lift (c : ℂ) (μ : Fin h →₀ ℕ) :
    (a.rows (C c)).coeff μ =
      if μ = 0 then algebraMap ℂ (Ambient.Space ℂ ρ (n + 1)) c else 0 := by
  classical
  rw [rows, aeval_C]
  change (C (algebraMap ℂ (Ambient.Space ℂ ρ (n + 1)) c)).coeff μ = _
  simp [MvPolynomial.coeff_C, eq_comm]

/-- At every order the constant line has the polynomial lift with D_M,0
constant and each other D_M,μ zero. -/
theorem constant_lift_polynomials (c : ℂ) (μ : Fin h →₀ ℕ) :
    Ambient.proj ℂ ρ (n + 1) (if μ = 0 then C c else 0) = (a.rows (C c)).coeff μ := by
  rw [a.constant_lift]
  split_ifs <;> simp [← MvPolynomial.algebraMap_eq]

/-- After elimination, the constant lift and C have the same jet effect. -/
theorem constant_effect (c : ℂ) :
    JetArc.pointColumn (aevalTower a.endpoint a.lie (a.rows (C c))) =
      JetArc.constantColumn σ n c := by
  simp [JetArc.constantColumn]

/-- On the arc the torsion-normalized logarithm of the endpoint equals
its Lie entry. `eq:graphlog` then sends every P to its constant
coefficient, so the hyperplane P(0) = 0 contributes no time effect. -/
theorem graphlog (b : JetArc σ n)
    (hpath : ∀ j, b.project (a.endpoint (a.log j)) = b.project (a.lie j))
    (P : MvPolynomial (Fin h) ℂ) :
    b.project (aeval a.argument P) = algebraMap ℂ (TimeJet n) (MvPolynomial.constantCoeff P) := by
  rw [comp_aeval_apply]
  have hz : (fun j => b.project (a.argument j)) = 0 := by
    funext j
    simp [argument, hpath]
  rw [hz, aeval_def]
  exact eval₂Hom_zero_apply _ P

/-- The P column for G vanishes under the joint arc substitution. -/
theorem period_vanish (b : JetArc σ n)
    (hpath : ∀ j, b.project (a.endpoint (a.log j)) = b.project (a.lie j))
    (P : MvPolynomial (Fin h) ℂ) (hP : MvPolynomial.constantCoeff P = 0) :
    b.timeCorrection (JetArc.pointColumn (aeval a.argument P)) = 0 := by
  simp only [JetArc.timeCorrection_point, a.graphlog b hpath P, hP, map_zero]

end RelativeLog

end
end SectionConjecture.LogBound.JointPlan.Centres
