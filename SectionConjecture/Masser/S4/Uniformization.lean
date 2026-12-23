import SectionConjecture.Masser.S6.Hilbert
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-!
# S4a. Theta uniformization of an embedded complex abelian variety

A complex abelian variety `E ⊆ ℙ^σ` is `ℂ^g/Λ`, and the homogeneous coordinates of the
embedding pull back to entire functions `θ : ℂ^g → ℂ^σ` without common zeros (theta
functions for the line bundle `O(1)|_E`) satisfying
`exp(-c(1+|z|²)) ≤ |θ(z)| ≤ exp(c(1+|z|²))` (Masser 1984, §2 and Lemma 9).

References: Mumford, *Abelian Varieties*, §1–3 (complex tori, Appell–Humbert); Birkenhake–
Lange, *Complex Abelian Varieties*, Ch. 1–3 (Thm 2.2.3 Appell–Humbert, §3.2 canonical
factors, Prop. 3.3.5); Lang, *Introduction to Algebraic and Abelian Functions*, Ch. VI;
Masser 1984 Lemma 9 (from the functional equation and absence of common zeros).
Route: `E` is a compact connected complex Lie group ⇒ `exp : Lie(E) → E` surjective
homomorphism with lattice kernel; `H¹(ℂ^g, 𝒪^*)`-triviality (or Appell–Humbert) for the
pulled-back `O(1)`; growth from the factor of automorphy `exp(π H(z,ω) + …)`.
An algebraic alternative for the upper
bound: define `θ(2z) = Dup(θ(z))` by the duplication polynomials (needs `[2]^*O(1)`
cut out by forms of degree 4) — the lower bound then still needs the functional equation.

**Model form.** openai/math proves most of uniformization for scheme models
(`exp`, lattice, Appell–Humbert theta frames, `AGp.fromCommOver`). So S4a is stated for an
embedded `E` with an algebraic model (`ProjGroup.HasModel`): an OAI abelian variety
`A : AGp (Sp k)`, a complex point `s` of the base, sections `t` generating a line bundle,
and `e : A.pt s ≃+ E.G` under which `E.ι` is given by the coordinates `t`. The deliverable is
`exists_uniformization_of_model`; `exists_uniformization` follows.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Masser

noncomputable section

variable {σ : Type} [Fintype σ]

/-- Theta uniformization of an embedded abelian variety (Masser 1984, §2). -/
structure Uniformization (E : ProjGroup σ) where
  /-- The dimension. -/
  g : ℕ
  /-- The exponential map `ℂ^g → E`. -/
  exp : (Fin g → ℂ) →+ E.G
  surjective : Function.Surjective exp
  /-- Theta functions: homogeneous coordinates of `exp`. -/
  θ : (Fin g → ℂ) → σ → ℂ
  entire : ∀ i, Differentiable ℂ fun z => θ z i
  ne_zero : ∀ z, θ z ≠ 0
  coords : ∀ z, PS.mk (θ z) (ne_zero z) = E.ι (exp z)
  growth : ∃ c : ℝ, ∀ z, ‖θ z‖ ≤ Real.exp (c * (1 + ‖z‖ ^ 2)) ∧
    Real.exp (-(c * (1 + ‖z‖ ^ 2))) ≤ ‖θ z‖
  /-- The period lattice `ker exp` is cocompact … -/
  cocompact : ∃ c : ℝ, ∀ z, ∃ ω ∈ exp.ker, ‖z - ω‖ ≤ c
  /-- … and discrete. -/
  discrete : ∃ ε : ℝ, 0 < ε ∧ ∀ ω ∈ exp.ker, ω ≠ 0 → ε ≤ ‖ω‖

section Lemmas

variable {k : Type} [Field k] {A : AGp (Sp k)} {s : (Sp k).pt ℂ} {L : A.alg.X.Line}

/-- The Gaussian of a theta frame grows at most quadratically. -/
theorem exists_abs_g_le (T : A.Theta s L) {n : ℕ} (b : (Fin n → ℂ) →L[ℂ] A.Lie s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |T.g (b z)| ≤ K * ‖z‖ ^ 2 := by
  have hc : Continuous fun z => T.g (b z) := T.continuous_g.comp b.continuous
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [AGp.Theta.g]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : (((‖z‖ : ℝ) : ℂ)⁻¹ • z) ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hz' : z = ((‖z‖ : ℝ) : ℂ) • (((‖z‖ : ℝ) : ℂ)⁻¹ • z) := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
  have h1 := hK _ hu
  rw [Real.norm_eq_abs] at h1
  rw [hz', map_smul, T.g_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_mul,
    abs_of_pos (by positivity), ← hz', mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (by positivity)

/-- Translating by an element of a subgroup does not change the distance to it. -/
theorem infDist_add_mem {V : Type*} [NormedAddCommGroup V] (K : AddSubgroup V) (x : V)
    {v : V} (hv : v ∈ K) : Metric.infDist (x + v) K = Metric.infDist x K := by
  have himg : (fun y => y + v) '' (K : Set V) = K := by
    ext y
    refine ⟨?_, fun hy => ⟨y - v, K.sub_mem hy hv, sub_add_cancel y v⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact K.add_mem hy hv
  calc Metric.infDist (x + v) K
      = Metric.infDist ((fun y => y + v) x) ((fun y => y + v) '' (K : Set V)) := by rw [himg]
    _ = Metric.infDist x K := Metric.infDist_image (isometry_add_right v)

end Lemmas

open AGp in
/-- Uniformization of an embedded group with an algebraic model (proof of
`exists_uniformization_of_model`). -/
theorem Proofs.exists_uniformization_of_model {σ : Type} [Fintype σ] (E : ProjGroup σ)
    {k : Type} [Field k] (A : AGp (Sp k)) (hA : A.AbVar) (s : (Sp k).pt ℂ)
    {L : A.alg.X.Line} {t : σ → A.alg.X.Raw} (ht : L.Generates t)
    (e : A.pt s ≃+ E.G)
    (he : ∀ x : A.pt s, ∃ h : (fun i => x.val.eval (t i)) ≠ 0,
      E.ι (e x) = PS.mk (fun i => x.val.eval (t i)) h) :
    ∃ U : Uniformization E, U.g = Module.finrank ℂ (A.Lie s) := by
  have := AGp.ExpTheory.assembled
  have := AGp.AppellTheory.assembled
  have := hA.compact s
  have : FiniteDimensional ℂ (A.Lie s) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  set n := Module.finrank ℂ (A.Lie s)
  let b : (Fin n → ℂ) ≃L[ℂ] A.Lie s :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [n])).toContinuousLinearEquiv
  let T := hA.theta s L
  let vec : A.Lie s → σ → ℂ := fun w i => T.ratio (t i) w
  have hvec_cont : Continuous vec := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun w => (T.hol_ratio (ht.reg i) w).continuousAt
  -- the ratio vector is the coordinate vector divided by the frame
  have hvec (w : A.Lie s) : vec w = ((T.p w : ℂ)⁻¹) • fun i => (A.exp s w).val.eval (t i) := by
    funext i
    simp only [vec, Theta.ratio, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hvec_ne (w : A.Lie s) : vec w ≠ 0 := by
    obtain ⟨h0, -⟩ := he (A.exp s w)
    rw [hvec w]
    exact smul_ne_zero (inv_ne_zero (Units.ne_zero _)) h0
  -- the periodic function `‖θ‖ exp g`
  let F : A.Lie s → ℝ := fun w => ‖vec w‖ * Real.exp (T.g w)
  have hF_per (w : A.Lie s) (v : A.lattice s) : F (w + v) = F w := by
    have hexp : A.exp s (w + v) = A.exp s w := by
      rw [map_add, mem_lattice.mp v.property, add_zero]
    have hshift := T.g_shift w v v.property
    have hg : T.g (w + v) = T.g w - logU (T.p w) + logU (T.p (w + v)) := by linarith
    simp only [F]
    rw [hvec, hvec w, hexp, norm_smul, norm_smul, hg, Real.exp_add, Real.exp_sub, exp_logU,
      exp_logU, norm_inv, norm_inv]
    have h1 : ‖((T.p w : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
    have h2 : ‖((T.p (w + v) : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
    field_simp
  have hF_cont : Continuous F := (hvec_cont.norm).mul T.continuous_g.rexp
  have hF_cpt : IsCompact (Set.range F) := isCompact_periodic hF_cont hF_per
  obtain ⟨m, ⟨w₀, rfl⟩, hm⟩ := hF_cpt.exists_isLeast (Set.range_nonempty F)
  have hm_pos : 0 < F w₀ := mul_pos (norm_pos_iff.mpr (hvec_ne w₀)) (Real.exp_pos _)
  -- the upper bound
  obtain ⟨C, hC0, hCb⟩ : ∃ C : ℝ, 0 < C ∧ ∀ w, ‖vec w‖ * Real.exp (T.g w) ≤ C := by
    choose C hC using fun i => T.bound_ratio hA (ht.reg i)
    refine ⟨∑ i, |C i| + 1, by positivity, fun w => ?_⟩
    have : ‖vec w‖ ≤ (∑ i, |C i| + 1) * Real.exp (-T.g w) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have h := hC i w
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      refine h.trans ((le_abs_self _).trans ?_)
      have := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j))
        (Finset.mem_univ i)
      linarith
    calc ‖vec w‖ * Real.exp (T.g w)
        ≤ (∑ i, |C i| + 1) * Real.exp (-T.g w) * Real.exp (T.g w) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = ∑ i, |C i| + 1 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
  obtain ⟨K, hK0, hK⟩ := exists_abs_g_le T b.toContinuousLinearMap
  -- the exponential in coordinates
  let ex : (Fin n → ℂ) →+ E.G :=
    e.toAddMonoidHom.comp ((A.exp s).comp b.toLinearEquiv.toAddMonoidHom)
  have hex (z : Fin n → ℂ) : ex z = e (A.exp s (b z)) := rfl
  have hker (z : Fin n → ℂ) : ex z = 0 ↔ b z ∈ A.lattice s := by
    rw [hex, mem_lattice, AddEquiv.map_eq_zero_iff]
  let c : ℝ := max K (max (Real.log C) (-Real.log (F w₀)))
  refine ⟨{
    g := n
    exp := ex
    surjective := (e.surjective.comp (hA.toGood.exp_surjective s)).comp b.surjective
    θ := fun z => vec (b z)
    entire := fun i z =>
      ((T.hol_ratio (ht.reg i) (b z)).analyticAt.differentiableAt).comp z
        (b.differentiableAt (𝕜 := ℂ))
    ne_zero := fun z => hvec_ne (b z)
    coords := fun z => by
      obtain ⟨h0, h1⟩ := he (A.exp s (b z))
      rw [hex, h1]
      exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨(T.p (b z))⁻¹, by
        rw [hvec (b z), Units.smul_def, Units.val_inv_eq_inv_val]⟩
    growth := ⟨c, fun z => ⟨?_, ?_⟩⟩
    cocompact := ?_
    discrete := ?_ }, rfl⟩
  · -- upper bound
    have h1 := hCb (b z)
    have hg := hK z
    have hθ : ‖vec (b z)‖ ≤ C * Real.exp (-T.g (b z)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact h1
    refine hθ.trans ?_
    rw [← Real.exp_log hC0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc1 : Real.log C ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have hc2 : K ≤ c := le_max_left _ _
    have : -T.g (b z) ≤ K * ‖z‖ ^ 2 := (neg_le_abs _).trans hg
    nlinarith [sq_nonneg ‖z‖]
  · -- lower bound
    have h1 : F w₀ ≤ F (b z) := hm ⟨b z, rfl⟩
    have hg := hK z
    have hθ : F w₀ * Real.exp (-T.g (b z)) ≤ ‖vec (b z)‖ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact h1
    refine le_trans ?_ hθ
    rw [← Real.exp_log hm_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc1 : -Real.log (F w₀) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have hc2 : K ≤ c := le_max_left _ _
    have : T.g (b z) ≤ K * ‖z‖ ^ 2 := (le_abs_self _).trans hg
    nlinarith [sq_nonneg ‖z‖]
  · -- the kernel is cocompact
    let D : A.Lie s → ℝ := fun w => Metric.infDist (b.symm w) (ex.ker : Set (Fin n → ℂ))
    have hD_cont : Continuous D :=
      (Metric.continuous_infDist_pt _).comp b.symm.continuous
    have hD_per (w : A.Lie s) (v : A.lattice s) : D (w + v) = D w := by
      simp only [D, map_add]
      refine infDist_add_mem ex.ker _ ?_
      rw [AddMonoidHom.mem_ker, hker, ContinuousLinearEquiv.apply_symm_apply]
      exact v.property
    obtain ⟨B, hB⟩ := (isCompact_periodic hD_cont hD_per).bddAbove
    refine ⟨B + 1, fun z => ?_⟩
    have hz : Metric.infDist z (ex.ker : Set (Fin n → ℂ)) < B + 1 := by
      have := hB ⟨b z, rfl⟩
      simp only [D, ContinuousLinearEquiv.symm_apply_apply] at this
      linarith
    obtain ⟨ω, hω, hd⟩ := (Metric.infDist_lt_iff ⟨0, ex.ker.zero_mem⟩).mp hz
    exact ⟨ω, hω, by rw [← dist_eq_norm]; exact hd.le⟩
  · -- the kernel is discrete
    obtain ⟨V, hV, hV0⟩ : ∃ V : Set (A.Lie s), IsOpen V ∧
        V ∩ (A.lattice s : Set (A.Lie s)) = {0} := by
      have ho : IsOpen ({0} : Set (A.lattice s)) := isOpen_discrete _
      obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp ho
      refine ⟨V, hV, Set.Subset.antisymm ?_ ?_⟩
      · rintro x ⟨hxV, hxL⟩
        have : (⟨x, hxL⟩ : A.lattice s) ∈ Subtype.val ⁻¹' V := hxV
        rw [hpre] at this
        exact congrArg Subtype.val this
      · rintro x rfl
        refine ⟨?_, (A.lattice s).zero_mem⟩
        have : (0 : A.lattice s) ∈ ({0} : Set (A.lattice s)) := rfl
        rw [← hpre] at this
        exact this
    have h0 : (0 : A.Lie s) ∈ V := by
      have : (0 : A.Lie s) ∈ V ∩ (A.lattice s : Set (A.Lie s)) := by rw [hV0]; rfl
      exact this.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.preimage b.continuous) 0
      (by simpa using h0)
    refine ⟨ε, hε, fun ω hω hne => ?_⟩
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hb : b ω ∈ V ∩ (A.lattice s : Set (A.Lie s)) :=
      ⟨hball (by simpa using hlt), (hker ω).mp hω⟩
    rw [hV0] at hb
    exact hne (b.map_eq_zero_iff.mp hb)

theorem exists_uniformization_of_model (E : ProjGroup σ)
    {k : Type} [Field k] (A : AGp (Sp k)) (hA : A.AbVar) (s : (Sp k).pt ℂ)
    {L : A.alg.X.Line} {t : σ → A.alg.X.Raw} (ht : L.Generates t)
    (e : A.pt s ≃+ E.G)
    (he : ∀ x : A.pt s, ∃ h : (fun i => x.val.eval (t i)) ≠ 0,
      E.ι (e x) = PS.mk (fun i => x.val.eval (t i)) h) :
    ∃ U : Uniformization E, U.g = Module.finrank ℂ (A.Lie s) :=
  Proofs.exists_uniformization_of_model E A hA s ht e he

/-- `E` has an algebraic model: the data of `exists_uniformization_of_model`. -/
def ProjGroup.HasModel (E : ProjGroup σ) : Prop :=
  ∃ (k : Type) (_ : Field k) (A : AGp (Sp k)) (_ : A.AbVar) (s : (Sp k).pt ℂ)
    (L : A.alg.X.Line) (t : σ → A.alg.X.Raw) (_ : L.Generates t) (e : A.pt s ≃+ E.G),
    ∀ x : A.pt s, ∃ h : (fun i => x.val.eval (t i)) ≠ 0,
      E.ι (e x) = PS.mk (fun i => x.val.eval (t i)) h

theorem exists_uniformization (E : ProjGroup σ) (hE : E.HasModel) :
    Nonempty (Uniformization E) := by
  obtain ⟨k, _, A, hA, s, L, t, ht, e, he⟩ := hE
  obtain ⟨U, -⟩ := exists_uniformization_of_model E A hA s ht e he
  exact ⟨U⟩

end

end SectionConjecture.Masser
