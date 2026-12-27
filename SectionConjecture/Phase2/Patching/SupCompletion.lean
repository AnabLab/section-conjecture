import SectionConjecture.Standard.RigidGluing
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.UniformRing

/-!
# Completions for a supremum of multiplicative seminorms

The affinoid algebras used in the gluing step of §3 (`prop:patching`) of *The p-adic section
conjecture* (6 October 2026) are completions of rings of rational functions for the supremum over a
set of points (`Standard.IsSupCompletion`). We construct these completions, extend homomorphisms and
points to them, and compute the norm from the extended points.
-/

namespace SectionConjecture.Phase2

open Standard UniformSpace
open scoped Topology

/-- A ring homomorphism that is continuous for the seminorm induced by a dense homomorphism to a
normed ring extends to that ring, if the target is complete. -/
theorem exists_extend_of_denseRange {R A T : Type} [CommRing R] [NormedCommRing A]
    [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T] [CompleteSpace T]
    [T2Space T] {f : R →+* A} (hf : DenseRange f) (g : R →+* T)
    (hg : ∀ s ∈ 𝓝 (0 : T), ∃ ε > 0, ∀ x, ‖f x‖ < ε → g x ∈ s) :
    ∃ G : A →+* T, Continuous G ∧ ∀ x, G (f x) = g x := by
  let : UniformSpace R := UniformSpace.comap f inferInstance
  have hu : IsUniformInducing f := ⟨rfl⟩
  have : IsUniformAddGroup R := hu.isUniformAddGroup f
  have hc : UniformContinuous g := by
    apply uniformContinuous_of_continuousAt_zero g
    intro s hs
    rw [map_zero] at hs
    obtain ⟨ε, hε, h⟩ := hg s hs
    rw [Filter.mem_map, hu.isInducing.nhds_eq_comap, map_zero]
    exact ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ h x (by simpa using hx)⟩
  exact ⟨IsDenseInducing.extendRingHom hu hf hc,
    (uniformContinuous_uniformly_extend hu hf hc).continuous,
    fun x ↦ IsDenseInducing.extend_eq (hu.isDenseInducing hf) hc.continuous x⟩

section

variable {R : Type} [CommRing R] {Φ : Set (MulRingSeminorm R)}

/-- The completion for a pointwise bounded set of multiplicative seminorms exists. -/
theorem exists_isSupCompletion (hb : ∀ x, BddAbove ((fun φ : MulRingSeminorm R ↦ φ x) '' Φ)) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : CompleteSpace A) (f : R →+* A),
      IsSupCompletion Φ f := by
  let N (x : R) : ℝ := sSup (insert 0 ((fun φ : MulRingSeminorm R ↦ φ x) '' Φ))
  have hlub (x : R) : IsLUB (insert 0 ((fun φ : MulRingSeminorm R ↦ φ x) '' Φ)) (N x) :=
    isLUB_csSup (Set.insert_nonempty _ _) ((hb x).insert 0)
  have h0 (x : R) : 0 ≤ N x := (hlub x).1 (Set.mem_insert _ _)
  have hle {φ : MulRingSeminorm R} (hφ : φ ∈ Φ) (x : R) : φ x ≤ N x :=
    (hlub x).1 (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩)
  have hN {x : R} {c : ℝ} (hc : 0 ≤ c) (h : ∀ φ ∈ Φ, φ x ≤ c) : N x ≤ c := by
    refine (hlub x).2 ?_
    rintro _ (rfl | ⟨φ, hφ, rfl⟩)
    exacts [hc, h φ hφ]
  let S : RingSeminorm R :=
    { toFun := N
      map_zero' := le_antisymm (hN le_rfl fun φ _ ↦ (map_zero φ).le) (h0 0)
      add_le' := fun x y ↦ hN (add_nonneg (h0 x) (h0 y)) fun φ hφ ↦
        (map_add_le_add φ x y).trans (add_le_add (hle hφ x) (hle hφ y))
      neg' := fun x ↦ le_antisymm
        (hN (h0 x) fun φ hφ ↦ (map_neg_eq_map φ x).le.trans (hle hφ x))
        (hN (h0 (-x)) fun φ hφ ↦ (map_neg_eq_map φ x).ge.trans (hle hφ (-x)))
      mul_le' := fun x y ↦ hN (mul_nonneg (h0 x) (h0 y)) fun φ hφ ↦
        (map_mul φ x y).le.trans
          (mul_le_mul (hle hφ x) (hle hφ y) (apply_nonneg φ y) (h0 x)) }
  let : SeminormedCommRing R := { S.toSeminormedRing with mul_comm := mul_comm }
  refine ⟨Completion R, inferInstance, inferInstance, Completion.coeRingHom,
    Completion.denseRange_coe, fun x ↦ ?_⟩
  have : ‖(Completion.coeRingHom x : Completion R)‖ = N x := Completion.norm_coe x
  rw [this]
  exact hlub x

variable {A : Type} [NormedCommRing A] {f : R →+* A}

/-- Each defining seminorm is bounded by the supremum norm on the image of the original ring. -/
theorem _root_.SectionConjecture.Standard.IsSupCompletion.le_norm (h : IsSupCompletion Φ f)
    {φ : MulRingSeminorm R} (hφ : φ ∈ Φ) (x : R) : φ x ≤ ‖f x‖ :=
  (h.isLUB_norm x).1 (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩)

/-- A nonnegative common bound for the defining seminorms bounds the norm in the completion. -/
theorem _root_.SectionConjecture.Standard.IsSupCompletion.norm_le (h : IsSupCompletion Φ f)
    {x : R} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ φ ∈ Φ, φ x ≤ c) : ‖f x‖ ≤ c := by
  refine (h.isLUB_norm x).2 ?_
  rintro _ (rfl | ⟨φ, hφ, rfl⟩)
  exacts [hc, hx φ hφ]

/-- A multiplicative seminorm bounded by the norm of a dense subring extends to the completion. -/
theorem exists_seminorm_extension (hf : DenseRange f) (φ : MulRingSeminorm R)
    (hφ : ∀ x, φ x ≤ ‖f x‖) :
    ∃ ψ : MulRingSeminorm A, (∀ x, ψ (f x) = φ x) ∧ (∀ a, ψ a ≤ ‖a‖) ∧
      (IsNonarchimedean φ → IsNonarchimedean ψ) := by
  let : PseudoMetricSpace R := PseudoMetricSpace.induced f inferInstance
  have hu : IsUniformInducing f := ⟨rfl⟩
  have hd : IsDenseInducing f := hu.isDenseInducing hf
  have hc : UniformContinuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).uniformContinuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_sub_map_le_sub φ x y).trans ((hφ _).trans_eq ?_)
    rw [map_sub, ← dist_eq_norm]
    rfl
  let F : A → ℝ := hd.extend φ
  have hF : Continuous F := (uniformContinuous_uniformly_extend hu hf hc).continuous
  have he (x : R) : F (f x) = φ x := hd.extend_eq hc.continuous x
  have h0 (a : A) : 0 ≤ F a := by
    refine hf.induction_on a (isClosed_le continuous_const hF) fun x ↦ ?_
    rw [he]
    exact apply_nonneg φ x
  refine ⟨{ toFun := F
            map_zero' := by rw [← map_zero f, he, map_zero]
            map_one' := by rw [← map_one f, he, map_one]
            add_le' := fun a b ↦ ?_
            neg' := fun a ↦ ?_
            map_mul' := fun a b ↦ ?_ }, he, fun a ↦ ?_, fun hn a b ↦ ?_⟩
  · refine hf.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) a b
    rw [← map_add, he, he, he]
    exact map_add_le_add φ x y
  · refine hf.induction_on a (isClosed_eq (by fun_prop) hF) fun x ↦ ?_
    rw [← map_neg, he, he, map_neg_eq_map]
  · change F (a * b) = F a * F b
    refine hf.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) a b
    rw [← map_mul, he, he, he, map_mul]
  · change F a ≤ ‖a‖
    refine hf.induction_on a (isClosed_le hF (by fun_prop)) fun x ↦ ?_
    rw [he]
    exact hφ x
  · change F (a + b) ≤ max (F a) (F b)
    refine hf.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) a b
    rw [← map_add, he, he, he]
    exact hn x y

/-- The norm of a completion for a supremum of seminorms is tested on the extended points. -/
theorem _root_.SectionConjecture.Standard.IsSupCompletion.norm_le_of_extension
    (h : IsSupCompletion Φ f) {a : A} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ φ ∈ Φ, ∀ ψ : MulRingSeminorm A, (∀ x, ψ (f x) = φ x) → (∀ b, ψ b ≤ ‖b‖) →
      (IsNonarchimedean φ → IsNonarchimedean ψ) → ψ a ≤ c) : ‖a‖ ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x, hx⟩ := h.denseRange.exists_dist_lt a (half_pos hε)
  rw [dist_eq_norm] at hx
  have h1 : ‖f x‖ ≤ c + ε / 2 := h.norm_le (by positivity) fun φ hφ ↦ by
    obtain ⟨ψ, h1, h2, h3⟩ := exists_seminorm_extension h.denseRange φ (h.le_norm hφ)
    rw [← h1]
    have h4 : ψ (f x) ≤ ψ a + ψ (f x - a) := by
      simpa using map_add_le_add ψ a (f x - a)
    have h5 : ψ (f x - a) ≤ ε / 2 := (h2 _).trans (by rw [norm_sub_rev]; exact hx.le)
    linarith [ha φ hφ ψ h1 h2 h3]
  have h2 : ‖a‖ ≤ ‖f x‖ + ‖a - f x‖ := by simpa using norm_add_le (f x) (a - f x)
  linarith

end

end SectionConjecture.Phase2
