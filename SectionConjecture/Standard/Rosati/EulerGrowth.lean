import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SerreVanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Euler characteristics of ample twists

These estimates apply to the possibly nonreduced divisor in the Rosati positivity argument
of Milne, *Abelian Varieties*, Theorem 17.3, used for the real homomorphism calculus in §2
of *The Abelian Zilber–Pink Conjecture*.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- Serre vanishing identifies the Euler characteristic of a high twist with its `h⁰`. -/
private theorem eventually_euler_eq_h_zero (π : X ⟶ Sp k) [IsProper π]
    (L N : X.Line) (hL : L.IsAmple) :
    ∀ᶠ m : ℕ in atTop, (L ^ m * N).euler π = ((L ^ m * N).toMod.h π 0 : ℤ) := by
  filter_upwards [N.fp.eventually_acyclic_nat π hL] with m hm
  rw [LineBundle.euler, LineBundle.toMod_mul, ModSh.euler_of_acyclic π hm]

/-- Multiplying by all the generators of `D` embeds the sections of `M` into a product
of copies of the sections of `D * M`. -/
private theorem h_zero_le_of_generates (π : X ⟶ Sp k) [IsProper π]
    (M : X.Line) {D : X.Line} {ι : Type} [Fintype ι] {s : ι → X.Raw} (hs : D.Generates s) :
    M.toMod.h π 0 ≤ Fintype.card ι * (D * M).toMod.h π 0 := by
  let := Module.compHom M.toMod.Sections π.spSections
  let := Module.compHom (D * M).toMod.Sections π.spSections
  have := (D * M).fp.finite_sections π
  let f (i : ι) := (M.toMod.smulMap _ (hs.reg i)).sections
  let F : M.toMod.Sections →ₗ[k] (ι → (D * M).toMod.Sections) :=
    { toFun := fun a i => f i a
      map_add' := fun a b => funext fun i => map_add (f i) a b
      map_smul' := fun c a => funext fun i => map_smul (f i) (π.spSections c) a }
  have hF : Function.Injective F := by
    intro a b hab
    ext x ⟨⟩
    obtain ⟨i, hi⟩ := hs.exists_isUnit x
    exact hi.mul_right_inj.mp (congrArg (fun v => v i x ()) hab)
  have h := LinearMap.finrank_le_finrank_of_injective hF
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ModSh.finrank_sections, ModSh.finrank_sections] at h

variable [Nonempty X] (π : X ⟶ Sp k) [IsProper π]

/-- On a nonempty proper scheme, high ample twists of a line bundle have positive
Euler characteristic. -/
theorem eventually_pos_euler_twist (L N : X.Line) (hL : L.IsAmple) :
    ∀ᶠ m : ℕ in atTop, 0 < (L ^ m * N).euler π := by
  filter_upwards [eventually_euler_eq_h_zero π L N hL,
    hL.eventually_globallyGenerated_mul N] with m he hg
  rw [he, Int.natCast_pos, Nat.pos_iff_ne_zero, Ne, (L ^ m * N).fp.h_zero_eq_zero_iff π,
    not_subsingleton_iff_nontrivial, LineBundle.nontrivial_sections_iff]
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨s, hs, hu⟩ := hg x
  exact ⟨s, hs, fun h => hu.ne_zero (congrFun h x)⟩

/-- For large `m`, the Euler characteristic of `B ^ m * N` is positive and bounded by
a fixed multiple of that of `L ^ (t * m) * N` for a fixed positive `t`. -/
theorem eventually_le_euler_twist (L B N : X.Line) (hL : L.IsAmple) (hB : B.IsAmple) :
    ∃ t c : ℕ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, 0 < (B ^ m * N).euler π ∧
      (B ^ m * N).euler π ≤ (c : ℤ) * (L ^ (t * m) * N).euler π := by
  obtain ⟨t, ht, hg⟩ := ((eventually_gt_atTop 0).and
    (hL.eventually_globallyGenerated_mul B⁻¹)).exists
  have := hL.compactSpace
  obtain ⟨ι, _, s, hs⟩ := hg.exists_generates
  let := Fintype.ofFinite ι
  refine ⟨t, Fintype.card ι, ht, ?_⟩
  filter_upwards [eventually_pos_euler_twist π B N hB, eventually_euler_eq_h_zero π B N hB,
    eventually_euler_eq_h_zero π (L ^ t) N (hL.pow ht)] with m hp h₁ h₂
  refine ⟨hp, ?_⟩
  rw [pow_mul, h₁, h₂]
  have h := h_zero_le_of_generates π (B ^ m * N) (hs.pow m)
  rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel_left] at h
  exact_mod_cast h

end SectionConjecture.Standard.Rosati
