import SectionConjecture.LogBound.MarkedCharts.CompactPlaces
import SectionConjecture.LogBound.MarkedCharts.AlgebraicOrigin

/-!
# Uniform control of the two lifted legs at every complex place

Use one local section on both legs. On each sheet, comparing both
points with the chosen centre of the neighbourhood costs twice the
initial tolerance. This allows the actual origin to vary with the place.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence Filter Topology

variable {k S E : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    [CommRing S] [CommRing E] [Algebra S E] [Module.Finite S E] [Algebra.Etale S E]

local notation "Pt" => Sol (algebraMap ℤ ℂ)

set_option maxHeartbeats 400000 in
theorem uniform_short_legs [iS : Algebra ℤ S] [iE : Algebra ℤ E]
    (χ : S →+* k) (F : Finset E) {δ : ℝ} (pos : 0 < δ) :
    ∃ (T : Finset S) (ε : ℝ), 0 < ε ∧ ∀ ψ : k →+* ℂ,
      ∃ V : Set (Pt S), IsOpen V ∧
      (∀ z : Pt S, (∀ a ∈ T, dist (z a) (ψ (χ a)) < ε) → z ∈ V) ∧
      ∀ (x : Pt E) (f g : C(unitInterval, V)),
        (f 0).val.toRingHom = ψ.comp χ → (∀ a, (f 1).val a = x (algebraMap S E a)) →
        (∀ a, (g 0).val a = x (algebraMap S E a)) →
        ∃ (y : Sol χ E) (p q : C(unitInterval, Pt E)),
          p 1 = x ∧ q 0 = x ∧ (∀ a, p 0 a = ψ (y a)) ∧
          ∀ t, (∀ a, p t (algebraMap S E a) = (f t).val a) ∧
            (∀ a, q t (algebraMap S E a) = (g t).val a) ∧
            ∀ b ∈ F, dist (p t b) (ψ (y b)) < δ ∧ dist (q t b) (ψ (y b)) < δ := by
  obtain rfl : Ring.toIntAlgebra S = iS := Subsingleton.elim _ _
  obtain rfl : Ring.toIntAlgebra E = iE := Subsingleton.elim _ _
  let test (y z : Pt E) := ∀ b ∈ F, dist (z b) (y b) < δ / 2
  have near (y : Pt E) : ∀ᶠ z in 𝓝 y, test y z := by
    have one (b : F) : ∀ᶠ z in 𝓝 y, dist (z b.val) (y b.val) < δ / 2 :=
      (Sol.continuous_apply b.val).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos pos))
    filter_upwards [eventually_all.mpr one] with z hz b hb
    exact hz ⟨b, hb⟩
  let o (j : Pt k) := complexPoint (j.toRingHom.comp χ)
  choose V ho op lift using fun j => fixed_sheets (Sol.isCoveringMap_restrict S) (o j)
    (Sol.finite_restrictFiber E (o j)) test (fun y _ => near y)
  obtain ⟨T, ε, hε, good⟩ := uniform_place_tests χ V op ho
  refine ⟨T, ε, hε, fun ψ => ?_⟩
  obtain ⟨j, ok⟩ := good ψ
  refine ⟨V j, op j, ok, fun x f g hf hx hg => ?_⟩
  have hx : (f 1).val = x.restrict S := Sol.ext hx
  have hg : (g 0).val = x.restrict S := Sol.ext hg
  obtain ⟨s, through, prop⟩ := lift j x (hx ▸ (f 1).property)
  have origin : (s (f 0)).toRingHom.comp (algebraMap S E) = ψ.comp χ :=
    (congrArg Sol.toRingHom (prop (f 0)).1).trans hf
  obtain ⟨y, hy⟩ := algebraic_origin χ ψ (s (f 0)).toRingHom origin
  have pass (z : V j) (hz : z.val = x.restrict S) : s z = x :=
    (congrArg s (Subtype.ext hz)).trans through
  have close (z : V j) (b : E) (hb : b ∈ F) : dist (s z b) (ψ (y b)) < δ := by
    rw [hy]
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add ((prop z).2 b hb) ((prop (f 0)).2 b hb)).trans_eq (add_halves _))
  exact ⟨y, s.comp f, s.comp g, pass _ hx, pass _ hg, fun a => (hy a).symm,
    fun t => ⟨fun a => DFunLike.congr_fun (prop (f t)).1 a,
      fun a => DFunLike.congr_fun (prop (g t)).1 a,
      fun b hb => ⟨close _ b hb, close _ b hb⟩⟩⟩

end SectionConjecture.LogBound.MarkedCharts

namespace SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback

open SAV AV Vertical OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {s : V.Normalized O} (P : U.Pullback s)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    {B : Type} [CommRing B]

local notation "Pt" => Sol (algebraMap ℤ ℂ)
local notation "Base" => Localization.Away P.d

set_option maxHeartbeats 400000 in
theorem uniform_short_leg_tests (ι : B →+* A) (test : Finset B) {δ : ℝ} (pos : 0 < δ) :
    ∃ (F : Finset Base) (ε : ℝ), 0 < ε ∧ ∀ ψ : k →+* ℂ,
      ∃ V : Set (Pt Base), IsOpen V ∧
      (∀ z : Pt Base, (∀ a ∈ F, dist (z a) (ψ (P.zeroPoint a)) < ε) → z ∈ V) ∧
      ∀ (x : Pt (P.Cover A)) (f g : C(unitInterval, V)),
        (f 0).val.toRingHom = ψ.comp P.zeroPoint → (f 1).val = x.restrict Base →
        (g 0).val = x.restrict Base →
        ∃ (x₀ : Sol U.centre.toRingHom A) (p q : C(unitInterval, Pt (P.Cover A))),
          p 1 = x ∧ q 0 = x ∧ (∀ a, p 0 (P.fromSpread A a) = ψ (x₀ a)) ∧
          ∀ t, (p t).restrict Base = (f t).val ∧ (q t).restrict Base = (g t).val ∧
            ∀ b ∈ test, dist (p t (P.fromSpread A (ι b))) (ψ (x₀ (ι b))) < δ ∧
              dist (q t (P.fromSpread A (ι b))) (ψ (x₀ (ι b))) < δ := by
  classical
  have : Module.Finite Base (P.Cover A) := P.finite A
  have : Algebra.Etale Base (P.Cover A) := P.etale A
  let e := (P.fromSpread A).comp ι
  obtain ⟨F, ε, pos', all⟩ := MarkedCharts.uniform_short_legs P.zeroPoint (test.image e) pos
  refine ⟨F, ε, pos', fun ψ => ?_⟩
  obtain ⟨V, op, near, lift⟩ := all ψ
  refine ⟨V, op, near, fun x f g hf hx hg => ?_⟩
  obtain ⟨y, p, q, hp, hq, start, small⟩ := lift x f g hf
    (fun a => DFunLike.congr_fun hx a) (fun a => DFunLike.congr_fun hg a)
  exact ⟨P.fibreEquiv A y, p, q, hp, hq, fun a => start (P.fromSpread A a),
    fun t => ⟨Sol.ext (small t).1, Sol.ext (small t).2.1,
      fun b hb => (small t).2.2 _ (Finset.mem_image_of_mem e hb)⟩⟩

end SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback
