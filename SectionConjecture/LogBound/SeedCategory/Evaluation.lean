import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import SectionConjecture.LogBound.SeedCategory.Fixed
import SectionConjecture.LogBound.SeedCategory.Recorded

/-!
# Reading a fixed family of differentials

Finitely many differentials are finite sums of terms a db, simultaneously.
An admissible plot reads the coefficients and derivatives in the same field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation
open Period Availability Nonstandard Transport GeometricDetection KaehlerDifferential

open OAI.NumberTheory.Transcendence.Groups (FI)

private lemma forms_induction {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Ω[R⁄ℚ]) (P : (ι → Ω[R⁄ℚ]) → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (term : ∀ a b : ι → R, P (fun i => a i • D ℚ R (b i))) : P ω := by
  classical
  have one (j : ι) (z : Ω[R⁄ℚ]) (a : ι → R) :
      P (fun i => if i = j then a i • z else 0) := by
    have h : z ∈ Submodule.span R (Set.range (D ℚ R)) := by
      rw [span_range_derivation]
      trivial
    induction h using Submodule.span_induction generalizing a with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      convert term (fun i => if i = j then a i else 0) (fun _ => b) using 1
      ext i
      split <;> simp
    | zero =>
      convert zero using 1
      ext i
      simp
    | add x y _ _ hx hy =>
      convert add _ _ (hx a) (hy a) using 1
      ext i
      by_cases h : i = j <;> simp [smul_add, h]
    | smul c y _ hy =>
      simpa only [mul_smul] using hy (fun i => a i * c)
  let f (j i : ι) := if i = j then ω j else 0
  have hf (j : ι) : P (f j) := by simpa [f] using one j (ω j) (fun _ => 1)
  have he : ω = ∑ j, f j := by ext i; simp [f, Finset.sum_apply]
  rw [he]
  exact Finset.sum_induction f P add zero (fun j _ => hf j)

/-- A single tangent stage evaluates any fixed finite family of one-forms
in its field. -/
theorem hit_fixed (X : SystemData) (hx : X.X.Good) {ι : Type} [Fintype ι]
    (ω : ι → Ω[X.X.H.A⁄ℚ]) :
    ∀ᵂ M, ∀ {S : Scale} {g : JumpContext S ☆X} {t : Test S ☆X},
      TangentStage S ☆X g.x g.j t → ∀ (δ : Turn S) (r : ★ι), ☆((⬡(t δ)).hit (ω r)) ∈ S.K := by
  refine forms_induction ω (fun u => ∀ᵂ M, ∀ {S : Scale} {g : JumpContext S ☆X} {t : Test S ☆X},
    TangentStage S ☆X g.x g.j t → ∀ (δ : Turn S) (r : ★ι), ☆((⬡(t δ)).hit (u r)) ∈ S.K)
    ?_ ?_ ?_
  · eventually M =>
    intro S g t _ δ r
    convert S.K.zero_mem using 1
    transfer
    exact map_zero _
  · intro a b ha hb
    eventually M =>
    intro S g t c δ r
    convert S.K.add_mem (‡ha c δ r) (‡hb c δ r) using 1
    transfer +merge
    exact map_add _ _ _
  · intro a b
    obtain ⟨l, hl⟩ := finite_program_depth X.X hx a
    obtain ⟨m, hm⟩ := finite_program_depth X.X hx b
    eventually M =>
    intro S g t c δ r
    obtain ⟨y, ey, -⟩ := ‡accepted c (‡(standard_fixed l)) ✧(a r) (by transfer; exact hl r)
    obtain ⟨z, -, ez⟩ := ‡accepted c (‡(standard_fixed m)) ✧(b r) (by transfer; exact hm r)
    have e := (‡through c δ).1
    convert S.K.mul_mem y.property (δ z).property using 1
    rw [← ey, ← ez]
    transfer +merge [e]
    simp only [LinearMap.map_smulₛₗ, smul_eq_mul, ← e, sight]

/-- One fixed panel in the root test family. Its comparison uses the same
field and the same picks. No extra velocity inputs are needed. -/
theorem compatible_fixed (X : SystemData) (hx : X.X.Good) {i : FI}
    (U : Panel 2 X.X.H i) (d w : i → ℤ) (su : U.Sound)
    (hW : ∀ s p, (U.fiber s).W p = std (-w) (-p))
    (hF : ∀ s, (U.fiber s).F = push (U.P s).val (std d)) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M] [Finite (Ix.E ☆i)]
      {S : Scale} [LocalComparison S.twist] {g : JumpContext S ☆X} {t : Test S ☆X}
      (_ : S.Pick), TangentStage S ☆X g.x g.j t →
      ∃ B : FilteredComparison S.diagram (Ix.E ☆i),
        Records (panelFamily (I := Ix.E ☆i) g t (fixedPanel X U) ✧d ✧w) B ∧
        CompatiblePanel g t (plain (fixedPanel X U)) B := by
  obtain ⟨n, hn⟩ := inScale_some d
  obtain ⟨m, hm⟩ := inScale_some w
  eventually M =>
  intro _ _ _ _ S _ g t p c
  let d₁ : iVec ℤ (Ix.E ☆i) := ✧d
  let w₁ : iVec ℤ (Ix.E ☆i) := ✧w
  obtain ⟨a, ha⟩ := ‡exists_dots (Ix.E ☆i) d₁ (‡(standard_fixed n))
    (by unfold d₁; transfer; exact hn)
  obtain ⟨b, hb⟩ := ‡exists_dots (Ix.E ☆i) w₁ (‡(standard_fixed m))
    (by unfold w₁; transfer; exact hm)
  have ht := ‡(hit_fixed X hx (Function.uncurry U.conn)) c
  obtain ⟨B, hr, h⟩ := ‡compatible_auxiliary g t (Ix.E ☆i) (fixedPanel X U) d₁ w₁ p
    (by unfold fixedPanel; transfer; exact su)
    (by unfold fixedPanel w₁; transfer; exact hW)
    (by unfold fixedPanel d₁; transfer; exact hF)
    (fun r => ⟨a r, b r, congrFun ha r, congrFun hb r⟩)
    (fun δ r s => by
      obtain ⟨rs, hrs⟩ : ∃ rs : ★(i.α × i.α),
          ☆(rs = (⬡(toIx (Ix.E ☆i) r), ⬡(toIx (Ix.E ☆i) s))) := by
        transfer
        exact ⟨_, rfl⟩
      convert ht δ rs using 1
      unfold fixedPanel
      transfer +merge [hrs]
      rw [hrs]
      rfl)
  exact ⟨B, hr, h⟩

end SectionConjecture.LogBound.SeedCategory
