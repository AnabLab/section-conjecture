import SectionConjecture.LogBound.CurveAnchor.Ray
import SectionConjecture.LogBound.CurveAnchor.Projection

/-!
# The Hom comparison on arbitrary marked rays

Two logarithmic sectors can use the same ray with different units.
The quotient comparison sees the difference of their limiting
logarithms and the two limiting regular factors. The rational
corrections are the actual marking changes on a final interval.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open Filter Matrix
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {H U J K : Hall} {e : Edge H.A U.A} {x : H.Pt}
    {V : Panel 2 J n} {W : Panel 2 K m}

/-- A marked sector with the residue in the Betti frame. -/
structure LogSector (V : Panel 2 J n) where
  mark : ℂ → J.Mark
  cont : ∀ᶠ z in high, ContinuousAt mark z
  N : Matrix n n ℂ
  square : N * N = 0
  reg : ℂ → Matrix n n ℂ
  C : GL n ℂ
  limit : Tendsto reg high (𝓝 C.val)
  period : ∀ᶠ z in high, (V.P (mark z)).val = (1 + z • N) * reg z

namespace LogSector

variable (A : LogSector V) (a : MarkedRay U e x.toRingHom)
    (f : Pass U J) (w : I → ℂ) (c : ℂ)

/-- The sector covers the pullback of this ray with the specified
choice of a logarithm at the face. -/
structure Covers : Prop where
  cont : Continuous w
  value : w 0 = Complex.exp c
  loc : ∀ᶠ i in 𝓝[>] (0 : I),
    J.loc (f.lift (a.lift i)) = J.loc (A.mark (rayLog a w c i))

/-- The matrix on the final interval is an actual rational dock. -/
def Changes (B : GL n ℚ) : Prop :=
  ∀ᶠ i in 𝓝[>] (0 : I), ∃ d,
    V.shift (f.lift (a.lift i)) (A.mark (rayLog a w c i)) d = B

/-- Express the marked periods along this ray in the given logarithmic frame. -/
theorem correct (h : A.Covers a f w c) :
    ∃ B : GL n ℚ, A.Changes a f w c B ∧
      ∀ᶠ i in 𝓝[>] (0 : I),
        (GeneralLinearGroup.map (algebraMap ℚ ℂ) B * V.P (f.lift (a.lift i))).val =
          (1 + rayLog a w c i • A.N) * A.reg (rayLog a w c i) := by
  obtain ⟨B, hb⟩ := change_on_ray a w c h.cont h.value f V A.mark A.cont h.loc
  have hz := (rayLog_properties a w c h.cont h.value).2.1
  refine ⟨B, hb.mono fun i hi => hi.1, ?_⟩
  filter_upwards [hb, hz.eventually A.period] with i hi he using hi.2.symm.trans he

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (D : LogSector W)
  (g : Pass U K) (u : I → ℂ) (d : ℂ)

/-- One pair of rational marking changes gives the limit for every
Hom column, without restricting the winding of the original ray. -/
theorem compare (h₁ : A.Covers a f w c) (h₂ : D.Covers a g u d)
    (Q : Matrix n m ℂ →ₗ[ℂ] F)
    (kill : ∀ Z, Q (A.N * Z) = Q (Z * D.N)) :
    ∃ (B : GL n ℚ) (R : GL m ℚ), A.Changes a f w c B ∧ D.Changes a g u d R ∧
      ∀ X : Matrix n m ℂ,
      let Z := A.C.val * X * D.C.val⁻¹
      Tendsto (fun i => Q
        ((GeneralLinearGroup.map (algebraMap ℚ ℂ) B * V.P (f.lift (a.lift i))).val * X *
          (GeneralLinearGroup.map (algebraMap ℚ ℂ) R * W.P (g.lift (a.lift i)))⁻¹.val))
        (𝓝[>] 0) (𝓝 (Q Z + ((c - d) / (2 * Real.pi * Complex.I)) • Q (A.N * Z))) := by
  obtain ⟨B, hb, he⟩ := A.correct a f w c h₁
  obtain ⟨R, hr, hj⟩ := D.correct a g u d h₂
  refine ⟨B, R, hb, hr, fun X => ?_⟩
  have hc := (rayLog_properties a w c h₁.cont h₁.value).2.1
  have hd := (rayLog_properties a u d h₂.cont h₂.value).2.1
  exact hom_limit Q A.N D.N A.square D.square kill
    (fun i => GeneralLinearGroup.map (algebraMap ℚ ℂ) B * V.P (f.lift (a.lift i)))
    (fun i => GeneralLinearGroup.map (algebraMap ℚ ℂ) R * W.P (g.lift (a.lift i)))
    (A.reg ∘ rayLog a w c) (D.reg ∘ rayLog a u d) (rayLog a w c) (rayLog a u d)
    he hj (A.limit.comp hc) (D.limit.comp hd) D.C.isUnit
    (difference a u d w c h₂.cont h₁.cont h₂.value h₁.value) X

end LogSector
end SectionConjecture.LogBound.CurveAnchor
