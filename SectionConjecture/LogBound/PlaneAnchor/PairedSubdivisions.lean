import SectionConjecture.LogBound.PlaneAnchor.LoopIntegrals

/-!
# Subdivisions on a face chart and its reference ray

In C2.12–15 for trperiod, Lemma `lem:gen`, the two bases can differ.
The arc totals and the incidence matrix are shared. Use the second basis
at both endpoints of the same marked turn on the ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter PlaneTest
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped Topology unitInterval

local notation "φ" => algebraMap ℚ ℂ

variable {n X : Type} [Fintype n] [DecidableEq n] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}

/-- The subdivisions are taken in lattice bases chosen once on each
of the two charts. A turn on the ray starts at the specified mark. -/
structure PairedSubdivisions (P : PlaneChart S z f) (Z : MarkedPlane P.star.U.H n)
    (x : P.Y.Pt) (l : I → ℂ) (t : I → P.star.U.H.Mark)
    (round : I → P.star.U.H.Mark → Prop)
    (w : X → ℂ) (c : P.Y.Pt → X) (a₀ : X) (c₀ : I → X) where
  D : Matrix n n ℚ
  square : D * D = 0
  localRows : n → PeriodBlock n (c x) w a₀
  reference : n → PeriodBlock n a₀ w a₀
  matchFace : ∀ i j, (localRows i).total j a₀ = (reference i).total j a₀
  localBasis : Z.LoopCoordinates
  referenceBasis : Z.LoopCoordinates
  sheets : ∀ᶠ y in 𝓝 x, ∀ v, Puiseux.q v = w (c y) →
    ∃ s u, P.star.loc.pt (P.star.U.H.loc s) = y ∧
      localBasis.Turn Z localRows D (c y) v s u
  along : ∀ᶠ i in 𝓝[>] (0 : I), ∀ u, round i u →
    referenceBasis.Turn Z reference D (c₀ i) (l i) (t i) u

variable {Z : MarkedPlane P.star.U.H n}
    {x : P.Y.Pt} {l : I → ℂ} {t : I → P.star.U.H.Mark}
    {round : I → P.star.U.H.Mark → Prop}
    {w : X → ℂ} {c : P.Y.Pt → X} {a₀ : X} {c₀ : I → X}

/-- Cancel the constant change from the original marking to the basis
on the ray and then apply the prescribed change. -/
theorem PairedSubdivisions.blocks [BettiMarkingLaws] [Comparison]
    (b : P.PairedSubdivisions Z x l t round w c a₀ c₀)
    (V : Panel 2 P.star.U.H n) (per : ∀ s, (V.P s).val = Z.matrix s)
    (A : GL n ℚ) (N : Matrix n n ℚ)
    (turn : ∀ᶠ i in 𝓝[>] (0 : I), ∃ u, round i u ∧
      A.val.map φ * (V.P u).val = (1 + N.map φ) * (A.val.map φ * (V.P (t i)).val))
    (cont : Continuous c)
    (lim : Tendsto c₀ (𝓝[>] 0) (𝓝 a₀))
    (log : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q (l i) = w (c₀ i)) :
    Nonempty (P.PairedBlocks V x N l (fun i => A.val.map φ * (V.P (t i)).val) w c a₀ c₀) := by
  obtain ⟨R, hR⟩ := b.localBasis.turn_readings Z b.localRows
  obtain ⟨Q, hQ⟩ := b.referenceBasis.turn_readings Z b.reference
  refine ⟨⟨b.D, b.square, R, A * Q⁻¹, b.localRows, b.reference, b.matchFace, ?_, ?_⟩⟩
  · filter_upwards [b.sheets, (cont.tendsto x).eventually hR] with y hy read
    intro v hv
    obtain ⟨s, u, loc, pair⟩ := hy v hv
    obtain ⟨h, -, h'⟩ := read v hv _ s u pair
    rw [← per] at h
    exact ⟨s, loc, h, h'.trans (congrArg (_ * ·) h.symm)⟩
  · have cancel (s : P.star.U.H.Mark) :
        (A * Q⁻¹).val.map φ * (Q.val.map φ * Z.matrix s) = A.val.map φ * (V.P s).val := by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, per]
    filter_upwards [b.along, turn, lim.eventually hQ, log] with i hi ht read hq
    obtain ⟨u, hu, action⟩ := ht
    obtain ⟨h, h', first⟩ := read _ hq _ _ _ (hi u hu)
    refine ⟨first, ?_, ?_⟩
    · rw [← h, cancel]
    · rw [← h', cancel, action]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
