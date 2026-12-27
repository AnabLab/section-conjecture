import SectionConjecture.LogBound.PlaneAnchor.LinkPath
import SectionConjecture.LogBound.PlaneAnchor.StripRegular

/-!
# A path comparison from the local plane patches

The endpoint tests are the marking changes recorded when correcting
the two rays. The plane changes along the joining path come from one
continuous strip in the same patches, on the same logarithm.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily CurveAnchor Matrix Filter Set
open scoped unitInterval Topology Kronecker Matrix.Norms.Elementwise

variable [Current] {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {H U J : Hall} {e : Edge H.A U.A} {s t : H.Mark}
    {n : Type} [DecidableEq n] [Fintype n] {F : H.Mark → LinkFrame n}
    {V : Panel 2 J n} {L : Panel 2 (line K).H Ix}
    {D : Coeff J n} {R : Coeff (line K).H Ix} {f : Pass U J} {g : Pass U (line K).H}
    {a : MarkedRay U e (H.eval s)} {b : MarkedRay U e (H.eval t)}
    {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    {x : ∀ i, X i} {w : ∀ i, X i → ℂ}

/-- Produce the path lift used in both comparisons. The patch coordinates
and the local time may be chosen independently at every position. -/
theorem path_of_patches (M : (F s).Lift (D.pull f) (R.pull g) a)
    (M' : (F t).Lift (D.pull f) (R.pull g) b)
    (dT : D.toArithmeticSystem = V.toArithmeticSystem)
    (rT : R.toArithmeticSystem = L.toArithmeticSystem)
    (p : Path (H.loc s) (H.loc t))
    (A : Legendre.Frame L) (C : Legendre.Coordinate e g) (h₀ : e.base C.u = 1)
    (hA : A.A.Changes a g (C.value a) 0 M.C) (hB : A.A.Changes b g (C.value b) 0 M'.C)
    (S : ∀ i, MarkedStrip V (x i) (w i))
    (reg : ∀ i u, H.loc u = p i → (F u).U.val = (S i).U (x i))
    (overlap : MarkedStrip.ConstantChanges V) (hp : Continuous (fun a => (V.P a).val))
    {δ : I} (hδ : 0 < δ) (m : (I × I) × I → J.Mark)
    (hm : ContinuousOn m ((univ ×ˢ Ioo 0 δ) ×ˢ univ))
    (hl : ∀ v : I × I, v.2 ∈ Ioo 0 δ → J.loc (m (v, 0)) = J.loc (m (v, 1)))
    (W : I → Set (I × I)) (hw : ∀ i, IsConnected (W i))
    (near : ∀ i, W i ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
    (inside : ∀ i, W i ⊆ univ ×ˢ Ioo 0 δ)
    (P : ∀ i, (S i).Patch m (W i)) (z : I × I → ℂ)
    (hz : ∀ i v, v ∈ W i → (P i).z (v, 0) = z v)
    (hy : ∀ i, Tendsto (fun v => (P i).y (v, 0)) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (x i)))
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift i))
      ((S 0).mark ((P 0).y ((0, i), 0)) (z (0, i))) d = M.B)
    (hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (b.lift i))
      ((S 1).mark ((P 1).y ((1, i), 0)) (z (1, i))) d = M'.B)
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i,
      Follows J (f.sendLift _ _ ((cut a i hi).up (cut b i hi) (H.sail ⟦p⟧)))
        (fun j => m ((j, i), 0)))
    (limits : ∀ (f : I × I → Matrix n n ℂ) (v : I → Matrix n n ℂ),
      (∀ i, Tendsto f (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (v i))) → Continuous v) :
    Nonempty (PathLift F M M' p) := by
  obtain ⟨U₀, B, hc, hreg, shifts⟩ := MarkedStrip.regular_along_path S overlap hp hδ m hm hl
    W hw near inside P z hz hy (fun i => (S i).unit.unit) (fun _ => rfl) limits
  let marks (j i : I) := (S j).mark ((P j).y ((j, i), 0)) (z (j, i))
  exact ⟨pathLift M M' dT rT p A C h₀ hA hB (marks 0) (marks 1) (fun i j => m ((j, i), 0))
    B U₀ hc (fun i u h => (hreg i).trans (reg i u h).symm) ha hb (shifts 0) (shifts 1) path⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
