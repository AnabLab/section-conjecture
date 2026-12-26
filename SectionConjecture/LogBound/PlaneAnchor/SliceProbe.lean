import SectionConjecture.LogBound.PlaneAnchor.ProbeEndpoints
import SectionConjecture.LogBound.PlaneAnchor.ProbeMaps

/-!
# The radial probe on the plane slices

The map to the ambient family is evaluated on the local model together
with the time, so the same formula works on a shortened segment.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open AlgebraicGeometry Smoothing Necks
open OAI.NumberTheory.Transcendence PeriodRelations
open scoped unitInterval

variable {S G E X O Y Z : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {ρ : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K ρ u v}
    {P : H.Product π j V O} {i : C(Y, X)} {i₀ : C(Z, X)} (base : ∀ z, π (j z) = z.val.1)
    [TopologicalSpace E] {node : C(E, Z)} {cone : C(E × I × Circle, Z)}
    {neck : C(E × I × Circle, Y)} {t : I} (a : C(I, ↥V))
    {B : Scheme.{0}} {M : SFT B} {γ : C(I, B.pt ℂ)}
    {s : C(Y, M.pt (γ 1))} {r : C(Z, M.pt (γ 0))}
    (D₀ : P.Slice (a 0) i₀) (D : P.Slice (a 1) i)
    (pinch : Pinch D₀.old D.old cone neck node t)

/-- Place a radial homotopy in the actual ambient probe, with the
endpoint maps of the two Cartesian models. -/
def probe (g : C({q : X × I // π q.1 = (a q.2).val}, M.X.pt ℂ))
    (proj : ∀ q, M.π.pt (g q) = γ q.val.2)
    (hi : ∀ y, g (D.into base a y) = (s y).val)
    (hi₀ : ∀ z, g (D₀.into base a z) = (r z).val)
    (motion : (D.into base a).Homotopic ((D₀.into base a).comp pinch.f)) :
    Necks.Probe pinch M γ s r {q : X × I // π q.1 = (a q.2).val} where
  p := D.into base a
  q := D₀.into base a
  map := intoProbe (π := π) (β := fun t => (a t).val) M γ g proj
  motion := motion
  smooth := ContinuousMap.ext fun y => Subtype.ext (Prod.ext (hi y) rfl)
  central := ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hi₀ z) rfl)

/-- A time-independent map of local models need only satisfy the
projection identity along the segment. -/
def probeOfMap (g : C(X, M.X.pt ℂ))
    (proj : ∀ t x, π x = (a t).val → M.π.pt (g x) = γ t)
    (hi : ∀ y, g (i y) = (s y).val) (hi₀ : ∀ z, g (i₀ z) = (r z).val)
    (motion : (D.into base a).Homotopic ((D₀.into base a).comp pinch.f)) :
    Necks.Probe pinch M γ s r {q : X × I // π q.1 = (a q.2).val} :=
  probe base a D₀ D pinch ⟨fun q => g q.val.1, g.continuous.comp continuous_subtype_val.fst⟩
    (fun q => proj q.val.2 q.val.1 q.property) hi hi₀ motion

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
