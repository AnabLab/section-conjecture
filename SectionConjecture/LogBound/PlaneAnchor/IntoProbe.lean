import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
import Mathlib.Topology.Homotopy.Basic

/-!
# A radial homotopy in the actual probe

Map the local family over the path into the total space of the algebraic
family. The local point and the time together determine its image in the
probe. The smooth end is at path time one and the central end at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodRelations
open scoped unitInterval

variable {S : Scheme.{0}} (A : SFT S) (γ : C(I, S.pt ℂ))
    {B X : Type} [TopologicalSpace X] {π : X → B} {β : I → B}

/-- A comparison over the path suffices. Its first coordinate can depend
on the time as well as on the point of the local family. -/
def intoProbe (g : C({q : X × I // π q.1 = β q.2}, A.X.pt ℂ))
    (proj : ∀ q, A.π.pt (g q) = γ q.val.2) :
    C({q : X × I // π q.1 = β q.2}, Tame.Total A γ) :=
  ⟨fun q => ⟨(g q, q.val.2), proj q⟩,
    (g.continuous.prodMk continuous_subtype_val.snd).subtype_mk _⟩

/-- Postcompose a homotopy in the local pullback to get the comparison
of the two actual fibre inclusions required for restriction of classes. -/
theorem homotopic_in_probe (g : C({q : X × I // π q.1 = β q.2}, A.X.pt ℂ))
    (proj : ∀ q, A.π.pt (g q) = γ q.val.2)
    (c : C(A.pt (γ 1), A.pt (γ 0)))
    {p q : C(A.pt (γ 1), {r : X × I // π r.1 = β r.2})}
    (h : p.Homotopic q)
    (start : ∀ y, (g (p y), (p y).val.2) = (y.val, (1 : I)))
    (finish : ∀ y, (g (q y), (q y).val.2) = ((c y).val, (0 : I))) :
    (Tame.includeFiber A γ 1).Homotopic ((Tame.includeFiber A γ 0).comp c) := by
  let G := intoProbe (π := π) (β := β) A γ g proj
  have h₁ : G.comp p = Tame.includeFiber A γ 1 :=
    ContinuousMap.ext fun y => Subtype.ext (start y)
  have h₀ : G.comp q = (Tame.includeFiber A γ 0).comp c :=
    ContinuousMap.ext fun y => Subtype.ext (finish y)
  rw [← h₁, ← h₀]
  exact (ContinuousMap.Homotopic.refl G).comp h

/-- For a map on the local total space, the endpoint tests reduce to the
two inclusions of the slices and their values after applying that map. -/
theorem homotopic_in_probe_of_map (g : C(X, A.X.pt ℂ))
    (proj : ∀ t x, π x = β t → A.π.pt (g x) = γ t)
    (c : C(A.pt (γ 1), A.pt (γ 0)))
    (i : C(A.pt (γ 1), X)) (i₀ : C(A.pt (γ 0), X))
    (hi : ∀ y, g (i y) = y.val) (hi₀ : ∀ y, g (i₀ y) = y.val)
    {p q : C(A.pt (γ 1), {r : X × I // π r.1 = β r.2})}
    (h : p.Homotopic q)
    (start : ∀ y, (p y).val = (i y, 1))
    (finish : ∀ y, (q y).val = (i₀ (c y), 0)) :
    (Tame.includeFiber A γ 1).Homotopic ((Tame.includeFiber A γ 0).comp c) := by
  refine homotopic_in_probe (π := π) (β := β) A γ
    ⟨fun r => g r.val.1, g.continuous.comp continuous_subtype_val.fst⟩
    (fun r => proj r.val.2 r.val.1 r.property) c h ?_ ?_
  · intro y
    change (g (p y).val.1, (p y).val.2) = _
    simp only [start, hi]
  · intro y
    change (g (q y).val.1, (q y).val.2) = _
    simp only [finish, hi₀]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
