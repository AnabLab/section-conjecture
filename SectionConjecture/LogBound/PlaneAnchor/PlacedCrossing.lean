import SectionConjecture.LogBound.PlaneAnchor.DiskExteriors
import SectionConjecture.LogBound.PlaneAnchor.ClockCrossing

/-!
# Parametrized paths through the collapsed waist

For trperiod, Lemma `lem:gen`, C2.16. The two halves of the same crossing
read the chosen branches of the normalization. The lower path runs in
reverse and the upper path runs forward, both with their stationary ends.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} (A : AxisDomains D) {u : ℝ}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

variable {O : Type} [TopologicalSpace O]

local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)

open Node Smoothing.Necks
open scoped unitInterval

local notation "k" => SFT.Hom.an (r.I.c ≫ r.I.π) pt
local notation "l" => SFT.Hom.an (r.I.l ≫ r.I.π) pt

/-- Identify all three branch formulas on the original parametrized paths. -/
theorem placed_crossing
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(r.I.Z.pt pt, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (D₀ : P.Slice ⟨(p, g, 0), h⟩ i)
    [CompactSpace O] [T2Space (r.I.Z.pt pt)]
    (image : ∀ y, (i y).val = ((p, g, 0), r.planeView x y))
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    (hu : 0 < u) (read : ∀ z ∈ closedBall (0 : ℂ) u, A.Reads g z)
    (c : ∀ j : Option G, ((D.chart j).chart g).Cylinder F (p, g, 0) u u (cone u u)) :
    let n := assemble fun j => (c j).place D₀.affine
    ∃ (lo : Path ((0 : I), (1 : Circle)) (waistTime, (1 : Circle)))
      (hi : Path (waistTime, (1 : Circle)) ((1 : I), (1 : Circle))),
      (lo.trans hi).Homotopic (crossing (.const I 1)) ∧
      (∀ i t, n (i, hi t) =
        k ((A.c (A.curve (.inl i))).map (u * (Clock.param (t : ℝ) : ℂ)))) ∧
      (∀ i : {i // pencilSigns S i ≠ 1}, ∀ t, n (some i.val, lo t) =
        k ((A.c (A.curve (.inr i))).map (u * (Clock.param (1 - (t : ℝ)) : ℂ)))) ∧
      ∀ i : Option {i // pencilSigns S i = 1}, ∀ t,
        n (i.map Subtype.val, lo t) =
          l ((A.k (A.line i)).map (u * (Clock.param (1 - (t : ℝ)) : ℂ))) := by
  intro n
  have dim (t : ℝ) : (u : ℂ) * (Clock.param t : ℂ) ∈ closedBall (0 : ℂ) u := by
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (Clock.mem t).1]
    exact mul_le_of_le_one_right hu.le (Clock.mem t).2
  have eq (j : Option G) (z : I × Circle) :
      PSpace.Rep (r.planeView x (n (j, z)))
        (triple false (((D.chart j).chart g).xy ((p, g, 0), cone u u z))) := by
    rw [← (c j).apply z]
    exact D₀.affine_rep image ((c j).lift z)
  obtain ⟨lo, hi, hom, halves⟩ := clock_crossing
  refine ⟨lo, hi, hom, fun j t => ?_, fun j t => ?_, fun j t => ?_⟩
  · apply r.planeView_injective x
    have h := eq j (hi t)
    rw [(halves u u t).2] at h
    exact h.unique ((read _ (dim _)).high j)
  · apply r.planeView_injective x
    have h := eq (some j.val) (lo t)
    rw [(halves u u t).1] at h
    exact h.unique ((read _ (dim _)).self j)
  · apply r.planeView_injective x
    have h := eq (j.map Subtype.val) (lo t)
    rw [(halves u u t).1] at h
    exact h.unique ((read _ (dim _)).line j)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
