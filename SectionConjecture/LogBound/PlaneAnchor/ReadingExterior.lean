import SectionConjecture.LogBound.PlaneAnchor.CutSheet
import SectionConjecture.LogBound.PlaneAnchor.LocalExterior
import SectionConjecture.LogBound.PlaneAnchor.SmallerSheets

/-!
# The product with the prescribed cuts and their logarithms

For trperiod, Lemma `lem:gen`, C2.12–15. Choose the product after the
endpoint sections and the first variation logarithms have been fixed.
The same construction works at arbitrary and at zero free coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open Filter Topology Set Smoothing.Exterior Node
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {S R E B : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CommRing R] {d : ℕ}
    {e : S → R →+* ℂ} {a b : Terms d → R} {p : S} {g : Terms d → ℂ}
    [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S] [FiniteDimensional ℂ S] [Finite E] [Nonempty E]
    {z : E → S → ℂ × ℂ} {A : E → Node.Chart S (Terms d → ℂ)}
    {u v c : E → ℂ} {ρ : ℝ}

local notation "par" => (S × (Terms d → ℂ) × ℂ)
local notation "eqn" => (analyticPencil e a b)

/-- Even after intersecting with the given neighbourhood, the product
is the identity on the original exterior and follows each prescribed rim. -/
theorem reading_exterior (he : ∀ r, AnalyticAt ℂ (fun t => e t r) p)
    (nodes : NodalForm (e p ∘ a) (fun i => triple false (z i p)))
    (hd : 0 < d)
    (ha : ∀ i, (A i).At eqn p (z i) g)
    {W : Node.Chart.SeamWindow eqn A p g} {N : B → par × ℂ × ℂ → ℂ}
    (D : CutReading eqn A p g N W ρ u v c)
    {T : Set par} (ht : T ∈ 𝓝 (p, g, (0 : ℂ))) :
    let f := localForm e a b
    let π := fun x : total W.U f => x.val.1
    let t := (p, g, (0 : ℂ))
    ∃ (J : Set par) (H : Node.Chart.Cuts eqn A W.U J W.radius u v)
        (C : Completion eqn W.U f),
      J ⊆ D.K ∧ J ∈ 𝓝 t ∧
      let O := fibreAt π (H.exterior π C.j) t
      IsCompact O ∧ ∃ V ∈ 𝓝 t, IsOpen V ∧ V ⊆ T ∧
        ∃ P : H.Product π C.j V O,
          (∀ s o, s.val = t → P.map (s, o) = o.val) ∧
          (∀ i q, (P.label i q).val = H.rim C.j i t q) ∧
          (∀ i, ContinuousOn (D.read i).log V) ∧
          ∀ y ∈ V, ∀ τ, Puiseux.q τ = y.2.2 → ∀ i,
            Nonempty ((D.read i).Realization eqn y τ) := by
  intro f π t
  obtain ⟨J, H, C, sub, nh, compact, V, op, mem, P, idc, rim⟩ :=
    local_exterior he nodes hd ha W D.nhds D.cuts
  obtain ⟨L, hL, openL, small, reg, real⟩ := D.sheet (inter_mem (op.mem_nhds mem) ht)
  have rest : L ⊆ V := fun _ h => (small h).1.1
  have cont : Continuous π := continuous_subtype_val.fst
  refine ⟨J, H, C, sub, nh, ?_, L, hL, openL, fun _ h => (small h).1.2,
    P.smaller rest, fun s o heq => idc (Set.inclusion rest s) o heq, rim, reg, real⟩
  exact compact.inter_right (isClosed_eq cont (continuous_const (y := t)))

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
