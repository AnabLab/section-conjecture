import SectionConjecture.Phase2.StableNodes
import SectionConjecture.Standard.ArcCycle

/-!
# Circuits of normalized valuations

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). Glue valuation arcs in cyclic order and translate
the parametrization to place the marked point at zero.
-/

namespace SectionConjecture.Phase2

open Standard.ArcCycle
open scoped NNReal unitInterval

private def valuationSeminorm {M : Type} [Field M] (v : Valuation M ℝ≥0) :
    MulRingSeminorm M where
  toFun a := v a
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by simp
  add_le' a b := by
    exact_mod_cast (v.map_add a b).trans (max_le (by simp) (by simp))
  neg' a := by rw [v.map_neg]

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ}

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A finite cycle of normalized valuation arcs with disjoint half-open
edges gives the circuit condition of the stable edge construction. The
chosen point can lie anywhere on the cycle. -/
theorem onCircuit_of_valuation_arcs {D : IntermediateField K₀ (Ω F)}
    {U : ValuationSubring (Ω F)} {n : ℕ} [NeZero n]
    (v : ZMod n × I → Valuation D ℝ≥0) (a : ZMod n × I)
    (hglue : ∀ i, v (i, 1) = v (i + 1, 0))
    (hinj : ∀ b c : ZMod n × I, (b.2 : ℝ) < 1 → (c.2 : ℝ) < 1 → v b = v c → b = c)
    (hcont : ∀ i y, Continuous fun t ↦ v (i, t) y)
    (hp : ∀ b, (v b (p : D) : ℝ) = (p : ℝ)⁻¹)
    (hconst : ∀ b, ∀ y : D, (y : Ω F) ∈ Kbar k F → v b y = v a y)
    (ha : ∀ y : D, v a y ≤ 1 ↔ (y : Ω F) ∈ U) :
    OnCircuit p D U := by
  obtain ⟨g, hg, hv, hc⟩ := exists_parametrization v hglue hinj
  refine ⟨fun z ↦ valuationSeminorm (g (z + point a)), ?_, ?_, ?_, ?_, ?_⟩
  · intro z z' h
    refine add_right_cancel (show z + point a = z' + point a from ?_)
    apply hg
    apply DFunLike.ext
    intro y
    exact NNReal.eq (DFunLike.congr_fun h y)
  · intro y
    have h := hc (fun w ↦ (w y : ℝ)) fun i ↦ NNReal.continuous_coe.comp (hcont i y)
    exact h.comp (continuous_id.add continuous_const)
  · intro z
    obtain ⟨b, hb, -⟩ := exists_point n (z + point a)
    dsimp only
    rw [← hb, hv]
    refine ⟨?_, hp b⟩
    intro x y
    change (v b (x + y) : ℝ) ≤ max (v b x : ℝ) (v b y : ℝ)
    exact_mod_cast (v b).map_add x y
  · intro z y hy
    obtain ⟨b, hb, -⟩ := exists_point n (z + point a)
    dsimp only
    rw [← hb, hv, zero_add, hv]
    exact congrArg ((↑) : ℝ≥0 → ℝ) (hconst b y hy)
  · intro y
    dsimp only
    rw [zero_add, hv]
    change (v a y : ℝ) ≤ 1 ↔ _
    exact_mod_cast ha y

end SectionConjecture.Phase2
