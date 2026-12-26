import SectionConjecture.Standard.Semicontinuity.Module
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CxPeel
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-!
# Upper semicontinuity for the cohomology of derived fibres

We use the cone construction of openai/math, `CoherentSheaves/CxPeel.lean`.
As in the four-term calculation in `CoherentSheaves/CxFiber.lean`, the dimension in
degree `i` is the sum of two fibre dimensions of finite modules minus a constant.
Here we only need the dimensions. The base ring need not be reduced.
-/

noncomputable section

open Module TensorProduct Function Filter Topology
open OAI.NumberTheory.Transcendence Cx

namespace SectionConjecture.Semicontinuity

variable {R : Type} [CommRing R] {X P : Cx.{0}} [X.Scalar R] [P.Scalar R]
  {i n : ℤ} {u : P ⟶ₖ X}

/-- In the long exact sequence, vanishing on both sides gives a four-term exact sequence. -/
private lemma cone_dimension {k : Type} [Field k] {C F : Cx.{0}} [C.Scalar k] [F.Scalar k]
    {v : F ⟶ₖ C} [hv : Fact (v.Linear k)]
    (hF : Subsingleton (F.H i)) (hC : Subsingleton ((cone v).H (i + 1)))
    [Module.Finite k ((cone v).H i)] [Module.Finite k (F.H (i + 1))] :
    finrank k ((cone v).H i) + finrank k (C.H (i + 1)) =
      finrank k (C.H i) + finrank k (F.H (i + 1)) := by
  let a := (cone.ι v).HLinear (R := k) cone.linear_ι i
  let b : (cone v).H i →ₗ[k] F.H (i + 1) :=
    { cone.δ v rfl with map_smul' := cone.δ_smul _ }
  let c := v.HLinear hv.out (i + 1)
  have ha : Injective a := inj_of_exact_zero ((cone.les v).mid _) hF
  have hab : Exact a b := (cone.les v).right rfl
  have hbc : Exact b c := (cone.les v).left rfl
  have hc : Surjective c := surj_of_exact_zero ((cone.les v).mid _) hC
  have hb := b.finrank_range_add_finrank_ker
  have hc' := c.finrank_range_add_finrank_ker
  rw [hab.linearMap_ker_eq, LinearMap.finrank_range_of_inj ha] at hb
  rw [hbc.linearMap_ker_eq, LinearMap.range_eq_top.mpr hc, finrank_top] at hc'
  omega

/-- Killing degree `n+1` lowers the upper bound on cohomology. -/
private lemma cone_bound [Fact (u.Linear R)] (h : Peel R (n + 1) u) (b : X.IsHLE (n + 1)) :
    (cone u).IsHLE n := by
  intro j hj
  by_cases e : j = n + 1
  · subst j
    exact h.killed
  have := b j (by omega)
  exact (h.iso e (by omega)).surjective.subsingleton

variable [IsNoetherianRing R]

/-- After reducing to a complex bounded in cohomology above `i+1`, use a final cone to
express the fibre dimension at `i` in terms of ordinary tensor products. -/
private lemma fibre_dimension [Fact (u.Linear R)] (h : Peel R (i + 1) u)
    (fin : IsHFinite R X) (b : X.IsHLE (i + 1))
    {k : Type} [Field k] [Algebra R k] {Y : Cx.{0}} [Y.Scalar k]
    {β : X ⟶ₖ Y} (hβ : β.RBC (algebraMap R k)) :
    finrank k (k ⊗[R] (cone u).H i) + finrank k (k ⊗[R] X.H (i + 1)) =
      finrank k (Y.H i) + finrank R (P.H (i + 1)) := by
  have : Nontrivial R := (algebraMap R k).domain_nontrivial
  obtain ⟨P', _, u', _, _, _, α, v, γ, -⟩ := h.bc hβ
  have bound := cone_bound h b
  have bc := γ.isBC i (.inr fun j hj ↦ by have := bound j hj; infer_instance)
  have bx := hβ.isBC (i + 1) (.inr fun j hj ↦ by have := b j hj; infer_instance)
  have := (h.cone_finite fin).finite i
  have := h.finite
  have := h.free
  have := bc.finite
  have := (α (i + 1)).finite
  have := h.killed
  have zero := (γ.isBC (i + 1)
    (.inr fun j hj ↦ by have := bound j (by omega); infer_instance)).subsingleton_target
  rw [bc.equiv.finrank_eq, bx.equiv.finrank_eq, ← (α (i + 1)).finrank_eq]
  exact cone_dimension (v i (by omega)) zero

/-- Upper semicontinuity of the dimensions in degree `i` of derived fibres of a complex
with bounded finite cohomology. The given function `d` records the dimensions computed by
any choice of derived base changes to fields over the primes. -/
theorem isOpen_fibreDimension_lt {K : PrimeSpectrum R → Type}
    [∀ p, Field (K p)] [∀ p, Algebra R (K p)]
    (hk : ∀ p, p.asIdeal = RingHom.ker (algebraMap R (K p)))
    (fin : IsHFinite R X) (i : ℤ) (d : PrimeSpectrum R → ℕ)
    (hd : ∀ p, ∃ (Y : Cx.{0}) (_ : Y.Scalar (K p)) (β : X ⟶ₖ Y),
      β.RBC (algebraMap R (K p)) ∧ finrank (K p) (Y.H i) = d p) (m : ℕ) :
    IsOpen {p | d p < m} := by
  obtain ⟨n, hn, b⟩ : ∃ n, i + 1 ≤ n ∧ X.IsHLE n := by
    obtain ⟨n, hn⟩ := fin.above
    exact ⟨_, le_max_left _ n, fun j hj ↦ hn j (by omega)⟩
  induction n, hn using Int.leInduction generalizing X with
  | base =>
    obtain ⟨P, _, u, _, h⟩ := peel (fin.finite (i + 1))
    have := (h.cone_finite fin).finite i
    have := fin.finite (i + 1)
    have eq (p) :
        finrank (K p) (K p ⊗[R] (cone u).H i) + finrank (K p) (K p ⊗[R] X.H (i + 1)) =
          d p + finrank R (P.H (i + 1)) := by
      obtain ⟨Y, _, β, hβ, e⟩ := hd p
      rw [← e]
      exact fibre_dimension h fin b hβ
    rw [isOpen_iff_mem_nhds]
    intro p hp
    change d p < m at hp
    filter_upwards [eventually_finrank_le hk ((cone u).H i) p,
      eventually_finrank_le hk (X.H (i + 1)) p] with q h₁ h₂
    have le := Nat.add_le_add h₁ h₂
    rw [eq q, eq p] at le
    exact lt_of_le_of_lt (Nat.le_of_add_le_add_right le) hp
  | succ n hn ih =>
    obtain ⟨P, _, u, _, h⟩ := peel (fin.finite (n + 1))
    refine ih (h.cone_finite fin) (fun p ↦ ?_) (cone_bound h b)
    obtain ⟨Y, _, β, hβ, e⟩ := hd p
    obtain ⟨P', _, v, _, _, γ, -, hz, hγ, -⟩ := h.bc hβ
    have iso := LinearEquiv.ofBijective ((cone.ι v).HLinear (R := K p) cone.linear_ι i)
      (cone.bijective_ι (hz _ (by omega)) (hz _ (by omega)))
    exact ⟨cone v, inferInstance, γ, hγ, iso.finrank_eq.symm.trans e⟩

end SectionConjecture.Semicontinuity
