import SectionConjecture.LogBound.CostedLists.JointGrowth

/-!
# Lower bounds reserved in the growth of a packet

Trchoice 34–107 and trcal 473–475. Include the reciprocal of the
minimum pitch and the two mesh charges in the same finite family as
the bounds on the normalized slopes and the regular fees.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CostedLists

open Filter

/-- The floor and ceiling are uniform over all choices at one open.
The mesh constant bounds the logarithm of each order divided by the
common height. An index in the table supplies an upper bound for a
normalized slope, a repeated fee, or a summand in the cost of H. -/
structure PacketRates where
  floor : ℝ
  ceiling : ℝ
  mesh : ℝ
  pos : 0 < floor
  one : 1 ≤ ceiling
  nonneg : 0 ≤ mesh
  I : Type
  [finite : Fintype I]
  C : I → ℝ
  degree : I → ℕ

attribute [local instance] PacketRates.finite

namespace PacketRates

noncomputable section

variable (r : PacketRates)

/-- Add two entries of degree zero before choosing the envelope. -/
def coefficient : Bool ⊕ r.I → ℝ :=
  Sum.elim (fun b => if b then 16 + 4 * r.mesh else 1 / r.floor) r.C

def power : Bool ⊕ r.I → ℕ := Sum.elim (fun _ => 0) r.degree

/-- The table may be consulted at different indices for different axes. -/
def Covers (k x : ℝ) : Prop :=
  ∃ i, x ≤ r.C i * (1 + Real.log k) ^ r.degree i

/-- Estimates at the original scale and growth. At a given height one
mesh allowance works for all pairs of orders, including unequal ones. -/
structure Paid (k g : ℝ) : Prop where
  one : 1 ≤ g
  pitch : 1 ≤ g * r.floor
  slope : ∀ {H v : ℝ}, 1 ≤ H → r.Covers k ((v + 1) / H) → v + 1 ≤ g * H
  copies : ∀ {Cr : ℝ} {extra : ℕ}, 1 ≤ Cr → r.Covers k ((extra : ℝ) * Cr) →
    (extra : ℝ) * Cr ≤ g ∧ (extra : ℝ) ≤ g ∧ 120 * r.ceiling * (1 + (extra : ℝ)) ≤ k ^ 8
  orders : ∀ H : ℝ, 1 ≤ H → ∃ g₀ : ℝ, 0 ≤ g₀ ∧ g₀ + 4 ≤ g ∧
    ∀ a b : ℕ+, Real.log (a : ℕ) ≤ r.mesh * H → Real.log (b : ℕ) ≤ r.mesh * H →
      2 * (1 + Real.log (a : ℕ)) + 2 * (1 + Real.log (b : ℕ)) +
        Real.log 2 + 7 ≤ g₀ * H
  total : ∀ (S : Finset r.I) (x : r.I → ℝ),
    (∀ i ∈ S, x i ≤ r.C i * (1 + Real.log k) ^ r.degree i) → ∑ i ∈ S, x i ≤ g

/-- Terminal estimate from the fixed envelope, before any growth is evaluated. -/
def Terminal (e : Envelope) (C : ℝ) : Prop :=
    ∀ᶠ k : ℝ in atTop, ∀ (g c H M Cr : ℝ) (extra : ℕ),
      1 ≤ g → 5 * g ≤ e.C * (1 + Real.log k) ^ e.degree →
      0 < c → 1 / c ≤ g → 1 ≤ H → 0 ≤ M → 16 + 4 * M ≤ g →
      1 ≤ Cr → (extra : ℝ) * Cr ≤ g →
      1 ≤ g * c ∧ (extra : ℝ) ≤ g ∧
      (∀ v : ℝ, (v + 1) / H ≤ g → v + 1 ≤ g * H) ∧
      120 * C * (1 + (extra : ℝ)) ≤ k ^ 8 ∧
      ∃ g₀ : ℝ, 0 ≤ g₀ ∧ g₀ + 4 ≤ g ∧
        ∀ a b : ℕ+, Real.log (a : ℕ) ≤ M * H → Real.log (b : ℕ) ≤ M * H →
          2 * (1 + Real.log (a : ℕ)) + 2 * (1 + Real.log (b : ℕ)) +
            Real.log 2 + 7 ≤ g₀ * H

/-- The sum bound produced by `Charges.common` at one scale. -/
def Sums (k g : ℝ) : Prop :=
  ∀ (S : Finset (Bool ⊕ r.I)) (x : Bool ⊕ r.I → ℝ),
    (∀ i ∈ S, x i ≤ r.coefficient i * (1 + Real.log k) ^ r.power i) →
      ∑ i ∈ S, x i ≤ g

/-- Apply the terminal estimate at the same growth that pays for the
two constant entries and for every partial sum of the original table. -/
theorem paid (e : Envelope) (h : Terminal e r.ceiling) :
    ∀ᶠ k : ℝ in atTop, ∀ g : ℝ, 1 ≤ g →
      5 * g ≤ e.C * (1 + Real.log k) ^ e.degree → r.Sums k g → r.Paid k g := by
  classical
  filter_upwards [h] with k hk
  intro g hg bound sums
  have le (i : Bool ⊕ r.I) : r.coefficient i * (1 + Real.log k) ^ r.power i ≤ g := by
    simpa only [Finset.sum_singleton] using
      sums {i} (fun t => r.coefficient t * (1 + Real.log k) ^ r.power t) (fun _ _ => le_rfl)
  have pitch : 1 / r.floor ≤ g := by simpa [coefficient, power] using le (.inl false)
  have mesh : 16 + 4 * r.mesh ≤ g := by simpa [coefficient, power] using le (.inl true)
  have cover {x : ℝ} (hx : r.Covers k x) : x ≤ g := by
    obtain ⟨i, hi⟩ := hx
    exact hi.trans (le (.inr i))
  have pay (H : ℝ) (hH : 1 ≤ H) := hk g r.floor H r.mesh 1 0 hg bound r.pos pitch hH
    r.nonneg mesh le_rfl (by simpa using zero_le_one.trans hg)
  refine ⟨hg, (pay 1 le_rfl).1, ?_, ?_, fun H hH => (pay H hH).2.2.2.2, ?_⟩
  · intro H v hH hv
    exact (pay H hH).2.2.1 v (cover hv)
  · intro Cr extra hCr hx
    have paid' := hk g r.floor 1 r.mesh Cr extra hg bound r.pos pitch le_rfl
      r.nonneg mesh hCr (cover hx)
    exact ⟨cover hx, paid'.2.1, paid'.2.2.2.1⟩
  · intro S x hx
    let f : r.I ↪ Bool ⊕ r.I := ⟨Sum.inr, Sum.inr_injective⟩
    have key := sums (S.map f) (Sum.elim (fun _ => 0) x) (by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      exact hx a ha)
    rw [Finset.sum_map] at key
    exact key

end
end PacketRates
end SectionConjecture.LogBound.CostedLists
