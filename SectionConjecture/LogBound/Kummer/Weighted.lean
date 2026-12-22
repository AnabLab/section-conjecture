import SectionConjecture.LogBound.Kummer.IntegralAverage

/-!
# Acting on the preimage of a translation subgroup, Proposition 11.1

Only the right factors of the weighted integral operator need to
preserve W with a controlled loss. The left factors act after the
rank-one operator and so preserve divisibility automatically.
-/

open Module

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

variable {V G Γ : Type} [AddCommGroup V] [Module ℤ_[2] V] [Group G] [Group Γ]
  {σ : G →* Module.End ℤ_[2] V} {τ : Γ →* Module.End ℤ_[2] V}
  {n r t c : ℕ} {W : Submodule ℤ_[2] V}

def stabilizer (W : Submodule ℤ_[2] V) : Submodule ℤ_[2] (Module.End ℤ_[2] V) where
  carrier := {f | ∀ w ∈ W, f w ∈ W}
  zero_mem' := fun _ _ => W.zero_mem
  add_mem' hf hg := fun w hw => W.add_mem (hf w hw) (hg w hw)
  smul_mem' a _ hf := fun w hw => W.smul_mem a (hf w hw)

theorem stable_span [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]
    (hi : PowerIndex σ τ t) (hdeep : ∀ x : V, (2 ^ n : ℕ) • x ∈ W)
    (hstable : ∀ h, τ h ∈ stabilizer W)
    (a : Module.End ℤ_[2] V) (ha : a ∈ Submodule.span ℤ_[2] (principal σ : Set _)) :
    Square.Cost (stabilizer W) (t * (3 * finrank ℤ_[2] V)) a := by
  refine Square.cost_of_span ?_ ha
  rintro _ ⟨hg, g, rfl⟩
  apply hi.cost _ (n := n) _ hstable g hg
  exact fun Z w _ => hdeep (Z w)

lemma weighted_image {ι : Type} [Fintype ι] {v : ι → Module.End ℤ_[2] V}
    (u : ι → Module.End ℤ_[2] V) (d : ℕ) {X : Module.End ℤ_[2] V}
    (hv : ∀ i, Square.Cost (stabilizer W) r (v i))
    (hx : ∀ w ∈ W, ∃ z : V, X w = (2 ^ n : ℕ) • z) (w : V) (hw : w ∈ W) :
    ∃ y : V, (2 ^ r : ℕ) • weighted u v d X w = (2 ^ n : ℕ) • y := by
  choose z hz using fun i => hx ((2 ^ r : ℕ) • v i w) (hv i w hw)
  refine ⟨(2 ^ d : ℕ) • ∑ i, u i (z i), ?_⟩
  unfold weighted
  rw [LinearMap.smul_apply, smul_comm, LinearMap.sum_apply, smul_comm (2 ^ n : ℕ)]
  apply congrArg (fun x : V => (2 ^ d : ℕ) • x)
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, ← map_nsmul, ← map_nsmul, hz,
    map_nsmul]

variable [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]
  {E : Set (Module.End ℤ_[2] V)}

/-- Apply the projection using the index of the smaller image. -/
theorem IntegralAverage.transfer (h : IntegralAverage σ E c)
    (hi : PowerIndex σ τ t) (hdeep : ∀ x : V, (2 ^ n : ℕ) • x ∈ W)
    (hstable : ∀ h, τ h ∈ stabilizer W)
    {X : Module.End ℤ_[2] V} (htr : LinearMap.trace ℤ_[2] V X = 1)
    (hx : ∀ w ∈ W, ∃ z : V, X w = (2 ^ n : ℕ) • z) :
    ∃ Y ∈ Submodule.span ℤ_[2] E, LinearMap.trace ℤ_[2] V Y = 2 ^ c ∧
      ∀ w ∈ W, ∃ z : V,
        (2 ^ (t * (3 * finrank ℤ_[2] V)) : ℕ) • Y w = (2 ^ n : ℕ) • z := by
  obtain ⟨k, d, u, v, hv, he⟩ := h
  obtain ⟨hmem, htrace⟩ := he X
  refine ⟨_, hmem, ?_, weighted_image u d (fun i =>
    stable_span hi hdeep hstable _ (hv i)) hx⟩
  rw [htrace, htr, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

end
end SectionConjecture.LogBound.Kummer.Two
