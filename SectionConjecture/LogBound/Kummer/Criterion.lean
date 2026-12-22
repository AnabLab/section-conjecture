import SectionConjecture.LogBound.Kummer.Saturation

/-!
# Translation criterion for Proposition 11.1

The estimate has three costs. They come from the integral matrix algebra,
a central scalar, and the index in (11.3) (`eq:sat`). All hypotheses
refer to one and the same action and point.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  (ρ : Γ →* AddMonoid.End M) {P Q : M} {n s : ℕ}

/-- Each translation at a lower level comes from a translation by the
same automorphism at the upper level. -/
theorem orbit_lift (hp : ∀ g, ρ g P = P) {l c : ℕ}
    (hQ : (2 ^ n : ℕ) • Q = P)
    {y : M} (hy : y ∈ orbit ρ l ((2 ^ c : ℕ) • Q)) :
    ∃ x ∈ orbit ρ n Q, y = (2 ^ c : ℕ) • x := by
  obtain ⟨_, g, hg, hy⟩ := hy
  refine ⟨ρ g Q - Q, diff_mem ρ hp hQ hg, ?_⟩
  rw [smul_sub, ← map_nsmul, hy]
  abel

namespace Order

variable {ρ} (E : Order ρ) {b c d : ℕ}

/-- Finite-level form of the matrix-algebra step following (11.4)
(`eq:matrix`). For the bound c, all translations at level n land
under some primitive endomorphism in the 2^c-torsion. -/
def RowBound (P : M) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (Q : M), (2 ^ n : ℕ) • Q = P → Detector ρ n Q →
    ∃ φ : M →+ M, E.Primitive φ ∧ ∀ z ∈ orbit ρ n Q, (2 ^ c : ℕ) • φ z = 0

variable {E}

theorem no_detector (hp : ∀ g, ρ g P = P) (hf : E.Faithful P)
    (hi : E.IndexBound P d) (hr : E.RowBound P c) (hb : Scalars ρ b)
    (hn : d + b + c < n) (hQ : (2 ^ n : ℕ) • Q = P) : ¬Detector ρ n Q := by
  intro hd
  obtain ⟨φ, hφ, ha⟩ := hr n Q hQ hd
  have he : n = n - c + c := by omega
  have hq : (2 ^ (n - c) : ℕ) • (2 ^ c : ℕ) • Q = P := by
    rw [← mul_smul, ← pow_add, ← he, hQ]
  apply hi.no_annihilator hf hb hp (by omega : d + b < n - c) hq hφ
  intro z hz
  obtain ⟨x, hx, rfl⟩ := orbit_lift ρ hp hQ hz
  exact (map_nsmul φ _ _).trans (ha x hx)

/-- The translation group at every finite level contains the required
ball, with one exponent independent of that level. -/
theorem covers (hp : ∀ g, ρ g P = P) (hf : E.Faithful P)
    (hi : E.IndexBound P d) (hr : E.RowBound P c) (hb : Scalars ρ b)
    (hQ : (2 ^ n : ℕ) • Q = P) : Covers ρ (d + b + c) n Q :=
  covers_of_no_detector ρ hp (fun _ hn _ hq => no_detector hp hf hi hr hb hn hq) hQ

end Order
end
end SectionConjecture.LogBound.Kummer
