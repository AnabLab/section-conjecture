import SectionConjecture.LogBound.Ranks.Cost

/-!
# From the ordinary flag calculations to Lemma 17.1

The five upper estimates concern only the common centre and require
simultaneous frames. The lower estimates require only induced flags.
The charged ranks for G and PI use containing spaces of jet effects.
-/

namespace SectionConjecture.LogBound.Ranks

noncomputable section

variable {h d R : ℕ} {α : Type} (a : Readings h d α) (b : Costs h d R) (η : ℝ)

/-- Common-centre part of Lemma 17.1 (`lem:table`), the directions
that require upper estimates for the restrictions. -/
structure Upper : Prop where
  I : a.m (a.U (a.s+1)) ≤ b.base + b.eqs - 2 * η * b.charges.sumC
  pc : a.m a.pc ≤ b.base + b.L - 2 * η * R
  top : a.topA ≤ b.base + b.full η + b.eqs + 2 * b.X + b.L + b.out
  CX : a.cx ≤ b.L + b.X - 2 * η * b.sumCX
  C : a.c ≤ b.L - 2 * η * R

/-- Lower estimates of Lemma 17.1 (`lem:table`) after removing the
common unit. PI uses the point jet space. G uses the kernel of
restriction to the arc in the sum of point and parameter jets. -/
structure Lower : Prop where
  PI : b.base + b.full η + b.eqs - 2 * η * b.charges.sumX ≤ a.m (a.U 0)
  pcC : b.base + 2 * b.L - 2 * η * R ≤ a.m a.pcC
  G : b.base + b.hyperplane η + b.eqs + b.X - 2 * η * b.sumG ≤ a.arcG
  CXO : b.L + b.X + b.out ≤ a.cxo
  CN : b.L + b.X - 2 * η * b.sumCN ≤ a.arcCN

variable {a b η}

/-- Lemma 17.1 (`lem:table`), after summing the charges. -/
theorem table (hh : 0 < h) (hη : η ≤ 1) (hu : Upper a b η) (hl : Lower a b η) :
    a.Table R η b.charges := by
  obtain ⟨hcx, hg, hcn⟩ := b.scalar_totals
  refine ⟨b.jet_total hh, ?_, hu.I, hu.pc, hl.pcC, ?_, ?_, ?_, hu.C, hl.CXO, ?_⟩
  · rw [← b.full_eq]
    exact hl.PI
  · rw [← b.full_eq]
    exact hu.top
  · have hG := hl.G
    rw [hg] at hG
    calc
      _ = b.base + (b.charges.J h d η - b.L - 2 * (1 - η) * d) + b.eqs + b.X -
          2 * η * (b.charges.sumX - R) := by
        change b.base + b.charges.J h d η - b.L - 2 * (1 - η) * d + b.eqs + b.X -
          2 * η * (b.charges.sumX - R) = _
        ring
      _ ≤ _ := le_trans (by gcongr; exact b.hyperplane_ge hη) hG
  · have h := hu.CX
    rw [hcx] at h
    exact h
  · have h := hl.CN
    rw [hcn] at h
    exact h

end
end SectionConjecture.LogBound.Ranks
