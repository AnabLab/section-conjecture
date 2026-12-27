import SectionConjecture.LogBound.TateSeeds.Install

/-!
# A common scalar pool for the issued wires

Trchoice 89–104 and Proof-SeedSquare §4. One finite list of
routes suffices before fixing labels, shears or truncation.
The scalar gates use only the cusp slot of this pool.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith
open Transport Adapter MarkedCharts MovingGates

variable {Z : Type} [Finite Z] (v : Z → CuspRoute Unit)
    {w : ∀ z, Ink (v z).U.Var}

/-- The choice of pool is uniform in the actions to be installed.
Take the sum of the scalar slopes, reserving one archimedean unit
even for the empty family. -/
theorem cuspPool (w : ∀ z, Ink (v z).U.Var) (e : ℕ+) :
    ∃ p : Pool, p.e = e ∧ (∀ z, 10 * ((v z).C + 1) ≤ p.tax) ∧
      ∀ z a, (w z).s a ≤ p.w.z a := by
  let := Fintype.ofFinite Z
  let s := CompositeHeights.Airy.joint Finset.univ (fun z => (w z).s)
  let t := s + CompositeHeights.Airy.arch 1 zero_le_one
  have lamp (a : Emb qbar) : infinity a.base ≤ t a := by
    have h : infinity a.base = a.arch 1 := by simp [infinity, Emb.arch]
    rw [h]
    exact le_add_of_nonneg_left (s.nonneg a)
  obtain ⟨C, hC⟩ := (Set.finite_range fun z => 10 * ((v z).C + 1)).bddAbove
  refine ⟨⟨e, ⟨t, s, fun a => le_add_of_nonneg_right (a.arch_nonneg zero_le_one), lamp⟩, C⟩,
    rfl, fun z => hC (Set.mem_range_self z), fun z a => ?_⟩
  exact CompositeHeights.Airy.le_joint Finset.univ (fun z => (w z).s) a (Finset.mem_univ z)

/-- Use exactly the fitted routes in every tensor band at every
frequency. The price depth can be increased before the installation. -/
theorem scalarPool (laws : ∀ z, (v z).M.frame.Laws)
    (lit : ∀ z, Lit (w z) (v z).r (v z).γ)
    (e : ℕ+) (he : ∀ z, e = (v z).M.e) :
    ∃ (p : Pool) (o : Extras) (d : ℕ), p.e = e ∧
      ∀ (E : Extras), o ≤ E → ∀ n ≥ d,
      ∀ (L : Z → TensorBand) (ρ : ∀ z l i, (v z).M.G →* Equiv.Perm ((L z).area l i))
        (s : ∀ z l i, Fin ((v z).r.n + 1) → Equiv.Perm ((L z).area l i)),
      ∃ r : ∀ z, CuspPath.Family p E n (L z),
        (∀ z l i, (r z l i).toCuspRoute = (v z).labels (ρ z l i) (s z l i)) ∧
        ∀ σ S, p.Aired σ S → ∀ z, MarkedPath.Converges (CuspPath.paths (r z)) σ S := by
  obtain ⟨p, hp, ht, hw⟩ := cuspPool v w e
  obtain ⟨o, ho⟩ := install_cusps v laws lit
  obtain ⟨d, hd⟩ := (Set.finite_range fun z => 1 + (v z).r.n + 1 + 8).bddAbove
  refine ⟨p, o, d, hp, fun E hE n hn => ?_⟩
  exact ho p (fun z => hp.trans (he z)) ht hw E hE n
    (fun z => (hd (Set.mem_range_self z)).trans hn)

end
end SectionConjecture.LogBound.SeedEstimates
