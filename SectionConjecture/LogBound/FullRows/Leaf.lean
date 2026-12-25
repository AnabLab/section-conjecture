import SectionConjecture.LogBound.FullRows.Constant
import SectionConjecture.LogBound.FourierPump.Pump
import SectionConjecture.LogBound.TateSeeds.Rename

/-!
# The leaf gate of a point

addendum, proof of Proposition L22.1, item (W1): "the leaf gates on full arrays are the Fourier
conjugates, in the sample index, of the direct sum of the sampled operators of one marking". The
sampled operator of a marking is the Kronecker product of the moving gate and the stationary Tate
seed gates (fxstart.tex l.1–8: the scalar registers are included *before* sampling, in their
split flags). The ordinary-factor gates, the final arc transports and the permutation to the
nominated coordinates are *not* in the leaf gates: they form the last gate
`L_e = D_e J_e b_{e,γ}` (trmean.tex l.22–31, flagpivot.tex l.55–58), so the negative row, which
has no last gates, contains none of them.

Here the sampled operator `g` is any stored gate on ports `X`. Its leaf gate is the Fourier
conjugate `pumpU` of `g` (applied once to the whole operator), the identity on the remaining
registers `A`, then a permutation `τ` of the ports of the modem (the template permutation of the
leaf), all reindexed to the ports `P` of the modem.

* `sampledOp`, `stored_sampledOp`: the sampled operator of a marking, the Kronecker product of the
  moving gate and the seed gate, each renamed into the common variables.
* `leafGate`: the leaf gate.
* `stored_leafGate`: it is stored for the budget of `g`.
* `lastGate`, `stored_lastGate`: the last gate `L_e = D_e J_e b_{e,γ}`, the final scalar
  operations `DJ` on the scalar register and the identity on the others, followed by the
  permutation `b` to the nominated coordinates.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups
open HodgeBounds FourierGates

variable {J K X A P : Type} [Field K] [NumberField K] [Fintype J] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P] {e : J → ℕ+}
  (js jc : J) (n d : ℕ) [NeZero n] [NeZero d]
  (φ : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)

section Sampled

variable {I I' J K XM XS : Type} [Field K] [NumberField K] [Fintype I] [Fintype I'] [Fintype J]
  [Fintype XM] [DecidableEq XM] [Fintype XS] [DecidableEq XS] {d : I → ℕ+} {d' : I' → ℕ+}
  {e : J → ℕ+} {φ : K →+* qbar}

/-- **The sampled operator of a marking**: the moving gate `gM` (in the variables `I`) and the
seed gate `gS` (in the variables `I'`, for the seeds the cusp root alone), both renamed into the
common variables `J`, on the product of their ports. -/
def sampledOp (ψM : I ↪ J) (ψS : I' ↪ J) (gM : Air I qbar XM) (gS : Air I' qbar XS) :
    Air J qbar (XM × XS) :=
  glTens (renameGate ψM gM, renameGate ψS gS)

/-- The sampled operator is stored for the merged renamed budgets, if the root orders agree. -/
theorem stored_sampledOp {sM : GrowthBudget K d} {sS : GrowthBudget K d'} {ψM : I ↪ J}
    {ψS : I' ↪ J} {gM : Air I qbar XM} {gS : Air I' qbar XS} (heM : e ∘ ψM = d)
    (heS : e ∘ ψS = d') (hM : Stored φ sM gM) (hS : Stored φ sS gS) :
    Stored φ ((sM.rename ψM e).merge (sS.rename ψS e)) (sampledOp ψM ψS gM gS) :=
  (hM.rename ψM heM).kron (hS.rename ψS heS)

end Sampled

/-- **The leaf gate of a point**: the Fourier conjugate of the sampled operator `g` in the
sampling variable `js` and the cusp root `jc`, the identity on the registers `A`, reindexed to
the ports `P` of the modem by `eM`, followed by the template permutation `τ`. -/
def leafGate (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P) (g : Air J qbar X) :
    Air J qbar P :=
  glPerm _ τ * glReindex eM (glTens (FourierPump.pumpU js jc (φ ζ) n d
    (h.map_of_injective φ.injective) g, 1))

/-- **The leaf gate is stored** for the budget of the sampled operator. -/
theorem stored_leafGate {s : GrowthBudget K e} {g : Air J qbar X} (hg : Stored φ s g)
    (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P) :
    Stored φ s (leafGate js jc n d φ h eM τ g) := by
  have := (Stored.perm (s := 0) τ).mul
    (((FourierPump.stored_pumpU js jc ζ n d φ h hg).kron (Stored.one (s := 0))).reindex eM)
  rw [GrowthBudget.merge_zero, GrowthBudget.zero_merge] at this
  exact this

/-- **The last gate** `L_e = D_e J_e b_{e,γ}` (trmean.tex l.22–31): the final scalar operations
`DJ` on the scalar register `S`, the identity on the other registers `H`, reindexed to the ports
`P` of the modem by `eL`, after the permutation `b` to the nominated coordinates. -/
def lastGate {H S : Type} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S]
    (eL : H × S ≃ P) (DJ : Air J qbar S) (b : Equiv.Perm P) : Air J qbar P :=
  glReindex eL (glTens (1, DJ)) * glPerm _ b

/-- **The last gate is stored** for the budget of the final scalar operations. -/
theorem stored_lastGate {H S : Type} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S]
    {s : GrowthBudget K e} {DJ : Air J qbar S} (hDJ : Stored φ s DJ) (eL : H × S ≃ P)
    (b : Equiv.Perm P) : Stored φ s (lastGate eL DJ b) := by
  have := ((Stored.one (s := 0)).kron hDJ).reindex eL |>.mul (Stored.perm (s := 0) b)
  rw [GrowthBudget.zero_merge, GrowthBudget.merge_zero] at this
  exact this

end
end SectionConjecture.LogBound.FullRows
