import SectionConjecture.LogBound.EndpointFlags.IndexedChanges
import SectionConjecture.LogBound.PriceChange.TerminalModes

/-!
# Both endpoint permutations on the paid gates

Trcal 449–495 and pojunction 154–201. The paid schedule already
provides both ordered products in a single ordering. The comparison
therefore acts on the page alone and leaves every Taylor index fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}

namespace Schedule

variable {E : Type} {m : ℕ} {q : Ordered μ o x}

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale)
    (pc : GL s.Wire (ZMod n) →* Perm (Y i))

local notation "width₀" => Calendar.width orders r i
local notation "reg₀" j:max => Safe.post (transportModes c orders r j)
local notation "raw₀" => (reg₀ 0 ◇ Y ⇝ reg₀ 0 ◇ Y)

/-- A marking change in the paid ordering fixes all mode coordinates. -/
theorem page_label (l : Schedule E width₀ q m) (u : GL s.Wire (ZMod n)) :
    (labels c orders r i pc l).permCongr ((q.products pc).act u) =
      (Equiv.refl ((reg₀ m) i)).prodCongr (pc u) := by
  apply Equiv.ext
  intro z
  obtain ⟨y, rfl⟩ := (labels c orders r i pc l).surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact labels_act c orders r i pc l u y

/-- The gate on the arc after the initial change agrees with the
final change after the common gate. The initial markings may differ. -/
theorem gate_endpoint_square (g : Bool → E → raw₀) (l : Schedule E width₀ q m)
    (marked : ∀ a, Marked c orders r i Y pc (g a) a l) (hv : Radicals.Tame n μ) :
    let change := fun z : Vertex s n =>
      (Equiv.refl ((reg₀ m) i)).prodCongr (pc (between (s := s) z.first z.second))
    (gate c orders r Y (g true) l.tags).mat i * (change o).pmat ℂ =
      (change x).pmat ℂ * (gate c orders r Y (g false) l.tags).mat i := by
  intro change
  have sq := (q.endpoint_squares pc hv).1
  have h := EndpointFlags.reindex_square (labels c orders r i pc l)
    ((q.products pc).act (between (s := s) o.first o.second))
    ((q.products pc).act (between (s := s) x.first x.second)) sq
  rw [page_label, page_label] at h
  rw [gate_mat c orders r i Y pc _ l (marked true), gate_mat c orders r i Y pc _ l (marked false)]
  exact h

end Schedule
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
