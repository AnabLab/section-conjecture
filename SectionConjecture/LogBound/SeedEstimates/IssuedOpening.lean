import SectionConjecture.LogBound.SeedEstimates.TableTransfer
import SectionConjecture.LogBound.SeedEstimates.CuspRail

/-!
# The opening of a table on its own rooted line

Trmark 194–212 and 370–395. Choose the map on the issued room
and the full frame on the punctured line before varying the
embedding or choosing a displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction
open HodgeBounds PuiseuxBounds MarkedCharts TraceCharts CuspLine

local instance issuedOpeningDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {H : Hall} {D : Cage H} {hc : D.cusp} {d : ℕ+}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {F : Torsor D.W.A (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    (a : TableLevel M D F) (r : Room S.c M.F M.e) [ConnectedSpace (PrimeSpectrum r.D)]

local notation "edge₀" => rooted D hc d
local notation "proj₀" => projection D hc d
local notation "rail₀" => rail D hc d a.base.toRingHom

/-- The frame works for all later comparisons on the given rooted line. -/
theorem issued_opening (full : FullRoom r) (hr : Reads r)
    (cusp : S.c ∈ S.C.holes) (zero : a.base S.c = 0) (order : d = M.e)
    (δ : r.E →+* qbar)
    (hδ : r.Over M.q δ) {u : (edge D hc).Deck d →+* ℂ} {x : H.A →+* ℂ}
    {a₀ : Ray (edge₀).A} (h : (edge₀).Runs a₀ x u)
    (σ₀ : qbar →+* ℂ) (start : x.comp a.base.toRingHom = σ₀.comp M.q)
    {x' : D.W.A →+* ℂ} (eu : u.comp (proj₀) = x')
    (w : Sol x' F.A) (A : GL I ℤ_[2]) :
    ∃ (j : r.D →+* (edge₀).A) (B : GL I ℤ_[2]),
      j.comp (algebraMap (Polynomial S.A) r.D) = rail₀ ∧
      CarriesOpening a r j (proj₀) δ h σ₀ eu w A B := by
  have base := CuspLine.rail_base D hc d a.base.toRingHom a.line a.line_base
  have coord := CuspLine.rail_time D hc d a.base.toRingHom a.line a.coord (c := S.c) zero
  have axis : (proj₀) (a.line S.C.w) = (edge₀).loc
      ((rail₀) (Polynomial.C S.c + Polynomial.X ^ M.e.val)) := by
    rw [← order]
    exact coord
  obtain ⟨j, hj, _⟩ := on_issued_room (E := edge₀) r hr cusp (rail₀)
    (rail_X ..) ((proj₀).comp a.line) base axis
  have eq : j.comp (algebraMap (Polynomial S.A) r.D) = rail₀ := RingHom.ext hj
  obtain ⟨B, carry⟩ := table_transfer (E := edge₀) a r (rail₀) (rail_X ..) j eq
    full hr cusp (proj₀) base axis (rail_face D hc d a.base.toRingHom) δ hδ h σ₀ start eu w A
  exact ⟨j, B, eq, carry⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
