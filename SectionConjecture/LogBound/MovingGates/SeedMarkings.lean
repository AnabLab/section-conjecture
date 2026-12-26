import SectionConjecture.LogBound.TateSeeds.Gate

/-!
# Seed markings of fitted routes

At a puncture use the given root order. At an ordinary vertex use
the unramified room, so that even the zero arc is allowed. Choosing
once per centre and arc makes the marking independent of the labels,
the path, and the position of a vertex on that path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts

variable {S : Bottom} (M : MarkedChart S) (U : Coords S)

/-- Existence of a formal sheet with the requested vertex arc. -/
theorem exists_isVertex (c : S.A) (u : Polynomial qbar) (clear : Clear S.C c M.q)
    (pitch : Pitch S.C c M.G M.e) (h₀ : u.coeff 0 = 0)
    (h₁ : c ∈ S.C.holes → u.coeff 1 = 1) :
    ∃ χ, IsVertex M U c u χ := by
  classical
  let e : ℕ+ := if c ∈ S.C.holes then M.e else 1
  have hp : Pitch S.C c M.G e := fun hc => by simpa [e, hc] using pitch hc
  obtain ⟨L⟩ := (M.atVertex c clear e hp).nonempty_roomLift (U.withVertex c)
  let φ : M.F.A →+* Puiseux U.Var qbar := L.marking
  have h := (isMixed_atVertex_iff M U c clear e hp φ).mp L.isMixed
  obtain ⟨P⟩ := thread_exists (none : U.Var) M.e (cusp := c ∈ S.C.holes) (r := e) (u := u)
    (fun hc => by simp [e, hc]) (fun hc => by simp [e, hc]) h₀ h₁
  have hr (y : M.F.A) : Regular (c ∈ S.C.holes) none (φ y) := by
    intro nc i hi
    obtain ⟨f, n, hn, hcoef, -⟩ := L.sweep y
    by_contra! hneg
    apply hi
    refine (hcoef i).trans ?_
    apply coeff_sew_of_not_nonneg f
    intro h
    have h' : 0 ≤ i none + (Pi.single none (n : ℤ) : U.Var → ℤ) none := h none
    rw [Pi.single_eq_same, hn nc, Nat.cast_zero, add_zero] at h'
    exact hneg.not_ge h'
  obtain ⟨χ, _, hb, hw, -⟩ := Thread.exists_slide (β := ⇑(U.baseSeries M.q)) (c := c)
    (fun x i hi => (baseSeries_support U M.q x i hi).2) h.1
    (by rw [h.2, zRoot_pow_eq]) hr P
  exact ⟨χ, hb, by rw [hw, vertexLine, zRoot_pow_eq]⟩

variable {M} {Y : Type} {r : Route S Y}

/-- Repeated vertices with the same arc get the same sheet. -/
def Route.Fit.markings (hr : r.Fit M) : r.Markings M U :=
  fun i => ⟨_, (exists_isVertex M U _ _ (hr.clear i) (hr.pitch i) (hr.zero i) (hr.one i)).choose_spec⟩

theorem Route.Fit.markings_eq {Y' : Type} {r' : Route S Y'} (hr : r.Fit M) (hr' : r'.Fit M)
    {i : Fin (r.n + 1)} {j : Fin (r'.n + 1)}
    (hc : r.centre i = r'.centre j) (hu : r.arc i = r'.arc j) :
    (hr.markings U i).1 = (hr'.markings U j).1 := by
  unfold markings
  dsimp only
  congr 1
  rw [hc, hu]

/-- Every choice of markings can be restricted to the cusp fibre,
including after prescribed changes of label. -/
theorem Route.Fit.rooted (hr : r.Fit M) (γ : r.Markings M U) (i : Fin (r.n+1)) (y : M.F.A) :
    (γ i).1 y ∈ (TateSeeds.fibre U).Rooted := by
  classical
  obtain ⟨_, _, _, h⟩ := lit_route U r
  obtain ⟨_, _, _, hl⟩ := h M hr
  exact TateSeeds.rooted_of_lit (hl γ) i y

theorem exists_seed_markings (r : Route S Y) (hr : r.Fit M) :
    ∃ γ : r.Markings M U, ∀ i y, (γ i).1 y ∈ (TateSeeds.fibre U).Rooted :=
  ⟨hr.markings U, hr.rooted U _⟩

end SectionConjecture.LogBound.MovingGates
