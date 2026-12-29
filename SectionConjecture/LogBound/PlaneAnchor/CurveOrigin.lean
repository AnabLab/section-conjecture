import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}

/-- C2.5 of #2721 for trperiod, Lemma `lem:gen`. Read the dimension
of the smooth component from the same pointed projection as piece I. -/
theorem curve_origin (r : W.Restriction J) :
    PureDim (r.I.C.pt (J.seat (J.loc J.zero))) 1 := by
  obtain ⟨K, _, _, _, _, _, _, M, _, _, _, _, _, _, DC, cD, bD, _, _⟩ := W.projection
  -- Every complex point of `S.C` over the marked point comes from `DC`, where `M` has
  -- relative dimension one.
  have hS : ∀ y : S.C.X.pt ℂ, S.C.π.pt y = Sp.pt (H.loc s₀).toRingHom →
      S.C.π.rdim y.support = 1 := by
    intro y hy
    have h : (Sp.map (H.loc s₀).toRingHom).pt (Sp.pt (RingHom.id ℂ)) =
        Sp.pt (H.loc s₀).toRingHom := by
      rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
    obtain ⟨z, hz⟩ := (cD.ptEquiv' h).surjective ⟨y, hy⟩
    have hz' : cD.hom.pt z.1 = y := congrArg Subtype.val hz
    rw [← hz', Scheme.pt.support_pt, ← cD.rdim_π, bD.rdim_π, M.dim]
  -- The restriction sends the origin of `J` to the marked point `s₀`.
  have hx : (Sp.map r.p.ψ).pt (J.seat (J.loc J.zero)) = Sp.pt (H.loc s₀).toRingHom := by
    have := r.p.toHom.seat (J.loc J.zero)
    rw [← r.p.loc_lift, r.atZero] at this
    exact this
  intro x
  have key : r.I.C.π.rdim x.1.support = 1 := by
    rw [r.c.rdim_π]
    exact hS (r.c.hom.pt x.1) ((r.c.pt x).2.trans hx)
  exact key ▸ r.I.C.π.hasDim_an x

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
