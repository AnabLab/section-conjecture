import SectionConjecture.LogBound.SeedEstimates.DeskFrames

/-!
# Desk routes along passes and at a changed mark

Part of #2120 (the H certificate, (P1): the endpoint readings of a central arrow). A desk route
(`deskRoute`) is the route of a hall under an étale path of a desk base `R₀`, read through a map
`κ₀` from the hall into `R₀`. Here it is moved to another hall and to another mark.

* `sendLift_deskRoute`: a pass sends the desk route through `κ₀` to the desk route through
  `κ₀ ∘ ψ` (naturality of `mapEtalePath`).
* `deskRoute_congr`: equal maps give equal desk routes.
* `deskRoute_dock`: at a second mark over the same location, the desk route is the first one
  conjugated by the dock between the two marks.
* `trZ_pull`: the integral transport of a pulled system is that of the system along the sent
  route, between the lifted marks.
* `intertwines_dock`: a matrix intertwining the integral transports of two systems along every
  route, composed with the dock transport of the target, intertwines the transport of a loop at
  the first mark with the transport of the conjugated loop at the second mark.
* `dock_normalize`: read in the frames at one common mark, this matrix is the intertwiner itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix

variable {H J : Hall} {R₀ : Type} [CommRing R₀]

/-- Two marks below one complex desk point have the same location. -/
theorem loc_eq_of_desk {κ₀ : H.A →+* R₀} {u : R₀ →+* ℂ} {s t : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (ht : u.comp κ₀ = (H.loc t).toRingHom) :
    H.loc s = H.loc t :=
  Sol.ext fun x => RingHom.congr_fun (hs.symm.trans ht) x

/-- Below a pass, a desk point over a mark lies over the lifted mark. -/
theorem desk_lift (f : Pass H J) (κ₀ : H.A →+* R₀) {u : R₀ →+* ℂ} {s : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) :
    u.comp (κ₀.comp f.ψ) = (J.loc (f.lift s)).toRingHom := by
  rw [← RingHom.comp_assoc, hs, f.loc_lift]
  rfl

/-- **Desk routes along a pass.** The pass sends the desk route through `κ₀` to the desk route
through `κ₀ ∘ ψ`, between the lifted marks. -/
theorem sendLift_deskRoute (f : Pass H J) (κ₀ : H.A →+* R₀) {u u' : R₀ →+* ℂ} {s s' : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (hs' : u'.comp κ₀ = (H.loc s').toRingHom)
    (γ : EtalePathAction.Line u u') :
    f.sendLift s s' (deskRoute κ₀ hs hs' γ) =
      deskRoute (κ₀.comp f.ψ) (desk_lift f κ₀ hs) (desk_lift f κ₀ hs') γ :=
  mapEtalePath_comp_of_eq _ _ _ (Sp.map_comp _ _) _ _ _ _ _ _ _

/-- Equal maps into the desk base give equal desk routes. -/
theorem deskRoute_congr {κ₀ κ₁ : H.A →+* R₀} (e : κ₀ = κ₁) {u u' : R₀ →+* ℂ} {s s' : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (hs' : u'.comp κ₀ = (H.loc s').toRingHom)
    (ht : u.comp κ₁ = (H.loc s).toRingHom) (ht' : u'.comp κ₁ = (H.loc s').toRingHom)
    (γ : EtalePathAction.Line u u') :
    deskRoute κ₀ hs hs' γ = deskRoute κ₁ ht ht' γ := by
  subst e
  rfl

private theorem mapEtalePath_dock {X : Scheme.{0}} (g : X ⟶ Sp H.A) {a b : X.pt ℂ}
    (w : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath a b) {x y : H.Pt}
    (e : x = y) (p : g.pt a = H.seat x) (q : g.pt b = H.seat x) (p' : g.pt a = H.seat y)
    (q' : g.pt b = H.seat y) :
    OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath g p' q' w =
      (H.dock e.symm).trans
        ((OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath g p q w).trans
          (H.dock e)) := by
  subst e
  rw [Hall.dock_rfl, Site.FPath.refl_trans, Site.FPath.trans_refl]

/-- **A desk loop at a changed mark.** At a second mark `t` over the location of `s`, the desk
loop is the loop at `s` conjugated by the dock between the two marks. -/
theorem deskRoute_dock (κ₀ : H.A →+* R₀) {u : R₀ →+* ℂ} {s t : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (ht : u.comp κ₀ = (H.loc t).toRingHom)
    (γ : EtalePathAction.Line u u) :
    deskRoute κ₀ ht ht γ =
      (H.dock (loc_eq_of_desk hs ht).symm).trans
        ((deskRoute κ₀ hs hs γ).trans (H.dock (loc_eq_of_desk hs ht))) :=
  mapEtalePath_dock _ γ (loc_eq_of_desk hs ht) _ _ _ _

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The integral transport of a pulled system: that of the system along the sent route, between
the lifted marks. -/
theorem trZ_pull {X : ArithmeticSystem 2 J I} (h : X.Integral) (f : Pass H J)
    (h' : (X.pull f).Integral) (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    h'.trZ s t r = h.trZ (f.lift s) (f.lift t) (f.sendLift s t r) :=
  ArithmeticSystem.Integral.up_injective (by
    rw [ArithmeticSystem.Integral.up_trZ, ArithmeticSystem.Integral.up_trZ]
    rfl)

/-- Equal systems have equal integral transports. -/
theorem trZ_of_eq {X Y : ArithmeticSystem 2 H I} (hX : X.Integral) (hY : Y.Integral) (e : X = Y)
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : hX.trZ s t r = hY.trZ s t r := by
  subst e
  rfl

/-- The transport of a conjugated loop at the second mark of a dock. -/
theorem trZ_dock_conj {X : ArithmeticSystem 2 H I} (h : X.Integral) {s t : H.Mark}
    (e : H.loc s = H.loc t) (r : H.Route (H.loc s) (H.loc s)) :
    h.trZ t t ((H.dock e.symm).trans (r.trans (H.dock e))) * h.trZ s t (H.dock e) =
      h.trZ s t (H.dock e) * h.trZ s s r := by
  have back : X.tr t s (H.dock e.symm) * X.tr s t (H.dock e) = 1 := by
    rw [← X.tr_trans, ← Hall.dock_trans, Hall.dock_rfl, X.tr_refl]
  apply ArithmeticSystem.Integral.up_injective
  simp only [map_mul, ArithmeticSystem.Integral.up_trZ]
  rw [X.tr_trans, X.tr_trans, mul_assoc _ (X.tr t s _), back, mul_one]

variable {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

/-- **An intertwiner moved by a dock.** If `C` intertwines the integral transports of `X₁` and
`X₂` along every route of the hall, then `trZ₂ (dock e) * C` intertwines the transport of `X₁`
along a loop at `s` with that of `X₂` along the conjugated loop at `t`. -/
theorem intertwines_dock {X₁ : ArithmeticSystem 2 H I₁} {X₂ : ArithmeticSystem 2 H I₂}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral) (C : Matrix I₂ I₁ ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C)
    {s t : H.Mark} (e : H.loc s = H.loc t) (r : H.Route (H.loc s) (H.loc s)) :
    ((h₂.trZ s t (H.dock e)).val * C) * (h₁.trZ s s r).val =
      (h₂.trZ t t ((H.dock e.symm).trans (r.trans (H.dock e)))).val *
        ((h₂.trZ s t (H.dock e)).val * C) := by
  rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, ← Units.val_mul, ← trZ_dock_conj h₂ e r,
    Units.val_mul, Matrix.mul_assoc]

/-- **Docks from a common mark.** Read both systems in their frames at one mark `m₀` over the
location of `m₁` and `m₂`. The intertwiner `trZ₂ (dock) * C` between the marks `m₁` and `m₂` then
becomes `C` itself. -/
theorem dock_normalize {X₁ : ArithmeticSystem 2 H I₁} {X₂ : ArithmeticSystem 2 H I₂}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral) (C : Matrix I₂ I₁ ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C)
    {m₀ m₁ m₂ : H.Mark} (e₁ : H.loc m₀ = H.loc m₁) (e₂ : H.loc m₀ = H.loc m₂)
    (e : H.loc m₁ = H.loc m₂) :
    (h₂.trZ m₀ m₂ (H.dock e₂))⁻¹.val * ((h₂.trZ m₁ m₂ (H.dock e)).val * C) *
      (h₁.trZ m₀ m₁ (H.dock e₁)).val = C := by
  have hd : h₂.trZ m₁ m₂ (H.dock e) * h₂.trZ m₀ m₁ (H.dock e₁) = h₂.trZ m₀ m₂ (H.dock e₂) := by
    apply ArithmeticSystem.Integral.up_injective
    simp only [map_mul, ArithmeticSystem.Integral.up_trZ]
    rw [← X₂.tr_trans, ← Hall.dock_trans]
  calc (h₂.trZ m₀ m₂ (H.dock e₂))⁻¹.val * ((h₂.trZ m₁ m₂ (H.dock e)).val * C) *
        (h₁.trZ m₀ m₁ (H.dock e₁)).val
      = (h₂.trZ m₀ m₂ (H.dock e₂))⁻¹.val * ((h₂.trZ m₁ m₂ (H.dock e)).val *
          (C * (h₁.trZ m₀ m₁ (H.dock e₁)).val)) := by simp only [Matrix.mul_assoc]
    _ = (h₂.trZ m₀ m₂ (H.dock e₂))⁻¹.val * ((h₂.trZ m₁ m₂ (H.dock e)).val *
          ((h₂.trZ m₀ m₁ (H.dock e₁)).val * C)) := by rw [hC]
    _ = ((h₂.trZ m₀ m₂ (H.dock e₂))⁻¹ *
          (h₂.trZ m₁ m₂ (H.dock e) * h₂.trZ m₀ m₁ (H.dock e₁))).val * C := by
        simp only [Units.val_mul, Matrix.mul_assoc]
    _ = C := by rw [hd, inv_mul_cancel, Units.val_one, Matrix.one_mul]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
