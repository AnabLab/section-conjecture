import SectionConjecture.LogBound.SeedEstimates.ColumnTransport

/-!
# Frames of desk points along étale paths of the desk

Part of #2120 (H instruction (c): the auxiliary vector, and the central arrows over the desk).
A desk is a connected base `R₀` with a finite étale algebra `E`. It receives the base of a hall
by `κ₀ : H.A →+* R₀` and the frame torsor at level `n` by `κ : F.T n →+* E`, compatibly.

* `deskPoint`: a complex point of `E` over `u`, restricted to the torsor, is a point over the
  location of any mark `s` with `u ∘ κ₀ = loc s`.
* `deskRoute`: an étale path of the desk between complex points is sent to a route of the hall
  (`mapEtalePath` along `Sp κ₀`).
* `deskPoint_sol`: **the étale path ↔ route step.** Transport along the desk path, then
  restriction, equals restriction, then transport along the route (`EtalePathAction.natural`).
* `deskCmp`: the frame comparison of a desk point, the unique `b` with
  `push b (deskPoint x) = frame s`. Along a desk path it is multiplied on the left by `trZ` of
  the route (`deskCmp_sol`, by `TorsorFrame.tr_frame`). A deck change `g` acting as `push g`
  on the torsor multiplies it on the right by `g⁻¹` (`deskCmp_comp`).
* `FrameComparison`: these two laws for loops at one complex base point, the interface shared
  with the central arrows; `FrameComparison.ofFrame` builds it; `column_invariant`: a vector
  fixed by the monodromy has the same column at every point of a loop orbit.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open MarkedCharts.HallFrames

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- **Frame comparison on a desk.** Points of `E` over the complex base point `u` carry a
comparison with the fixed frame. A deck change multiplies it on the right by the inverse, the
étale loops of the desk act on the left through `ρ`. -/
structure FrameComparison {R₀ E : Type} [CommRing R₀] [CommRing E] [Algebra R₀ E]
    [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E]
    (u : R₀ →+* ℂ) {G : Type} [Group G] (deck : G → E →ₐ[R₀] E)
    (ρ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u) → G) where
  /-- The comparison of a point with the fixed frame. -/
  cmp : Sol (EtalePathAction.seat u).rv E → G
  /-- A deck change acts on the right. -/
  equivariant (g : G) (x : Sol (EtalePathAction.seat u).rv E) :
    cmp (x.comp (deck g)) = cmp x * g⁻¹
  /-- An étale loop acts on the left by its monodromy. -/
  transport (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u))
    (x : Sol (EtalePathAction.seat u).rv E) : cmp (γ.trSol x) = ρ γ * cmp x

variable {I : Type} [DecidableEq I] [Fintype I]

/-- **Columns along loop orbits.** A vector fixed by the monodromy of every loop has the same
column `cmp⁻¹ *ᵥ w` at a point and at its transport along any loop. -/
theorem FrameComparison.column_invariant {R₀ E : Type} [CommRing R₀] [CommRing E]
    [Algebra R₀ E] [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E]
    [Module.Finite R₀ E] {u : R₀ →+* ℂ} {n : ℕ} {deck : GL I (DigitRing n) → E →ₐ[R₀] E}
    {ρ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u) → GL I (DigitRing n)}
    (C : FrameComparison u deck ρ) {w : I → DigitRing n} (hw : ∀ γ, (ρ γ).val *ᵥ w = w)
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u))
    (x : Sol (EtalePathAction.seat u).rv E) :
    (C.cmp (γ.trSol x))⁻¹.val *ᵥ w = (C.cmp x)⁻¹.val *ᵥ w := by
  have fixed : (ρ γ)⁻¹.val *ᵥ w = w := by
    conv_lhs => rw [← hw γ]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  rw [C.transport, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec, fixed]

section Desk

variable {H : Hall} {X : ArithmeticSystem 2 H I} {h : X.Integral}
    (F : ArithmeticSystem.TorsorFrame h) (n : ℕ)
    {R₀ E : Type} [CommRing R₀] [CommRing E] [Algebra R₀ E]
    [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E]
    (κ₀ : H.A →+* R₀) (κ : F.T n →+* E)
    (hκ : κ.comp (algebraMap H.A (F.T n)) = (algebraMap R₀ E).comp κ₀)

omit [ConnectedSpace (PrimeSpectrum R₀)] in
/-- The seat of a complex desk point is the seat of the mark below it. -/
theorem desk_seat {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom) :
    (Sp.map κ₀).pt (Sp.pt u) = H.seat (H.loc s) := by
  change _ = Sp.pt (H.loc s).toRingHom
  rw [← hs]
  ext
  exact (Sp.map_comp u κ₀).symm

/-- A complex desk point, restricted to the frame torsor, over the location of the mark. -/
def deskPoint {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    (x : Sol u E) : Sol (H.loc s).toRingHom (F.T n) :=
  ⟨x.toRingHom.comp κ, fun a => by
    change x (κ (algebraMap H.A (F.T n) a)) = (H.loc s).toRingHom a
    rw [← RingHom.comp_apply κ, hκ, RingHom.comp_apply, Sol.commutes, ← hs]
    rfl⟩

omit [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E] in
@[simp] theorem deskPoint_apply {u : R₀ →+* ℂ} {s : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (x : Sol u E) (a : F.T n) :
    deskPoint F n κ₀ κ hκ hs x a = x (κ a) := rfl

/-- The route of the hall under an étale path of the desk between complex points. -/
def deskRoute {u u' : R₀ →+* ℂ} {s s' : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    (hs' : u'.comp κ₀ = (H.loc s').toRingHom) (γ : EtalePathAction.Line u u') :
    H.Route (H.loc s) (H.loc s') :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath (Sp.map κ₀)
    (desk_seat κ₀ hs) (desk_seat κ₀ hs') γ

/-- **The étale path ↔ route step.** Transporting a desk point along a desk path and then
restricting it to the torsor is transporting the restriction along the route below. -/
theorem deskPoint_sol {u u' : R₀ →+* ℂ} {s s' : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (hs' : u'.comp κ₀ = (H.loc s').toRingHom)
    (γ : EtalePathAction.Line u u') (x : Sol u E) :
    deskPoint F n κ₀ κ hκ hs' (EtalePathAction.sol γ x) =
      (deskRoute κ₀ hs hs' γ).sol (deskPoint F n κ₀ κ hκ hs x) :=
  Sol.ext fun a => (RingHom.congr_fun (EtalePathAction.natural κ₀ (desk_seat κ₀ hs)
    (desk_seat κ₀ hs') κ hκ γ (deskPoint F n κ₀ κ hκ hs x) x rfl) a).symm

omit [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E] in
/-- A deck change acting as `push g` on the torsor. -/
theorem deskPoint_comp {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    {g : GL I (DigitRing n)} {d : E →ₐ[R₀] E} (hd : ∀ a, d (κ a) = κ ((F.T n).act g⁻¹ a))
    (x : Sol u E) :
    deskPoint F n κ₀ κ hκ hs (x.comp d) = (F.T n).pushSol g (deskPoint F n κ₀ κ hκ hs x) :=
  Sol.ext fun a => congrArg x (hd a)

/-- The frame comparison of a desk point: the unique `b` with `push b (deskPoint x) = frame s`. -/
def deskCmp {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom) (x : Sol u E) :
    GL I (DigitRing n) :=
  (Equiv.ofBijective _ ((F.T n).bijective_pushSol (deskPoint F n κ₀ κ hκ hs x))).symm
    (F.frame n s)

omit [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E] in
theorem pushSol_deskCmp {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    (x : Sol u E) :
    (F.T n).pushSol (deskCmp F n κ₀ κ hκ hs x) (deskPoint F n κ₀ κ hκ hs x) = F.frame n s :=
  Equiv.ofBijective_apply_symm_apply (fun g => (F.T n).pushSol g (deskPoint F n κ₀ κ hκ hs x))
    ((F.T n).bijective_pushSol _) (F.frame n s)

omit [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E] in
theorem deskCmp_eq {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    {x : Sol u E} {b : GL I (DigitRing n)}
    (hb : (F.T n).pushSol b (deskPoint F n κ₀ κ hκ hs x) = F.frame n s) :
    deskCmp F n κ₀ κ hκ hs x = b :=
  ((F.T n).bijective_pushSol _).injective ((pushSol_deskCmp F n κ₀ κ hκ hs x).trans hb.symm)

/-- **Frames along a desk path.** The comparison is multiplied on the left by the monodromy of
the route below. -/
theorem deskCmp_sol {u u' : R₀ →+* ℂ} {s s' : H.Mark}
    (hs : u.comp κ₀ = (H.loc s).toRingHom) (hs' : u'.comp κ₀ = (H.loc s').toRingHom)
    (γ : EtalePathAction.Line u u') (x : Sol u E) :
    deskCmp F n κ₀ κ hκ hs' (EtalePathAction.sol γ x) =
      ArithmeticSystem.toDigitRing n (h.trZ s s' (deskRoute κ₀ hs hs' γ)) *
        deskCmp F n κ₀ κ hκ hs x := by
  apply deskCmp_eq
  rw [deskPoint_sol, Torsor.pushSol_mul, ← sol_pushSol, pushSol_deskCmp]
  exact F.tr_frame n s s' _

omit [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E] in
/-- **Frames under a deck change.** A deck change acting as `push g` multiplies the comparison
on the right by `g⁻¹`. -/
theorem deskCmp_comp {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    {g : GL I (DigitRing n)} {d : E →ₐ[R₀] E} (hd : ∀ a, d (κ a) = κ ((F.T n).act g⁻¹ a))
    (x : Sol u E) :
    deskCmp F n κ₀ κ hκ hs (x.comp d) = deskCmp F n κ₀ κ hκ hs x * g⁻¹ := by
  apply deskCmp_eq
  rw [deskPoint_comp F n κ₀ κ hκ hs hd, ← Torsor.pushSol_mul, mul_assoc, inv_mul_cancel,
    mul_one, pushSol_deskCmp]

/-- **The frame comparison of a torsor frame on a desk**, at one complex base point and one
mark below it. The monodromy of a loop is `trZ` of its route. -/
def FrameComparison.ofFrame {u : R₀ →+* ℂ} {s₀ : H.Mark}
    (hs₀ : u.comp κ₀ = (H.loc s₀).toRingHom) (deck : GL I (DigitRing n) → E →ₐ[R₀] E)
    (hdeck : ∀ g a, deck g (κ a) = κ ((F.T n).act g⁻¹ a)) :
    FrameComparison u deck
      (fun γ => ArithmeticSystem.toDigitRing n (h.trZ s₀ s₀ (deskRoute κ₀ hs₀ hs₀ γ))) where
  cmp x := deskCmp F n κ₀ κ hκ hs₀ (EtalePathAction.read u x)
  equivariant g x := deskCmp_comp F n κ₀ κ hκ hs₀ (hdeck g) (EtalePathAction.read u x)
  transport γ x := deskCmp_sol F n κ₀ κ hκ hs₀ hs₀ γ (EtalePathAction.read u x)

omit [ConnectedSpace (PrimeSpectrum R₀)] [Algebra.Etale R₀ E] [Module.Finite R₀ E] in
/-- **The notes column through the comparison.** A column `c` fixed by the frame relation
`b *ᵥ c = w` at every `b` taking the point to the frame (as `composite_columns` gives) is
`(deskCmp x)⁻¹ *ᵥ w` when the point is the restriction of the desk point `x`. -/
theorem column_eq_deskCmp {u : R₀ →+* ℂ} {s : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    {K : Type} [CommRing K] (p : F.T n →+* K) (σ : K →+* ℂ) (x : Sol u E)
    (hp : σ.comp p = (deskPoint F n κ₀ κ hκ hs x).toRingHom) {c w : I → DigitRing n}
    (hc : ∀ b, (F.T n).push b (σ.comp p) = (F.frame n s).toRingHom → b.val *ᵥ c = w) :
    c = (deskCmp F n κ₀ κ hκ hs x)⁻¹.val *ᵥ w := by
  have e := hc (deskCmp F n κ₀ κ hκ hs x) (by
    rw [hp, ← Torsor.pushSol_toRingHom, pushSol_deskCmp])
  rw [← e, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

section Column

variable {O : VariationTuple} (V : TensorPresentation O I) (a : ∀ j, Pass H (O.U j))

/-- **The column is constant along desk paths whose routes are field maps on the arms.** Let
`d` say that the lifts of the marks lie over the centre of the arms, and let the lifts of the
route below the desk path be one route `O.Along φ` (the input: the passes are constant on the
tip). Then the column `(deskCmp x)⁻¹ *ᵥ shift d *ᵥ v` of an invariant vector `v` is the same at
both ends. -/
theorem deskColumn_sol
    (proj : ∀ s t (r : H.Route (H.loc s) (H.loc t)), h.trZ s t r =
      V.tr (x := fun j => (a j).lift s) (y := fun j => (a j).lift t)
        (fun j => (a j).sendLift s t r))
    {v : I → ℤ} (hv : V.InvariantVector v) {u u' : R₀ →+* ℂ}
    {s s' : H.Mark} (hs : u.comp κ₀ = (H.loc s).toRingHom)
    (hs' : u'.comp κ₀ = (H.loc s').toRingHom) (ds : O.Same O.cp (fun j => (a j).lift s))
    (ds' : O.Same O.cp (fun j => (a j).lift s')) (γ : EtalePathAction.Line u u')
    {φ : ℂ →+* ℂ} (w : O.Along φ (fun j => (a j).lift s) (fun j => (a j).lift s'))
    (hw : (fun j => (a j).sendLift s s' (deskRoute κ₀ hs hs' γ)) = w.route) (x : Sol u E) :
    (deskCmp F n κ₀ κ hκ hs' (EtalePathAction.sol γ x))⁻¹.val *ᵥ
        (fun k => (((V.shift ds').val *ᵥ v) k : DigitRing n)) =
      (deskCmp F n κ₀ κ hκ hs x)⁻¹.val *ᵥ
        (fun k => (((V.shift ds).val *ᵥ v) k : DigitRing n)) := by
  have carry := (carry_column V a proj F hv (deskRoute κ₀ hs hs' γ) w hw ds ds'
    (pushSol_deskCmp F n κ₀ κ hκ hs x) (c := (deskCmp F n κ₀ κ hκ hs x)⁻¹.val *ᵥ
      (fun k => (((V.shift ds).val *ᵥ v) k : DigitRing n))) (by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec])).2
  rw [← deskCmp_sol] at carry
  rw [← carry, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

end Column

end Desk

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
