import SectionConjecture.LogBound.MarkedCharts.Basic
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# Level torsors of a dyadic local system on the punctured line

Rows H2–H4 of the work list on #2098 (trmark 189–220; oai-miner's notes on #2120, 8094240717
item 4 and 8094826397 item 2). A marked chart (`MarkedChart`) needs a level torsor `F` over the
punctured line `S.C.B`, a reduction `Reduces 2 F S.F₀` to the fixed bottom level, a root order
with `Pitch`, and the diagonal frames. This file builds all of them from one integral dyadic
local system, so that they apply to whichever block is built.

The local system is given by its monodromy at a geometric point `x` of `Spec R`: a continuous
homomorphism `ρ` from the étale loops at `x` to `GL n ℤ_[2]`. For an `ArithmeticSystem 2 H n`
that is integral in its coordinates, this is `tr s s`.

* `level ρ b`: the reduction of `ρ` modulo `2 ^ b`.
* `IsFrameTorsor ρ b F`: `F` is the full frame torsor of `ρ` at level `2 ^ b`. Its points over
  `x` are the frames `GL n (ZMod (2 ^ b))`. A loop `g` acts on them by `level ρ b g` on the left,
  and the structure group acts by right multiplication.
* `exists_frameTorsor` (H2): this torsor exists. It comes from the Galois correspondence for
  finite étale algebras (`EtSite.realize`).
* `reduces_of_isFrameTorsor` (H3): for `1 ≤ b₀ ≤ b`, reduction of frames is a torsor map. Its
  group map `GL n (ZMod (2 ^ b)) → GL n (ZMod (2 ^ b₀))` is onto, with a `2`-group kernel.
* `markedChart` (H4): a marked chart over the bottom data with bottom level `F₀`. Its root
  order is the order of the structure group, so that `Pitch` holds (`Pitch` asks the group
  order to divide the root order). Its frames come from `Jet.DiagonalFrame.of_prerequisites`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

/-- The bottom data `S` with its bottom level replaced by `F₀`. -/
abbrev Bottom.withLevel (S : Bottom) {G₀ : Type} [Group G₀] [Finite G₀] (F₀ : Torsor S.C.B G₀) :
    Bottom where
  A := S.A
  m := S.m
  C := S.C
  c := S.c
  G₀ := G₀
  F₀ := F₀

namespace LevelTorsors

variable {R : Type} [CommRing R] {x : (EtSite (Sp R)).pt} {n : Type} [Fintype n] [DecidableEq n]

/-- The reduction modulo `2 ^ b` of an integral monodromy representation. -/
def level (ρ : EtPath x x →* GL n ℤ_[2]) (b : ℕ) : EtPath x x →* GL n (ZMod (2 ^ b)) :=
  (GeneralLinearGroup.map (PadicInt.toZModPow b)).comp ρ

variable [ConnectedSpace (PrimeSpectrum R)]

/-- `F` is the full frame torsor of `ρ` at level `2 ^ b`. Its points over `x` are identified
with the frames `GL n (ZMod (2 ^ b))`, so that a loop `g` acts by `level ρ b g` on the left and
an element `h` of the structure group acts by right multiplication. -/
def IsFrameTorsor (ρ : EtPath x x →* GL n ℤ_[2]) (b : ℕ)
    (F : Torsor R (GL n (ZMod (2 ^ b)))) : Prop :=
  ∃ e : GL n (ZMod (2 ^ b)) ≃ Sol x.rv F.A,
    (∀ g i, g.trSol (e i) = e (level ρ b g * i)) ∧
      ∀ h i, (e i).comp (F.act h : F.A →ₐ[R] F.A) = e (i * h)

/-- (H2) **The frame torsor at level `2 ^ b`** of a continuous integral dyadic local system. -/
theorem exists_frameTorsor (ρ : EtPath x x →* GL n ℤ_[2]) (hρ : Continuous ρ) (b : ℕ) :
    ∃ F : Torsor R (GL n (ZMod (2 ^ b))), IsFrameTorsor ρ b F := by
  sorry

/-- (H3) **Reduction to the bottom level.** For `1 ≤ b₀ ≤ b`, the frame torsor at level `2 ^ b`
reduces to the one at level `2 ^ b₀`: reduction of frames is a torsor map, over the reduction
`GL n (ZMod (2 ^ b)) → GL n (ZMod (2 ^ b₀))`, which is onto with a `2`-group kernel. -/
theorem reduces_of_isFrameTorsor (ρ : EtPath x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀)
    (hb : b₀ ≤ b) {F : Torsor R (GL n (ZMod (2 ^ b)))} {F₀ : Torsor R (GL n (ZMod (2 ^ b₀)))}
    (hF : IsFrameTorsor ρ b F) (hF₀ : IsFrameTorsor ρ b₀ F₀) :
    Reduces 2 F F₀ := by
  sorry

end LevelTorsors

open LevelTorsors

variable {n : Type} [Fintype n] [DecidableEq n]

/-- (H4) **A marked chart from a dyadic local system.** Over the bottom data `S` with bottom
level the frame torsor `F₀` at level `2 ^ b₀`, the frame torsor `F` at level `2 ^ b` gives a
marked chart with centre `q`. Its root order is the order of `GL n (ZMod (2 ^ b))`. -/
def markedChart (S : Bottom) [ConnectedSpace (PrimeSpectrum S.C.B)] {x : (EtSite (Sp S.C.B)).pt}
    (ρ : EtPath x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b)
    {F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))} (hF₀ : IsFrameTorsor ρ b₀ F₀)
    (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))) (hF : IsFrameTorsor ρ b F)
    (q : S.A →+* qbar) (clear : Clear S.C S.c q) : MarkedChart (S.withLevel F₀) where
  q := q
  clear := clear
  G := GL n (ZMod (2 ^ b))
  F := F
  reduces := reduces_of_isFrameTorsor ρ h0 hb hF hF₀
  e := ⟨Nat.card (GL n (ZMod (2 ^ b))), Nat.card_pos⟩
  pitch _ := dvd_rfl
  frame := (Jet.DiagonalFrame.of_prerequisites.diag F).some

/-- (H2–H4) **Marked charts exist for every dyadic local system** on the punctured line. For
`1 ≤ b₀ ≤ b` there are the frame torsors `F₀` and `F` at levels `2 ^ b₀` and `2 ^ b`, and a
marked chart over the bottom data with bottom level `F₀`, centre `q` and level `F`. -/
theorem exists_markedChart (S : Bottom) [ConnectedSpace (PrimeSpectrum S.C.B)]
    {x : (EtSite (Sp S.C.B)).pt} (ρ : EtPath x x →* GL n ℤ_[2]) (hρ : Continuous ρ)
    {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) (q : S.A →+* qbar) (clear : Clear S.C S.c q) :
    ∃ (F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))) (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))),
      IsFrameTorsor ρ b₀ F₀ ∧ IsFrameTorsor ρ b F ∧
      ∃ M : MarkedChart (S.withLevel F₀), M.q = q ∧ M.F ≍ F := by
  obtain ⟨F₀, hF₀⟩ := exists_frameTorsor ρ hρ b₀
  obtain ⟨F, hF⟩ := exists_frameTorsor ρ hρ b
  exact ⟨F₀, F, hF₀, hF, markedChart S ρ h0 hb hF₀ F hF q clear, rfl, HEq.rfl⟩

end SectionConjecture.LogBound.MarkedCharts
