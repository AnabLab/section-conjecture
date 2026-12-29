import SectionConjecture.LogBound.TorusCharts.SubdividedPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The auxiliary paths on the punctured line

Trmark 163–186 and [M] 7140–7178. At the working parameter `w = c`,
on every lift, take paths in the punctured line from the moving base
point `cusp + c` to the auxiliary sections. The conditions recorded in
`Routes.Auxiliary` are those read by the consumers (#2719):

* (R1) separation at `w = 0` from all punctures, except for the cusp
  at the base point (trmark 177–178, [M] 7165–7172);
* (R2) the patches are flat: disks inside the punctured line, as
  needed for `Jet.Edge` on the vertical slices;
* (R3) one base point for out-and-back walks, on a line with at least
  two punctures (the period tour).

The generation condition (R4) of [M] 7149–7151 needs the seed's local
system. It is kept as the named hypothesis `Generates` on the
transport, which the construction carries along unchanged.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence Metric

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}

namespace Routes

variable {E A Q : Type} (d : B.Routes E A Q) (σ : k →+* ℂ)

/-- The punctured line at a lift: the complement of the punctures. -/
def line (x : B.Fibre) : Set ℂ := {z | ∀ q, z ≠ σ (x (d.puncture q))}

/-- The punctures are the complement of the line. -/
theorem compl_line (x : B.Fibre) :
    (d.line σ x)ᶜ = Set.range fun q => σ (x (d.puncture q)) := by
  ext z
  simp [line, eq_comm]

/-- The auxiliary paths with the conditions (R1)–(R3) of #2719. -/
structure Auxiliary where
  /-- The moving base point near the cusp. -/
  base : E
  /-- The puncture at the cusp, the limit of the base point. -/
  cusp : Q
  /-- The working parameter. -/
  c : ℂ
  /-- Every path starts at the base point. -/
  start : ∀ a, d.start a = base
  /-- No path ends at the base point. -/
  finish_ne : ∀ a, d.finish a ≠ base
  /-- At `w = 0` the base point is the cusp. -/
  limit : d.fixed base = d.puncture cusp
  /-- At `w = c` the base point is `cusp + c`. -/
  atBase : ∀ x, d.atC x base = σ (x (d.puncture cusp)) + c
  /-- The auxiliary sections do not move with `w`. -/
  atAux : ∀ x e, e ≠ base → d.atC x e = σ (x (d.fixed e))
  /-- (R1) Separation from every puncture except the cusp at the base. -/
  avoid : ∀ e q, d.avoid e q ↔ ¬(e = base ∧ q = cusp)
  /-- (R2) The patches are disks inside the punctured line. -/
  flat : ∀ x a, ∀ W ∈ d.patches x a, ∃ z r, W = ball z r ∧ closedBall z r ⊆ d.line σ x
  /-- (R3) At least two punctures. -/
  two : ∀ x, 2 ≤ (d.line σ x)ᶜ.ncard

variable {d σ}

/-- The paths stay in the punctured line. -/
theorem Auxiliary.mem_line (h : d.Auxiliary σ) (x : B.Fibre) (a : A) (s : unitInterval) :
    d.path x a s ∈ d.line σ x := by
  obtain ⟨W, hW, -, hs⟩ := d.cover x a s
  obtain ⟨z, r, rfl, hr⟩ := h.flat x a W hW
  exact hr (ball_subset_closedBall hs)

/-- Finitely many punctures. -/
theorem finite_compl_line [Finite Q] (x : B.Fibre) : (d.line σ x)ᶜ.Finite := by
  rw [compl_line]
  exact Set.finite_range _

/-- With finitely many punctures the line is open. -/
theorem isOpen_line [Finite Q] (x : B.Fibre) : IsOpen (d.line σ x) := by
  rw [← isClosed_compl_iff]
  exact (finite_compl_line x).isClosed

end Routes

/-- The punctured line over the cover: the punctures, with the cusp
among them, and the auxiliary sections. These are the fields `holes`,
`sep`, `aux`, `clear` of OAI's `PuncturedLineData`, for several
auxiliary sections. -/
structure LineData (B : Centre U N K L) (Q J : Type) where
  /-- The punctures. -/
  holes : Q → B.ring
  /-- The cusp, one of the punctures. -/
  cusp : Q
  /-- Distinct punctures stay distinct. -/
  sep : ∀ q q', q ≠ q' → IsUnit (holes q - holes q')
  /-- The auxiliary sections. -/
  aux : J → B.ring
  /-- The auxiliary sections avoid the punctures. -/
  clear : ∀ j q, IsUnit (aux j - holes q)

namespace LineData

variable {Q J A : Type} (D : B.LineData Q J) (σ : k →+* ℂ) (c : ℂ)

/-- The line data of an OAI punctured line with its cusp at zero. -/
def ofPunctured (C : PeriodBounds.MarkedSystems.PuncturedLineData B.ring) (hc : C.cusp) :
    B.LineData C.holes Unit where
  holes q := q
  cusp := ⟨0, hc⟩
  sep q q' h := C.sep q q.2 q' q'.2 fun e => h (Subtype.ext e)
  aux _ := C.aux
  clear _ q := C.clear q q.2

/-- The punctured line at a lift. -/
def line (x : B.Fibre) : Set ℂ := {z | ∀ q, z ≠ σ (x (D.holes q))}

/-- The moving base point at the working parameter. -/
def basePoint (x : B.Fibre) : ℂ := σ (x (D.holes D.cusp)) + c

/-- Distinct punctures are distinct at every lift. -/
theorem holes_ne (x : B.Fibre) {q q' : Q} (h : q ≠ q') :
    σ (x (D.holes q)) ≠ σ (x (D.holes q')) := by
  rw [Ne, σ.injective.eq_iff, ← sub_eq_zero, ← map_sub]
  exact ((D.sep q q' h).map x).ne_zero

/-- The auxiliary sections lie on the punctured line at every lift. -/
theorem aux_mem_line (x : B.Fibre) (j : J) : σ (x (D.aux j)) ∈ D.line σ x := by
  intro q
  rw [Ne, σ.injective.eq_iff, ← sub_eq_zero, ← map_sub]
  exact ((D.clear j q).map x).ne_zero

/-- Paths in the punctured line from the moving base point to the
auxiliary sections, `target a` for the path `a`. -/
structure Paths (target : A → J) where
  /-- The path `a` on the lift `x`. -/
  γ : B.Fibre → A → unitInterval → ℂ
  cont : ∀ x a, Continuous (γ x a)
  source : ∀ x a, γ x a 0 = D.basePoint σ c x
  finish : ∀ x a, γ x a 1 = σ (x (D.aux (target a)))
  mem : ∀ x a s, γ x a s ∈ D.line σ x

variable {D σ c} {target : A → J}

/-- The routes of a choice of paths. The patches are all disks inside
the punctured line. -/
def Paths.routes [Finite Q] (P : D.Paths σ c target) : B.Routes (Option J) A Q where
  start _ := none
  finish a := some (target a)
  fixed e := e.elim (D.holes D.cusp) D.aux
  puncture := D.holes
  avoid e q := ¬(e = none ∧ q = D.cusp)
  separate x e q h := by
    cases e with
    | none =>
      have hq : D.cusp ≠ q := fun e => h ⟨rfl, e.symm⟩
      rw [Ne, ← sub_eq_zero, ← map_sub]
      exact ((D.sep _ _ hq).map x).ne_zero
    | some j =>
      rw [Ne, ← sub_eq_zero, ← map_sub]
      exact ((D.clear j q).map x).ne_zero
  atC x e := e.elim (D.basePoint σ c x) fun j => σ (x (D.aux j))
  path := P.γ
  cont := P.cont
  source := P.source
  target := P.finish
  patches x _ := {W | ∃ z r, W = ball z r ∧ closedBall z r ⊆ D.line σ x}
  cover x a s := by
    have ho : IsOpen (D.line σ x) := by
      have : D.line σ x = ⋂ q, {z | z ≠ σ (x (D.holes q))} := by
        ext z
        simp [line]
      rw [this]
      exact isOpen_iInter_of_finite fun q => isOpen_ne
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho _ (P.mem x a s)
    exact ⟨ball (P.γ x a s) (ε / 2), ⟨_, _, rfl, (closedBall_subset_ball (by linarith)).trans hb⟩,
      isOpen_ball, mem_ball_self (by linarith)⟩

/-- The routes of any choice of paths satisfy (R1)–(R3). -/
def Paths.auxiliary [Finite Q] (P : D.Paths σ c target) (h2 : ∃ q q' : Q, q ≠ q') :
    P.routes.Auxiliary σ where
  base := none
  cusp := D.cusp
  c := c
  start _ := rfl
  finish_ne _ := Option.some_ne_none _
  limit := rfl
  atBase _ := rfl
  atAux x e he := by
    cases e with
    | none => exact (he rfl).elim
    | some j => rfl
  avoid _ _ := Iff.rfl
  flat _ _ _ hW := hW
  two x := by
    obtain ⟨q, q', hq⟩ := h2
    rw [Routes.compl_line]
    calc 2 = ({σ (x (D.holes q)), σ (x (D.holes q'))} : Set ℂ).ncard :=
          (Set.ncard_pair (D.holes_ne σ x hq)).symm
      _ ≤ _ := Set.ncard_le_ncard (by
          rintro _ (rfl | rfl)
          exacts [⟨q, rfl⟩, ⟨q', rfl⟩]) (Set.finite_range _)

/-- The paths of the routes are the given ones. -/
@[simp] theorem Paths.routes_path [Finite Q] (P : D.Paths σ c target) : P.routes.path = P.γ :=
  rfl

/-- Paths exist as soon as the base point is on the line: the
complement of finitely many points of `ℂ` is path connected. -/
theorem exists_paths [Finite Q] (hc : ∀ x : B.Fibre, D.basePoint σ c x ∈ D.line σ x) :
    Nonempty (D.Paths σ c target) := by
  have hl : ∀ x, D.line σ x = (Set.range fun q => σ (x (D.holes q)))ᶜ := by
    intro x
    ext z
    simp [line, eq_comm]
  have hp : ∀ x, IsPathConnected (D.line σ x) := fun x => by
    rw [hl]
    exact (Set.countable_range _).isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  have hj : ∀ x a, JoinedIn (D.line σ x) (D.basePoint σ c x) (σ (x (D.aux (target a)))) :=
    fun x a => (hp x).joinedIn _ (hc x) _ (D.aux_mem_line σ x _)
  exact ⟨⟨fun x a => (hj x a).somePath, fun x a => (hj x a).somePath.continuous,
    fun x a => (hj x a).somePath.source, fun x a => (hj x a).somePath.target,
    fun x a s => (hj x a).somePath_mem s⟩⟩

/-- (R4), the generation condition of [M] 7149–7151, relative to the
transport of the seed's local system: on each lift, the auxiliary
vectors transported along the paths to the base point span a subgroup
of finite index of the base lattice, i.e. contain a rational basis. -/
def Generates {Λ : B.Fibre → Type} [∀ x, AddCommGroup (Λ x)]
    (transport : ∀ x, A → (unitInterval → ℂ) → Λ x)
    (γ : B.Fibre → A → unitInterval → ℂ) : Prop :=
  ∀ x, (AddSubgroup.closure (Set.range fun a => transport x a (γ x a))).FiniteIndex

/-- Under the generation hypothesis there are routes with (R1)–(R4). -/
theorem exists_auxiliary [Finite Q] (h2 : ∃ q q' : Q, q ≠ q')
    {Λ : B.Fibre → Type} [∀ x, AddCommGroup (Λ x)]
    (transport : ∀ x, A → (unitInterval → ℂ) → Λ x)
    (gen : ∃ P : D.Paths σ c target, Generates transport P.γ) :
    ∃ d : B.Routes (Option J) A Q, Nonempty (d.Auxiliary σ) ∧ Generates transport d.path := by
  obtain ⟨P, hP⟩ := gen
  exact ⟨P.routes, ⟨P.auxiliary h2⟩, hP⟩

end LineData

end

end SectionConjecture.LogBound.TorusCharts.Centre
