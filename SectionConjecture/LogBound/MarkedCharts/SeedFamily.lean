import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# The finite family of moving seeds, each on its own line

Trmark 153–219, M 3589–3614, M 4880–4888, M 6262–6275 and M 7139–7181. Each moving seed is an
integral dyadic system of its own rank, on its own relative punctured line, with its own cusp,
punctures and path vertices (M 6264–6271). The text joins only the bases of the seeds, by an
étale fibre product in the sampling parameter (M 4880–4886). So each seed `s` has its own line
over the common spread (`TraceCharts.SeedLine`), whose hall is `W s`. The path data of all the
seeds are imposed together, with only the edges and puncture pairs within each seed, on one
translated cover. Each seed keeps the restriction of that cover, with the same `P`, `P.Cover`
and `fromSpread`, so the sheets of all the seeds are tensored over one ring.

* The system of a seed is pulled back from its own hall to its line along a pass, and its
  frames are taken there (`SeedFrames.pull`, `SeedFamily.ofPasses`). The text takes the frame
  covers over the common spread `U′` (trmark 190–192).
* Producing the lines and passes for the actual seeds of an expansion point is not done here.

An occurrence `i : Λ` of a seed reads the frames of its seed `kind i`. Two occurrences of one
system therefore use the very same torsors at every level (`SeedFamily.occ_eq`). The text
writes everything in frames fixed once per system: "taking products of full frames
suffices" (trmark 208). One root order serves all occurrences at their levels
(`SeedFamily.order`). It is divisible by every frame group order that occurs
(`SeedFamily.dvd_order`). `SeedFamily.orderUpTo top` is one order for all seeds at every level
up to `top`, fixed before the levels are chosen (`SeedFamily.dvd_orderUpTo`). The Legendre
blocks with their chosen frames form an instance (`LegendreBlock.ofBlocks`), with the same
torsors.

## Not yet in the bundle

Two kinds of data fixed by trmark 193–200 are not part of `SeedFrames` or `SeedFamily`:

* **Maps, residue lattices and output quotients at `σ = 0`** (trmark 194–196). The lattices
  used for residues and the quotients giving the arithmetic output are integral dyadic systems
  themselves. They enter as further seeds of the family, with their own frames. "A
  sufficiently deep fixed level preserves the finitely many commensurable lattices"
  (M 4891). A map between two systems of the family enters as a morphism of the pulled
  systems. In the frames of the two seeds at one level it is a locally constant matrix on the
  product of the two torsors (trmark 208–212). The cyclic decompositions and lifts are
  computed from it by a fixed rule. This belongs to the trace side (the arithmetic output),
  and the receiver matching of 4b does not use it.
* **The limiting frame at a cusp vertex** (trmark 197–203). At a vertex at the cusp,
  the frames live on a root of the line coordinate of order divisible by the inertia order.
  In Lean this is the root room at the cusp vertex. `TraceCharts/SeedRooms.lean` takes it
  with the common order `SeedFamily.order`, chosen once per seed, level and vertex. The rooms
  of the different occurrences each carry their own determination of the root. This is the
  second convention of trmark 214–218: the cusp determinations are part of the marking set
  `𝒯_k`, and the estimates use uniform phases on the full root cover.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MarkedCharts LevelTorsors

namespace MarkedCharts

namespace SeedFrames

variable {W H : Hall}

/-- Move a seed to the common hall along a pass from it into the seed's own hall. Only the
integral system is pulled back. Its frames are chosen anew on the common hall, as the text
takes the frame covers over the common spread (trmark 190–192). -/
def pull (f : Pass W H) (F : SeedFrames H) : SeedFrames W :=
  ofIntegral (F.integral.pull f)

theorem pull_I (f : Pass W H) (F : SeedFrames H) : (F.pull f).I = F.I := rfl

theorem pull_system (f : Pass W H) (F : SeedFrames H) :
    (F.pull f).system = F.system.pull f := rfl

end SeedFrames

/-- The moving seeds at one expansion point, each with its frames on its own line, and the
seed read at each occurrence `i : Λ`. The hall `W s` is that of the line of the seed `s`. -/
structure SeedFamily {Seed : Type} (W : Seed → Hall) (Λ : Type) where
  frames : ∀ s, SeedFrames (W s)
  kind : Λ → Seed

namespace SeedFamily

variable {Seed : Type} {W : Seed → Hall} {Λ : Type} (S : SeedFamily W Λ)

/-- The frames read at an occurrence: those of its seed. -/
abbrev occ (i : Λ) : SeedFrames (W (S.kind i)) := S.frames (S.kind i)

/-- Two occurrences of one seed read the same system with the same torsors at every level. -/
theorem occ_eq {i i' : Λ} (h : S.kind i = S.kind i') : S.occ i ≍ S.occ i' :=
  congr_arg_heq S.frames h

/-- Seeds on their own halls, pulled back to their lines along given passes. -/
def ofPasses {H : Seed → Hall} (base : ∀ s, SeedFrames (H s))
    (pass : ∀ s, Pass (W s) (H s)) (kind : Λ → Seed) : SeedFamily W Λ where
  frames s := (base s).pull (pass s)
  kind := kind

theorem ofPasses_system {H : Seed → Hall} (base : ∀ s, SeedFrames (H s))
    (pass : ∀ s, Pass (W s) (H s)) (kind : Λ → Seed) (i : Λ) :
    ((ofPasses base pass kind).occ i).system = (base (kind i)).system.pull (pass (kind i)) :=
  rfl

/-- The frame group orders of all the seeds at all levels up to `top`. -/
def groupOrders (top : ℕ) (x : Seed × Fin (top + 1)) : ℕ :=
  Nat.card (GL (S.frames x.1).I (ZMod (2 ^ (x.2 : ℕ))))

theorem groupOrders_ne_zero (top : ℕ) (x : Seed × Fin (top + 1)) : S.groupOrders top x ≠ 0 :=
  Nat.card_pos.ne'

variable [Fintype Seed]

/-- One root order for all the seeds at every level up to `top`. It is fixed before any
level is chosen, and serves every occurrence whose level is at most `top`. -/
def orderUpTo (top : ℕ) : ℕ+ :=
  ⟨Finset.univ.lcm (S.groupOrders top),
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x _ => S.groupOrders_ne_zero top x)⟩

theorem dvd_orderUpTo {top : ℕ} (i : Λ) {b : ℕ} (hb : b ≤ top) :
    Nat.card (GL (S.occ i).I (ZMod (2 ^ b))) ∣ (S.orderUpTo top).val := by
  have h : S.groupOrders top (S.kind i, ⟨b, Nat.lt_succ_of_le hb⟩) ∣
      Finset.univ.lcm (S.groupOrders top) :=
    Finset.dvd_lcm (Finset.mem_univ _)
  simp only [groupOrders] at h
  show Nat.card (GL (S.frames (S.kind i)).I (ZMod (2 ^ b))) ∣ Finset.univ.lcm (S.groupOrders top)
  exact h

variable [Fintype Λ] (levels : Λ → ℕ)

/-- One root order for all the occurrences at their levels. -/
def order : ℕ+ :=
  SeedFrames.commonOrder (line := fun i => W (S.kind i)) S.occ levels

omit [Fintype Seed] in
theorem dvd_order (i : Λ) :
    Nat.card (GL (S.occ i).I (ZMod (2 ^ levels i))) ∣ (S.order levels).val :=
  SeedFrames.dvd_commonOrder (line := fun i => W (S.kind i)) S.occ levels i

end SeedFamily
end MarkedCharts

namespace LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable {H : Hall} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {P : Cage H} {a : Pair c} {Λ : Type} {f : Λ → Pass P.W (chart c).U}

/-- The Legendre blocks of one pair, one pass per occurrence, with their chosen frames. Each
occurrence is its own seed. -/
def ofBlocks (F : ∀ i, BlockFrames P a (f i)) : SeedFamily (fun _ : Λ => P.W) Λ where
  frames i := (F i).toSeedFrames
  kind := id

theorem ofBlocks_level (F : ∀ i, BlockFrames P a (f i)) (i : Λ) (b : ℕ) :
    ((ofBlocks F).occ i).level b = (F i).level b := rfl

end LegendreBlock
end SectionConjecture.LogBound
