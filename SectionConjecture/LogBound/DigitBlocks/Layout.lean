import SectionConjecture.LogBound.DigitBlocks.Rows
import SectionConjecture.LogBound.Flags.Slots

/-!
# The coefficient presentation in the finite register

Section 16 (`sec:merge`). The split inclusion of the scalar register
leaves Q as the full inverse image of PI. It is this Q that carries
the polynomial map. The kernel and all equation coordinates stay in Q.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

open Flags

variable {r : Registers}

/-- Inclusion of the kernel of the scalar projection. -/
def includeQ (r : Registers) : r.Q →+ r.A := r.inc.comp (.inl r.Q r.B)

theorem injective (r : Registers) : Function.Injective (includeQ r) :=
  fun _ _ e => congrArg Prod.fst (r.inj e)

/-- Recover a point of Q from its image, without choosing a section
of the polynomial projection. -/
def decode (r : Registers) : (includeQ r).range ≃+ r.Q :=
  (AddMonoidHom.ofInjective (injective r)).symm

theorem decode_apply (x : r.Q) : decode r ⟨includeQ r x, x, rfl⟩ = x :=
  (AddMonoidHom.ofInjective (injective r)).symm_apply_apply x

theorem scalar_disjoint (r : Registers) :
    Disjoint (includeQ r).range (r.c.map r.f) := by
  rw [AddSubgroup.disjoint_def]
  rintro _ ⟨x, rfl⟩ ⟨y, _, hy⟩
  have e : ((0, y) : r.Q × r.B) = (x, 0) := r.inj hy
  have h : 0 = x := congrArg Prod.fst e
  rw [← h, map_zero]

theorem displayed (L : AddSubgroup r.Q) (T : AddSubgroup r.B) :
    r.present L T = L.map (includeQ r) ⊔ T.map r.f := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact AddSubgroup.mem_sup.mpr
      ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by
        change r.inc (a, 0) + r.inc (0, b) = _
        rw [← map_add]
        simp⟩
  · intro h
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp h
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    change _ = r.inc (a, 0) + r.inc (0, b)
    rw [← map_add]
    simp

/-- The shape of a presentation before any row condition. -/
structure Layout (r : Registers) (h d : ℕ) where
  bits : ℕ
  poly : r.Q →+ Block h d bits
  onto : Function.Surjective poly
  pc : AddSubgroup r.Q
  cut : ℕ → ℕ
  start : cut 0 = 0
  up : Monotone cut
  last : cut (r.s+1) = bits
  level : ∀ j, r.level j = (deep _ (cut j)).comap poly

namespace Layout

variable (p : Layout r h d)

def display : Display r.A h d r.s where
  bits := p.bits
  PI := (includeQ r).range
  poly := p.poly.comp (decode r).toAddMonoidHom
  C := r.c.map r.f
  apart := scalar_disjoint r
  pc := p.pc.map (includeQ r)
  inside := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  cut := p.cut
  start := p.start
  up := p.up
  last := p.last

theorem plus : p.display.plus = r.plus := by
  rw [Registers.plus, displayed, AddSubgroup.map_top]
  rfl

theorem pc_eq : p.display.pc = r.present p.pc ⊥ := by
  rw [displayed, AddSubgroup.map_bot, sup_bot_eq]
  rfl

theorem pcC : p.display.pcC = r.present p.pc r.c := by
  rw [displayed]
  rfl

private theorem lift_eq (L : AddSubgroup r.Q) :
    (L.comap (decode r).toAddMonoidHom).map (includeQ r).range.subtype =
      L.map (includeQ r) := by
  ext z
  constructor
  · rintro ⟨⟨_, x, rfl⟩, hx, rfl⟩
    change decode r ⟨includeQ r x, x, rfl⟩ ∈ L at hx
    rw [decode_apply] at hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨includeQ r x, x, rfl⟩, ?_, rfl⟩
    exact (show decode r ⟨includeQ r x, x, rfl⟩ ∈ L by rwa [decode_apply])

theorem U (j : ℕ) : p.display.U j = r.U j := by
  rw [Registers.U, displayed, AddSubgroup.map_bot, sup_bot_eq, p.level]
  exact lift_eq (r := r) ((deep _ (p.cut j)).comap p.poly)

/-- Use the exact row at ν as the defining hyperplane. The projected
condition is then the required digit-row subgroup in the common frame. -/
theorem D (j : ℕ) (ν : Request h d)
    (he : r.ph = ((row ν p.bits).comp p.poly).ker) :
    p.display.D j ν = r.D j := by
  rw [Display.D, p.U, Registers.U, Registers.D, displayed, displayed, he, p.level, p.level,
    congruence p.onto ν (p.up (Nat.le_succ j)), AddSubgroup.map_bot, sup_bot_eq, sup_bot_eq,
    AddSubgroup.map_inf _ _ _ (injective r)]
  exact congrArg (_ ⊓ ·) (lift_eq (r := r)
    ((deep _ (p.cut (j+1))).comap ((row ν p.bits).comp p.poly)))

/-- Re-express the V flag in common coordinates. Only the defining
hyperplane changes. In particular the scalar lift is fixed. -/
def atRequest (ν : Request h d) : Registers :=
  { r with
    ph := ((row ν p.bits).comp p.poly).ker
    last := by
      rw [p.level, p.last, deep_top, AddMonoidHom.comap_bot]
      intro z hz
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hz,
        map_zero] }

theorem D_at (j : ℕ) (ν : Request h d) :
    p.display.D j ν = (p.atRequest ν).D j := by
  let t : Layout (p.atRequest ν) h d :=
    ⟨p.bits, p.poly, p.onto, p.pc, p.cut, p.start, p.up, p.last, p.level⟩
  exact t.D j ν rfl

theorem fixed (ν : Request h d) :
    (p.atRequest ν).F = r.F ∧ (p.atRequest ν).E = r.E ∧
    (p.atRequest ν).graph = r.graph := ⟨rfl, rfl, rfl⟩

end Layout

end

end SectionConjecture.LogBound.DigitBlocks
