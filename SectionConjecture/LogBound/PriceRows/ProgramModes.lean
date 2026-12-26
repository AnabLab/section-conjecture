import SectionConjecture.LogBound.PriceBounds.SharedOrders
import SectionConjecture.LogBound.Scales.PriceList

/-!
# Labels of the dyadic gate programs

Proof-PrescribedRows §§1, 5.4, 9 and trchoice 396–425.
Keep the position of each retained triple on the original power
list, including when several positions have the same weight. Use
the modes from two onward for the paired orders. The two earlier
modes are still available on the power list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter Flags Scales RowLaws PriceBounds

namespace Scales.Band

/-- An exponent pair and a mode at which the paired cutoff pays
for the unpaired orders. -/
abbrev ProgramMode (B : Band) (N : ℕ) :=
  {x : ↥(B.alternatives N) // 2 ≤ x.val.2.2}

/-- Number the modes with an optional finite refinement. These
labels fit the capacity of the original table. -/
def programLabels (B : Band) (N e : ℕ) :
    B.ProgramMode N × Fin e ↪ ↥(B.alternatives N) × Fin e where
  toFun x := (x.1.val, x.2)
  inj' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h₁) h₂

end Scales.Band

namespace PriceRows

variable {B : Band} {N k : ℕ} {v : Parameters}

/-- At one packet fix a single indexing of the receiver powers and
a common cloud start before choosing the tests or the mesh. -/
structure ProgramModes (v : Parameters) (B : Band) (N k : ℕ) where
  levels : ↥(B.alternatives N) ≃ v.Λ
  weight : ∀ e, let w := v.weight (levels e)
    w = (k : ℝ) ^ (e.val.1 : ℝ) ∧ 1 ≤ w ∧ ∃ b : ℕ, w = b
  two : 2 ≤ (k : ℝ)
  orders : SharedOrders k N

namespace ProgramModes

/-- The same construction works after any relabelling of the
original parameters that preserves the power list. -/
theorem of_powers (h : v.ListsPowers B N k) (hk : 2 ≤ (k : ℝ)) :
    Nonempty (ProgramModes v B N k) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨w⟩ := SharedOrders.exists_of_scale hk N
  exact ⟨⟨l, hl, hk, w⟩⟩

variable (M : ProgramModes v B N k) (x : B.ProgramMode N)

/-- Keep one position for all the occurrences of this alternative. -/
def level : v.Λ := M.levels x.val

theorem level_injective : Function.Injective M.level :=
  fun _ _ h => Subtype.ext (M.levels.injective h)

/-- Every strike in every replica mesh is exact at this position. -/
theorem exact {p : ℕ} {D ε R : ℝ} (t : StrikeMesh p D ε R) {y : ℝ} (hy : y ∈ t.mesh.Q) :
    R * y ∈ scoreGrid p (v.weight (M.level x)) :=
  scoreGrid_of_integral (t.exact y hy) (v.positive _) (M.weight x.val).2.2

theorem depth : x.val.val.2.2 ≤ N := (B.mem_alternatives.mp x.val.property).2.2.2

/-- The same two orders serve all occurrences of the triple. -/
def cutoffs {b : ℕ} (hb : M.orders.start ≤ b) (j : ℕ) :
    Cutoffs k (Amplitude.dyadic x.val.val.2.2) b j :=
  M.orders.mode hb j (depth x)

theorem priced {b : ℕ} (hb : M.orders.start ≤ b) (j : ℕ) {G : ℝ} (hg : 1 ≤ G) :
    let c := M.cutoffs x hb j
    Orders k b j ((2 : ℝ) ^ c.moving) ((2 : ℝ) ^ c.taylor) (5 * G) :=
  M.orders.priced hb j M.two (depth x) x.property hg

/-- The retained physical mode fixes one table entry. Its weight
is the prescribed power, and from the same start all its
independently computed raw orders agree with the packet. -/
def Uses (a s : ℚ) (m : ℕ) : Prop :=
    ∃! x : B.ProgramMode N,
      x.val.val = (a, s, m) ∧ v.weight (M.level x) = (k : ℝ) ^ (a : ℝ) ∧
      1 ≤ v.weight (M.level x) ∧
      ∀ b, ∀ hb : M.orders.start ≤ b, ∀ j, ∀ y : Cutoffs k (Amplitude.dyadic m) b j,
        y.moving + m = (M.orders.base b hb j).moving + N ∧
        y.taylor = (M.orders.base b hb j).taylor

/-- The selected label is forced by the triple. Any choices of the
physical dyadic orders within the rounding intervals agree with this
entry, even when the physical choices were made independently. -/
theorem selected {a s : ℚ} {m : ℕ} (h : v.HasMode B N k a s m) (hm : 2 ≤ m) :
    M.Uses a s m := by
  obtain ⟨_, _, z, hz, _⟩ := h
  let x : B.ProgramMode N := ⟨z, by rw [hz]; exact hm⟩
  have hx : x.val.val = (a, s, m) := hz
  have he : v.weight (M.level x) = (k : ℝ) ^ (a : ℝ) := by
    rw [level, (M.weight x.val).1, hx]
  refine ⟨x, ⟨hx, he, (M.weight z).2.1, ?_⟩, ?_⟩
  · intro b hb j y
    have hd := depth x
    rw [hx] at hd
    exact (M.orders.base b hb j).agree y hd
  · intro y hy
    exact Subtype.ext (Subtype.ext (hy.1.trans hx.symm))

end ProgramModes
end PriceRows

end
end SectionConjecture.LogBound
