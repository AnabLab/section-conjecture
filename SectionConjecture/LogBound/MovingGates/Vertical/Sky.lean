import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.PoleClearance
import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.Jensen

/-!
# Vertical continuation on one marked page

For trcal 289–312 and [M] 8121–8227, work on the inverse disk with one
main and one external register. The moving marking over `B.cp / z` is
only local. The centre and every point of the rim may use different
sections. The forward and backward loops change by the same permutation
on the main register, so doubling gives the two orbits for the annular
comparison. The marking space may depend on the page and the mode count.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open CompositeHeights Exterior Transit Matrix Filter Rect
open scoped Topology Matrix.Norms.L2Operator

variable {M E S Y : Type} [Fintype M] [Fintype E] [Fintype S]
  [DecidableEq M] [DecidableEq E] [DecidableEq S]

/-- Conditions on the two undoubled transports through the same marking.
The pole estimate is for arbitrary branches, including choices that
need not be continuous across the cuts of the covering. -/
structure Branches (B : BlaschkeData) (lit : ℂ → Y → Prop)
    (f g : Y → Matrix (Ax M E S) (Ax M E S) ℂ) (m : ℕ) : Prop where
  nz (z) : z ∈ B.field → z ≠ 0
  localLift (z) : z ∈ B.field → ∃ y : ℂ → Y, ∀ᶠ t in 𝓝 z,
    lit (B.cp / t) (y t) ∧ AnalyticAt ℂ (fun u => f (y u)) t ∧
      AnalyticAt ℂ (fun u => g (y u)) t
  change (z) : z ∈ B.field → ∀ u v, lit (B.cp / z) u → lit (B.cp / z) v →
    ∃ p : Equiv.Perm M, (pm ℂ (Rect.turn p)).val * f u = f v * (pm ℂ (Rect.turn p)).val ∧
      (pm ℂ (Rect.turn p)).val * g u = g v * (pm ℂ (Rect.turn p)).val
  poles (y : ℂ → Y) : (∀ t ∈ B.field, lit (B.cp / t) (y t)) → ∀ a ∈ B.holes,
    Clean a m (fun u => f (y u)) ∧ Clean a m (fun u => g (y u))

variable {B : BlaschkeData} {lit : ℂ → Y → Prop}
  {f g : Y → Matrix (Ax M E S) (Ax M E S) ℂ} {m n : ℕ}

private theorem turn_double (p : Equiv.Perm M) :
    (pm ℂ (Rect.turn (E := E) (S := Bool × S) p)).val =
      stack (pm ℂ (Rect.turn (E := E) (S := S) p)).val 0 0
        (pm ℂ (Rect.turn p)).val := by
  simp only [pm_val, Rect.turn, Equiv.pmat_prodCongr, Equiv.pmat_refl]
  exact (stack_diag_tensor _).symm

/-- The gate and its inverse each have an orbit of pole cost at most
three times the cost of the two loops. -/
def Branches.orbit [Nonempty Y] (h : Branches B lit f g m) (hm : 0 < m)
    (hn : 3 * m ≤ n) (b : Bool) : Orbit B M E (Bool × S) where
  power := n
  gate z u := ∃ y, lit (B.cp / z) y ∧ u = way b (double (f y) (g y))
  unit := by
    rintro _ _ _ ⟨y, _, rfl⟩
    exact (if b then (double (f y) (g y))⁻¹ else double (f y) (g y)).isUnit
  deck := by
    rintro z hz _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    obtain ⟨p, hf, hg⟩ := h.change z hz u v hu hv
    refine ⟨p, ?_⟩
    rw [turn_double]
    exact double_move _ _ _ _ _ hf hg b
  sheet := by
    intro z hz
    obtain ⟨y, s⟩ := h.localLift z hz
    refine ⟨fun t => way b (double (f (y t)) (g (y t))), _,
      mem_nhdsWithin_of_mem_nhds s, fun t ht => ?_, fun t ht => ⟨y t, ht.1, rfl⟩⟩
    exact (double_an ht.2.1 ht.2.2 b).differentiableAt.differentiableWithinAt
  thin := by
    intro v hv a ha
    choose! y hy he using hv
    obtain ⟨hf, hg⟩ := h.poles y hy a ha
    have hc := ((hf.double hg hm b).mono hn)
    have hs : B.field ⊆ {a}ᶜ := fun _ hz h' => hz.2 (Set.mem_singleton_iff.mp h' ▸ ha)
    refine Tendsto.congr' ?_ (Tendsto.mono_left hc (nhdsWithin_mono _ hs))
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [he z hz]

/-- At the centre of the inverse disk the line parameter is one.
On the halo take the actual two loops on any marked lift of the same
line parameter. Both orbits realize the prescribed matrices. -/
theorem Branches.sky (h : Branches B lit f g m) (hm : 0 < m) (hn : 3 * m ≤ n)
    {x : Y} (hx : lit 1 x) (y : Circle → Y)
    (hy : ∀ θ, lit (B.cp / (B.halo.turn θ : ℂ)) (y θ)) :
    Sky B M E (Bool × S) n (double (f x) (g x)).val
      (fun θ => (double (f (y θ)) (g (y θ))).val) := by
  let : Nonempty Y := ⟨x⟩
  have hc : lit (B.cp / B.cp) x := by rwa [div_self (h.nz _ B.cp_mem)]
  refine ⟨h.orbit hm hn false, h.orbit hm hn true, rfl, rfl,
    ⟨x, hc, rfl⟩, ⟨x, hc, ?_⟩, fun θ => ⟨y θ, hy θ, rfl⟩,
    fun θ => ⟨y θ, hy θ, ?_⟩⟩
  · exact Matrix.inv_eq_right_inv (Units.mul_inv _)
  · exact Matrix.inv_eq_right_inv (Units.mul_inv _)

end
end SectionConjecture.LogBound.MovingGates.Vertical

/-!
## Keeping the middle of a marked path fixed

On the annulus in trcal 289–312 and [M] 8121–8227, only the end steps
to and from the moving point depend on the inverse-disk parameter.
Each step costs at most `m` powers per puncture. Both sectors use the
same marking of that moving point, including in the inverse gate.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open CompositeHeights Exterior Transit Matrix Filter Rect
open scoped Topology Matrix.Norms.L2Operator

variable {M E S Y : Type} [Fintype M] [Fintype E] [Fintype S]
  [DecidableEq M] [DecidableEq E] [DecidableEq S]

/-- Conditions on the moving end steps of a pair of marked paths.
`enter` goes from the moving mark into the fixed path and `leave`
returns to the moving mark. A deck transformation acts at that end
only, by a permutation of the main labels. -/
structure Ends (B : BlaschkeData) (lit : ℂ → Y → Prop)
    (enter leave : Bool → Y → Matrix (Ax M E S) (Ax M E S) ℂ) (m : ℕ) : Prop where
  nz (z) : z ∈ B.field → z ≠ 0
  localLift (z) : z ∈ B.field → ∃ y : ℂ → Y, ∀ᶠ t in 𝓝 z,
    lit (B.cp / t) (y t) ∧ ∀ b,
      AnalyticAt ℂ (fun u => enter b (y u)) t ∧ AnalyticAt ℂ (fun u => leave b (y u)) t
  change (z) : z ∈ B.field → ∀ u v, lit (B.cp / z) u → lit (B.cp / z) v →
    ∃ p : Equiv.Perm M, ∀ b, enter b u = enter b v * (pm ℂ (Rect.turn p)).val ∧
      (pm ℂ (Rect.turn p)).val * leave b u = leave b v
  poles (y : ℂ → Y) : (∀ t ∈ B.field, lit (B.cp / t) (y t)) → ∀ a ∈ B.holes, ∀ b,
    Clean a m (fun u => enter b (y u)) ∧ Clean a m (fun u => leave b (y u))

variable {B : BlaschkeData} {lit : ℂ → Y → Prop}
  {enter leave : Bool → Y → Matrix (Ax M E S) (Ax M E S) ℂ} {m : ℕ}

/-- A fixed interior matrix in either direction adds one to the two
end-step pole orders, irrespective of how many intermediate steps it contains. -/
theorem Ends.branches (h : Ends B lit enter leave m) (A D : Matrix (Ax M E S) (Ax M E S) ℂ) :
    Branches B lit (fun y => leave false y * A * enter false y)
      (fun y => leave true y * D * enter true y) (m + 1 + m) where
  nz := h.nz
  localLift z hz := by
    obtain ⟨y, hy⟩ := h.localLift z hz
    refine ⟨y, ?_⟩
    filter_upwards [hy] with t ht
    exact ⟨ht.1, ((ht.2 false).2.mul analyticAt_const).mul (ht.2 false).1,
      ((ht.2 true).2.mul analyticAt_const).mul (ht.2 true).1⟩
  change z hz u v hu hv := by
    obtain ⟨p, hp⟩ := h.change z hz u v hu hv
    refine ⟨p, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, (hp false).2, (hp false).1, ← mul_assoc]
    · rw [← mul_assoc, ← mul_assoc, (hp true).2, (hp true).1, ← mul_assoc]
  poles y hy a ha := by
    have hc := h.poles y hy a ha
    exact ⟨((hc false).2.mul (Clean.const (a := a) (m := 1) zero_lt_one A)).mul (hc false).1,
      ((hc true).2.mul (Clean.const (a := a) (m := 1) zero_lt_one D)).mul (hc true).1⟩

/-- A pole cost linear in the number of modes is still linear after
closing the path and doubling. The additive cost is paid once per page. -/
theorem Ends.sky {c d W : ℕ} (h : Ends B lit enter leave (c * d + W))
    (A D : Matrix (Ax M E S) (Ax M E S) ℂ) {x : Y} (hx : lit 1 x) (y : Circle → Y)
    (hy : ∀ θ, lit (B.cp / (B.halo.turn θ : ℂ)) (y θ)) :
    Sky B M E (Bool × S) (6 * c * d + (6 * W + 3))
      (double (leave false x * A * enter false x) (leave true x * D * enter true x)).val
      (fun θ => (double (leave false (y θ) * A * enter false (y θ))
        (leave true (y θ) * D * enter true (y θ))).val) := by
  refine (h.branches A D).sky (by omega) ?_ hx y hy
  exact le_of_eq (by ring)

end
end SectionConjecture.LogBound.MovingGates.Vertical
