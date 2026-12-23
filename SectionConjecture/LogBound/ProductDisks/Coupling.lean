import SectionConjecture.LogBound.JointPlan.Angular

/-!
# Preparation with a fixed second disk factor

Addendum Proposition 15 (`prop:prep`) and (21.1), with the
centering qualification in [A, lines 2900–2921], [M, lines 6776–6781,
7721–7730]. We use separate isometry on the full small space. The
two variables can each include passive coordinates. The proof does
not split a realized state into its active and passive parts.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

section

variable [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F}
  {s v u : c.Stock} {X Y : Safe F.C.mood} (h : Couple s v u)

/-- Adding a common scalar factor preserves distance on the moving factor. -/
theorem fixed (z : v.P Y) :
    Isometry (fun x : s.P X => h.tensor x z) :=
  (table F.C c.l).iso_tensor_right h.h z

/-- Triangle estimate in place of the centered squared identity.
It applies to the actual representatives, before taking limits. -/
theorem addCost (x x' : s.P X) (z z' : v.P Y) :
    dist (h.tensor x z) (h.tensor x' z') ≤ dist x x' + dist z z' := by
  apply (dist_triangle _ (h.tensor x' z) _).trans
  unfold Couple.tensor
  rw [((table ..).iso_tensor_right _ _).dist_eq, ((table ..).iso_tensor_left _ _).dist_eq]

/-- Disjoint registers alone do not imply a squared product law.
Taking both differences to be shifts by the same amount realizes
equality in the triangle bound. See [A, Theorem B.12]. -/
theorem sharp (x : s.P X) (z : v.P Y) (a : ℝ) :
    dist (h.tensor (shift x a) (shift z a)) (h.tensor x z) =
      dist (shift x a) x + dist (shift z a) z := by
  have e : h.tensor (shift x a) (shift z a) = shift (h.tensor x (shift z a)) a :=
    ((table ..).bills_tensor h.h _).lift_shift x a
  have e' : h.tensor x (shift z a) = shift (h.tensor x z) a :=
    ((table ..).bills_tensor_left h.h _).lift_shift z a
  rw [e, e', shift_shift, dist_shift_self, dist_shift_self, dist_shift_self,
    ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]

/-- The capped disk after adjoining the geometric scalar realization.
The cap and both radii are unchanged. -/
theorem disk [Mask.Full c.m] {S L R : ℝ} {G : ℂ → s.P X} {D : s.P X}
    (a : DiskInput S L R G D) (z : v.P Y) :
    DiskInput S L R (fun q => h.tensor (G q) z) (h.tensor D z) where
  holo := a.holo.map (Supply.wFixed ((table F.C c.l).w_tensor h.h) z)
  strip _ hq := ((table F.C c.l).bills_tensor h.h z).strip_iff.mpr (a.strip _ hq)

/-- A scalar gate independent of the sampling phase passes through the
entire geodesic expression and its sampled array together. -/
theorem build {w : Board ι} {τ : ι → Circle}
    {f : Circle → s.P X} {A : s.P (w.Belt F ◇ X)}
    (a : Built s X w τ f A) (z : v.P Y) :
    Built u (X ◇ Y) w τ (fun q => h.tensor (f q) z) (h.attach A z) := by
  induction a with
  | @gate f a ap =>
    refine .gate fun ε hε => ?_
    obtain ⟨g,b,hg,hb,hfg,hab⟩ := ap ε hε
    refine ⟨_, _, ((fixed h z).continuous.comp hg), hb.tensor h z, fun q => ?_, ?_⟩
    · exact ((fixed h z).dist_eq (f q) (g q)).trans_le (hfg q)
    · exact ((h.iso_attach_right z).dist_eq ..).trans_le hab
  | @step f g a b t _ _ left right =>
    have hh : (fun q => h.tensor (chord (f q) (g q) t) z) =
        fun q => chord (h.tensor (f q) z) (h.tensor (g q) z) t :=
      funext fun _ => CAT.map_chord (fixed h z) _ _ _
    rw [hh, show h.attach (chord a b t) z = chord (h.attach a z) (h.attach b z) t from
      CAT.map_chord (h.iso_attach_right z) a b t]
    exact .step _ left right

end

local instance : InterpolationSystem := recovery.sky
attribute [local instance] DiskSample.full

variable {r : Regime} {k o y : ℝ}

variable (s : DiskSample r k o y) {v u : s.c.Stock} (h : Couple s.s v u)
  {Y : Safe s.F.C.mood}

/-- Proposition 15, inner and center terms. This equality holds on
the whole disk, in particular on every translated inner circle. -/
theorem oscillation (z : v.P Y) (q : ℂ) (x : s.s.P s.X) :
    dist (h.tensor (s.G q) z) (h.tensor x z) = dist (s.G q) x :=
  (fixed h z).dist_eq _ _

/-- The sampled disk on the product register. Both the normalized
inner error and every observed window distance are unchanged. -/
def product (z : v.P Y) : DiskSample r k o y where
  H := s.H
  θ := s.θ
  β := s.β
  S := s.S
  R := s.R
  large := s.large
  positive := s.positive
  narrow := s.narrow
  exponent := s.exponent
  power := s.power
  signal := s.signal
  ι := s.ι
  F := s.F
  c := s.c
  axes := s.axes
  s := u
  X := s.X ◇ Y
  G q := h.tensor (s.G q) z
  D := h.tensor s.D z
  disk := disk h s.disk z
  w := s.w
  fits := s.fits
  τ := s.τ
  Y := h.attach s.Y z
  captures := ArrayOf.tensor s.captures h z
  identifies := by
    refine s.identifies.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [s.w.attach_I, h.copies_tensor]
    have e := (h.iso_attach_right z).dist_eq (s.w.I p s.Y) (s.s.copies _ (s.G 0))
    rw [e]
  inner := by
    simp only [sliceAt, oscillation]
    exact s.inner

/-- The two realizations on one board of the common sample.
The scalar arithmetic state can depend on the private angles,
but it is fixed along the sampling circle. The two target
realizations may each jointly occupy active and passive slots. -/
structure Trial (r : Regime) (k o y : ℝ) where
  s : DiskSample r k o y
  v : s.c.Stock
  u : s.c.Stock
  join : Couple s.s v u
  Y : Safe s.F.C.mood
  f : Circle → s.s.P s.X
  A : s.s.P (s.w.Belt s.F ◇ s.X)
  many : Tendsto s.w.N s.F.b.U atTop
  expression : Built s.s s.X s.w s.τ f A
  target : s.s.P s.X
  scalar : v.P Y
  split : v.P Y

namespace Trial

variable (t : Trial r k o y)

/-- Normalization in [M], Section K3, is division by the signal
in metric units. -/
def norm := t.s.R / √2

/-- The (P1) boundary discrepancy at one sampling angle. -/
def moving (q : Circle) :=
  dist (t.f q) (sliceAt t.s.G t.s.S q) / t.norm

/-- The (P2) discrepancy from the scalar split assignment. -/
def tate := dist t.scalar t.split / t.norm

/-- The error on the combined register, before angular averaging. -/
def total (q : Circle) :=
  dist (t.join.tensor (t.f q) t.scalar)
    (t.join.tensor (sliceAt t.s.G t.s.S q) t.split) / t.norm

/-- Positive signal even for the smallest allowed phase depth. -/
theorem positive : 0 < t.norm := div_pos t.s.signal (by positivity)

/-- The actual joint error is nonnegative. -/
theorem nonneg (q : Circle) : 0 ≤ t.total q :=
  div_nonneg dist_nonneg t.positive.le

/-- The discrepancy after joining is bounded by the sum at the
two corresponding phases, independently of any centering. -/
theorem estimate (q : Circle) : t.total q ≤ t.moving q + t.tate := by
  unfold total moving tate
  rw [← add_div]
  exact div_le_div_of_nonneg_right (addCost ..) t.positive.le

/-- The scalar realization disappears in comparing the center of
the disk with the combined geometric target. -/
theorem centre :
    dist (t.join.tensor (t.s.G 0) t.split) (t.join.tensor t.target t.split) / t.norm =
      dist (t.s.G 0) t.target / t.norm := by
  rw [oscillation]

/-- Compare the arithmetic and geometric arrays after the same
reordering of registers. -/
def comparison :=
  dist (t.join.attach t.A t.scalar) (t.join.attach t.s.Y t.split) / t.norm

/-- Section 21.3, Lemma 21.3. The boundary sample gives the
combined error and the arithmetic array from this trial. -/
def boundary : Boundary (product t.s t.join t.split) t.comparison
    (∫ q, t.total q ^ 2 ∂circleMeasure) where
  f q := t.join.tensor (t.f q) t.scalar
  A := t.join.attach t.A t.scalar
  many := t.many
  expression := build t.join t.expression t.scalar
  identifies := rfl
  energy := rfl

end Trial

end
end SectionConjecture.LogBound.ProductDisks
