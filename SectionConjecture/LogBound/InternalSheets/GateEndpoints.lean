import SectionConjecture.LogBound.FullRows.LeafSeries
import SectionConjecture.LogBound.InternalSheets.FibreSlice
import SectionConjecture.LogBound.InternalSheets.Negative
import SectionConjecture.LogBound.MarkedCatalogue.Prescribed

/-!
# The actual negative list on a fibre

Lemma 22.4, trmean 190–222 and 239–323. Match each marked row to
a lifted window at the original palette. Distinctness and the degree
suffice, separately at each endpoint. The two numberings need not
agree and no condition on the evaluated last gates is used.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot
open FullRows PriceRows SignedSamples RowLaws Trace
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J L K : Type} [Fintype L] [Field K] [NumberField K] {θ : ℝ}
  {u v : Term (Atom I J)}

/-- A marked row on a given layout. No equation is imposed on
the last gates, which disappear at the negative sign. -/
structure SheetRow (B : Scored.Bank X) (u v : Term (Atom I J))
    (L K : Type) [Fintype L] [Field K] [NumberField K] where
  point : I → (Block B.W.gen.portLayout L K)ˣ
  perm : J → Equiv.Perm B.W.gen.portLayout.port
  first : (Block B.W.gen.portLayout L K)ˣ
  second : (Block B.W.gen.portLayout L K)ˣ
  present : Set B.W.gen.portLayout.port
  future : Set B.W.gen.portLayout.port
  hY : B.sites.Nonempty
  C₁ : ℝ
  C₂ : ℝ

namespace SheetRow

variable (a : SheetRow B u v L K)

def data : RowData L K :=
  ⟨B.W.gen.portLayout, I, J, u, v, a.point, a.perm, a.first, a.second,
    a.present, a.future, B.sites, a.hY, a.C₁, a.C₂⟩

variable {D : Branch (Atom I J)} (T : Stack.Window B θ (Branch.compile u) D)
  (i : K →+* qbar) (e : L → ℕ+) (S : L → ℝ) (z : Palette qbar θ L) (q : ℝ)

/-- A pointwise identification of the two compiled leaf families
and the two fills. All positions are in the same port coordinates. -/
def Evaluates : Prop :=
  T.floor false = a.C₁ ∧ T.floor true = a.C₂ - q ∧
  (∀ c, AbsoluteGate (z.1.1.comp i) (tint e S z.2) (a.point c)) ∧
  ∃ r : X ≃ B.Leg, B.W.Plain r ∧
    (∀ c, (T.V c).val = ((Port.tinted (z.1.1.comp i) e S z.2).evalM
      (atomGate a.point (fun j => glPerm (Puiseux L K) (a.perm j)) c).val).submatrix r r) ∧
    T.P false = ((Port.tinted (z.1.1.comp i) e S z.2).evalM
      (proj (Puiseux L K) a.future)).submatrix r r ∧
    T.P true = ((Port.tinted (z.1.1.comp i) e S z.2).evalM
      (proj (Puiseux L K) (a.present ∪ a.future))).submatrix r r

theorem picture (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v)) (hθ : θ ≠ 0)
    (h : a.Evaluates T i e S z q) :
    let m := a.data.mark false q
    m.test.picture i e S (archScalars m.test.score θ) z =
      T.internal.gen.vol ⟨θ, z.1.2, .east⟩ := by
  obtain ⟨h₁, h₂, hp, r, hr, hv, hP, hQ⟩ := h
  exact negative_picture q a.C₁ a.C₂ hD T hθ h₁ h₂ a.hY i e S z a.point a.perm a.first a.second
    a.present a.future (fun j => (hp j).1) (fun j => (hp j).2) r hr hv hP hQ

end SheetRow

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters}
  {ι : Type} (m : MarkedRows hk b j n q (c.ordinary + c.privateDim))
  (x : Arch c b ι)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- The colours seen by this very block at infinity. -/
def palette : Palette qbar (units hk b j).lam m.L :=
  colors c b (Angles.ofVars m.slot m.wind m.shift) (Fintype.equivFin m.L).symm x

/-- The slot, winding and phase are those of the actual variable,
even when the variables of the two blocks are ordered differently. -/
theorem palette_apply (l : m.L) :
    (palette m x).2 l = m.shift l *
      ((RowLaws.join (x.1.2.1, x.2) (m.slot l)).toCircle ^ (m.wind l : ℕ)) := by
  have h := (Angles.ofVars m.slot m.wind m.shift).tint_apply (Fintype.equivFin m.L).symm
    (x.1.2.1, x.2) (Fintype.equivFin m.L l)
  simpa [palette, colors, Angles.ofVars] using h

theorem source_values (l : Fin n) :
    let t := ((m.rows l).mark false q).test
    (m.source c false).values x l =
      t.picture m.ι m.e m.S (archScalars t.score (units hk b j).lam) (palette m x) := rfl

section Angles

variable {g : ℕ} (s : TraceRows.Slots c g) (w : TraceRows.Winding g)
  (o : s.Outer b) (a : ι) (t : UnitAddTorus (Fin g))

/-- Only the designated perturbation variables vary along a slice.
Here the measured angle equals the winding of that very variable. -/
theorem palette_moving (l : m.L) (i : Fin g)
    (hs : m.slot l = finSumFinEquiv (.inl (s.order (.inr i))))
    (hw : m.wind l = w.powers i) (hp : m.shift l = w.shift i) :
    (palette m (s.recover b (o, a, t))).2 l = Circle.exp (w.radians t i) := by
  rw [palette_apply, hs, hw, hp, RowLaws.join_left]
  exact (w.original s (o.2.1, t) i).symm

/-- Every other ordinary slot remains at its prescribed outer angle. -/
theorem palette_fixed (l : m.L) (i : Fin s.rest)
    (hs : m.slot l = finSumFinEquiv (.inl (s.order (.inl i)))) :
    (palette m (s.recover b (o, a, t))).2 l =
      m.shift l * ((o.2.1 i).toCircle ^ (m.wind l : ℕ)) := by
  rw [palette_apply, hs, RowLaws.join_left]
  change m.shift l * ((s.insert (o.2.1, t) (s.order (.inl i))).toCircle ^ _) = _
  rw [s.fixed]

/-- The private coordinates also stay frozen. -/
theorem palette_private (l : m.L) (i : Fin c.privateDim)
    (hs : m.slot l = finSumFinEquiv (.inr i)) :
    (palette m (s.recover b (o, a, t))).2 l =
      m.shift l * ((o.2.2 i).toCircle ^ (m.wind l : ℕ)) := by
  rw [palette_apply, hs, RowLaws.join_right]
  rfl

end Angles

namespace Cover

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} {Y : Type} [TopologicalSpace Y]
  {D : Branch (Atom I J)}
  (F : Cover Y n Λ S B (units hk b j).lam (Branch.compile u) D)

/-- The raw vector of the actual negative source reads the entire
fibre, in the numbering of these lifts. -/
theorem readsAt_marked (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    {z : Space g} (hz : z ∈ S) (l : Fin n → Y) (hi : Function.Injective l)
    (hp : ∀ a, F.π (l a) = TraceRows.project Λ z)
    (he : ∀ a, ∃ r : SheetRow B u v m.L m.K, m.rows a = r.data ∧
      r.Evaluates (F.W (l a)) m.ι m.e m.S (palette m x) q) :
    F.ReadsAt ⟨(units hk b j).lam, (palette m x).1.2, .east⟩ (TraceRows.project Λ z)
      ((m.source c false).values x) := by
  apply F.readsAt_of_injective hz hi hp
  intro a
  obtain ⟨r, hr, h⟩ := he a
  rw [source_values, hr]
  exact r.picture (F.W (l a)) m.ι m.e m.S (palette m x) q hD (tick_pos b).ne' h

/-- The complete geometric input at one endpoint. The lifts are
indexed by the rows of this block, before any repetition. -/
def Assigned (v : Term (Atom I J)) (z : Space g) : Prop :=
  ∃ l : Fin n → Y, Function.Injective l ∧ (∀ a, F.π (l a) = TraceRows.project Λ z) ∧
    ∀ a, ∃ r : SheetRow B u v m.L m.K, m.rows a = r.data ∧
      r.Evaluates (F.W (l a)) m.ι m.e m.S (palette m x) q

open TraceRows PeriodBounds.ExactCosts
open scoped EmbeddingLaw

/-- A single price for the entire inner integral. It depends on
neither the label nor the perturbation angles. -/
def outerPrice (hk : 2 ≤ κ) (j : ℕ) (s : Slots c g) (o : s.Outer b) : VolumeData :=
  ⟨(units hk b j).lam, decode (Warm none (VolumeComparison.tick b)) o.1.2, .east⟩

variable {R : Region g} {K₀ L₀ : ℝ}

/-- The endpoint condition of `FibreSlice.meets` for an active
sample. Use the same price, cover and perturbation in both lists.
The two blocks may have different local variables and slots. -/
theorem both (F : Cover Y n R.B (R.domain L₀) B (units hk b j).lam (Branch.compile u) D)
    (lead internal : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (s : Slots c g) (o : s.Outer b) (a : ι) (t : UnitAddTorus (Fin g)) (w : Winding g)
    (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    (hr : R.ContainsBoth K₀ L₀) {z : Space g} (hz : z ∈ R.D)
    (ha : ∃ y ∈ R.C, F.Assigned lead (s.recover b (o, a, t)) v y)
    (hc : F.Assigned internal (s.recover b (o, a, t)) v
      (z + R.κ (Trace.angle K₀ (w.radians t)))) :
    (∃ y ∈ R.C, F.ReadsAt (outerPrice hk j s o) (TraceRows.project R.B y)
      ((lead.source c false).values (s.recover b (o, a, t)))) ∧
    F.ReadsAt (outerPrice hk j s o) (TraceRows.project R.B (z + R.κ (Trace.angle K₀ (w.radians t))))
      ((internal.source c false).values (s.recover b (o, a, t))) := by
  obtain ⟨y, hy, l, hl, hp, he⟩ := ha
  obtain ⟨l', hl', hp', he'⟩ := hc
  exact ⟨⟨y, hy, F.readsAt_marked lead _ hD (hr.arc hy) l hl hp he⟩,
    F.readsAt_marked internal _ hD (hr.common z hz _) l' hl' hp' he'⟩

end Cover
end
end SectionConjecture.LogBound.InternalSheets
