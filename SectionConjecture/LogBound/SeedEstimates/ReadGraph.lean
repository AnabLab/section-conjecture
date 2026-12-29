import SectionConjecture.LogBound.SeedEstimates.WireGraph
import SectionConjecture.LogBound.SeedEstimates.GraphReadings
import SectionConjecture.LogBound.SeedEstimates.MeasuredFrames

/-!
# Measurements in the issued bases

Trmark 298–318 and trcal 114–189. A change of the rational basis
belongs on the source side of the measurement. At a sum take the
two bases in order. At a map or comap the two vertical integral
actions preserve the cleared rational relation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice GeometricTree

variable [M : World] [Arith M] [BandRules M] {a : ★ Arena} {t : Temp}
    {A B : Wire} {L : Type} {x : L → A.Register a} {y : L → B.Register a}
    {k β : ★ℝ} {m v : ℕ} {N : ℕ → ℕ} {K : Band}
    {b : RegisterModel (sLog k) a t} {d : Measure k β v N b.toValuedLattice}
    {i j : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    [Fintype j] [DecidableEq j] [FrameIx j]
    {U : L → Case i} {V : L → Case j}
    {G : L → GL i (★ℚ_[2])} {H : L → GL j (★ℚ_[2])}
    {s : Hom A A} {t' : Hom B B} {P : GL i (★ℤ_[2])} {Q : GL j (★ℤ_[2])}
    {g : GL i ℚ} {h : GL j ℚ}

local notation "rat" => Rat.castHom (★ℚ_[2])

/-- One presentation on all measurements indexed by L, with the issued
relation and the source basis both fixed. -/
def ReadsGraph (d : Measure k β v N b.toValuedLattice) (K : Band) (s : Hom A A)
    (P : GL i (★ℤ_[2])) (g : GL i ℚ) {X Y : Wire} (code : ★(X.W → Y.W → Prop))
    (x : L → A.Register a) (U : L → Case i) (G : L → GL i (★ℚ_[2])) : Prop :=
  ∃ R, WireGraph code R ∧ ReadsIn b s (K.pMap P.val) R x
    (fun l => untwist (G l * (GeneralLinearGroup.map rat g)⁻¹) (d.run K (U l)))

namespace ReadsGraph

omit [FrameIx i] in
private theorem base_limit {T : GL i (★ℚ_[2])} (hT : Both Limited T) (g : GL i ℚ) :
    Both Limited (T * (GeneralLinearGroup.map rat g)⁻¹) :=
  hT.mul (Both.inv (p := Limited) (both_rat _))

variable [GraphKit M] {X Y X' Y' Z : Wire} {code : ★(X.W → Y.W → Prop)}
    {code' : ★(X'.W → Y'.W → Prop)}

/-- The column read by NoteAt.centre_column has a hot anchor and
the graph of the issued dyadic reset on the second block. -/
theorem reset (f : Hom Y Y) (F : Matrix i i (★ℤ_[2])) (D : GL i (★ℤ_[2]))
    (out : K.line i = Y) (label : SameHom (K.pMap F) f)
    (z : L → ((K.line i).prod (K.line i)).Register a)
    (p : ReadsIn b ((Hom.id (K.line i)).prodMap (K.pMap D.val)) (K.pMap P.val)
      (fun v r => Hom.fst _ _ v = r ∧ Hom.snd _ _ v = K.pMap F r) z
      (fun l => untwist (G l) (d.run K (U l)))) :
    ReadsGraph d K ((Hom.id (K.line i)).prodMap (K.pMap D.val)) P 1
      (X := Y.prod Y) (Y := Y)
      ☆(fun (v : Y.W × Y.W) (r : Y.W) => v.1 = r ∧ v.2 = f r) z U G := by
  refine ⟨_, GraphKit.reset f (K.pMap F) out label, ?_⟩
  simpa only [map_one, inv_one, mul_one] using p

theorem sum (valid : Valid k K) (u : ∀ l, (U l).Good k) (w : ∀ l, (V l).Good k)
    (lim : ∀ l, Both Limited (G l)) (lim' : ∀ l, Both Limited (H l))
    (f : Hom (Y.prod Y') Z) (out : K.line (i ⊕ j) = Z)
    (label : SameHom (K.merge (ixOf i) (ixOf j)) f)
    (p : ReadsGraph d K s P g code x U G) (q : ReadsGraph d K t' Q h code' y V H) :
    ReadsGraph d K (s.prodMap t') (glSum (P, Q)) (glSum (g, h)) (X := X.prod X') (Y := Z)
      ☆(fun (z : X.W × X'.W) (r : Z.W) => ∃ v w, code z.1 v ∧ code' z.2 w ∧ f (v, w) = r)
      (fun l => (x l).pack (y l)) (fun l => (U l).sum (V l))
      (fun l => glSum (G l, H l)) := by
  obtain ⟨R, hr, rp⟩ := p
  obtain ⟨S, hs, rq⟩ := q
  refine ⟨_, GraphKit.sum _ _ R S f (K.merge (ixOf i) (ixOf j)) hr hs out label, ?_⟩
  have p := ReadsIn.sum (d := d) (U := U) (V := V)
    (G := fun l => G l * (GeneralLinearGroup.map rat g)⁻¹)
    (H := fun l => H l * (GeneralLinearGroup.map rat h)⁻¹) valid u w
    (fun l => base_limit (lim l) g)
    (fun l => base_limit (lim' l) h) rp rq
  refine p.congr (fun _ _ => Iff.rfl) fun l => ?_
  simp only [map_glSum]
  rw [← _root_.map_inv glSum, ← _root_.map_mul glSum]
  rfl

/-- Recover the end maps for the whole family. The same quotient and
the same two changes work before any particular phase is selected. -/
theorem observation {C : Wire} (q : Hom X C) (i₀ : Hom Y C) (p : Hom A C)
    (j₀ : Hom (K.line i) C) (hq : SameHom p q) (hj : SameHom j₀ i₀)
    (rel : ☆(∀ x y, code x y ↔ q x = i₀ y))
    (r : ReadsGraph d K s P 1 code x U G) :
    ∃ δ : DropSpec A (K.line i),
      (∀ u v, p u = j₀ v ↔ δ.q (s u) = δ.i (K.pMap P.val v)) ∧
      ∀ l, Live (sLog k) t (x l) ∧
        residue δ (b.obj (x l)) = untwist (G l) (d.run K (U l)) := by
  obtain ⟨R, hr, read⟩ := r
  obtain ⟨δ, eq, val⟩ := read.observation
  have same := GraphKit.presents code R q i₀ p j₀ hr rel hq hj
  refine ⟨δ, fun u v => (same u v).symm.trans (eq u v), fun l => ?_⟩
  simpa only [map_one, inv_one, mul_one] using val l

variable {r : Matrix j i ℚ} {F : Matrix j i (★ℤ_[2])}
    (wide : Wide k (N m) K) (u : ∀ l, (U l).Costs k m) (w : ∀ l, (V l).Costs k m)
    (lim : ∀ l, Both Limited (G l)) (lim' : ∀ l, Both Limited (H l))
    (num : Numer ((h.val * r * g⁻¹.val).map rat) F)
    (change : Q.val.map dyMap * (h.val * r * g⁻¹.val).map rat =
      (h.val * r * g⁻¹.val).map rat * P.val.map dyMap)
    (sq : ∀ l, r.map rat * (G l).val = (H l).val * r.map rat)

include wide u w lim lim' num change sq

theorem row (f : Hom Y Z) (out : K.line j = Z) (label : SameHom (K.pMap F) f)
    (sub : ∀ l, (U l).Onto k β (V l) (r.map (Rat.castHom _)))
    (p : ReadsGraph d K s P g code x U G) :
    ReadsGraph d K (s.prodMap (.id (K.line j))) Q h (X := X.prod Z) (Y := Z)
      ☆(fun (z : X.W × Z.W) (v : Z.W) => ∃ y, code z.1 y ∧ f y + z.2 = v)
      (fun l => (x l).pack (cold a t (K.line j))) V H := by
  obtain ⟨R, hr, rp⟩ := p
  refine ⟨_, GraphKit.row _ R f (K.pMap F) hr out label, ?_⟩
  exact ReadsIn.onto (d := d) (U := U) (V := V) (f := fun _ => r)
    (G := fun l => G l * (GeneralLinearGroup.map rat g)⁻¹)
    (H := fun l => H l * (GeneralLinearGroup.map rat h)⁻¹) wide u w
    (fun l => base_limit (lim l) g)
    (fun l => base_limit (lim' l) h)
    (max_rat _) num change (fun l => framed_motion g h r _ _ (sq l)) sub rp

theorem col (f : Hom Z Y') (out : K.line i = Z) (label : SameHom (K.pMap F) f)
    (sub : ∀ l, (U l).Into k β (V l) (r.map (Rat.castHom _)))
    (q : ReadsGraph d K t' Q h code' y V H) :
    ReadsGraph d K ((Hom.id (K.line i)).prodMap t') P g (X := Z.prod X') (Y := Z)
      ☆(fun (z : Z.W × X'.W) (v : Z.W) => z.1 = v ∧ code' z.2 (f v))
      (fun l => (hot a t (K.line i)).pack (y l)) U G := by
  obtain ⟨R, hr, rq⟩ := q
  refine ⟨_, GraphKit.col _ R f (K.pMap F) hr out label, ?_⟩
  exact ReadsIn.into (d := d) (U := U) (V := V) (f := fun _ => r)
    (G := fun l => G l * (GeneralLinearGroup.map rat g)⁻¹)
    (H := fun l => H l * (GeneralLinearGroup.map rat h)⁻¹) wide u w
    (fun l => base_limit (lim l) g)
    (fun l => base_limit (lim' l) h)
    (max_rat _) num change (fun l => framed_motion g h r _ _ (sq l)) sub rq

end ReadsGraph
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
