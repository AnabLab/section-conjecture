import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseScalar
import SectionConjecture.LogBound.SeedEstimates.RelationChange
import SectionConjecture.LogBound.SeedEstimates.FrameArrows

/-!
# Finite relations of the measured edges

Trmark 298–318 and trcal 114–189. Use the integer matrix in the
instruction. On the lattice the choice of a standard denominator does
not matter. On the finite graph it specifies the actual map.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.ReadsIn

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice

variable [M : World] [Arith M] [BandRules M] {a : ★ Arena} {t : Temp}
    {A B : Wire} {L : Type} {x : L → A.Register a} {y : L → B.Register a}
    {k β : ★ℝ} {m v : ℕ} {N : ℕ → ℕ} {K : Band}
    {b : RegisterModel (sLog k) a t} {d : Measure k β v N b.toValuedLattice}
    {i j : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    [Fintype j] [DecidableEq j] [FrameIx j]
    {U : L → Case i} {V : L → Case j}
    {G : L → GL i (★ℚ_[2])} {H : L → GL j (★ℚ_[2])}
    {s : Hom A A} {t' : Hom B B} {P : GL i (★ℤ_[2])} {Q : GL j (★ℤ_[2])}
    {R : A.E → (K.line i).E → Prop} {S : B.E → (K.line j).E → Prop}

/-- Join the two resulting ends using the band order. -/
theorem sum (valid : Valid k K) (u : ∀ l, (U l).Good k) (w : ∀ l, (V l).Good k)
    (g : ∀ l, Both Limited (G l)) (h : ∀ l, Both Limited (H l))
    (p : ReadsIn b s (K.pMap P.val) R x (fun l => untwist (G l) (d.run K (U l))))
    (q : ReadsIn b t' (K.pMap Q.val) S y (fun l => untwist (H l) (d.run K (V l)))) :
    ReadsIn b (s.prodMap t') (K.pMap (glSum (P, Q)).val)
      (fun z r => ∃ v w, R (Hom.fst _ _ z) v ∧ S (Hom.snd _ _ z) w ∧
        K.merge (ixOf i) (ixOf j) (pair v w) = r)
      (fun l => (x l).pack (y l))
      (fun l => untwist (glSum (G l, H l)) (d.run K ((U l).sum (V l)))) := by
  obtain ⟨_, ep, rp⟩ := p
  obtain ⟨_, eq, rq⟩ := q
  refine ⟨_, ep.sum eq (K.pMap_GL P).surj (K.pMap_GL Q).surj
    (K.pMap_GL (glSum (P, Q))).inj (merge_frames K P Q), ?_⟩
  have rs := (rp.pack rq).post (.ofSurj (K.merge (ixOf i) (ixOf j)) (Band.merge_bij ..).surj)
  refine rs.congr (fun z r => ?_) (fun l => ?_)
  · constructor
    · rintro ⟨p, ⟨h₁, h₂⟩, hp⟩
      refine ⟨_, _, h₁, h₂, ?_⟩
      simpa [DropSpec.ofSurj] using hp
    · rintro ⟨v, w, hv, hw, hvw⟩
      exact ⟨pair v w, by simp [hv, hw], by simpa [DropSpec.ofSurj] using hvw⟩
  · rw [residue_ofSurj, d.sum valid (u l) (w l), untwist_pair (g l) (h l)]
    rfl

variable {f : L → Matrix j i ℚ} {r : Matrix j i (★ℚ_[2])} {F : Matrix j i (★ℤ_[2])}
    (wide : Wide k (N m) K) (u : ∀ l, (U l).Costs k m) (w : ∀ l, (V l).Costs k m)
    (g : ∀ l, Both Limited (G l)) (h : ∀ l, Both Limited (H l))
    (bound : MaxEntry Limited r) {r₀ : Matrix j i (★ℚ_[2])} (num : Numer r₀ F)
    (change : Q.val.map dyMap * r₀ = r * P.val.map dyMap)
    (sq : ∀ l, (f l).map (Rat.castHom _) * (G l).val = (H l).val * r)

section
include wide u w g h bound num change sq

/-- A surjective arrow adds its cold input in the output coordinates. -/
theorem onto
    (sub : ∀ l, (U l).Onto k β (V l) ((f l).map (Rat.castHom _)))
    (p : ReadsIn b s (K.pMap P.val) R x (fun l => untwist (G l) (d.run K (U l)))) :
    ReadsIn b (s.prodMap (.id (K.line j))) (K.pMap Q.val)
      (fun z r => ∃ v, R (Hom.fst _ _ z) v ∧ K.pMap F v + Hom.snd _ _ z = r)
      (fun l => (x l).pack (cold a t (K.line j))) (fun l => untwist (H l) (d.run K (V l))) := by
  obtain ⟨F', hF, comm⟩ := transport_numer K P Q num change
  obtain ⟨_, e, read⟩ := p
  refine ⟨_, e.row (K.pMap_GL P).surj (K.pMap_GL Q).inj comm, ?_⟩
  refine (read.image (K.pMap F') _ (K.pMap_GL Q).surj).congr (fun _ _ => Iff.rfl) (fun l => ?_)
  rw [← d.onto_rat wide (u l) (w l) (sub l),
    untwist_square_push (g l) (h l) (max_rat _) bound (sq l), hF.push]

/-- An injective arrow tests the image of the named hot input. -/
theorem into
    (sub : ∀ l, (U l).Into k β (V l) ((f l).map (Rat.castHom _)))
    (q : ReadsIn b t' (K.pMap Q.val) S y (fun l => untwist (H l) (d.run K (V l)))) :
    ReadsIn b ((Hom.id (K.line i)).prodMap t') (K.pMap P.val)
      (fun z r => Hom.fst _ _ z = r ∧ S (Hom.snd _ _ z) (K.pMap F r))
      (fun l => (hot a t (K.line i)).pack (y l)) (fun l => untwist (G l) (d.run K (U l))) := by
  obtain ⟨F', hF, comm⟩ := transport_numer K P Q num change
  obtain ⟨_, e, read⟩ := q
  refine ⟨_, e.col (K.pMap_GL P).inj comm, ?_⟩
  refine (read.preimage (K.pMap F') _ (K.pMap_GL P).surj).congr (fun _ _ => Iff.rfl) (fun l => ?_)
  rw [← d.into_rat wide (u l) (w l) (sub l),
    untwist_square_pull (g l) (h l) (max_rat _) bound (sq l), hF.pull]

end

omit [FrameIx i] in
/-- Reframe along the identity matrix, keeping both band framings explicit.
The input change continues to fix the new hot anchor. -/
theorem reframe [Giant k] (fr orig : FrameIx i)
    (lim : ∀ l, Both Limited (G l)) (width : Wide k (N m) K)
    (cost : ∀ l, (U l).Costs k m)
    (R₀ : B.E → (@Band.line M K i orig).E → Prop)
    (read : ReadsIn b t' (@Band.pMap M i i orig orig K P.val) R₀ y
      (fun l => untwist (G l) (d.run K (U l)))) :
    letI := fr
    ReadsIn b ((Hom.id (K.line i)).prodMap t') (K.pMap P.val)
      (fun z r => Hom.fst _ _ z = r ∧ R₀ (Hom.snd _ _ z) (@Band.pMap M i i fr orig K 1 r))
      (fun l => (hot a t (K.line i)).pack (y l)) (fun l => untwist (G l) (d.run K (U l))) := by
  refine @into M _ _ a t B L y k β m v N K b d i i _ _ fr _ _ orig U U G G t' P P R₀
    (fun _ => 1) 1 1 width cost cost lim lim MaxEntry.one 1 ?_ ?_ ?_ ?_ read
  · exact ⟨1, one_ne_zero, by rw [Matrix.map_one _ (map_zero _) (map_one _), one_smul]⟩
  · rw [Matrix.one_mul, Matrix.mul_one]
  · intro l
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact Matrix.one_mul _
  · intro l
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    simpa only [one_smul] using (Case.nat_one (U l) d.gap (n := 1) one_ne_zero).1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.ReadsIn
