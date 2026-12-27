import SectionConjecture.LogBound.SeedEstimates.SamplePages

/-!
# Seating the indexed block list

Adapted from OAI's `DiagramBounds/LayoutAssignment.lean`. We retain the
injection into the seats, the actual bins and the coordinate formula
for the same additive equivalence used to reset the product of states.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.M5

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open OAI.AlgebraicGeometry.ZilberPink Grid
open HodgeBounds HodgeBounds.DiagramBounds Arena DigitWindows Circuit BundleLabels Seating
open scoped Alphabet

variable {B : Type} {R : B → ℕ → Type} {N : ℕ} {k : ℝ}
  {ι : B → Type} {r : Region} {C : Type}

/-- Record the actual copied bin. A total reset alone forgets this. -/
def Copied (p : Plan R N) (j : Fin N) : SamplePages.Block ι R C r → Prop
  | .anchor _ => True
  | .seed b g _ => p.bin (b, j) = ⟨r, g⟩

section Projection

variable {J Z : Type} {a : J → Z}

/-- Extend a family over an injection, with specified values on the complement. -/
private theorem fill {S : Z → Type*} (ha : Function.Injective a)
    (used : ∀ j, S (a j)) (other : ∀ z, S z) :
    ∃ f : ∀ z, S z, (∀ j, f (a j) = used j) ∧ ∀ z ∉ Set.range a, f z = other z := by
  have aux (z : Z) : ∃ s : S z, (∀ j (h : z = a j), h ▸ s = used j) ∧
      (z ∉ Set.range a → s = other z) := by
    by_cases hz : z ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hz
      refine ⟨used j, fun i h => ?_, fun hn => (hn ⟨j, rfl⟩).elim⟩
      cases ha h
      rfl
    · exact ⟨other z, fun j h => (hz ⟨j, h.symm⟩).elim, fun _ => rfl⟩
  choose f h h' using aux
  exact ⟨f, fun j => h _ j rfl, h'⟩

variable {X : J → Type} {Y : Z → Type}
  [∀ j, AddCommGroup (X j)] [∀ z, AddCommGroup (Y z)]

/-- Projection to occupied coordinates followed by the individual relabellings.
The other coordinates have a unique value, so the projection is invertible. -/
private theorem project (ha : Function.Injective a)
    (g : ∀ j, Y (a j) ≃+ X j) (hu : ∀ z ∉ Set.range a, Subsingleton (Y z)) :
    ∃ e : (∀ z, Y z) ≃+ (∀ j, X j), ∀ x j, e x j = g j (x (a j)) := by
  let f : (∀ z, Y z) →+ (∀ j, X j) :=
    { toFun := fun x j => g j (x (a j))
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro x y h
    funext z
    by_cases hz : z ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hz
      exact (g j).injective (congrFun h j)
    · exact (hu z hz).elim ..
  · intro x
    obtain ⟨y, hy, _⟩ := fill (S := Y) ha (fun j => (g j).symm (x j)) 0
    exact ⟨y, funext fun j => (congrArg (g j) (hy j)).trans ((g j).apply_symm_apply _)⟩

/-- Under this very projection, the same relabellings act on packed states. -/
private theorem project_pack [Finite J] [Finite Z] (ha : Function.Injective a)
    (g : ∀ j, Y (a j) ≃+ X j) (hu : ∀ z ∉ Set.range a, Subsingleton (Y z))
    (e : (∀ z, Y z) ≃+ (∀ j, X j)) (he : ∀ x j, e x j = g j (x (a j)))
    {A : Arena} (x : ∀ j, A (X j)) (y : ∀ z, A (Y z))
    (h : ∀ j, run (g j).toEquiv (y (a j)) = x j) :
    packPi x = run e.toEquiv (packPi y) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite Z
  apply label_injective
  rw [label_packPi, label_run, label_packPi]
  apply Fintype.prod_of_injective a ha
  · intro z hz
    let : Unique (Y z) := ⟨⟨0⟩, fun _ => (hu z hz).elim ..⟩
    rw [show y z = run (Equiv.ofUnique Unit (Y z)) (vac (X := A.S)) from Subsingleton.elim ..]
    rw [label_run, label_vac]
  · intro j
    rw [← h, label_run]
    congr 1
    funext w
    apply (g j).injective
    change g j ((g j).symm _) = g j _
    rw [AddEquiv.apply_symm_apply, ← he]
    exact (congrFun (e.apply_symm_apply _) j).symm

end Projection

private def entryFor [Finite C] (i : Fin N) (v : SamplePages.Block ι R C r) :
    Entry R (place v.feed.color i) :=
  match v with
  | .anchor _ => show Row from { X := panel C r }
  | .seed b g _ => ULift.up (⟨r, g⟩ : Bin R b)

private theorem copied_of_entry [Finite C] (p : Plan R N) (i : Fin N)
    (v : SamplePages.Block ι R C r)
    (h : p.entry (place v.feed.color i) = entryFor i v) : Copied p i v := by
  cases v with
  | anchor => trivial
  | seed b g e => exact congrArg (ULift.down (α := Bin R b)) h

variable [∀ b, Finite (ι b)]

private def ReadsBlock [Finite C] (v : SamplePages.Block ι R C r) {z : Seats B N}
    (d : Entry R z) : Prop :=
  ∃ g : (wire ι d).X ≃+ panel C r, ∀ {A : Arena} T (s : BlockStates ι R A),
    run g.toEquiv ((feed ι d).emit T s) = v.feed.emit T s

private theorem entryFor_spec [Finite C] (v : SamplePages.Block ι R C r)
    (hv : v.feed.Fits N k) (i : Fin N) :
    (feed ι (entryFor i v)).Fits N k ∧ ReadsBlock v (entryFor i v) := by
  cases v with
  | anchor => exact ⟨hv, .refl _, fun _ _ => run_id _⟩
  | seed b g e =>
    exact ⟨hv, e, fun _ s => congrArg (run e.toEquiv) (run_id (s b r g))⟩

private theorem padding (hR : ∀ b, Nonempty (R b 0)) (hk : 1 ≤ k) (z : Seats B N) :
    ∃ d : Entry R z, (feed ι d).Fits N k ∧ Subsingleton (wire ι d).X := by
  cases z with
  | inr => exact ⟨trivialRow, trivial, inferInstanceAs (Subsingleton Unit)⟩
  | inl z =>
    refine ⟨ULift.up (⟨.point 0, (hR z.1).some⟩ : Bin R z.1), ?_, ?_⟩
    · change ((Region.point 0).len : ℝ) ≤ _
      rw [Region.len_point, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hk)
    · change Subsingleton (ι z.1 × Bool → ZMod (Digit.val ^ 0))
      rw [pow_zero]
      infer_instance

variable [Finite B] {J : Type} [Finite J] {W : J → Type} [∀ j, Finite (W j)]
  {K : J → Region} (v : ∀ j, SamplePages.Block ι R (W j) (K j))

/-- A reset for the specified assignment. Its coordinate formula holds on
all labels, and the same local maps act on the individual emitted states,
including both kinds of anchor. -/
def AssignedReset (p : Plan R N) (idx : J ↪ Fin N)
    (e : (p.src ι).Z ≃+ (SamplePages.sources v).Z) : Prop :=
  (∀ {A : Arena} T (s : BlockStates ι R A),
    (SamplePages.sources v).emit T s = run e.toEquiv ((p.src ι).emit T s)) ∧
  ∀ j, let z : (p.src ι).J := place (v j).feed.color (idx j)
    ∃ g : (p.src ι).X z ≃+ panel (W j) (K j),
      (∀ x, e x j = g (x z)) ∧
      ∀ {A : Arena} T (s : BlockStates ι R A),
        run g.toEquiv (((p.src ι).feed z).emit T s) = (v j).feed.emit T s

/-- Choose distinct slots for the occurrences in the original list.
No choice of output pattern enters the assignment or the reset. -/
theorem seat_blocks (hR : ∀ b, Nonempty (R b 0)) (hk : 1 ≤ k)
    (hv : (SamplePages.sources v).Fits N k) :
    ∃ (p : Plan R N) (idx : J ↪ Fin N), p.Fits k ∧
      (∀ j, Copied p (idx j) (v j)) ∧
      ∃ e : (p.src ι).Z ≃+ (SamplePages.sources v).Z, AssignedReset v p idx e ∧
        ∀ {Y : Type} [AddCommGroup Y] (φ : Pattern (SamplePages.sources v).Z Y),
          Ready k (SamplePages.sample v φ) p := by
  let idx : J ↪ Fin N := (Finite.equivFin J).toEmbedding.trans (Fin.castLEEmb hv.card)
  let a (j : J) := place (v j).feed.color (idx j)
  have snd (c : B ⊕ Bool) (i : Fin N) : Sum.elim Prod.snd Prod.snd (place c i) = i := by
    cases c <;> rfl
  have ha : Function.Injective a := fun _ _ h =>
    idx.injective ((snd _ _).symm.trans ((congrArg _ h).trans (snd _ _)))
  choose blank fitBlank uniqueBlank using padding (N := N) (ι := ι) hR hk
  obtain ⟨d, hd, hd'⟩ := fill (S := Entry R) ha (fun j => entryFor (idx j) (v j)) blank
  let p : Plan R N := ⟨d⟩
  have occupied (j : J) : (feed ι (d (a j))).Fits N k ∧ ReadsBlock (v j) (d (a j)) := by
    rw [hd]
    exact entryFor_spec _ (hv.fits j) _
  have fit (z : Seats B N) : (feed ι (d z)).Fits N k := by
    by_cases hz : z ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hz
      exact (occupied j).1
    · rw [hd' z hz]
      exact fitBlank z
  have hp : p.Fits k := fun z => fit (.inl z)
  have hu (z : Seats B N) (hz : z ∉ Set.range a) : Subsingleton (wire ι (d z)).X := by
    rw [hd' z hz]
    exact uniqueBlank z
  choose g hg using fun j => (occupied j).2
  obtain ⟨e, he⟩ := project ha g hu
  have reset : AssignedReset v p idx e := by
    refine ⟨?_, fun j => ⟨g j, fun x => he x j, hg j⟩⟩
    intro A T s
    exact project_pack (A := A) ha g hu e he _ _ (fun j => hg j T s)
  refine ⟨p, idx, hp, fun j => copied_of_entry p _ _ (hd j), e, reset, ?_⟩
  intro Y _ φ
  exact ⟨hk, hv, hp, e, reset.1⟩

end
end SectionConjecture.LogBound.SeedEstimates.M5
