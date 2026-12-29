import SectionConjecture.LogBound.JointPlan.Centres.TableTapes
import SectionConjecture.LogBound.SeedCategory.OrdinarySpans

/-!
# Ordinary spanning vectors and the active table tape

For #2721 and the active central flag of #2098. This gives the active equality in (P-b) of
StandardTree, using the ordinary column data for the full Laurent flag. The period matrix
and the change to table coordinates act after specialization.

* `labels` identifies the rows of the fixed ordinary list with the external indices.
* `asFlt_span` reads a finite spanning list as the range of a transferred matrix.
* `sp_asFlt` applies the finite family of comparisons from `FiniteSteps.spans`. For each
  representative the coincident levels on retained lifts form an interval, so the same
  event works for every integer.
* `active_asFlt` converts to table coordinates. Relabelling commutes with specialization and
  extension of scalars, so the input to `sp` is itself a Laurent flag on the external indices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.TableTapes

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds
open Nonstandard
open FlagInterpolation hiding ht Maps
open Active.Stage (test)
open ScalarCopy.Labels (columns)
open SeedCategory.Pivot MarkedSystems.FormalFlags
open scoped PowerSeries LaurentSeries

variable {Z : FI}

private theorem has_label (Z : FI) (z : Z.α) :
    ∀ᵂ M, ∃ x : (columns Z).E, ☆(x = z) := by
  eventually M =>
  transfer
  exact ⟨z, rfl⟩

private theorem label_inj (Z : FI) (a b : Z.α) :
    ∀ᵂ M, ∀ x y : (columns Z).E, ☆(x = a) → ☆(y = b) → x = y → a = b := by
  by_cases h : a = b
  · eventually M =>
    exact fun _ _ _ _ _ => h
  eventually M =>
  intro x y hx hy he
  have ne : x ≠ y := by
    transfer [hx, hy]
    exact fun e => h (hx.symm.trans (e.trans hy))
  exact (ne he).elim

/-- For a fixed finite set of labels every external index is the interpretation of exactly
one ordinary label. This includes the empty index set. -/
theorem labels (Z : FI) :
    ∀ᵂ M, ∃ e : Z.α ≃ (columns Z).E, ∀ z, ☆(⬡(e z) = z) := by
  have h := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
    label_inj Z a b
  have hh := Filter.eventually_all.mpr fun z => has_label Z z
  eventually M =>
  have : Finite (columns Z).E := ‡(Ix.finite_fixed Z)
  have := ‡IndexWorld.event
  choose f hf using fun z : Z.α => show ∃ x : (columns Z).E, ☆(x = z) from ‡hh z
  refine ⟨Equiv.ofBijective f ?_, hf⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b => ‡h a b _ _ (hf a) (hf b), ?_⟩
  apply Nat.cast_injective (R := ★ ℕ)
  rw [IndexWorld.card, ‡(star_natCast_nat (Fintype.card Z.α))]
  unfold columns
  transfer
  rfl

/-- Give the coordinates of a tape the corresponding external labels. -/
def relabel {I J K : Type} [Field K] (e : I ≃ J) (G : ModuleFlag K I) : ModuleFlag K J :=
  fun j => (G j).map (LinearMap.funLeft K K e.symm)

private theorem asMat_label (Z W : FI) (A : ℕ → Matrix Z.α W.α ℂ) (z : Z.α) (w : W.α) :
    ∀ᵂ M, ∀ (x : (columns Z).E) (y : (columns W).E), ☆(x = z) → ☆(y = w) → ∀ i : ★ ℕ,
      asMat ℂ (columns Z).E (columns W).E ✧(A i) x y = ✧(A i z w) := by
  eventually M =>
  intro x y hx hy i
  obtain ⟨T, hT⟩ : ∃ T : iMat ℂ (columns Z).E (columns W).E, T = ✧(A i) := ⟨_, rfl⟩
  rw [← hT]
  rw [asMat_apply, toIx_self_apply, toIx_self_apply]
  transfer [hT, hx, hy]
  subst hT hx hy
  rfl

/-- Externalize the ordinary span of one fixed finite list at a step. The list has the same
length and order on the two sides, including when it is empty. -/
theorem asFlt_span (G : ℕ → Tape ℂ Z.α) (j : ℤ) {d : ℕ} (v : ℕ → Fin d → Z.α → ℂ) :
    ∀ᵂ M, ∀ [BaseArith M] [Finite (columns Z).E] (e : Z.α ≃ (columns Z).E),
      (∀ z, ☆(⬡(e z) = z)) → ∀ i : ★ ℕ,
      test {l | G l j = Submodule.span ℂ (Set.range (v l))} i →
      (Submodule.span (★ ℂ) (Set.range fun t z => (✧(v i t z) : ★ ℂ))).map
        (LinearMap.funLeft (★ ℂ) (★ ℂ) e.symm) = asFlt ℂ (columns Z).E ✧(G i) j := by
  let W := FI.of (Fin d)
  let A (l : ℕ) : Matrix Z.α W.α ℂ := Matrix.of fun z t => v l t z
  have hA := Filter.eventually_all.mpr fun z => Filter.eventually_all.mpr fun w =>
    asMat_label Z W A z w
  eventually M =>
  intro _ _ e he i hi
  have : Finite (columns W).E := ‡(Ix.finite_fixed W)
  obtain ⟨g, hg⟩ := ‡(labels W)
  let B : iMat ℂ (columns Z).E (columns W).E := ✧(A i)
  let C := asMat ℂ (columns Z).E (columns W).E B
  have hv : (LinearMap.funLeft (★ ℂ) (★ ℂ) e.symm) ∘
      (fun (t : Fin d) z => (✧(v i t z) : ★ ℂ)) = C.col ∘ g := by
    funext t x
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Function.comp_apply, LinearMap.funLeft_apply, e.symm_apply_apply]
    exact (‡hA z t _ _ (he z) (hg t) i).symm
  rw [Submodule.map_span, ← Set.range_comp, hv, g.surjective.range_comp, ← Matrix.range_mulVecLin,
    ‡(asMat_range ℂ) _ _ B, asFlt_apply, ‡(asSub_eq ℂ) _ _ _, ‡(star_intCast j)]
  unfold B
  unfold test at hi
  transfer [hi]
  rw [Matrix.range_mulVecLin]
  exact hi.symm

/-- Relabelling the Laurent flag and then specializing gives the relabelling of the
specialized flag. In particular the relabelling can take place at the generated node. -/
theorem relabel_sp {I J K : Type} [Field K] (e : I ≃ J) (G : ModuleFlag K⸨X⸩ I) :
    (relabel e G).sp = relabel e G.sp := by
  ext j x
  constructor
  · rintro ⟨w, ⟨y, hy, hw⟩, rfl⟩
    refine ⟨centerCoord (w ∘ e), ModuleFlag.mem_sp.mpr ⟨w ∘ e, ?_, rfl⟩, ?_⟩
    · have h : y = latticeCoord (w ∘ e) := by
        funext z
        simpa only [LinearMap.funLeft_apply, e.symm_apply_apply, latticeCoord_apply,
          Function.comp_apply] using congrFun hw (e z)
      rwa [← h]
    · funext z
      simp only [LinearMap.funLeft_apply, centerCoord_apply, Function.comp_apply,
        e.apply_symm_apply]
  · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
    exact ModuleFlag.mem_sp.mpr ⟨w ∘ e.symm, ⟨_, hw, rfl⟩, rfl⟩

/-- Extending scalars commutes with changing the coordinate labels. -/
theorem relabel_vecScale {I J K L : Type} [Field K] [Field L] (e : I ≃ J)
    (G : ModuleFlag K I) (τ : K →+* L) :
    (relabel e G).vecScale τ = relabel e (G.vecScale τ) :=
  funext fun i => Submodule.spanMap_map
    (f := vecMap (n := I) τ) (g := vecMap (n := J) τ)
    (a := LinearMap.funLeft K K e.symm) (a' := LinearMap.funLeft L L e.symm)
    (fun _ => rfl) (G i)

/-! A representative step can occur at an unbounded set of integers. For descending flags the
set of levels agreeing with a given representative on every retained lift is an interval. Its
two endpoints, when finite, suffice for transfer at **every** standard level. -/

private theorem star_between (s : Set ℤ) (hs : s.Nonempty) :
    ∀ᵂ M, ∀ j ∈ s, ∃ a b : ★ ℤ, ☆(a ∈ s) ∧ ☆(b ∈ s) ∧ a ≤ j ∧ (j : ★ ℤ) ≤ b := by
  have lo : ∀ᵂ M, ∀ j ∈ s, ∃ a : ★ ℤ, ☆(a ∈ s) ∧ a ≤ j := by
    by_cases h : BddBelow s
    · obtain ⟨a, ha, low⟩ := Int.exists_least_of_bdd (P := fun i => i ∈ s)
        (by obtain ⟨a, h⟩ := h; exact ⟨a, fun _ hi => h hi⟩) hs
      eventually M =>
      intro j hj
      refine ⟨a, ?_, Int.cast_le.mpr (low j hj)⟩
      rw [‡(star_intCast a)]
      transfer
      exact ha
    · have l : ∀ᵂ M, ∀ z : ★ ℤ, ∃ a : ★ ℤ, ☆(a ∈ s) ∧ a ≤ z := by
        eventually M =>
        transfer
        intro z
        obtain ⟨a, ha, hz⟩ := not_bddBelow_iff.mp h z
        exact ⟨a, ha, hz.le⟩
      eventually M =>
      exact fun j _ => ‡l j
  have hi : ∀ᵂ M, ∀ j ∈ s, ∃ b : ★ ℤ, ☆(b ∈ s) ∧ (j : ★ ℤ) ≤ b := by
    by_cases h : BddAbove s
    · obtain ⟨b, hb, high⟩ := Int.exists_greatest_of_bdd (P := fun i => i ∈ s)
        (by obtain ⟨b, h⟩ := h; exact ⟨b, fun _ hi => h hi⟩) hs
      eventually M =>
      intro j hj
      refine ⟨b, ?_, Int.cast_le.mpr (high j hj)⟩
      rw [‡(star_intCast b)]
      transfer
      exact hb
    · have u : ∀ᵂ M, ∀ z : ★ ℤ, ∃ b : ★ ℤ, ☆(b ∈ s) ∧ z ≤ b := by
        eventually M =>
        transfer
        intro z
        obtain ⟨b, hb, hz⟩ := not_bddAbove_iff.mp h z
        exact ⟨b, hb, hz.le⟩
      eventually M =>
      exact fun j _ => ‡u j
  eventually M =>
  intro j hj
  obtain ⟨a, ha, la⟩ := ‡lo j hj
  obtain ⟨b, hb, lb⟩ := ‡hi j hj
  exact ⟨a, b, ha, hb, la, lb⟩

private theorem asFlt_eq_step (G : ℕ → Tape ℂ Z.α) (retained : Set ℕ)
    (anti : ∀ l ∈ retained, Antitone (G l)) (t : ℤ) :
    ∀ᵂ M, ∀ [BaseArith M] [Finite (columns Z).E] (i : ★ ℕ), test retained i →
      ∀ j : ℤ, (∀ l ∈ retained, G l t = G l j) →
        asFlt ℂ (columns Z).E ✧(G i) t = asFlt ℂ (columns Z).E ✧(G i) j := by
  let s := {j : ℤ | ∀ l ∈ retained, G l t = G l j}
  have hs : s.Nonempty := ⟨t, fun _ _ => rfl⟩
  have h := star_between s hs
  eventually M =>
  intro _ _ i hi j hj
  obtain ⟨a, b, ha, hb, la, lb⟩ := ‡h j hj
  rw [asFlt_apply, asFlt_apply, ‡(asSub_eq ℂ) _ _ _, ‡(star_intCast t)]
  unfold test at hi
  transfer [hi, ha, hb, la, lb]
  exact le_antisymm ((hb _ hi).le.trans (anti _ hi lb))
    ((anti _ hi la).trans (ha _ hi).ge)

variable {R ι n : Type} [CommRing R] [Fintype n] [IsNoetherianRing R] [Finite ι]
  {F : FlagFamily R n}

/-- At the matched lift of the coefficient point the entire specialized Laurent flag, with its
coordinates relabelled, is exactly the externalization of the ordinary specializations. Only
the ordinary flags on retained lifts have to be descending. -/
theorem sp_asFlt (steps : FiniteSteps F) (cols : ∀ j, HasColumns F j)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (f : Matrix Z.α n R) (φ : ℕ → R →+* ℂ) (retained : Set ℕ)
    (anti : ∀ l ∈ retained,
      Antitone (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp) :
    ∀ᵂ M, ∀ [BaseArith M] [Finite (columns Z).E] (e : Z.α ≃ (columns Z).E),
      (∀ z, ☆(⬡(e z) = z)) → ∀ (i : ★ ℕ), test retained i →
      ∀ {K : Type} [Field K] [CharZero K] (τ : K →+* ★ ℂ) (x : ι → K),
      (∀ b, τ (x b) = ✧(φ i (π (MvPolynomial.X b)))) →
      ∃ ψ : R →+* K, (∀ b, ψ (π (MvPolynomial.X b)) = x b) ∧
        relabel e ((ModuleFlag.map (castL (f.map ψ)) (F K ψ)).sp.vecScale τ) =
          asFlt ℂ (columns Z).E ✧((ModuleFlag.map (castL (f.map (φ i))) (F ℂ (φ i))).sp) := by
  classical
  let G (l : ℕ) := (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp
  obtain ⟨U, hU, rep⟩ := steps.representatives
  let := hU.fintype
  obtain ⟨T, _, d, v, cmp⟩ := steps.spans cols π hπ f φ
  have hc := Filter.eventually_all.mpr fun t : U => Filter.eventually_all.mpr fun a : T =>
    asFlt_span (Z := Z) G t (v a)
  have hr := Filter.eventually_all.mpr fun t : U => asFlt_eq_step (Z := Z) G retained anti t
  refine ((cmp.and hc).and hr).mono ?_
  intro M ev _ _ _ e he i hi K _ _ τ x hx
  obtain ⟨ψ, hψ, all⟩ := ev.1.1 i τ x hx
  refine ⟨ψ, hψ, ?_⟩
  funext j
  obtain ⟨t, ht, hj⟩ := rep j
  let u : U := ⟨t, ht⟩
  obtain ⟨a, test, span⟩ := all t
  have hg : ∀ l ∈ retained, G l t = G l j := by
    intro l _
    unfold G ModuleFlag.sp ModuleFlag.integral ModuleFlag.map
    rw [hj (φ l)]
  refine Eq.trans ?_ (ev.2 u i hi j hg)
  unfold relabel
  have eq : (ModuleFlag.map (castL (f.map ψ)) (F K ψ)).sp.vecScale τ j =
      (ModuleFlag.map (castL (f.map ψ)) (F K ψ)).sp.vecScale τ t := by
    unfold ModuleFlag.vecScale ModuleFlag.sp ModuleFlag.integral ModuleFlag.map
    rw [hj ψ]
  rw [eq, span]
  exact ev.1.2 u a e he i test

/-- The active table tape at a retained centre, in the fixed table coordinates. Use the
transferred period matrix of this very lift and the same coefficient homomorphism at all
steps of the specialized flag. -/
theorem active_asFlt (steps : FiniteSteps F) (cols : ∀ j, HasColumns F j)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (f : Matrix Z.α n R) (φ : ℕ → R →+* ℂ) (retained : Set ℕ)
    (anti : ∀ l ∈ retained,
      Antitone (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp)
    (b : Matrix Z.α Z.α ℂ) (P : ℕ → Matrix Z.α Z.α ℂ) (eA : ℕ → Tape ℂ Z.α)
    (htab : ∀ l ∈ retained, eA l = push (b * P l)
      (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp) :
    ∀ᵂ M, ∀ [BaseArith M] [IndexWorld M] [Fintype (columns Z).E]
      (e : Z.α ≃ (columns Z).E), (∀ z, ☆(⬡(e z) = z)) → ∀ (i : ★ ℕ), test retained i →
      ∀ {K : Type} [Field K] [CharZero K] (τ : K →+* ★ ℂ) (x : ι → K),
      (∀ c, τ (x c) = ✧(φ i (π (MvPolynomial.X c)))) →
      ∃ ψ : R →+* K, (∀ c, ψ (π (MvPolynomial.X c)) = x c) ∧
        push (asMat ℂ (columns Z).E (columns Z).E ✧b *
          asMat ℂ (columns Z).E (columns Z).E ✧(P i))
          ((relabel e (ModuleFlag.map (castL (f.map ψ)) (F K ψ))).sp.vecScale τ) =
            asFlt ℂ (columns Z).E ✧(eA i) := by
  have h := sp_asFlt (Z := Z) steps cols π hπ f φ retained anti
  have ht := table_asFlt (Z := Z) b P
    (fun l => (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp) eA retained htab
  eventually M =>
  intro _ _ _ e he i hi K _ _ τ x hx
  obtain ⟨ψ, hψ, eq⟩ := ‡h e he i hi τ x hx
  refine ⟨ψ, hψ, ?_⟩
  rw [relabel_sp, relabel_vecScale, eq]
  exact ‡ht i hi

end SectionConjecture.LogBound.JointPlan.Centres.TableTapes
