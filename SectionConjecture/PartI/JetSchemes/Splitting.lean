import SectionConjecture.PartI.JetSchemes.Obstruction
import SectionConjecture.PartI.JetSchemes.Descent
import SectionConjecture.PartI.JetSchemes.RelativeWitt

/-!
# The obstruction over a finite extension

Modulo p in the relative Witt ring, two representatives differ in second
coordinate by the image of a p-th power from the *base* field. After descent,
the splitting therefore gives an integral splitting on the base curve.
-/

open TauCeti
namespace SectionConjecture.LocalCover.RelWitt

open LogDifferential

variable {K L : Type} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime]
  [CharP K p] [CharP L p]

local notation "W₂" => TruncatedWittVector p 2
local notation "ι" => algebraMap K L

omit [CharP K p] in
/-- Two representatives can differ only by a p-th power from the base field. -/
theorem coeff_one_congr {x y : ring p ι} (h : mk p ι x = mk p ι y) :
    ∃ c : K, (snd p ι x).coeff 1 = (snd p ι y).coeff 1 + ι (c ^ p) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  refine ⟨fst p ι z, ?_⟩
  have he : x = y + p * z := (sub_eq_iff_eq_add'.mp hz)
  rw [he, map_add, map_mul, map_natCast, coeff_one_add_p_mul, coeff_zero, map_pow]

/-- Passing from K to a relative Witt ring does not identify any more classes. -/
theorem diagMod_injective : Function.Injective (diagMod p ι) := by
  intro x y he
  obtain ⟨a, rfl⟩ := wittModMk_surjective p K x
  obtain ⟨b, rfl⟩ := wittModMk_surjective p K y
  have h : mk p ι (diag p ι a) = mk p ι (diag p ι b) := he
  obtain ⟨c, hc⟩ := coeff_one_congr p h
  rw [snd_diag, snd_diag, truncatedWittMap_coeff, truncatedWittMap_coeff, ← map_add] at hc
  have h₀ := congrArg (red p ι) h
  rw [red_mk, red_mk, fst_diag, fst_diag] at h₀
  have heq : a = b + p * truncatedTeichmuller p K c := by
    apply TruncatedWittVector.ext
    intro l
    fin_cases l
    · change a.coeff 0 = (b + p * truncatedTeichmuller p K c).coeff 0
      rw [← wittZero_apply p, ← wittZero_apply p, map_add, map_mul, map_natCast,
        CharP.cast_eq_zero, zero_mul, add_zero, h₀]
    · change a.coeff 1 = (b + p * truncatedTeichmuller p K c).coeff 1
      rw [coeff_one_add_p_mul, truncatedTeichmuller_coeff_zero]
      exact (algebraMap K L).injective hc
  rw [heq, map_add, map_mul, wittModMk_p, zero_mul, add_zero]

omit [CharP K p] [CharP L p] in
private theorem exists_diag (x : ring p ι) (c : K) (hc : ι c = (snd p ι x).coeff 1) :
    ∃ w : W₂ K, w.coeff 1 = c ∧ diag p ι w = x := by
  let w : W₂ K := TruncatedWittVector.mk p ![fst p ι x, c]
  refine ⟨w, rfl, ext p ι (by rw [fst_diag, wittZero_apply]; rfl) ?_⟩
  rw [snd_diag]
  apply TruncatedWittVector.ext
  intro l
  rw [truncatedWittMap_coeff]
  fin_cases l
  · exact (coeff_zero p ι x).symm
  · exact hc

variable {k : Type} [Field k] [IsAlgClosed k] [Algebra k K] [CharP k p]
  [FiniteDimensional K L]

/-- Draft §2, lines 259–303. There is no splitting on the function field with
coefficients in a finite extension that has integral representatives on local parameters. -/
theorem no_integral_section (hK : IsFunctionField k K) (hg : 2 ≤ genus k K)
    (s : K →+* modP p ι) (hs : ∀ a, red p ι (s a) = a)
    (hint : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧
      ∃ w : ring p ι, mk p ι w = s t ∧ PlaceIntegral P ((snd p ι w).coeff 1)) :
    False := by
  choose w hw using fun a : K ↦ mk_surjective p ι (s a)
  let δ : K → L := fun a ↦ (snd p ι (w a)).coeff 1
  have h₀ (a : K) : (snd p ι (w a)).coeff 0 = ι a := by
    rw [coeff_zero, ← red_mk, hw, hs]
  have hbase : ∀ a, ∃ b : K, ι b = δ a := by
    apply exists_base_of_integral_twisted p hK hg
    · intro a b
      have h : mk p ι (w (a + b)) = mk p ι (w a + w b) := by
        rw [hw, map_add, map_add, hw, hw]
      obtain ⟨c, hc⟩ := coeff_one_congr p h
      rw [map_add, coeff_one_add, h₀, h₀, ← map_wittCarry, add_assoc _ (ι _), ← map_add] at hc
      exact ⟨_, hc⟩
    · intro a b
      have h : mk p ι (w (a * b)) = mk p ι (w a * w b) := by
        rw [hw, map_mul, map_mul, hw, hw]
      obtain ⟨c, hc⟩ := coeff_one_congr p h
      rw [map_mul, truncatedWittVector_mul_coeff_one, h₀, h₀, CharP.cast_eq_zero,
        zero_mul, zero_mul, add_zero, ← map_pow, ← map_pow, mul_comm ((snd p ι (w a)).coeff 1)] at hc
      exact ⟨_, hc⟩
    · intro P
      obtain ⟨t, ht, v, hv, hi⟩ := hint P
      obtain ⟨c, hc⟩ := coeff_one_congr p (hv.trans (hw t).symm)
      rw [hc] at hi
      exact ⟨t, ht, c ^ p, hi⟩
  choose β hβ using hbase
  choose u hu he using fun a ↦ exists_diag p (w a) (β a) (hβ a)
  let d := diagMod p ι
  have hinj : Function.Injective d := diagMod_injective p
  let t : K → wittMod p K := fun a ↦ wittModMk p K (u a)
  have heq (a : K) : d (t a) = s a := by
    change mk p ι (diag p ι (u a)) = s a
    rw [he, hw]
  let r : K →+* wittMod p K :=
    { toFun := t
      map_zero' := hinj (by rw [heq, map_zero, map_zero])
      map_one' := hinj (by rw [heq, _root_.map_one, _root_.map_one])
      map_add' := fun a b ↦ hinj (by rw [heq, map_add, map_add, heq, heq])
      map_mul' := fun a b ↦ hinj (by rw [heq, map_mul, map_mul, heq, heq]) }
  refine no_integral_wittMod_section p hK hg r (fun a ↦ ?_) ?_
  · rw [← red_diagMod p ι, RingHom.comp_apply]
    change red p ι (d (t a)) = a
    rw [heq, hs]
  · intro P
    obtain ⟨a, ha, v, hv, hi⟩ := hint P
    obtain ⟨c, hc⟩ := coeff_one_congr p (hv.trans (hw a).symm)
    change (snd p ι v).coeff 1 = δ a + _ at hc
    rw [← hβ, ← map_add] at hc
    obtain ⟨z, hz, hez⟩ := exists_diag p v _ hc.symm
    refine ⟨a, ha, z, hinj ?_, ?_⟩
    · change mk p ι (diag p ι z) = d (t a)
      rw [hez, heq, hv]
    · rw [hz]
      exact PlaceIntegral.mem_integers (L := L) (hc ▸ hi)

end SectionConjecture.LocalCover.RelWitt
