import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.Standard.PadicQuotientCard

/-!
# Rank and structure of the `p`-power torsion levels

These group-theoretic results apply to the point groups of an abelian variety and its dual.
Finite-kernel maps in both directions give equality of the ranks, and the common rank
determines each torsion level up to additive equivalence.
-/

open TauCeti

namespace SectionConjecture.Standard.MultiplicativeTorsion

/-- A homomorphism with finite kernel cannot decrease the `p`-rank. This gives one direction
of isogeny invariance in the draft (`intnorms.tex`, lines 113–126, and `splitlocal.tex`,
lines 197–199). -/
theorem rank_le_of_finite_ker {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {p : ℕ} [Fact p.Prime] {f g : ℕ}
    (hM : ∀ n, Nat.card (TateModuleLevel p M n) = (p ^ n) ^ f)
    (hN : ∀ n, Nat.card (TateModuleLevel p N n) = (p ^ n) ^ g)
    (u : M →+ N) (hu : Finite u.ker) : f ≤ g := by
  have hp := (Fact.out : p.Prime)
  apply le_of_forall_pow_mul_le (K := Nat.card u.ker) hp.one_lt
  intro n
  have hpn := pow_ne_zero n hp.ne_zero
  have : Finite (TateModuleLevel p M n) :=
    Nat.finite_of_card_ne_zero (by rw [hM n]; exact pow_ne_zero _ hpn)
  have : Finite (TateModuleLevel p N n) :=
    Nat.finite_of_card_ne_zero (by rw [hN n]; exact pow_ne_zero _ hpn)
  let v := TateModule.levelMap (p := p) u n
  let i : v.ker → u.ker := fun x =>
    ⟨x.val.val, congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩
  have hi : Function.Injective i :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : u.ker => z.val) h))
  rw [pow_mul, pow_mul, ← hM n, ← hN n]
  exact (natCard_le_natCard_mul_of_ker_le v.ker v fun _ hx => hx).trans
    (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective i hi))

/-- The level orders determine the additive group of `p^n`-torsion points. Applied to the
dual variety, this identifies the character group for the multiplicative torsion used in
the draft (`splitlocal.tex`, lines 197–199, and `intnorms.tex`, lines 113–126). -/
theorem nonempty_level_equiv {M : Type} [AddCommGroup M] {p : ℕ} [Fact p.Prime] {f : ℕ}
    (hM : ∀ n, Nat.card (TateModuleLevel p M n) = (p ^ n) ^ f) (n : ℕ) :
    Nonempty (TateModuleLevel p M n ≃+ (Fin f → ZMod (p ^ n))) := by
  obtain ⟨e⟩ := TateModule.nonempty_linearEquiv_of_natCard hM
  let q := (TateModule.proj n).comp e.symm.toLinearMap.toAddMonoidHom
  have hq : Function.Surjective q :=
    (TateModule.proj_surjective
      (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : p.Prime).ne_zero hM)
      n).comp e.symm.surjective
  let r := (PadicInt.toZModPow (p := p) n).toAddMonoidHom.compLeft (Fin f)
  have hr : Function.Surjective r :=
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n)).comp_left
  have hker : r.ker ≤ q.ker := by
    intro x hx
    have hd (i : Fin f) : (p : ℤ_[p]) ^ n ∣ x i := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact congrFun (AddMonoidHom.mem_ker.mp hx) i
    choose y hy using hd
    have hxy : x = (p : ℤ_[p]) ^ n • y := funext hy
    change TateModule.proj n (e.symm x) = 0
    rw [hxy, map_smul, TateModule.proj_smul, map_pow, map_natCast, ← Nat.cast_pow,
      ZMod.natCast_self, zero_smul]
  let φ := r.liftOfSurjective hr ⟨q, hker⟩
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨r x, AddMonoidHom.liftOfRightInverse_comp_apply r _ (Function.rightInverse_surjInv hr)
      ⟨q, hker⟩ x⟩
  refine ⟨(AddEquiv.ofBijective φ ((Nat.bijective_iff_surjective_and_card φ).mpr ⟨hφ, ?_⟩)).symm⟩
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hM n]

end SectionConjecture.Standard.MultiplicativeTorsion
