import SectionConjecture.LogBound.KummerPanel.TraceQuotient
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor

/-!
# Transport on a cover with a chosen root

Trmark 190–211 and 306–332. An algebra map out of a finite étale cover
and into the tensor product with a root cover is a map of fibres
depending on a root. Along an arbitrary étale path it acts at the
transported root. The two cases we use are a root of 1 and a root
of the Kummer unit.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open AlgebraicGeometry OAI.NumberTheory.Transcendence Curves.Paths PeriodBounds MarkedSystems
open PeriodLemmas.Kummer PeriodSystems.TateCharacter
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

section Fibre

variable {R U V : Type} [CommRing R] [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
  (Q : EtRoot R) (f : V →ₐ[R] Q.Alg ⊗[R] U)

/-- The value of the family of maps at the specified root and point.
The formula holds for every simultaneous lift to the tensor product. -/
def Reads {x : (EtSite (Sp R)).pt} (β : x.Ω) (u : Sol x.rv U) (v : Sol x.rv V) : Prop :=
  ∀ w : Sol x.rv (Q.Alg ⊗[R] U), w (includeLeft (S := R) (R := R) Q.root) = β →
    w.comp includeRight = u → w.comp f = v

/-- A path carries the value of a root-dependent map to its value
at the transported root. -/
theorem reads_transport [ConnectedSpace (PrimeSpectrum R)]
    [Algebra.Etale R U] [Module.Finite R U] [Algebra.Etale R V] [Module.Finite R V]
    {x y : (EtSite (Sp R)).pt} (r : EtPath x y) {β : x.Ω} {γ : y.Ω}
    (hr : Q.Moves r β γ) {u : Sol x.rv U} {v : Sol x.rv V} {v' : Sol y.rv V}
    (h : Reads Q f (x := x) β u v)
    (h' : Reads Q f (x := y) γ (r.trSol u) v') : r.trSol v = v' := by
  have : Algebra.Etale R (Q.Alg ⊗[R] U) := .comp _ Q.Alg _
  have : Module.Finite R (Q.Alg ⊗[R] U) := .trans Q.Alg _
  obtain ⟨a, rfl, rfl⟩ := hr
  obtain ⟨w, rfl, rfl⟩ := Sol.exists_tensor_pair a u
  rw [← h w rfl rfl, r.trSol_comp]
  rw [r.trSol_comp, r.trSol_comp] at h'
  exact h' _ rfl rfl

end Fibre

variable {H : Hall} {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))

/-- Transport of a primitive root reads the cyclotomic character.
This uses the same standard root as the Kummer shift. -/
theorem moves_generator (b : ℕ) :
    (cover 2 (1 : H.Aˣ) b).Moves r (twist 2 b 1) (twist 2 b (scale 2 r).val) := by
  have h (x : H.Mark) : Log (H.seat (H.loc x)) 1 tau := by simp [Log, tau_period]
  have h' := traces_shift 2 (h s) (h t) r b
  rw [shift_tau, ← twist_one, ← twist_add, add_sub_cancel] at h'
  exact h'

/-- The chosen frames of a finite torsor, in the right action
convention. -/
def frames {G : Type} [Group G] {F : MarkedSystems.Torsor H.A G} {x : H.Pt}
    (p : Sol (H.port x).rv F.A) : G ≃ Sol (H.port x).rv F.A :=
  (Equiv.inv G).trans (Equiv.ofBijective _ (F.bijective_pushSol p))

theorem frames_apply {G : Type} [Group G] {F : MarkedSystems.Torsor H.A G} {x : H.Pt}
    (p : Sol (H.port x).rv F.A) (g : G) : frames (F := F) p g = p.comp (F.act g) := by
  change p.comp (F.act g⁻¹⁻¹ : F.A →ₐ[H.A] F.A) = _
  rw [inv_inv]

variable {G : Type} [Group G] (F : MarkedSystems.Torsor H.A G)
  (p : ∀ v : H.Mark, Sol (H.port (H.loc v)).rv F.A)

/-- The actual action of the path on the chosen frame. -/
def motion : G := (frames (F := F) (p t)).symm (r.trSol (p s))

theorem tr_frame : r.trSol (p s) = frames (F := F) (p t) (motion r F p) :=
  ((frames (F := F) (p t)).apply_symm_apply _).symm

theorem tr_frames (g : G) : r.trSol (frames (F := F) (p s) g) =
    frames (F := F) (p t) (motion r F p * g) := by
  rw [frames_apply, r.trSol_comp, tr_frame r F p, frames_apply, frames_apply, map_mul]
  rfl


open Matrix

variable {b : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {N : Matrix n n (ZMod (2 ^ b))} (hn : N * N = 0)

/-- The inverse unipotent turn raised to the given exponent modulo
the order of the standard root. -/
def rotation (k : ℤ_[2]) : GL n (ZMod (2 ^ b)) :=
  let a := PadicInt.toZModPow b k
  ⟨1 - a • N, 1 + a • N, by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, hn, smul_zero,
      smul_zero, add_zero, add_sub_cancel_right], by
    rw [mul_sub, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, hn, smul_zero,
      smul_zero, add_zero, add_sub_cancel_right]⟩

variable (U V : MarkedSystems.Torsor H.A (GL n (ZMod (2 ^ b))))
  (u : ∀ v : H.Mark, Sol (H.port (H.loc v)).rv U.A)
  (v : ∀ w : H.Mark, Sol (H.port (H.loc w)).rv V.A)

/-- A family over the roots of unity acting by the inverse turn
in the marked coordinates forces cyclotomic conjugation. -/
theorem conjugation_of_rotation
    (φ : U.A →ₐ[H.A] (cover 2 (1 : H.Aˣ) b).Alg ⊗[H.A] U.A)
    (hφ : ∀ a k g, Reads _ φ (x := H.port (H.loc a)) (twist 2 b k)
      (frames (F := U) (u a) g) (frames (F := U) (u a) (rotation hn k * g))) :
    (motion r U u).val * N =
      PadicInt.toZModPow b (scale 2 r).val • (N * (motion r U u).val) := by
  have h := hφ t (scale 2 r).val (motion r U u * 1)
  rw [← tr_frames r U u] at h
  have eq := reads_transport _ φ r (moves_generator r b) (hφ s 1 1) h
  rw [tr_frames r U u] at eq
  have he := congrArg Units.val ((frames (F := U) (u t)).injective eq)
  simp only [mul_one, Units.val_mul, rotation, map_one, one_smul, mul_sub, sub_mul,
    one_mul, Matrix.smul_mul] at he
  exact sub_right_injective he

/-- In the comparison of the two pullbacks the distinguished β at
the source is carried to the target β times the Kummer twist. -/
theorem relative_of_root {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ w, Complex.exp (z w) = H.eval w y)
    (ψ : V.A →ₐ[H.A] (cover 2 y b).Alg ⊗[H.A] U.A)
    (hψ : ∀ a k g, Reads _ ψ (x := H.port (H.loc a)) (fraction 2 b (z a) * twist 2 b k)
      (frames (F := U) (u a) g) (frames (F := V) (v a) (rotation hn k * g))) :
    (motion r V v).val =
      (1 - PadicInt.toZModPow b (shift 2 y (z s) (z t) r) • N) * (motion r U u).val := by
  have h := hψ t (shift 2 y (z s) (z t) r) (motion r U u * 1)
  rw [← tr_frames r U u] at h
  have h0 := hψ s 0 1
  rw [twist_zero, mul_one] at h0
  have eq := reads_transport _ ψ r (traces_shift 2 (log_seat (hz s)) (log_seat (hz t)) r b) h0 h
  rw [tr_frames r V v] at eq
  have he := congrArg Units.val ((frames (F := V) (v t)).injective eq)
  simpa only [mul_one, Units.val_mul, rotation, map_zero, zero_smul, sub_zero] using he

/-- The finite quotient comparison from maps of the marked fibres.
Only the pointwise actions in the chosen markings need to be checked.
The paths, including the arithmetic ones, are unrestricted. -/
theorem quotient_of_fibres {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ w, Complex.exp (z w) = H.eval w y)
    (φ : U.A →ₐ[H.A] (cover 2 (1 : H.Aˣ) b).Alg ⊗[H.A] U.A)
    (ψ : V.A →ₐ[H.A] (cover 2 y b).Alg ⊗[H.A] U.A)
    (hφ : ∀ a k g, Reads _ φ (x := H.port (H.loc a)) (twist 2 b k)
      (frames (F := U) (u a) g) (frames (F := U) (u a) (rotation hn k * g)))
    (hψ : ∀ a k g, Reads _ ψ (x := H.port (H.loc a)) (fraction 2 b (z a) * twist 2 b k)
      (frames (F := U) (u a) g) (frames (F := V) (v a) (rotation hn k * g)))
    (X : Matrix n n (ZMod (2 ^ b))) :
    quotient N ((motion r V v).val * X * ((motion r U u)⁻¹).val) =
      ((intTr (y := y) (z := z) s t r).val.map (PadicInt.toZModPow b)) *ᵥ quotient N X :=
  quotient_transport r b hn (conjugation_of_rotation r hn U u φ hφ)
    (relative_of_root r hn U V u v hz ψ hψ) X

/-- The finite action only needs the one positive turn. -/
theorem rotation_pow (k : ℤ_[2]) :
    rotation hn k = rotation hn 1 ^ (PadicInt.toZModPow b k).val := by
  have turns (j : ℕ) :
      (rotation hn 1 ^ j).val = 1 - (j : ZMod (2 ^ b)) • N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Units.val_mul, ih]
      simp only [rotation, map_one, one_smul, mul_sub, sub_mul, mul_one, one_mul,
        Matrix.smul_mul, hn, smul_zero, sub_zero, Nat.cast_succ, add_smul, sub_sub]
  apply Units.ext
  rw [turns, ZMod.natCast_zmod_val]
  rfl

end SectionConjecture.LogBound.KummerPanel
