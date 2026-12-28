import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# Transports that move loops by a map of the fibre

Prefix piece III (part of #2920), the rotations. Let `X` be a fibre, `V` its rational
cohomology, read through `sB : V ≃ₗ[ℚ] H¹(X, ℚ)`, and `T` a transport on `V`. Let `ρ` be
a map of the fibre. `RotLaw sB T ρ` says that `T` moves the value of a class on any loop
`p` to the value on `ρ ∘ p`. A sweep of the whole fibre over a loop of the base gives this
law for the transport along that loop (`swept_stiff`).

The law is enough for the algebra of the two Fermat rotations:
* `RotLaw.pow_eq_one`: if `ρ ^ d = id`, then `T ^ d = 1`;
* `RotLaw.comm`: commuting maps, one of them invertible, give commuting transports.
Both follow from `loopValue_ext`, since a class is determined by its values on loops. No
homotopy of base loops is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.RotationLaws

open OAI.NumberTheory.Transcendence Betti

variable {X : Type} [TopologicalSpace X] {V : Type} [AddCommGroup V] [Module ℚ V]
  (sB : V ≃ₗ[ℚ] cohom ℚ X 1)

/-- The value of a class on a loop, as a linear functional on `V`. -/
def loopFunctional {x : X} (p : Path x x) : V →ₗ[ℚ] ℚ where
  toFun w := loopValue p (sB w)
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smul, loopValue_smul, RingHom.id_apply]

@[simp] theorem loopFunctional_apply {x : X} (p : Path x x) (w : V) :
    loopFunctional sB p w = loopValue p (sB w) := rfl

/-- **The transport `T` moves loops by `ρ`**: the value of `w` on a loop `p` is the value
of `T w` on `ρ ∘ p`. -/
def RotLaw (T : V ≃ₗ[ℚ] V) (ρ : C(X, X)) : Prop :=
  ∀ (w : V) (x : X) (p : Path x x),
    loopValue p (sB w) = loopValue (p.map ρ.continuous) (sB (T w))

variable {sB}

/-- The identity transport moves loops by the identity. -/
theorem RotLaw.id : RotLaw sB 1 (ContinuousMap.id X) := by
  intro w x p
  rw [loopValue_congr (q := p)
    (fun t => rfl : ∀ t, (p.map (ContinuousMap.id X).continuous) t = p t)]
  rfl

/-- The law depends only on the values of the map. -/
theorem RotLaw.congr {T : V ≃ₗ[ℚ] V} {ρ ρ' : C(X, X)} (h : RotLaw sB T ρ)
    (e : ∀ a, ρ a = ρ' a) : RotLaw sB T ρ' := by
  intro w x p
  rw [h w x p, loopValue_congr (q := p.map ρ'.continuous) fun t => e (p t)]

/-- Composition: first `T` along `ρ`, then `T'` along `ρ'`. -/
theorem RotLaw.comp {T T' : V ≃ₗ[ℚ] V} {ρ ρ' : C(X, X)} (h : RotLaw sB T ρ)
    (h' : RotLaw sB T' ρ') : RotLaw sB (T' * T) (ρ'.comp ρ) := by
  intro w x p
  rw [h w x p, h' (T w) _ (p.map ρ.continuous), Path.map_map]
  rfl

/-- The `k`-fold composite of a map. -/
def itr (ρ : C(X, X)) : ℕ → C(X, X)
  | 0 => ContinuousMap.id X
  | k + 1 => ρ.comp (itr ρ k)

theorem itr_apply (ρ : C(X, X)) (k : ℕ) (a : X) : itr ρ k a = (⇑ρ)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Powers of the transport move loops by iterates of the map. -/
theorem RotLaw.pow {T : V ≃ₗ[ℚ] V} {ρ : C(X, X)} (h : RotLaw sB T ρ) :
    ∀ k, RotLaw sB (T ^ k) (itr ρ k)
  | 0 => by
    rw [pow_zero]
    exact RotLaw.id
  | k + 1 => by
    rw [pow_succ']
    exact (h.pow k).comp h

/-- Two transports with the same law along a map with a continuous right inverse are
equal: their classes agree on every loop. -/
theorem RotLaw.ext {T T' : V ≃ₗ[ℚ] V} {σ : C(X, X)} (h : RotLaw sB T σ)
    (h' : RotLaw sB T' σ) (τ : C(X, X)) (hτ : ∀ a, σ (τ a) = a) : T = T' := by
  ext w
  apply sB.injective
  refine loopValue_ext fun x q => ?_
  have e : ∀ t, ((q.map τ.continuous).map σ.continuous) t = q t := fun t => hτ (q t)
  rw [← loopValue_congr e, ← h w _ (q.map τ.continuous), h' w _ (q.map τ.continuous)]

/-- **A rotation of order `d` gives a transport of order `d`.** -/
theorem RotLaw.pow_eq_one {T : V ≃ₗ[ℚ] V} {ρ : C(X, X)} (h : RotLaw sB T ρ) {d : ℕ}
    (hρ : ∀ a, (⇑ρ)^[d] a = a) : T ^ d = 1 := by
  have e : ∀ a, ContinuousMap.id X a = itr ρ d a := fun a => by rw [itr_apply, hρ]; rfl
  exact (h.pow d).ext (RotLaw.id.congr e) (ContinuousMap.id X) fun a => by
    rw [itr_apply, hρ]
    rfl

/-- **Commuting rotations give commuting transports**, if their composite has a
continuous right inverse. -/
theorem RotLaw.comm {Tx Ty : V ≃ₗ[ℚ] V} {ρx ρy : C(X, X)} (hx : RotLaw sB Tx ρx)
    (hy : RotLaw sB Ty ρy) (hc : ∀ a, ρx (ρy a) = ρy (ρx a)) (τ : C(X, X))
    (hτ : ∀ a, ρy (ρx (τ a)) = a) : Tx * Ty = Ty * Tx :=
  ((hy.comp hx).congr (ρ' := ρy.comp ρx) hc).ext (hx.comp hy) τ hτ

/-- In the language of functionals: the value of `T w` on `ρ ∘ p` is that of `w` on `p`. -/
theorem RotLaw.functional {T : V ≃ₗ[ℚ] V} {ρ : C(X, X)} (h : RotLaw sB T ρ) {x : X}
    (p : Path x x) (w : V) :
    loopFunctional sB (p.map ρ.continuous) (T w) = loopFunctional sB p w :=
  (h w x p).symm

end SectionConjecture.LogBound.PlaneAnchor.RotationLaws
