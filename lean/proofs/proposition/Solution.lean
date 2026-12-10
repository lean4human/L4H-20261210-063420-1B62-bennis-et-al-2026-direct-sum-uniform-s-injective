import Target
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u

open BennisUniformDirectSum

private abbrev R := ULift.{u} ℤ
private abbrev I := ULift.{u} ℕ

private def powersOfTwo : Submonoid R.{u} := Submonoid.powers 2

private def annihilator (i : I.{u}) : Ideal R.{u} :=
  Ideal.span ({(2 : R.{u}) ^ i.down} : Set R.{u})

private abbrev E (i : I.{u}) := R.{u} ⧸ annihilator i

private theorem noetherian : IsUniformlySNoetherian powersOfTwo.{u} := by
  letI : IsNoetherianRing R.{u} := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  refine ⟨⟨1, one_mem _⟩, fun J => ⟨J, le_rfl, J.fg_of_isNoetherianRing, ?_⟩⟩
  intro x hx
  simpa using hx

private theorem annihilates (i : I.{u}) (x : E i) :
    (2 : R.{u}) ^ i.down • x = 0 := by
  have hz : Ideal.Quotient.mk (annihilator i) ((2 : R.{u}) ^ i.down) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (annihilator i) ((2 : R.{u}) ^ i.down * y) = 0
  rw [map_mul, hz, zero_mul]

private theorem each_injective (i : I.{u}) :
    IsUniformlySInjective powersOfTwo (E i) := by
  intro A B _ _ _ _ j hj
  refine ⟨⟨(2 : R.{u}) ^ i.down, ⟨i.down, rfl⟩⟩, fun f => ⟨0, ?_⟩⟩
  intro a
  simpa using (annihilates i (f a)).symm

private def diagonal : (I.{u} → R.{u}) →ₗ[R.{u}] (I.{u} → R.{u}) where
  toFun a i := (2 : R.{u}) ^ i.down * a i
  map_add' a b := by
    funext i
    simp [mul_add]
  map_smul' r a := by
    funext i
    simp [smul_eq_mul, mul_left_comm]

private theorem diagonal_injective : Function.Injective diagonal.{u} := by
  intro a b h
  funext i
  have hmul : (2 : R.{u}) ^ i.down * a i = (2 : R.{u}) ^ i.down * b i :=
    congrFun h i
  have hi : (2 : ℤ) ^ i.down * (a i).down = (2 : ℤ) ^ i.down * (b i).down :=
    congrArg ULift.down hmul
  exact ULift.ext (mul_left_cancel₀ (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)) hi)

private theorem smaller_power_nonzero (n : ℕ) :
    Ideal.Quotient.mk (annihilator (⟨n + 1⟩ : I.{u})) ((2 : R.{u}) ^ n) ≠ 0 := by
  intro h
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
  change (2 : R.{u}) ^ n = (2 : R.{u}) ^ (n + 1) * a at ha
  have heq : (2 : R.{u}) ^ n * 1 = (2 : R.{u}) ^ n * (2 * a) := by
    simpa [pow_succ, mul_assoc] using ha
  have hp : (2 : ℤ) ^ n * 1 = (2 : ℤ) ^ n * (2 * a.down) := congrArg ULift.down heq
  have hInt : (1 : ℤ) = 2 * a.down :=
    mul_left_cancel₀ (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)) hp
  omega

private theorem disproof_all_universes : ¬ wishpool_target_prop.{u} := by
  intro h
  have hsum := h R.{u} powersOfTwo noetherian I.{u} E each_injective
  obtain ⟨s, hs⟩ := hsum (I.{u} → R.{u}) (I.{u} → R.{u}) diagonal diagonal_injective
  obtain ⟨N, hN⟩ := (Submonoid.mem_powers_iff _ _).mp s.property
  let i : I.{u} := ⟨N + 1⟩
  let a : I.{u} → R.{u} := Pi.single i 1
  let f : (I.{u} → R.{u}) →ₗ[R.{u}] (DirectSum I.{u} E) :=
    (DirectSum.lof R.{u} I.{u} E i).comp
      ((Algebra.linearMap R.{u} (E i)).comp (LinearMap.proj i))
  obtain ⟨g, hg⟩ := hs f
  have hj : diagonal a = (2 : R.{u}) ^ i.down • a := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [diagonal, a]
    · simp [diagonal, a, Pi.single_eq_of_ne hk]
  have hleft : DirectSum.component R.{u} I.{u} E i (g (diagonal a)) = 0 := by
    rw [hj, map_smul, map_smul, annihilates]
  have hright : DirectSum.component R.{u} I.{u} E i ((s : R.{u}) • f a) =
      (s : R.{u}) • (1 : E i) := by
    rw [map_smul]
    simp [f, a]
  have hz : (s : R.{u}) • (1 : E i) = 0 := by
    rw [← hright, ← hg a, hleft]
  have hzero : Ideal.Quotient.mk (annihilator i) ((2 : R.{u}) ^ N) = 0 := by
    rw [hN]
    have hcast : (s : R.{u}) • (1 : E i) = Ideal.Quotient.mk (annihilator i) (s : R.{u}) := by
      change Ideal.Quotient.mk (annihilator i) ((s : R.{u}) * 1) = _
      rw [mul_one]
    rw [← hcast]
    exact hz
  exact smaller_power_nonzero N hzero

-- Use the admitted statement verbatim so its implicit universe is elaborated identically.
theorem wishpool_disproof : ¬ wishpool_target_prop := disproof_all_universes
