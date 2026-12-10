import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Defs

universe u

/-- One element of S witnesses finite generation up to multiplication for every ideal. -/
def BennisUniformDirectSum.IsUniformlySNoetherian {R : Type u} [CommRing R]
    (S : Submonoid R) : Prop :=
  ∃ s : S, ∀ J : Ideal R, ∃ K : Ideal R,
    K ≤ J ∧ K.FG ∧ ∀ x ∈ J, (s : R) * x ∈ K

/-- For each embedding, one element of S works for every map out of its domain. -/
def BennisUniformDirectSum.IsUniformlySInjective {R : Type u} [CommRing R]
    (S : Submonoid R) (E : Type u) [AddCommGroup E] [Module R E] : Prop :=
  ∀ (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (j : A →ₗ[R] B), Function.Injective j →
      ∃ s : S, ∀ f : A →ₗ[R] E,
        ∃ g : B →ₗ[R] E, ∀ a : A, g (j a) = (s : R) • f a

/-- The direct-sum implication raised in Section 1 of arXiv:2603.18890v1. -/
def wishpool_target_prop : Prop :=
  ∀ (R : Type u) [CommRing R] (S : Submonoid R),
    BennisUniformDirectSum.IsUniformlySNoetherian S →
      ∀ (I : Type u) (E : I → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
        (∀ i, BennisUniformDirectSum.IsUniformlySInjective S (E i)) →
          BennisUniformDirectSum.IsUniformlySInjective S (DirectSum I E)
