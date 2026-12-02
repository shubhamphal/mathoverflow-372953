module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

namespace Mathoverflow372953

open TensorProduct

universe u

/-- Universe-polymorphic coherence of a commutative ring: every finitely generated ideal is
finitely presented as a module. -/
def IsCoherent (R : Type u) [CommRing R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

/-- Universe-polymorphic vanishing of `R¹ lim` for an inverse tower `(M n, f n)` of `R`-modules. -/
def Lim1Zero {R : Type u} [CommRing R] (M : ℕ → Type u) [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] (f : ∀ n, M (n + 1) →ₗ[R] M n) : Prop :=
  Function.Surjective (fun x : (∀ n, M n) => fun n => x n - f n (x (n + 1)))

/-- Universe-polymorphic disproof of MathOverflow 372953: `R¹ lim` vanishing for two inverse
towers of finitely generated flat modules over a coherent commutative ring does not imply
`R¹ lim` vanishing for their termwise tensor product. -/
theorem mathoverflow_372953 :
    ¬ (∀ (R : Type u) [CommRing R], IsCoherent R →
      ∀ (M N : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
        [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)],
        (∀ n, Module.Finite R (M n)) → (∀ n, Module.Flat R (M n)) →
        (∀ n, Module.Finite R (N n)) → (∀ n, Module.Flat R (N n)) →
        ∀ (f : ∀ n, M (n + 1) →ₗ[R] M n) (g : ∀ n, N (n + 1) →ₗ[R] N n),
          Lim1Zero M f → Lim1Zero N g →
          Lim1Zero (fun n => M n ⊗[R] N n) (fun n => TensorProduct.map (f n) (g n))) := by
  sorry

/-- Sharp contrast: if both transition families `f n` and `g n` are surjective, then the termwise
tensor product tower `(M n ⊗[R] N n, TensorProduct.map (f n) (g n))` has vanishing `R¹ lim` over
any commutative ring `R`. -/
theorem lim1Zero_tensor_of_surjective {R : Type u} [CommRing R]
    (M N : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    (f : ∀ n, M (n + 1) →ₗ[R] M n) (g : ∀ n, N (n + 1) →ₗ[R] N n)
    (hf : ∀ n, Function.Surjective (f n)) (hg : ∀ n, Function.Surjective (g n)) :
    Lim1Zero (fun n => M n ⊗[R] N n) (fun n => TensorProduct.map (f n) (g n)) := by
  sorry

end Mathoverflow372953
