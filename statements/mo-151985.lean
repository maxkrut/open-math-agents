import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Lagrange resolvents with half the values zero

Source: https://mathoverflow.net/questions/151985
Credit: @maxkrut

The question asks for an example in every odd prime degree. The roots are ordered
along a cycle of a splitting-field automorphism, and the root of unity is
primitive. The product over the nonzero indices records the resolvents with
multiplicity. Its factor of `X` records the zero values, and the remaining
factor is irreducible over the rationals with nonzero constant coefficient.
-/

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_151985

noncomputable def resolvent {p : ℕ} (roots : Fin p → ℂ) (ζ : ℂ) (n : ℕ) : ℂ :=
  (∑ i : Fin p, roots i * ζ ^ (i.val * n)) ^ p

theorem main :
    ∀ p : ℕ, p.Prime → 2 < p →
      ∃ (P : ℚ[X]) (α : P.SplittingField)
          (σ : P.SplittingField ≃ₐ[ℚ] P.SplittingField)
          (ι : P.SplittingField →ₐ[ℚ] ℂ) (ζ : ℂ) (Q : ℚ[X]),
        let roots : Fin p → ℂ := fun i => ι ((σ ^ i.val) α)
        let h := (p - 1) / 2
        Irreducible P ∧ P.natDegree = p ∧ Group.IsSolvable P.Gal ∧
          P.eval₂ (algebraMap ℚ P.SplittingField) α = 0 ∧ Function.Injective roots ∧
          IsPrimitiveRoot ζ p ∧ Irreducible Q ∧ Q.natDegree = h ∧ Q.coeff 0 ≠ 0 ∧
          (∏ n ∈ Finset.Icc 1 (p - 1), (X - C (resolvent roots ζ n))) =
            X ^ h * Q.map (algebraMap ℚ ℂ) := by
  sorry

end OMA.S_mo_151985
