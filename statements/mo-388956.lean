import Mathlib.NumberTheory.Bernoulli

/-!
# Coprimality of the scaled Bernoulli numerators

Source: https://mathoverflow.net/questions/388956
Credit: @maxkrut

This records the precise arithmetic question in the final paragraph.
For a positive integer l, compare the reduced numerators of
|B_(2l)| / (4l) and |B_(4l)| / (8l).
-/

namespace OMA.S_mo_388956

def scaledNumerator (k : ℕ) : ℕ :=
  (|bernoulli k| / (2 * (k : ℚ))).num.natAbs

theorem main : ∀ l : ℕ, 0 < l →
    Nat.Coprime (scaledNumerator (2 * l)) (scaledNumerator (4 * l)) := by
  sorry

end OMA.S_mo_388956
