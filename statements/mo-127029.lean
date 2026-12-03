import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Memory of Uniformly Random Dyck Paths

Source: https://mathoverflow.net/questions/127029
Credit: @maxkrut

The question asks whether a distant step of a uniformly random Dyck path has
asymptotically the same distribution after conditioning on its first $k$ steps.
The fixed prefixes may depend on the size of the path and must admit Dyck
completions. The source's `t ≫ k` is read as `k/t → 0`. A zero-based
step index `i` in Lean corresponds to `t = i + 1` in the source.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_127029

/-- Dyck paths with exactly `n` up steps and `n` down steps. -/
abbrev Path (n : ℕ) := {p : DyckWord // p.semilength = n}

/-- The step with zero-based index `i`. -/
def stepAt {n : ℕ} (p : Path n) (i : Fin (2 * n)) : DyckStep :=
  p.val.toList[i.val]'(by
    rw [← p.val.two_mul_semilength_eq_length, p.property]
    exact i.isLt)

/-- The Dyck paths starting with the prescribed word. -/
noncomputable def completions {n k : ℕ} (hk : k ≤ 2 * n)
    (initial : Fin k → DyckStep) : Finset (Path n) := by
  classical
  exact Finset.univ.filter (fun p => ∀ j : Fin k, stepAt p (Fin.castLE hk j) = initial j)

/-- Probability that a path chosen uniformly from `paths` has the given step. -/
noncomputable def stepProbability {n : ℕ} (paths : Finset (Path n))
    (i : Fin (2 * n)) (x : DyckStep) : ℝ := by
  classical
  exact ((paths.filter (fun p => stepAt p i = x)).card : ℝ) / (paths.card : ℝ)

theorem main :
    ∀ (k : ℕ → ℕ) (i : ∀ n : ℕ, Fin (2 * (n + 1)))
      (hk : ∀ n, k n ≤ 2 * (n + 1)) (initial : ∀ n, Fin (k n) → DyckStep),
      Tendsto (fun n => (k n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => (k n : ℝ) / ((i n).val + 1 : ℝ)) atTop (𝓝 0) →
      (∀ n, (completions (hk n) (initial n)).Nonempty) →
      ∀ x : DyckStep, Tendsto (fun n =>
        |stepProbability (completions (hk n) (initial n)) (i n) x -
          stepProbability (Finset.univ : Finset (Path (n + 1))) (i n) x|) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_127029
