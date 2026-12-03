import OMAReductions.R_oeis_a259915_R1

-- Step oeis-a259915.R1.H1
-- Credit: @maxkrut

open scoped BigOperators

namespace OMA.A259915Finite

private def totientByFactors (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => p ^ (e - 1) * (p - 1)

private def sigmaByFactors (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i

private theorem sigma_eq_factors (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.sigma 1 n = sigmaByFactors n := by
  simpa [sigmaByFactors] using
    (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn)

/-- Entry `n - 1` stores a witness `k` and the square roots of `φ(k)` and `σ(k*n)`.
The witness values come from Zhi-Wei Sun's table at https://oeis.org/A259915/b259915.txt.
All equalities are checked in Lean using the prime factor products. -/
private def witnessTable : Array (ℕ × ℕ × ℕ) := #[
  (1, 1, 1), (85, 8, 18), (1, 1, 2), (273, 12, 56), (34, 4, 18),
  (85, 8, 36), (10, 2, 12), (364, 12, 84), (250, 10, 78), (17, 4, 18),
  (2, 1, 6), (2223, 36, 280), (204, 8, 84), (5, 2, 12), (34, 4, 36),
  (546, 12, 168), (10, 2, 18), (60, 4, 60), (680, 16, 180), (60, 4, 62),
  (10, 2, 24), (1, 1, 6), (5, 2, 12), (364, 12, 168), (48, 4, 62),
  (34, 4, 42), (40, 4, 60), (451, 20, 168), (136, 8, 90), (17, 4, 36),
  (10, 2, 24), (273, 12, 168), (2, 1, 12), (5, 2, 18), (2, 1, 12),
  (5089, 66, 728), (10570, 60, 912), (1020, 16, 360), (451, 20, 168), (10, 2, 31),
  (60, 4, 84), (5, 2, 24), (1970, 28, 396), (114, 6, 120), (114, 6, 120),
  (17, 4, 36), (2, 1, 12), (4446, 36, 840), (185, 12, 114), (8, 2, 31),
  (10, 2, 36), (17, 4, 42), (5, 2, 18), (546, 12, 308), (17, 4, 36),
  (285, 12, 240), (63, 6, 80), (204, 8, 180), (8, 2, 30), (540, 12, 341),
  (816, 16, 372), (5, 2, 24), (57, 6, 80), (147744, 216, 5460), (2761, 50, 504),
  (1, 1, 12), (505, 20, 204), (451, 20, 252), (5, 2, 24), (1, 1, 12),
  (10, 2, 36), (4848, 40, 1020), (306245, 484, 5328), (5285, 60, 912), (432, 12, 341),
  (170, 8, 180), (5, 2, 24), (34, 4, 84), (57, 6, 80), (5, 2, 31),
  (1, 1, 11), (10, 2, 42), (546, 12, 336), (451, 20, 336), (2, 1, 18),
  (985, 28, 396), (136, 8, 180), (57, 6, 120), (40, 4, 90), (12, 2, 60),
  (12, 2, 56), (1365, 24, 672), (10, 2, 48), (1, 1, 12), (136, 8, 180),
  (2223, 36, 840), (10, 2, 42), (629, 24, 342), (125, 10, 156), (12, 2, 62),
  (16802, 90, 1632), (5, 2, 36), (63, 6, 104), (204, 8, 252), (2, 1, 24),
  (17, 4, 54), (2, 1, 18), (10, 2, 60), (11229, 84, 1320), (9282, 48, 2016),
  (10570, 60, 1824), (902, 20, 504), (74, 6, 114), (1500, 20, 780), (1, 1, 12),
  (34, 4, 90), (1824, 24, 840), (12, 2, 60), (1, 1, 12), (10, 2, 62),
  (5889, 60, 1064), (136, 8, 186), (160, 8, 252), (451, 20, 336), (2142, 24, 936),
  (1020, 16, 720), (10, 2, 48), (97869, 240, 6120), (1970, 28, 792), (4525, 60, 1092),
  (985, 28, 396), (126, 6, 240), (40, 4, 120), (1717, 40, 612), (8, 2, 60),
  (285, 12, 360), (91202, 210, 4416), (17, 4, 72), (76, 6, 140), (114, 6, 240)
]

private def witnessAt (i : ℕ) : ℕ × ℕ × ℕ :=
  (witnessTable[i]?).getD (0, 0, 0)

private def checked (n : ℕ) (w : ℕ × ℕ × ℕ) : Prop :=
  0 < w.1 ∧
  totientByFactors w.1 = w.2.1 * w.2.1 ∧
  sigmaByFactors (w.1 * n) = w.2.2 * w.2.2

private theorem checked_sound {n : ℕ} (hn : 0 < n) {w : ℕ × ℕ × ℕ} (h : checked n w) :
    ∃ k : ℕ, 0 < k ∧ IsSquare (Nat.totient k) ∧ IsSquare (ArithmeticFunction.sigma 1 (k * n)) := by
  obtain ⟨hw, hphi, hsigma⟩ := h
  refine ⟨w.1, hw, ⟨w.2.1, ?_⟩, ⟨w.2.2, ?_⟩⟩
  · rw [Nat.totient_eq_prod_factorization hw.ne']
    exact hphi
  · rw [sigma_eq_factors _ (Nat.mul_ne_zero hw.ne' hn.ne')]
    exact hsigma

-- Separate the finite checks into groups of twenty.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock (block : Fin 7) :
    ∀ offset : Fin 20,
      checked (20 * block.val + offset.val + 1) (witnessAt (20 * block.val + offset.val)) := by
  fin_cases block <;> unfold checked <;> decide +kernel

theorem finiteRange :
    ∀ n : ℕ, 0 < n → n ≤ 140 →
      ∃ k : ℕ, 0 < k ∧ IsSquare (Nat.totient k) ∧ IsSquare (ArithmeticFunction.sigma 1 (k * n)) := by
  intro n hn hmax
  let i := n - 1
  let block : Fin 7 := ⟨i / 20, by dsimp [i]; omega⟩
  let offset : Fin 20 := ⟨i % 20, Nat.mod_lt _ (by decide)⟩
  have heq : 20 * block.val + offset.val + 1 = n := by
    dsimp [block, offset, i]
    omega
  have hpos : 0 < 20 * block.val + offset.val + 1 := Nat.succ_pos _
  simpa only [heq] using checked_sound hpos (checkedBlock block offset)

end OMA.A259915Finite

theorem OMA.solution : OMA.R_oeis_a259915_R1.H1 :=
  OMA.A259915Finite.finiteRange
