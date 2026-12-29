import OMAReductions.R_mo_409244_R2_H2_R1

/-!
The logarithm sandwich extends the range split by @bigdegenenergy.
At k = 2 use powers with common exponent 64. Bounds for log 2
put n^64 strictly between 2^354 and 2^355, separating 46 from 47.
-/

private theorem between {n : ℕ} (hn : 0 < (n : ℝ))
    (eq : Real.log n = 8 * (Real.log 2)^2) : False := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lo : 354 < 512 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hi : 512 * Real.log 2 < 355 := by linarith only [Real.log_two_lt_d9]
  have x : 354 * Real.log 2 < 64 * Real.log n := by
    rw [eq]
    linarith only [mul_lt_mul_of_pos_right lo hp]
  have y : 64 * Real.log n < 355 * Real.log 2 := by
    rw [eq]
    linarith only [mul_lt_mul_of_pos_right hi hp]
  by_cases h : n ≤ 46
  · have h' : (n : ℝ) ≤ 46 := by exact_mod_cast h
    have u : (n : ℝ)^64 ≤ 2^354 :=
      (pow_le_pow_left₀ hn.le h' 64).trans (by exact_mod_cast (show (46 : ℕ)^64 ≤ 2^354 by decide +kernel))
    have v := Real.log_le_log (by positivity) u
    rw [Real.log_pow, Real.log_pow] at v
    norm_num at v
    exact (not_lt_of_ge v) x
  · have h' : (47 : ℝ) ≤ n := by exact_mod_cast (show 47 ≤ n by omega)
    have u : (2 : ℝ)^355 ≤ (n : ℝ)^64 :=
      le_trans (show (2 : ℝ)^355 ≤ 47^64 by exact_mod_cast (show (2 : ℕ)^355 ≤ 47^64 by decide +kernel)) (pow_le_pow_left₀ (by norm_num) h' _)
    have v := Real.log_le_log (by positivity) u
    rw [Real.log_pow, Real.log_pow] at v
    norm_num at v
    exact (not_lt_of_ge v) y

theorem OMA.solution : OMA.R_mo_409244_R2_H2_R1.H1 := by
  rintro ⟨n,k,up,lo,pos,eq⟩
  have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h | h | h
  · subst k
    simp only [Nat.cast_one,Real.log_one,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
    exact (Real.log_pos hn).ne' eq
  · subst k
    norm_num at eq
    exact between (by linarith only [hn]) eq
  · have hk : (3 : ℝ) ≤ k := by exact_mod_cast h
    have kl : 1 ≤ Real.log k :=
      (show 1 ≤ Real.log 3 by linarith only [Real.log_three_gt_d9]).trans
        (Real.log_le_log (by norm_num) hk)
    have le : 2 * (3 : ℝ)^2 * 1^2 ≤ 2 * (k : ℝ)^2 * Real.log k ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk 2) (by norm_num))
        (pow_le_pow_left₀ (by norm_num) kl 2) (by norm_num) (by positivity)
    have cap : (n : ℝ) ≤ 2^14 := by
      exact_mod_cast (show n ≤ 2^14 by omega)
    have v := Real.log_le_log (by linarith only [hn]) cap
    rw [Real.log_pow] at v
    norm_num at v
    linarith only [v,le,eq,Real.log_two_lt_d9]
