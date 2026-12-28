import OMAReductions.R_oeis_a282322_R1_H1_R1_H1_R1

/-!
For every prime r ≥ 11 congruent to 2 modulo 3, both r and 2r
supply r+2 as a factor. A first appearance of r before 2r would need
a quotient r-2 or 2r-2. The first forces cancellation by 3, the
second forces cancellation by 2.

Basic identities and the first appearance perspective are adapted
from reductions/oeis-a282322.R1.H1.R1.lean, which credits @Air-crypto
and C. Backman's note on the exceptional set.
Copyright 2026 Guillaume Baud and Left to Solve contributors, Apache 2.0.
-/

namespace DoubleInput
open OMA.S_oeis_a282322

private theorem stock_pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [x]; omega

private theorem stock_factor (n : ℕ) :
    x (n+1) = x n * (2 + (n+2) / Nat.gcd (x n) (n+2)) := by
  rw [x, Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

private theorem value_eq (n : ℕ) :
    a135508 n = (n+2) / Nat.gcd (x n) (n+2) := by
  rw [a135508, stock_factor]
  simp [stock_pos]

private theorem stock_next (n : ℕ) : x (n+1) = x n * (a135508 n + 2) := by
  rw [stock_factor, value_eq, Nat.add_comm 2]

private theorem value_dvd (n : ℕ) : a135508 n ∣ n+2 := by
  rw [value_eq]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

private theorem stock_three (n : ℕ) (hn : 3 ≤ n) : 3 ∣ x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 3 ≤ n
    · rw [stock_next]
      exact (ih hn').mul_right _
    · have he : n = 2 := by omega
      subst n
      decide

private theorem stock_dvd {i j : ℕ} (h : i≤j) : x i ∣ x j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hj ih =>
    exact dvd_trans ih (by rw [stock_next]; exact dvd_mul_right _ _)



private theorem two (n : ℕ) (hn : 1 ≤ n) : 2 ∣ x n :=
  dvd_trans (by decide : 2 ∣ x 1) (stock_dvd hn)

/-- A divisor common to the input and the stock shortens the quotient. -/
private lemma cap {n d : ℕ} (ha : d ∣ a135508 n) (hb : d ∣ x n) :
    d * a135508 n ≤ n+2 := by
  have co := Nat.dvd_gcd hb (dvd_trans ha (value_dvd n))
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (x n) (by omega : 0 < n+2)) co
  rw [value_eq]
  exact (Nat.mul_le_mul_right _ hle).trans (Nat.mul_div_le _ _)

private theorem late {r : ℕ} (pr : r.Prime) (large : 11 ≤ r) (res : r%3 = 2)
    (n : ℕ) (small : n+2 ≤ 2*r) : ¬ r ∣ x n := by
  induction n with
  | zero => exact pr.not_dvd_one
  | succ n ih =>
    rw [stock_next, pr.dvd_mul]
    refine fun h => ?_
    rcases h with h|h
    · exact ih (by omega) h
    have upper : a135508 n ≤ n+2 := by rw [value_eq]; exact Nat.div_le_self _ _
    have low : r ≤ a135508 n + 2 := Nat.le_of_dvd (by omega) h
    obtain ⟨q, hq⟩ := h
    have options : q = 1 ∨ q = 2 := by
      by_contra bad
      by_cases zero : q = 0
      · subst q; simp at hq
      have high := Nat.mul_le_mul_left r (by omega : 3 ≤ q)
      omega
    rcases options with e|e
    · rw [e,mul_one] at hq
      have h3 : 3 ∣ a135508 n := by omega
      have := cap h3 (stock_three n (by omega))
      omega
    · rw [e] at hq
      have h2 : 2 ∣ a135508 n := by omega
      have := cap h2 (two n (by omega))
      omega

theorem twice {r : ℕ} (pr : r.Prime) (large : 11 ≤ r) (res : r%3 = 2) :
    (r+2)^2 ∣ x (2*r-1) := by
  have first : a135508 (r-2) = r := by
    have h := late pr large res (r-2) (by omega)
    rw [value_eq,show r-2+2=r by omega,
      (pr.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one, Nat.div_one]
  have paid : r+2 ∣ x (2*r-2) := by
    refine dvd_trans (b := x (r-2+1)) ?_ (stock_dvd (by omega))
    rw [stock_next, first]
    exact dvd_mul_left _ _
  have second : a135508 (2*r-2) = r := by
    have h := late pr large res (2*r-2) (by omega)
    obtain ⟨m, hm⟩ := two (2*r-2) (by omega)
    have ne : ¬r ∣ m := fun d => h (by rw [hm]; exact dvd_mul_of_dvd_right d 2)
    rw [value_eq,show 2*r-2+2=2*r by omega,hm,Nat.gcd_mul_left,
      (pr.coprime_iff_not_dvd.mpr ne).symm.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ (by decide)]
  rw [show 2*r-1 = 2*r-2+1 by omega,stock_next,second,pow_two]
  exact Nat.mul_dvd_mul paid dvd_rfl

end DoubleInput

theorem OMA.solution : OMA.R_oeis_a282322_R1_H1_R1_H1_R1.H2 := by
  intro p hp _ twin res
  have h := DoubleInput.twice twin (by omega) (by omega)
  rw [show p-2+2=p by omega] at h
  have b : 2*(p-2)-1 ≤ p^2-2 := by
    have h2 : 2*p ≤ p^2 := by nlinarith
    omega
  exact dvd_trans h (DoubleInput.stock_dvd b)
