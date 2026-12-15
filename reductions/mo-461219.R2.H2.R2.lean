import OMAReductions.R_mo_461219_R2

-- Credit: @jdehorty
-- Adapted from Justin Dehorty, Lean proofs for MathOverflow 461219, v0.1
-- https://doi.org/10.5281/zenodo.25229233 (Apache-2.0)
-- Reading notes: https://doi.org/10.5281/zenodo.25229248
-- Proof development and formalization with OpenAI Codex.


namespace OMA.R_mo_461219_R2_H2_R2

open Finset ArithmeticFunction

-- The three cases below can be settled or narrowed independently.
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → 2 < q →
    (Nat.totient (2*(2*p*q)^2) ∣ ∑ d ∈ (4*(2*p*q)^2-1).divisors, d) →
    (2*(2*p*q)-1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (2*n+1).Prime →
    (Nat.totient (2*n^2) ∣ ∑ d ∈ (4*n^2-1).divisors, d) →
    ¬ (2*n-1).Prime → 64 ∣ n+1 ∧ 6 ≤ (2*n-1).primeFactors.card

def H3 : Prop :=
  ∀ a p q : ℕ, p.Prime → q.Prime → p < q → 1 < a*p*q → 2*a^2+1 < p →
    Squarefree (2*(a*p*q)-1) → Squarefree (2*(a*p*q)+1) →
    (Nat.totient (2*(a*p*q)^2) ∣ ∑ d ∈ (4*(a*p*q)^2-1).divisors, d) →
    (2*(a*p*q)-1).Prime

-- The remaining inputs must meet all four restrictions.
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → (¬ ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ n=q^k) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → n ≠ 2*p*q) →
    ((2*n+1).Prime → 64 ∣ n+1 ∧ 6 ≤ (2*n-1).primeFactors.card) →
    (Squarefree (2*n-1) → Squarefree (2*n+1) →
      ∀ a p q : ℕ, p.Prime → q.Prime → p < q → n=a*p*q → p ≤ 2*a^2+1) →
    (¬ ∃ q t e f : ℕ, q.Prime ∧ t.Prime ∧ 0 < e ∧ 0 < f ∧
      q^e+1 = 2*n ∧ t^f = 2*n+1) →
    (Nat.totient (2*n^2) ∣ ∑ d ∈ (4*n^2-1).divisors, d) → (2*n-1).Prime

-- Inline the geometric sum so that only H1 through H4 are definitions.
theorem block_identity {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    (q - 1) * (∑ i ∈ range (e + 1), q^i) + 1 = q ^ (e + 1) := by
  induction e with
  | zero => simp [Nat.sub_add_cancel hq]
  | succ e ih =>
    rw [show (∑ i ∈ range (e + 1 + 1), q^i) = (∑ i ∈ range (e + 1), q^i) + q ^ (e + 1) from sum_range_succ _ _,
      mul_add, add_right_comm, ih]
    conv_lhs => lhs; rw [← one_mul (q ^ (e + 1))]
    rw [← add_mul, Nat.add_sub_of_le hq, ← pow_succ']

theorem lower_transfer {A q e m d : ℕ} (hq : 1 ≤ q) (h : A * q ^ e + 1 = m)
    (hm : d ∣ m) (hs : d ∣ (∑ i ∈ range (e + 1), q^i)) : d ∣ A + q := by
  have hi : A * ((q - 1) * (∑ i ∈ range (e + 1), q^i)) + (A + q) = m * q := by
    rw [← h, add_mul, one_mul, mul_assoc, ← pow_succ, ← block_identity hq, mul_add,
      mul_one, add_assoc]
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)).mp
    (hi.symm ▸ dvd_mul_of_dvd_left hm q)

theorem upper_transfer {A q e m d : ℕ} (hq : 1 ≤ q) (h : A * q ^ e = m + 1)
    (hm : d ∣ m) (hs : d ∣ (∑ i ∈ range (e + 1), q^i)) : A ≡ q [MOD d] := by
  have hi : A * ((q - 1) * (∑ i ∈ range (e + 1), q^i)) + A = m * q + q := by
    simpa only [mul_one, mul_add, pow_succ, ← mul_assoc] using
      congrArg (fun z => A * z) (block_identity hq e) |>.trans
        (by rw [pow_succ, ← mul_assoc, h, add_mul, one_mul])
  have left : d ∣ A * ((q - 1) * (∑ i ∈ range (e + 1), q^i)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _
  have right : d ∣ m * q := dvd_mul_of_dvd_left hm q
  exact Nat.ModEq.add_left_cancel ((Nat.modEq_zero_iff_dvd.mpr left).trans
    (Nat.modEq_zero_iff_dvd.mpr right).symm) (by rw [hi])

theorem totient_identity {n : ℕ} (hn : 1 < n) :
    Nat.totient (2 * n ^ 2) = n * Nat.totient (2 * n) := by
  have h := Nat.totient_gcd_mul_totient_mul n (2 * n)
  rw [Nat.gcd_eq_left (dvd_mul_left n 2), show n * (2 * n) = 2 * n ^ 2 by ring] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (show 0 < n by omega))
  exact h.trans (by ring)

theorem neighbors_coprime {n : ℕ} (hn : 1 < n) :
    Nat.Coprime (2 * n - 1) (2 * n + 1) := by
  rw [show 2 * n + 1 = 2 + (2 * n - 1) by omega, Nat.coprime_add_self_right,
    Nat.coprime_two_right]
  exact ⟨n - 1, by omega⟩

theorem sigma_identity {n : ℕ} (hn : 1 < n) :
    sigma 1 (4 * n ^ 2 - 1) = sigma 1 (2 * n - 1) * sigma 1 (2 * n + 1) := by
  have hf : 4 * n ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by
    calc
      4 * n ^ 2 - 1 = (2 * n) ^ 2 - 1 ^ 2 := by
        rw [one_pow, show 4 * n ^ 2 = (2 * n) ^ 2 by ring]
      _ = (2 * n - 1) * (2 * n + 1) := by rw [Nat.sq_sub_sq, Nat.mul_comm]
  rw [hf, sigma_one_apply, sigma_one_apply, sigma_one_apply]
  exact (neighbors_coprime hn).sum_divisors_mul

theorem twin_powers {n q t e f : ℕ} (hn : 1 < n)
    (hq : q.Prime) (ht : t.Prime) (he : 0 < e) (hf : 0 < f)
    (h₁ : q ^ e + 1 = 2 * n) (h₂ : t ^ f = 2 * n + 1)
    (hc : Nat.totient (2*n^2) ∣ ∑ d ∈ (4*n^2-1).divisors, d) :
    (2*n-1).Prime := by
  by_cases he' : e = 1
  · rw [he', pow_one] at h₁
    rwa [show 2*n-1 = q by omega]
  rw [totient_identity hn, ← sigma_one_apply, sigma_identity hn] at hc
  have even := even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < 2*n))
  have hm := dvd_trans (by simpa only [mul_comm n 2] using Nat.mul_dvd_mul_left n even :
    2*n ∣ n*(2*n).totient) hc
  rw [show 2*n-1=q^e by omega, ← h₂, sigma_one_apply_prime_pow hq,
    sigma_one_apply_prime_pow ht] at hm
  obtain ⟨d,g,hd',hg',hprod⟩ := Nat.dvd_mul.mp hm
  have hd := lower_transfer hq.one_lt.le (A:=1) (by simpa using h₁)
    (show d ∣ 2*n by rw [← hprod];exact dvd_mul_right _ _) hd'
  have hg := upper_transfer ht.one_lt.le (A:=1) (by simpa using h₂)
    (show g ∣ 2*n by rw [← hprod];exact dvd_mul_left _ _) hg'
  have hh := Nat.le_of_dvd (by omega : 0 < 1 + q) hd
  have hi : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right hq.pos (by omega)
  have ht' := ht.one_lt
  have hq' := hq.two_le
  have h3 : 3 ≤ q := by
    have hodd : Odd (q ^ e) := ⟨n-1, by omega⟩
    have hqodd := Nat.odd_iff.mp (hodd.of_dvd_nat (dvd_pow_self q he.ne'))
    omega
  exfalso
  by_cases hf' : f = 1
  · rw [hf'] at hg'
    have hle' : g ≤ 2 := by
      rw [hf', pow_one] at h₂
      have hg1 : g ∣ 1 + t := by simpa [Finset.sum_range_succ] using hg'
      have hg2 : g ∣ 2*n := by rw [← hprod];exact dvd_mul_left _ _
      have hsum : g ∣ 2*n+2 := by rwa [show 2*n+2=1+t by omega]
      exact Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hg2).mp hsum)
    have hsq := Nat.mul_le_mul hh hle'
    nlinarith only [hi, h₁, hprod, hsq, h3]
  have hg'' := Nat.le_of_dvd (by omega : 0 < t - 1)
    ((Nat.modEq_iff_dvd' ht'.le).mp hg)
  have hj : t ^ 2 ≤ t ^ f := Nat.pow_le_pow_right ht.pos (by omega)
  have hx := Nat.mul_le_mul hh hg''
  have hsub : (1 + q) * (t - 1) + (1 + q) = (1 + q) * t := by
    rw [← mul_add_one, Nat.sub_add_cancel ht'.le]
  rcases lt_or_ge q t with hqt | htq
  · have hlt : 1 + q ≤ t := by omega
    nlinarith only [hx, hprod, hj, h₂, Nat.mul_le_mul_right (t - 1) hlt,
      congrArg (t * ·) (Nat.sub_add_cancel ht'.le), ht']
  · nlinarith only [hx, hprod, hi, h₁, hsub, Nat.mul_le_mul_left (1 + q) htq]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_461219_R2.H2 := by
  intro twice upper large rest n hn composite mixed h
  by_contra bad
  apply bad
  refine rest n hn composite mixed ?_ (fun hu => upper n hn hu h bad) ?_ ?_ h
  · intro p q hp hq hpq he
    subst n
    by_cases hq2 : 2 < q
    · exact bad (twice p q hp hq hpq hq2 h)
    have := hp.two_le
    exact mixed ⟨2,3,Nat.prime_two,by decide,by rw [show p=2 by omega, show q=2 by omega];decide⟩
  · intro hs ht a p q hp hq hpq he
    subst n
    exact le_of_not_gt fun hl => bad (large a p q hp hq hpq hn hl hs ht h)
  · rintro ⟨q,t,e,f,hq,ht,he,hf,h₁,h₂⟩
    exact bad (twin_powers hn hq ht he hf h₁ h₂ h)

end OMA.R_mo_461219_R2_H2_R2
