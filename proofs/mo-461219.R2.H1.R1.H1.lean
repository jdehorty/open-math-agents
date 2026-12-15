import OMAReductions.R_mo_461219_R2_H1_R1

-- Credit: @jdehorty
-- Adapted from Justin Dehorty, Lean proofs for MathOverflow 461219, v0.1
-- https://doi.org/10.5281/zenodo.25229233 (Apache-2.0)
-- Reading notes: https://doi.org/10.5281/zenodo.25229248
-- Proof development and formalization with OpenAI Codex.

-- MO461219.Statement
namespace MO461219

def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

end MO461219

-- MO461219.Valuations
namespace MO461219

open Finset

def block (q e : ℕ) : ℕ := ∑ i ∈ range (e + 1), q ^ i

def supply (m ℓ : ℕ) : ℕ :=
  ∑ q ∈ m.primeFactors, (block q (m.factorization q)).factorization ℓ

theorem block_pos (q e : ℕ) : 0 < block q e :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

theorem sigma_pos {m : ℕ} (hm : 0 < m) : 0 < sigma m := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_pos_iff.mpr hm

theorem sigma_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) : sigma (q ^ e) = block q e := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_one_apply_prime_pow hq

theorem sigma_prime {q : ℕ} (hq : q.Prime) : sigma q = q + 1 := by
  simpa [block, sum_range_succ, add_comm] using sigma_prime_pow hq 1

theorem sigma_blocks {m : ℕ} (hm : 0 < m) :
    sigma m = ∏ q ∈ m.primeFactors, block q (m.factorization q) :=
  Nat.sum_divisors hm.ne'

theorem supply_eq {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    (sigma m).factorization ℓ = supply m ℓ := by
  rw [sigma_blocks hm, Nat.factorization_prod_apply (fun q _ => (block_pos q _).ne')]
  rfl

end MO461219

-- MO461219.Branches
namespace MO461219

open Finset

theorem block_identity {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    (q - 1) * block q e + 1 = q ^ (e + 1) := by
  induction e with
  | zero => simp [block, Nat.sub_add_cancel hq]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _,
      mul_add, add_right_comm, ih]
    conv_lhs => lhs; rw [← one_mul (q ^ (e + 1))]
    rw [← add_mul, Nat.add_sub_of_le hq, ← pow_succ']

theorem block_dvd_iff {q : ℕ} (hq : 1 < q) (e d : ℕ) :
    d ∣ block q e ↔ q ^ (e + 1) ≡ 1 [MOD (q - 1) * d] := by
  rw [← block_identity hq.le, Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega),
    Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by omega)]

theorem block_at_one {q d : ℕ} (h : q ≡ 1 [MOD d]) (e : ℕ) :
    block q e ≡ e + 1 [MOD d] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [one_pow] using ih.add (h.pow (e + 1))

theorem lower_transfer {A q e m d : ℕ} (hq : 1 ≤ q) (h : A * q ^ e + 1 = m)
    (hm : d ∣ m) (hs : d ∣ block q e) : d ∣ A + q := by
  have hi : A * ((q - 1) * block q e) + (A + q) = m * q := by
    rw [← h, add_mul, one_mul, mul_assoc, ← pow_succ, ← block_identity hq, mul_add,
      mul_one, add_assoc]
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)).mp
    (hi.symm ▸ dvd_mul_of_dvd_left hm q)

theorem upper_transfer {A q e m d : ℕ} (hq : 1 ≤ q) (h : A * q ^ e = m + 1)
    (hm : d ∣ m) (hs : d ∣ block q e) : A ≡ q [MOD d] := by
  have hi : A * ((q - 1) * block q e) + A = m * q + q := by
    simpa only [mul_one, mul_add, pow_succ, ← mul_assoc] using
      congrArg (fun z => A * z) (block_identity hq e) |>.trans
        (by rw [pow_succ, ← mul_assoc, h, add_mul, one_mul])
  have left : d ∣ A * ((q - 1) * block q e) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _
  have right : d ∣ m * q := dvd_mul_of_dvd_left hm q
  exact Nat.ModEq.add_left_cancel ((Nat.modEq_zero_iff_dvd.mpr left).trans
    (Nat.modEq_zero_iff_dvd.mpr right).symm) (by rw [hi])

end MO461219

-- MO461219.TwoPart
namespace MO461219

open Finset

theorem block_bound {q : ℕ} (hq : 1 < q) (e : ℕ) :
    (q - 1) * block q e < q * q ^ e := by
  rw [← pow_succ', ← block_identity hq.le]
  omega

theorem block_geometric_bound {q b : ℕ} (hb : 2 ≤ b) (hq : b ≤ q) (e : ℕ) :
    (b - 1) * block q e < b * q ^ e := by
  have hle : q ^ e ≤ block q e := by
    rw [block, sum_range_succ]
    exact Nat.le_add_left _ _
  have h := block_bound (show 1 < q by omega) e
  have hdiff' := Nat.mul_le_mul_right (block q e - q ^ e) hq
  have h1 : q - 1 + 1 = q := by omega
  have h2 : b - 1 + 1 = b := by omega
  have h3 : block q e - q ^ e + q ^ e = block q e := by omega
  nlinarith only [h, hdiff', congrArg (· * block q e) h1, congrArg (· * block q e) h2,
    congrArg (b * ·) h3, congrArg (q * ·) h3]

theorem block_odd_index (q s : ℕ) :
    block q (2 * s + 1) = (q + 1) * block (q ^ 2) s := by
  induction s with
  | zero => simp [block, sum_range_succ, add_comm]
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by omega,
      show block q (2 * s + 1 + 1 + 1) =
        block q (2 * s + 1 + 1) + q ^ (2 * s + 1 + 1 + 1) from sum_range_succ _ _,
      show block q (2 * s + 1 + 1) =
        block q (2 * s + 1) + q ^ (2 * s + 1 + 1) from sum_range_succ _ _,
      show block (q ^ 2) (s + 1) = block (q ^ 2) s + (q ^ 2) ^ (s + 1)
        from sum_range_succ _ _, ih, ← pow_mul, show 2 * (s + 1) = 2 * s + 1 + 1 by omega,
      pow_succ q (2 * s + 1 + 1)]
    ring

theorem block_gt_one {q e : ℕ} (hq : 0 < q) (he : 0 < e) : 1 < block q e := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
  have := block_pos q e
  have := Nat.pow_pos hq (n := e + 1)
  omega

end MO461219

-- MO461219.Allocation
namespace MO461219

def radical (m : ℕ) := ∏ p ∈ m.primeFactors, p

def predecessors (m : ℕ) := ∏ p ∈ m.primeFactors, (p - 1)

end MO461219

-- MO461219.PowersOfTwo
namespace MO461219

open Finset

theorem odd_block_facts {x q : ℕ} (hx : Odd x) (h : q ∈ x.primeFactors) :
    q.Prime ∧ 3 ≤ q ∧ 0 < x.factorization q := by
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have hm := Nat.odd_iff.mp hx
  have hq : q ≠ 2 := by rintro rfl; omega
  have := hp.two_le
  exact ⟨hp, by omega, hp.factorization_pos_of_dvd (by omega) hd⟩

end MO461219

-- MO461219.Order
namespace MO461219

theorem block_order {q e p : ℕ} (hq : 1 < q) (hp : p.Prime) (h : p ∣ block q e) :
    orderOf (q : ZMod p) ∣ e + 1 ∧ orderOf (q : ZMod p) ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : q ^ (e + 1) ≡ 1 [MOD p] :=
    Nat.ModEq.of_dvd (dvd_mul_left p _) ((block_dvd_iff hq e p).mp h)
  have hm : (q : ZMod p) ^ (e + 1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hpow
  have hne : (q : ZMod p) ≠ 0 := by
    intro h0
    simp [h0] at hm
  exact ⟨orderOf_dvd_of_pow_eq_one hm, ZMod.orderOf_dvd_card_sub_one hne⟩

theorem block_order_one {q e p : ℕ} (hq : 1 < q) (hp : p.Prime)
    (hc : (e + 1).Coprime (p - 1)) (h : p ∣ block q e) : p ∣ q - 1 := by
  obtain ⟨hl, hr⟩ := block_order hq hp h
  have he := (hc.of_dvd_left hl).eq_one_of_dvd hr
  have h1 : (q : ZMod p) = 1 := orderOf_eq_one_iff.mp he
  rw [← Nat.modEq_iff_dvd' hq.le]
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using h1)).symm

theorem block_lte {q p : ℕ} (hq : 1 < q) (hp : p.Prime) (ho : Odd p)
    (h : p ∣ q - 1) (e : ℕ) :
    (block q e).factorization p = (e + 1).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot : ¬p ∣ q := by
    intro hd
    have hh := Nat.dvd_sub hd h
    rw [Nat.sub_sub_self hq.le] at hh
    exact hp.not_dvd_one hh
  have ht := padicValNat.pow_sub_pow ho hq h hnot (Nat.succ_ne_zero e)
  rw [one_pow, ← block_identity hq.le, Nat.add_sub_cancel,
    padicValNat.mul (by omega) (block_pos q e).ne'] at ht
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact Nat.add_left_cancel ht

end MO461219

-- MO461219.OddPart
namespace MO461219

open Finset

def part (p x : ℕ) := p ^ x.factorization p

theorem part_pos (p x : ℕ) : 0 < part p x := Nat.ordProj_pos x p

theorem part_sigma {x : ℕ} (hx : 0 < x) (p : ℕ) :
    part p (sigma x) = ∏ q ∈ x.primeFactors, part p (block q (x.factorization q)) := by
  unfold part
  rw [supply_eq hx, supply, prod_pow_eq_pow_sum]

theorem block_mod_base {q e : ℕ} : block q e ≡ 1 [MOD q] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [add_zero] using ih.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self q (by omega : e + 1 ≠ 0)))

theorem block_two_part_eq {p q e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : Odd q) (hq3 : 3 ≤ q) (he : 0 < e)
    (h : block q e = 2 * part p (block q e)) : e = 1 := by
  have hb : Odd e := by
    have h2 : 2 ∣ block q e := ⟨_, h⟩
    have hodd : q ≡ 1 [MOD 2] := Nat.odd_iff.mp hq
    have h2' := Nat.modEq_zero_iff_dvd.mp
      ((block_at_one hodd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
    rw [Nat.odd_iff]; omega
  obtain ⟨s,hs⟩ := hb
  rw [show e = 2 * s + 1 by omega, block_odd_index] at h
  obtain ⟨r,hr⟩ := hq
  have half : q + 1 = 2 * (r + 1) := by omega
  let k := (block q (2 * s + 1)).factorization p
  have ht : (r + 1) * block (q ^ 2) s = p ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc, ← half]
    simpa only [k, part, block_odd_index] using h
  by_contra hn
  have hs0 : 0 < s := by omega
  have hpr : p ∣ r + 1 := by
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp
      (show r + 1 ∣ p ^ k by rw [← ht]; exact dvd_mul_right _ _)
    rw [ha]
    apply dvd_pow_self
    intro h0
    rw [h0, pow_zero] at ha
    omega
  have hq1 : p ∣ q ^ 2 - 1 := by
    have hd : p ∣ q + 1 := half.symm ▸ dvd_mul_of_dvd_right hpr 2
    rw [show q ^ 2 - 1 = (q + 1) * (q - 1) by simpa using Nat.sq_sub_sq q 1]
    exact dvd_mul_of_dvd_left hd _
  have hdiv : block (q ^ 2) s ∣ p ^ k := by rw [← ht]; exact dvd_mul_left _ _
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have heq := block_lte (by nlinarith : 1 < q ^ 2) hp ho hq1 s
  rw [hb, Nat.factorization_pow_self hp] at heq
  have hle : block (q ^ 2) s ≤ s + 1 := by
    rw [hb, heq]; exact Nat.ordProj_le _ (by omega)
  have hbound : s + 1 < block (q ^ 2) s := by
    have hpow := Nat.pow_le_pow_left (show 2 ≤ q ^ 2 by nlinarith) s
    have hs' : s < 2 ^ s := Nat.lt_two_pow_self
    rw [show block (q ^ 2) s = block (q ^ 2) (s - 1) + (q ^ 2) ^ s by
      cases s with
      | zero => omega
      | succ s => exact sum_range_succ _ _]
    have := block_pos (q ^ 2) (s - 1)
    omega
  omega

theorem impure_block {p q e : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (h3 : 3 ≤ q) (he : 0 < e) (hn : part p (block q e) ≠ block q e) :
    3 * part p (block q e) ≤ 2 * q ^ e := by
  let t := block q e / part p (block q e)
  have ht : 0 < t := Nat.ordCompl_pos p (block_pos q e).ne'
  have hu : part p (block q e) * t = block q e := Nat.ordProj_mul_ordCompl_eq_self _ _
  have h1 : t ≠ 1 := fun h => hn (by simpa only [h, mul_one] using hu)
  by_cases h2 : t = 2
  · have hs : block q e = 2 * part p (block q e) := by rw [mul_comm, ← h2]; exact hu.symm
    have := block_two_part_eq hp ho (hq.odd_of_ne_two (by omega)) h3 he hs
    subst e
    rw [show block q 1 = q + 1 by simp [block, sum_range_succ, add_comm]] at hs ⊢
    rw [pow_one]
    omega
  · have hlo : 3 * part p (block q e) ≤ block q e := by
      exact (Nat.mul_le_mul_right _ (show 3 ≤ t by omega)).trans_eq ((mul_comm _ _).trans hu)
    have hi := block_geometric_bound (by decide : 2 ≤ 3) h3 e
    omega

theorem pure_order_obstruction {p q e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : 1 < q) (hqo : Odd q) (he : 0 < e)
    (h : part p (block q e) = block q e) :
    Odd (e + 1) ∧ ¬ (e + 1).Coprime (p - 1) := by
  have hodd : Odd (block q e) := by
    rw [← h, part]; exact ho.pow
  have hb := block_at_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp hqo) e
  have hh : Odd (e + 1) := Nat.odd_iff.mpr (Eq.trans (show (e + 1) % 2 = block q e % 2 from hb.symm) (Nat.odd_iff.mp hodd))
  refine ⟨hh, fun hc => ?_⟩
  have hpdiv : p ∣ block q e := by
    have ht := block_gt_one (by omega : 0 < q) he
    have hne : (block q e).factorization p ≠ 0 := by
      intro hz
      rw [part, hz, pow_zero] at h; omega
    exact (hp.dvd_iff_one_le_factorization (block_pos q e).ne').mpr (by omega)
  have hh' := block_lte hq hp ho (block_order_one hq hp hc hpdiv) e
  have hbound : block q e ≤ e + 1 := by
    rw [← h, part, hh']
    exact Nat.ordProj_le p (by omega)
  have hpow := Nat.pow_le_pow_left (show 2 ≤ q from hq) e
  have hs : e < 2 ^ e := Nat.lt_two_pow_self
  rw [show block q e = block q (e - 1) + q ^ e by
    cases e with
    | zero => omega
    | succ e => exact sum_range_succ _ _] at hbound
  have := block_pos q (e - 1)
  omega

end MO461219

-- MO461219.PrimePowers
namespace MO461219

open Finset

def PureAt (p x : ℕ) : Prop :=
  ∃ q ∈ x.primeFactors, part p (block q (x.factorization q)) = block q (x.factorization q)

theorem impure_sigma_bound {x p : ℕ} (hx : Odd x) (hp : p.Prime) (ho : Odd p)
    (h : ¬ PureAt p x) :
    3 ^ x.primeFactors.card * part p (sigma x) ≤ 2 ^ x.primeFactors.card * x := by
  have hx0 : 0 < x := hx.pos
  have hi := prod_le_prod (s := x.primeFactors)
    (f := fun q => 3 * part p (block q (x.factorization q)))
    (g := fun q => 2 * q ^ x.factorization q) (fun _ _ => Nat.zero_le _) (by
      intro q hq
      obtain ⟨hq', h3, he⟩ := odd_block_facts hx hq
      exact impure_block hp ho hq' h3 he (fun H => h ⟨q,hq,H⟩))
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx0.ne'
  simp only [prod_mul_distrib, prod_const, ← part_sigma hx0, hprod] at hi
  exact hi

private theorem impure_many {n x p : ℕ} (hn : 5 ≤ n) (hx : Odd x)
    (hl : x ≤ 2 * n + 1) (hp : p.Prime) (ho : Odd p) (h : ¬ PureAt p x)
    (hc : 2 ≤ x.primeFactors.card) : part p (sigma x) < n := by
  have hi := impure_sigma_bound hx hp ho h
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hc
  rw [hr, pow_add, pow_add] at hi
  have h1 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) _
  have h2 : 2 ^ r * (9 * part p (sigma x)) ≤ 2 ^ r * (4 * x) := by
    have := Nat.mul_le_mul_right (part p (sigma x)) (Nat.mul_le_mul_left (3 ^ 2) h1)
    exact (by simpa only [show 3 ^ 2 = 9 by decide, show 2 ^ 2 = 4 by decide,
      mul_left_comm, mul_assoc, mul_comm] using this.trans hi)
  have := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

theorem single_block {n x : ℕ} (hn : 5 ≤ n)
    (hs : x + 1 = 2 * n ∨ x = 2 * n + 1)
    (hc : x.primeFactors.card = 1) (hd : n ∣ sigma x) : (2 * n - 1).Prime := by
  obtain ⟨q, hq⟩ := card_eq_one.mp hc
  have hmem : q ∈ x.primeFactors := hq.symm ▸ mem_singleton_self _
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hx : 0 < x := by omega
  let e := x.factorization q
  have he : 0 < e := hp.factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hmem)
  have hqpow : q ^ e = x := by
    have hprod : (∏ t ∈ x.primeFactors, t ^ x.factorization t) = x :=
      Nat.prod_factorization_pow_eq_self hx.ne'
    rw [hq, prod_singleton] at hprod
    exact hprod
  by_cases h1 : e = 1
  · rw [h1, pow_one] at hqpow
    subst x
    rcases hs with hl | hu
    · rwa [show 2 * n - 1 = q by omega]
    · rw [sigma_prime hp, hu, show 2 * n + 1 + 1 = 2 * n + 2 by omega,
        Nat.dvd_add_right (dvd_mul_left n 2)] at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
  have hsq := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
  rw [hqpow] at hsq
  have hsmall : q + 1 < n := by
    by_contra! h
    nlinarith only [hsq, hn, h, show x ≤ 2 * n + 1 by omega]
  have hb : n ∣ block q e := by rw [← sigma_prime_pow hp, hqpow]; exact hd
  have hbig := hp.one_lt
  rcases hs with hl | hu
  · have hdiv := lower_transfer hp.one_lt.le
      (show 1 * q ^ e + 1 = 2 * n by rw [one_mul, hqpow, hl]) (dvd_mul_left _ _) hb
    have := Nat.le_of_dvd (by omega : 0 < 1 + q) hdiv
    omega
  · have hdiv := upper_transfer hp.one_lt.le
      (show 1 * q ^ e = 2 * n + 1 by rw [one_mul, hqpow, hu]) (dvd_mul_left _ _) hb
    have := hdiv.eq_of_lt_of_lt (by omega) (by omega)
    omega

theorem needs_pure {p k x : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 5 ≤ p ^ k)
    (hs : x + 1 = 2 * p ^ k ∨ x = 2 * p ^ k + 1)
    (hc : ¬ (2 * p ^ k - 1).Prime) (hd : p ^ k ∣ sigma x) :
    PureAt p x := by
  have hx : 1 < x := by omega
  have hodd : Odd x := Nat.odd_iff.mpr (by omega)
  have hcard := card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
  by_contra hno
  by_cases h1 : x.primeFactors.card = 1
  · exact hc (single_block hn hs h1 hd)
  have hlt := impure_many hn hodd (by omega) hp ho hno (by omega)
  have hs0 := sigma_pos (show 0 < x by omega)
  have hle : p ^ k ≤ part p (sigma x) :=
    Nat.le_of_dvd (part_pos p _) ((hp.pow_dvd_iff_dvd_ordProj hs0.ne').mp hd)
  omega

end MO461219

-- MO461219.Odd.Length
namespace MO461219.OddPower

open Finset

variable {q e p d g : ℕ}

def rest (p S : ℕ) := S / part p S

theorem rest_pos {S : ℕ} (p : ℕ) (hs : 0 < S) : 0 < rest p S :=
  Nat.ordCompl_pos p hs.ne'

theorem part_rest (p S : ℕ) : part p S * rest p S = S :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

theorem rest_dvd (p S : ℕ) : rest p S ∣ S := Nat.ordCompl_dvd _ _

theorem rest_mul (p x y : ℕ) : rest p (x*y) = rest p x * rest p y :=
  Nat.ordCompl_mul _ _ _

theorem split_block (hq : 1 < q) (hg : 0 < g) (hd : 0 < d)
    (he : e+1 = g*d) :
    block q e = block q (g-1) * block (q^g) (d-1) := by
  have h₁ := block_identity hq.le (g-1)
  rw [Nat.sub_add_cancel hg] at h₁
  have hqg : 1 < q^g := one_lt_pow₀ hq hg.ne'
  have h₂ := block_identity hqg.le (d-1)
  rw [Nat.sub_add_cancel hd, ← pow_mul, ← he, ← block_identity hq.le] at h₂
  have h₃ : q^g-1 = (q-1)*block q (g-1) := by omega
  rw [h₃,mul_assoc] at h₂
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q-1) (Nat.add_right_cancel h₂.symm)

theorem square_lower (hq : 3 ≤ q) (hg : 1 ≤ g) :
    g^2 ≤ block q (g-1) := by
  induction g, hg using Nat.le_induction with
  | base => simp [block]
  | succ g hg ih =>
    have h : 2*g + 1 ≤ q^g := by
      clear ih
      induction g, hg using Nat.le_induction with
      | base => simpa using hq
      | succ g hg ih =>
        rw [pow_succ]
        have := Nat.mul_le_mul ih hq
        omega
    rw [Nat.add_sub_cancel,show block q g = block q (g-1) + q^g by
      have := sum_range_succ (fun i => q^i) g
      unfold block
      rwa [Nat.sub_add_cancel hg]]
    nlinarith only [h,ih]

theorem cube_pow (hg : 2 ≤ g) : g^3 ≤ 3^g := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g hg ih =>
    by_cases ht : g = 2
    · subst g; decide
    rw [pow_succ 3]
    have h₃ : 3*(g+1) ≤ 4*g := by omega
    have h₄ := Nat.pow_le_pow_left h₃ 3
    rw [mul_pow,mul_pow] at h₄
    omega

theorem composite_length (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q) (he : 0 < e)
    (hcom : ¬ (e+1).Prime) : e+1 ≤ rest p (block q e) := by
  let d := (e+1).minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : e+1 ≠ 1)).two_le
  obtain ⟨g,hg'⟩ := Nat.minFac_dvd (e+1)
  have hdg : e+1 = d*g := hg'
  have hdg' : d ≤ g := Nat.le_of_mul_le_mul_left (by
    rw [← hdg,← sq]
    exact Nat.minFac_sq_le_self (by omega) hcom) (by omega)
  have hg : 2 ≤ g := by omega
  have hqg : 1 < q^g := one_lt_pow₀ (by omega : 1 < q) (by omega)
  rw [split_block (by omega : 1 < q) (by omega : 0 < g) (by omega : 0 < d)
    (hdg.trans (mul_comm _ _)),rest_mul]
  by_cases h : p ∣ block q (g-1)
  · have hpow : p ∣ q^g-1 := by
      have hi := block_identity (by omega : 1 ≤ q) (g-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at hi
      rw [← hi,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right h _
    have hpart : part p (block (q^g) (d-1)) ≤ d := by
      unfold part
      rw [block_lte hqg hp ho hpow, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact Nat.ordProj_le _ (by omega)
    have hlarge : d * (e+1) ≤ block (q^g) (d-1) := by
      have hl : q^g ≤ (q^g)^(d-1) := le_self_pow₀ hqg.le (by omega)
      have hlo : (q^g)^(d-1) ≤ block (q^g) (d-1) := by
        rw [block,sum_range_succ];exact Nat.le_add_left _ _
      rw [hdg,← mul_assoc]
      exact (Nat.mul_le_mul_right g (Nat.mul_le_mul hdg' hdg')).trans
        (by
          rw [← sq,← pow_succ]
          exact (cube_pow hg).trans ((Nat.pow_le_pow_left hq g).trans (hl.trans hlo)))
    have hrest : e+1 ≤ rest p (block (q^g) (d-1)) := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < d)
      exact hlarge.trans ((part_rest _ _).symm.le.trans (Nat.mul_le_mul_right _ hpart))
    exact hrest.trans (Nat.le_mul_of_pos_left _ (rest_pos _ (block_pos _ _)))
  · have hi : rest p (block q (g-1)) = block q (g-1) := by
      simp [rest,part,Nat.factorization_eq_zero_of_not_dvd h]
    rw [hi,hdg]
    exact (Nat.mul_le_mul_right g hdg').trans (by
      rw [← sq]
      exact (square_lower hq (by omega)).trans
        (Nat.le_mul_of_pos_right _ (rest_pos _ (block_pos _ _))))

theorem prime_length_divisor {r : ℕ} (hq : 1 < q) (hl : (e+1).Prime)
    (hr : r.Prime) (hs : r ∣ block q e) : r = e+1 ∨ e+1 ∣ r-1 := by
  by_cases hh : (e+1).Coprime (r-1)
  · left
    have hd := block_order_one hq hr hh hs
    have hmod := (Nat.modEq_iff_dvd' hq.le).mpr hd
    have hh' := (block_at_one hmod.symm e).symm.trans hs.modEq_zero_nat
    exact (Nat.prime_dvd_prime_iff_eq hr hl).mp (Nat.modEq_zero_iff_dvd.mp hh')
  · exact .inr (not_not.mp (mt hl.coprime_iff_not_dvd.mpr hh))

theorem length_le_rest (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q)
    (he : 0 < e) (h : rest p (block q e) ≠ 1) : e+1 ≤ rest p (block q e) := by
  by_cases hl : (e+1).Prime
  · obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h
    have hb := Nat.le_of_dvd (rest_pos p (block_pos q e)) hd
    rcases prime_length_divisor (by omega : 1 < q) hl hr (hd.trans (rest_dvd p _)) with hh|hh
    · omega
    have := hr.one_lt
    have := Nat.le_of_dvd (by omega : 0 < r-1) hh
    omega
  · exact composite_length hp ho hq he hl

theorem prime_length (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q) (hqo : Odd q)
    (he : 0 < e) (h : rest p (block q e) = 1) :
    (e+1).Prime ∧ 3 ≤ e+1 ∧ e+1 ∣ p-1 := by
  have hl : (e+1).Prime := by
    by_contra hno
    have := composite_length hp ho hq he hno
    omega
  have hs := part_rest p (block q e)
  rw [h,mul_one] at hs
  obtain ⟨h₁,h₂⟩ := pure_order_obstruction hp ho (by omega : 1 < q) hqo he hs
  have := Nat.odd_iff.mp h₁
  exact ⟨hl,by omega,not_not.mp (mt hl.coprime_iff_not_dvd.mpr h₂)⟩

end MO461219.OddPower

-- MO461219.Odd.Signed
namespace MO461219.OddPower

def Signed (m a b : ℕ) : Prop :=
  a ≡ b [MOD m] ∨ a+b ≡ 0 [MOD m]

namespace Signed

variable {m a b c d : ℕ}

theorem trans (h : Signed m a b) (g : Signed m b c) : Signed m a c := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (h.trans g)
  · exact .inr ((h.add_right c).trans g)
  · exact .inr ((g.symm.add_left a).trans h)
  · rw [add_comm b c] at g
    exact .inl (Nat.ModEq.add_right_cancel' b (h.trans g.symm))

theorem symm (h : Signed m a b) : Signed m b a := by
  rcases h with h|h
  · exact .inl h.symm
  · exact .inr (by rwa [add_comm])

theorem mul_left (h : Signed m a b) (x : ℕ) : Signed m (x*a) (x*b) := by
  rcases h with h|h
  · exact .inl (h.mul_left _)
  · exact .inr (by rw [← mul_add];simpa using h.mul_left x)

theorem mul_right (h : Signed m a b) (x : ℕ) : Signed m (a*x) (b*x) := by
  rw [mul_comm a x, mul_comm b x]
  exact h.mul_left _

theorem mul (h : Signed m a b) (g : Signed m c d) : Signed m (a*c) (b*d) :=
  (h.mul_right c).trans (g.mul_left b)

theorem pow (h : Signed m a b) (x : ℕ) : Signed m (a^x) (b^x) := by
  induction x with
  | zero => exact .inl (by simp [Nat.ModEq])
  | succ x ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem size (h : Signed m a b) (hne : a ≠ b) : m ≤ a+b := by
  have hpos : 0 < a+b := by omega
  rcases h with h|h
  · by_contra! ht
    exact hne (h.eq_of_lt_of_lt (by omega) (by omega))
  · exact Nat.le_of_dvd hpos (Nat.modEq_zero_iff_dvd.mp h)

theorem eq (h : Signed m a b) (ht : a+b < m) : a = b :=
  by_contra (fun hne => (Nat.not_le.mpr ht) (h.size hne))

end Signed

variable {x k q e p t j : ℕ}

def Neighbor (x p k : ℕ) : Prop := x+1 = 2*p^k ∨ x = 2*p^k+1

theorem Neighbor.modEq {m : ℕ} (hs : Neighbor x p k) (hd : m ∣ x) :
    Signed m (2*p^k) 1 := by
  rcases hs with hs|hs
  · left
    rw [← hs]
    exact Nat.add_modEq_right_iff.mpr hd
  · right
    rw [← hs]
    exact hd.modEq_zero_nat

theorem base_mod (hs : Neighbor x p k) (hd : q ∣ x)
    (hblk : block q e = t*p^j) : Signed q (2^j) (t^k) := by
  have h₁ : Signed q (2^j * p^(k*j) * t^k) (t^k) := by
    simpa only [mul_pow, ← pow_mul, one_pow, one_mul] using
      (((hs.modEq hd).pow j).mul_right (t^k))
  have h₂ : t*p^j ≡ 1 [MOD q] := hblk ▸ block_mod_base (q := q) (e := e)
  have h₃ : 2^j * p^(k*j) * t^k ≡ 2^j [MOD q] := by
    rw [mul_assoc, mul_comm _ (t^k), mul_comm k j, pow_mul, ← mul_pow]
    simpa only [one_pow, mul_one] using (h₂.pow k).mul_left (2^j)
  exact Signed.trans (.inl h₃.symm) h₁

theorem pure_base (hs : Neighbor x p k) (hd : q ∣ x)
    (hblk : block q e = p^j) (hj : 0 < j) : q ≤ 2^j+1 := by
  have ht := base_mod hs hd (hblk.trans (one_mul _).symm)
  rw [one_pow] at ht
  exact ht.size (one_lt_pow₀ (by decide : 1 < 2) hj.ne').ne'

theorem pure_upper (hs : Neighbor x p k) (hd : q ∣ x)
    (hblk : block q e = p^j) (hj : 0 < j) (hq : 3 ≤ q) : p < 3^(e+1) := by
  have hb := block_bound (by omega : 1 < q) e
  have h₁ : p^j < q^(e+1) := by
    rw [← hblk, pow_succ']
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < q-1)).trans_lt hb
  have h₂ : q ≤ 3^j := (pure_base hs hd hblk hj).trans
    (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by decide : 2 < 3) hj.ne'))
  apply (Nat.pow_lt_pow_iff_left hj.ne').mp
  rw [← pow_mul, mul_comm, pow_mul]
  exact h₁.trans_le (Nat.pow_le_pow_left h₂ _)

end MO461219.OddPower

-- MO461219.Odd.Pure
namespace MO461219.OddPower

variable {x k q e p j a b : ℕ}

theorem pure_mod (hs : Neighbor x p k) (hd : q^e ∣ x)
    (hq : 3 ≤ q) (hblk : block q e = p^j) (hk : j*a+b = k) :
    Signed (q^e) (2*p^b) ((q-1)^a) := by
  have h₁ : Signed (q^e) ((q-1)*p^j) 1 := by
    right
    rw [← hblk,block_identity (by omega : 1 ≤ q)]
    exact (Nat.pow_dvd_pow q (Nat.le_succ _)).modEq_zero_nat
  have h₂ : Signed (q^e) ((q-1)^a*(2*p^k)) ((q-1)^a) := by
    simpa only [mul_one] using (hs.modEq hd).mul_left ((q-1)^a)
  have h₃ : Signed (q^e) ((q-1)^a*(2*p^k)) (2*p^b) := by
    rw [← hk, pow_add, pow_mul, show (q-1)^a * (2*((p^j)^a*p^b)) =
      ((q-1)*p^j)^a * (2*p^b) by rw [mul_pow];ring]
    simpa only [one_pow,one_mul] using (h₁.pow a).mul_right (2*p^b)
  exact h₃.symm.trans h₂

theorem pure_equal (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q)
    (he : 0 < e) (hblk : block q e = p^j) (h : 2*p^b = (q-1)^a) :
    b = 0 ∧ a = 1 ∧ q = 3 := by
  have hb : b = 0 := by
    by_contra hb
    have hd : p ∣ (q-1)^a := h ▸ dvd_mul_of_dvd_right (dvd_pow_self p hb) 2
    have hl := block_lte (by omega : 1 < q) hp ho (hp.dvd_of_dvd_pow hd) e
    rw [hblk,Nat.factorization_pow_self hp] at hl
    have hle : block q e ≤ e+1 := by
      rw [hblk,hl]; exact Nat.ordProj_le _ (by omega)
    have hgt := square_lower hq (show 1 ≤ e+1 by omega)
    rw [Nat.add_sub_cancel] at hgt
    nlinarith
  rw [hb, pow_zero,mul_one] at h
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h)
  have hqa : q-1 ≤ (q-1)^a := le_self_pow₀ (by omega) ha.ne'
  have heq : q = 3 := by omega
  rw [heq] at h
  exact ⟨hb, ((Nat.pow_right_injective (by decide : 2 ≤ 2)) (by
    change 2^a = 2^1;rw [pow_one];exact h.symm)),heq⟩

theorem pure_exponent (hs : Neighbor x p k) (hd : q^e ∣ x) (hex : ¬ q^(e+1) ∣ x)
    (hp : p.Prime) (ho : Odd p) (hp7 : 7 ≤ p) (hq : 3 ≤ q) (he : 0 < e)
    (hblk : block q e = p^j) (hj : 0 < j) : j*e ≤ k := by
  let a := k / j
  let b := k % j
  have hk : j*a+b = k := Nat.div_add_mod _ _
  have hb : b < j := Nat.mod_lt _ hj
  suffices h : e ≤ a from (Nat.mul_le_mul_left j h).trans (by omega)
  by_contra! ha
  have hl : 2*p^b + (q-1)^a < q^e := by
    have hi : 7*p^b ≤ p^j := (Nat.mul_le_mul_right _ hp7).trans
      (by rw [← pow_succ'];exact Nat.pow_le_pow_right hp.pos hb)
    rw [← hblk] at hi
    have hg := block_geometric_bound (by decide : 2 ≤ 3) hq e
    have hr : 3*(q-1)^a ≤ q^e := by
      have := Nat.mul_le_mul hq (Nat.pow_le_pow_left (Nat.sub_le q 1) a)
      rw [← pow_succ'] at this
      exact this.trans (Nat.pow_le_pow_right (by omega) ha)
    omega
  have hh := (pure_mod hs hd hq hblk hk).eq hl
  obtain ⟨hb₀,ha₁,hq₃⟩ := pure_equal hp ho hq he hblk hh
  have heq : j = k := by simpa only [hb₀,ha₁,mul_one,add_zero] using hk
  subst q
  have h : 2*p^k+1 = 3^(e+1) := by
    rw [← heq,← hblk]
    exact block_identity (by decide : 1 ≤ 3) _
  rcases hs with hs|hs
  · have h3 : 3 ∣ x := (dvd_pow_self _ he.ne').trans hd
    have hd₁ : 3 ∣ 2*p^k+1 := h.symm ▸ dvd_pow_self _ (by omega)
    omega
  · exact hex (dvd_of_eq (hs.trans h).symm)

end MO461219.OddPower

-- MO461219.Odd.Gap
namespace MO461219.OddPower

variable {p q r e j i a b l : ℕ}

theorem lift_lt (hp : p.Prime) (ho : Odd p) (hab : a < b) (hle : 0 < l)
    (hpl : ¬ p ∣ l) (hpa : ¬p ∣ b) (hm : a ≡ b [MOD p])
    (hh : a^l ≡ b^l [MOD p^j]) : a ≡ b [MOD p^j] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hi := padicValNat.pow_sub_pow ho hab ((Nat.modEq_iff_dvd' hab.le).mp hm)
    hpa hle.ne'
  rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp,Nat.factorization_eq_zero_of_not_dvd hpl,add_zero] at hi
  have hlt := Nat.pow_lt_pow_left hab hle.ne'
  rw [Nat.modEq_iff_dvd' hlt.le,hp.pow_dvd_iff_le_factorization (by omega),hi] at hh
  rw [Nat.modEq_iff_dvd' hab.le,hp.pow_dvd_iff_le_factorization (by omega)]
  exact hh

theorem lift (hp : p.Prime) (ho : Odd p) (hle : 0 < l)
    (hpl : ¬ p ∣ l) (hm : a ≡ b [MOD p]) (hj : 0 < j)
    (ha : a^l ≡ 1 [MOD p^j]) (hb : b^l ≡ 1 [MOD p^j]) : a ≡ b [MOD p^j] := by
  have hn (t : ℕ) (h : t^l ≡ 1 [MOD p^j]) : ¬p ∣ t := by
    intro ht
    have htp : t^l ≡ 0 [MOD p] := (ht.trans (dvd_pow_self t hle.ne')).modEq_zero_nat
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((h.symm.of_dvd (dvd_pow_self p hj.ne')).trans htp))
  rcases lt_trichotomy a b with he | he | he
  · exact lift_lt hp ho he hle hpl (hn b hb) hm (ha.trans hb.symm)
  · rw [he]
  · exact (lift_lt hp ho he hle hpl (hn a ha) hm.symm (hb.trans ha.symm)).symm

theorem power_residue (hp : p.Prime) (ho : Odd p) (hl : l.Prime)
    (hpl : ¬p ∣ l) (hj : 0 < j) (hq : ¬ q ≡ 1 [MOD p])
    (hq' : q^l ≡ 1 [MOD p^j]) (hr' : r^l ≡ 1 [MOD p^j]) :
    ∃ u < l, q^u ≡ r [MOD p^j] := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  letI : NeZero l := ⟨hl.ne_zero⟩
  have h (v : ℕ) (hv : v^l ≡ 1 [MOD p^j]) : (v : ZMod p)^l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (hv.of_dvd (dvd_pow_self p hj.ne'))
  have hne : (q : ZMod p) ≠ 1 := by
    intro he
    exact hq ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using he))
  have hpr : IsPrimitiveRoot (q : ZMod p) l := by
    simpa only [orderOf_eq_prime (h q hq') hne] using IsPrimitiveRoot.orderOf (q : ZMod p)
  obtain ⟨u,hu,hu'⟩ := hpr.eq_pow_of_pow_eq_one (h r hr')
  have hm : q^u ≡ r [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hu')
  refine ⟨u,hu,lift hp ho hl.pos hpl hm hj ?_ hr'⟩
  rw [← pow_mul,mul_comm u l,pow_mul]
  simpa using hq'.pow u

theorem block_strict {q : ℕ} (he : 0 < e) : q^e < block q e := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e+1) = block q e + q^(e+1) from Finset.sum_range_succ _ _]
  change q^(e+1) < block q e + q^(e+1)
  have := block_pos q e
  omega

theorem gap (hp : p.Prime) (ho : Odd p) (hq : 3 ≤ q) (hqr : q < r) (hr : r.Prime)
    (he : 0 < e) (hl : (e+1).Prime) (hpl : e+1 ∣ p-1)
    (hj : 0 < j) (h₁ : block q e = p^j) (h₂ : block r e = p^i) :
    p^j ≤ r ∧ j*e < i := by
  have hp1 := hp.one_lt
  have hlt : e+1 < p := by have := Nat.le_of_dvd (by omega : 0 < p-1) hpl;omega
  have hnd : ¬p ∣ e+1 := Nat.not_dvd_of_pos_of_lt (by omega) hlt
  have hs : block q e ≤ block r e := by
    apply Finset.sum_le_sum
    exact fun t _ => Nat.pow_le_pow_left hqr.le t
  have hi : j ≤ i := by rw [h₁,h₂] at hs;exact (Nat.pow_le_pow_iff_right hp1).mp hs
  have hn : ¬ q ≡ 1 [MOD p] := by
    intro hh
    have hd : p ∣ block q e := by rw [h₁];exact dvd_pow_self _ hj.ne'
    exact hnd (Nat.modEq_zero_iff_dvd.mp ((block_at_one hh e).symm.trans hd.modEq_zero_nat))
  have aux (t : ℕ) (ht : 1 < t) (hb : p^j ∣ block t e) : t^(e+1) ≡ 1 [MOD p^j] :=
    ((block_dvd_iff ht _ _).mp hb).of_dvd (dvd_mul_left _ _)
  obtain ⟨u,hu,hm⟩ := power_residue hp ho hl hnd hj hn
    (aux q (by omega) (dvd_of_eq h₁.symm)) (aux r hr.one_lt (h₂.symm ▸ Nat.pow_dvd_pow _ hi))
  have hqpow : q^u < p^j := (Nat.pow_le_pow_right (by omega : 0 < q) (show u ≤ e by omega)).trans_lt
    ((block_strict he).trans_eq h₁)
  have hb : p^j ≤ r := by
    by_contra! ht
    have heq := hm.eq_of_lt_of_lt hqpow ht
    by_cases hu0 : u = 0
    · simp [hu0] at heq;omega
    have hd : q ∣ r := heq ▸ dvd_pow_self q hu0
    exact (by omega : q ≠ 1) ((Nat.dvd_prime hr).mp hd |>.resolve_right hqr.ne)
  refine ⟨hb,(Nat.pow_lt_pow_iff_right hp1).mp ?_⟩
  rw [pow_mul,← h₂]
  exact (Nat.pow_le_pow_left hb e).trans_lt (block_strict he)

end MO461219.OddPower

-- MO461219.Odd.Groups
namespace MO461219.OddPower

open Finset

variable {x p k q r d e : ℕ}

def length (x q : ℕ) := x.factorization q + 1

def val (x p q : ℕ) := (block q (x.factorization q)).factorization p

def extra (x p q : ℕ) := rest p (block q (x.factorization q))

def pureSet (x p : ℕ) := x.primeFactors.filter (fun q => extra x p q = 1)

def otherSet (x p : ℕ) := x.primeFactors.filter (fun q => extra x p q ≠ 1)

def lengths (x p : ℕ) := (pureSet x p).image (length x)

def group (x p d : ℕ) := (pureSet x p).filter (fun q => length x q = d)

theorem extra_pos (x p q : ℕ) : 0 < extra x p q := rest_pos _ (block_pos _ _)

theorem block_eq (x p q : ℕ) :
    block q (x.factorization q) = extra x p q * p^(val x p q) := by
  rw [mul_comm];exact (part_rest p _).symm

structure Basic (x p : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  odd_x : Odd x

namespace Basic

variable (C : Basic x p)

include C

theorem three : 3 ≤ p := by
  have := C.prime.two_le
  have := Nat.odd_iff.mp C.odd
  omega

theorem pure_info (h : q ∈ pureSet x p) :
    q.Prime ∧ 3 ≤ q ∧ 0 < val x p q ∧
    block q (x.factorization q) = p^(val x p q) ∧
    (length x q).Prime ∧ 3 ≤ length x q ∧ length x q ∣ p-1 := by
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨hqp,hq,he⟩ := odd_block_facts C.odd_x hm
  have heq := block_eq x p q
  rw [ht,one_mul] at heq
  have hj : 0 < val x p q := by
    have hi := block_gt_one (by omega : 0 < q) he
    by_contra! hn
    rw [heq,show val x p q = 0 by omega,pow_zero] at hi
    omega
  exact ⟨hqp,hq,hj,heq,prime_length C.prime C.odd hq (hqp.odd_of_ne_two (by omega)) he ht⟩

theorem length_facts (hd : d ∈ lengths x p) :
    d.Prime ∧ 3 ≤ d ∧ d ∣ p-1 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  exact (C.pure_info hq).2.2.2.2

theorem separate (hq : q ∈ group x p d) (hr : r ∈ group x p d) (hqr : q < r) :
    p^(val x p q) ≤ r ∧ val x p q * (d-1) < val x p r := by
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  obtain ⟨hm',he'⟩ := mem_filter.mp hr
  obtain ⟨_,h3,hj,hb,hl,h3',hd⟩ := C.pure_info hm
  obtain ⟨hr',_,_,hb',_⟩ := C.pure_info hm'
  have hle : x.factorization q = x.factorization r := by unfold length at he he';omega
  have heq : x.factorization q = d-1 := by unfold length at he;omega
  rw [← hle] at hb'
  rw [← heq]
  apply gap C.prime C.odd h3 hqr hr' _ hl hd hj hb hb'
  unfold length at h3';omega

theorem group_sum_aux {s : Finset ℕ} (hsub : s ⊆ group x p d) (hs : s.Nonempty) :
    (d-2)*(∑ q ∈ s, val x p q) < (d-1)*val x p (s.max' hs) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let r := s.max' hs
    have hr : r ∈ s := s.max'_mem hs
    obtain ⟨hm,he⟩ := mem_filter.mp (hsub hr)
    obtain ⟨_,_,hj,_,_,hd,_⟩ := C.pure_info hm
    have hde : d-1 = d-2+1 := by omega
    change _ < (d-1)*val x p r
    rw [← sum_erase_add _ (val x p) hr, mul_add, hde, add_mul, one_mul]
    rcases (s.erase r).eq_empty_or_nonempty with hz|ht
    · rw [hz,sum_empty,mul_zero];omega
    let q := (s.erase r).max' ht
    have hq : q ∈ s.erase r := (s.erase r).max'_mem ht
    have hqr : q < r := lt_of_le_of_ne (s.le_max' q (mem_of_mem_erase hq)) (mem_erase.mp hq).1
    have ht' := ih _ (erase_ssubset hr) ((erase_subset _ _).trans hsub) ht
    have hb := (C.separate (hsub (mem_of_mem_erase hq)) (hsub hr) hqr).2
    rw [mul_comm] at hb
    change _ < (d-1)*val x p q at ht'
    omega

end Basic

structure Context (x p k : ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  seven : 7 ≤ p
  pos : 0 < k
  side : Neighbor x p k

namespace Context

variable (C : Context x p k)

include C

theorem odd_x : Odd x := by
  have := C.side
  unfold Neighbor at this
  rw [Nat.odd_iff];omega

theorem basic : Basic x p := ⟨C.prime,C.odd,C.odd_x⟩

theorem pure_info (h : q ∈ pureSet x p) :
    q.Prime ∧ 3 ≤ q ∧ 0 < val x p q ∧
    block q (x.factorization q) = p^(val x p q) ∧
    (length x q).Prime ∧ 3 ≤ length x q ∧ length x q ∣ p-1 :=
  C.basic.pure_info h

theorem pure_cost (h : q ∈ pureSet x p) : val x p q * x.factorization q ≤ k := by
  obtain ⟨hp,hq,hj,hb,_,hl,_⟩ := C.pure_info h
  have he : 0 < x.factorization q := by unfold length at hl;omega
  have hn : ¬ q^(x.factorization q+1) ∣ x := by
    rw [hp.pow_dvd_iff_le_factorization C.odd_x.pos.ne'];omega
  exact pure_exponent C.side (Nat.ordProj_dvd _ _) hn C.prime C.odd C.seven hq he hb hj

theorem length_info (hd : d ∈ lengths x p) :
    d.Prime ∧ 3 ≤ d ∧ d ∣ p-1 ∧ p < 3^d := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨_,h3,hj,hb,hl,hl3,hdiv⟩ := C.pure_info hq
  exact ⟨hl,hl3,hdiv,pure_upper C.side (Nat.dvd_of_mem_primeFactors
    (mem_filter.mp hq).1) hb hj h3⟩

theorem group_sum (hd : d ∈ lengths x p) :
    (d-2)*(∑ q ∈ group x p d, val x p q) < k := by
  obtain ⟨q,hq,he⟩ := mem_image.mp hd
  have hs : (group x p d).Nonempty := ⟨q,mem_filter.mpr ⟨hq,he⟩⟩
  refine (C.basic.group_sum_aux (Subset.refl _) hs).trans_le ?_
  obtain ⟨hm,hl⟩ := mem_filter.mp ((group x p d).max'_mem hs)
  unfold length at hl
  rw [show d-1 = x.factorization ((group x p d).max' hs) by omega,mul_comm]
  exact C.pure_cost hm

theorem pure_sum (hne : (lengths x p).Nonempty) (hd : ∀ l ∈ lengths x p, d ≤ l) :
    (d-2)*(∑ q ∈ pureSet x p, val x p q) < (lengths x p).card*k := by
  have hf := sum_fiberwise_of_maps_to (s := pureSet x p) (t := lengths x p) (g := length x)
    (fun q hq => mem_image_of_mem _ hq) (val x p)
  rw [← hf,mul_sum]
  have := sum_lt_sum_of_nonempty (f := fun l => (d-2)*(∑ q ∈ group x p l, val x p q))
    (g := fun _ => k) hne (fun l hl =>
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hd _ hl) 2)).trans_lt (C.group_sum hl))
  simpa only [group,sum_const,smul_eq_mul] using this

end Context

end MO461219.OddPower

-- MO461219.Odd.Lengths
namespace MO461219.OddPower

open Finset

variable {x p k q d j : ℕ}

theorem power_base_sq (hj : 2 ≤ j) : (2^j + 1)^2 ≤ 5^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    rw [pow_succ 2, pow_succ 5]
    nlinarith only [ih,Nat.zero_le (2^j)]

theorem base_bound_sq {e : ℕ} (hq : 3 ≤ q) (hj : 2 ≤ j)
    (he : block q e = p^j) (hu : q ≤ 2^j+1) :
    2*p^2 < 3*5^e := by
  have h₁ : q^2 ≤ 5^j := (Nat.pow_le_pow_left hu 2).trans (power_base_sq hj)
  have h₂ : 2*p^j < 3*q^e := by rw [← he];exact block_geometric_bound (by decide) hq e
  have h₃ : 2^j*3^2 ≤ 3^j*2^2 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
    rw [hl,pow_add,pow_add]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) l
    nlinarith only [this]
  have h₄ := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm e 2,pow_mul q] at h₄
  have h₅ := Nat.pow_le_pow_left h₁ e
  rw [← pow_mul 5,mul_comm j e] at h₅
  apply (Nat.pow_lt_pow_iff_left (show j ≠ 0 by omega)).mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm 2 j]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^2)
  nlinarith only [Nat.mul_lt_mul_of_pos_left h₄ (by positivity : 0 < 2^j),
    Nat.mul_le_mul_left (2^j*3^2) h₅,Nat.mul_le_mul_right (5^(e*j)) h₃]

namespace Basic

variable (C : Basic x p)

include C

theorem product_lengths {s : Finset ℕ} (h : s ⊆ lengths x p) :
    2 * ∏ l ∈ s, l < p := by
  have hp := C.three
  have hsub : insert 2 s ⊆ (p-1).primeFactors := by
    intro l hl
    apply Nat.mem_primeFactors.mpr
    rcases mem_insert.mp hl with h₂|hs
    · subst l
      have := Nat.odd_iff.mp C.odd
      exact ⟨Nat.prime_two,by omega,by omega⟩
    · obtain ⟨hlp,_,hd⟩ := C.length_facts (h hs)
      exact ⟨hlp,hd,by omega⟩
  have hdiv := (prod_dvd_prod_of_subset _ _ (fun a => a) hsub).trans (Nat.prod_primeFactors_dvd (p-1))
  have hnot : 2 ∉ s := by
    intro h₂
    have := (C.length_facts (h h₂)).2.1
    omega
  rw [prod_insert hnot] at hdiv
  have := Nat.le_of_dvd (by omega : 0 < p-1) hdiv
  omega

theorem count_lower (hd : ∀ l ∈ lengths x p, d ≤ l) :
    2*d^(lengths x p).card < p := by
  have hle := prod_le_prod (s := lengths x p) (f := fun _ => d) (g := fun i => i)
    (fun _ _ => Nat.zero_le _) hd
  rw [prod_const] at hle
  exact (Nat.mul_le_mul_left 2 hle).trans_lt (C.product_lengths (Subset.refl _))

end Basic

namespace Context

variable (C : Context x p k)

include C

theorem length_cases (hd : d ∈ lengths x p) :
    (p = block 3 (d-1)) ∨ (2*p^2 < 3*5^(d-1)) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨_,h₃,hj,hb,_⟩ := C.pure_info hq
  have hu := pure_base C.side (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1) hb hj
  rw [length,Nat.add_sub_cancel]
  by_cases he : val x p q = 1
  · left
    rw [he,pow_one] at hb hu
    rw [show q = 3 by omega] at hb ⊢
    exact hb.symm
  · right
    exact base_bound_sq h₃ (by omega : 2 ≤ val x p q) hb hu

theorem length_three (hd : 3 ∈ lengths x p) : p = 13 := by
  rcases C.length_cases hd with h|h
  · exact h.trans (by decide)
  · have := C.seven
    norm_num at h
    nlinarith

theorem length_five (hd : 5 ∈ lengths x p) : p = 11 := by
  rcases C.length_cases hd with h|h
  · have he : p = 121 := h.trans (by decide)
    exact False.elim ((by decide : ¬Nat.Prime 121) (he ▸ C.prime))
  · have := C.seven
    norm_num at h
    have hlt : p < 31 := by nlinarith
    have ht : ∀ y : Fin 31, y.val.Prime → 7 ≤ y.val → 5 ∣ y.val-1 → y.val = 11 :=
      by decide +kernel
    exact ht ⟨p,hlt⟩ C.prime C.seven (C.length_info hd).2.2.1

theorem eleven (hne : (lengths x p).Nonempty) : 11 ≤ p := by
  by_contra! hlt
  have hp := C.prime
  have h7 := C.seven
  obtain ⟨l,hl⟩ := hne
  obtain ⟨hlp,h3,hd,_⟩ := C.length_info hl
  have ht : ∀ y : Fin 11, y.val.Prime → 7 ≤ y.val → y.val = 7 := by decide +kernel
  have h : p = 7 := ht ⟨p,hlt⟩ hp h7
  have hd' : l ∣ 6 := by simpa [h] using hd
  have := Nat.le_of_dvd (by decide : 0 < 6) hd'
  have hle : l = 3 := by
    rcases (by omega : l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6) with rfl|rfl|rfl|rfl <;>
      first | rfl | contradiction
  have := C.length_three (hle ▸ hl)
  omega

theorem product_lengths {s : Finset ℕ} (h : s ⊆ lengths x p) :
    2 * ∏ l ∈ s, l < p :=
  C.basic.product_lengths h

theorem count_lower (hd : ∀ l ∈ lengths x p, d ≤ l) :
    2*d^(lengths x p).card < p :=
  C.basic.count_lower hd

theorem count_seven (h : 7 ∈ lengths x p) (hd : ∀ l ∈ lengths x p, 7 ≤ l) :
    (lengths x p).card ≤ 2 := by
  have hu : p ≤ 1093 := by
    rcases C.length_cases h with he|he
    · exact (he.trans (by decide : block 3 (7-1) = 1093)).le
    · norm_num at he
      nlinarith
  by_contra! hg
  have hpred (l : ℕ) (hl : l ∈ (lengths x p).erase 7) : 9 ≤ l := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hl
    have := hd l hm
    have := Nat.odd_iff.mp ((C.length_info hm).1.odd_of_ne_two (by omega))
    omega
  have hi := prod_le_prod (s := (lengths x p).erase 7) (f := fun _ => 9) (g := fun i => i)
    (fun _ _ => Nat.zero_le _) hpred
  rw [prod_const] at hi
  have hsz := card_erase_add_one h
  have hlow := (Nat.pow_le_pow_right (by decide : 0 < 9)
    (show 2 ≤ ((lengths x p).erase 7).card by omega)).trans hi
  have hlo := C.product_lengths (Subset.refl _)
  rw [← mul_prod_erase _ (fun a => a) h] at hlo
  omega

theorem count_eleven (h : 11 ∈ lengths x p) (hd : ∀ l ∈ lengths x p, 11 ≤ l) :
    (lengths x p).card ≤ 3 := by
  have hp := C.prime
  rcases C.length_cases h with he|he
  · have ht : p = 88573 := he.trans (by decide)
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 88573) (by decide) (by decide) : ¬ Nat.Prime 88573) (ht ▸ hp))
  · norm_num at he
    by_contra! hh
    have := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 11)
      (show 4 ≤ (lengths x p).card from hh))).trans_lt (C.count_lower hd)
    nlinarith

end Context

end MO461219.OddPower

-- MO461219.Odd.Count
namespace MO461219.OddPower

open Finset

variable {x p k q d j r : ℕ}

theorem exponential (hr : 5 ≤ r) : 3*9^r ≤ 2*11^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ,pow_succ]
    omega

namespace Context

variable (C : Context x p k)

include C

theorem least_ge (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l) (h7 : 7 ≤ d) :
    2*(lengths x p).card+3 ≤ d := by
  by_cases he : d = 7
  · subst d
    have := C.count_seven h hd
    omega
  obtain ⟨hl,_,_,h3⟩ := C.length_info h
  have hodd := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  have h11 : 11 ≤ d := by
    by_contra! hno
    have he9 : d = 9 := by omega
    exact (by decide : ¬ Nat.Prime 9) (he9 ▸ hl)
  by_contra! hsmall
  let r := (lengths x p).card
  have hh : d ≤ 2*r+1 := by unfold r;omega
  have h5 : 5 ≤ r := by omega
  have ha : 3^d ≤ 3*9^r := by
    rw [show 9=3^2 by decide,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hh
  have hb := C.count_lower (d := 11) (fun l hl => h11.trans (hd l hl))
  exact ((h3.trans_le ha).trans_le (exponential h5)).not_ge hb.le

theorem short (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l) (h7 : d < 7) :
    (lengths x p).card = 1 ∧ (d=3 ∧ p=13 ∨ d=5 ∧ p=11) := by
  obtain ⟨hl,h3,_⟩ := C.length_info h
  have hodd := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  have hpair : d=3 ∧ p=13 ∨ d=5 ∧ p=11 := by
    rcases (by omega : d = 3 ∨ d = 5) with rfl|rfl
    · exact .inl ⟨rfl,C.length_three h⟩
    · exact .inr ⟨rfl,C.length_five h⟩
  have hpos := card_pos.mpr (show (lengths x p).Nonempty from ⟨d,h⟩)
  refine ⟨?_,hpair⟩
  by_contra hh
  have hgt := (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left h3 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < d) (show 2 ≤ (lengths x p).card by omega)))).trans_lt
      (C.count_lower hd)
  omega

theorem count_four (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l)
    (hr : 4 ≤ (lengths x p).card) : 13 ≤ d := by
  have h7 : 7 ≤ d := le_of_not_gt (fun hsmall => by
    have := C.short h hd hsmall
    omega)
  have hge := C.least_ge h hd h7
  have hl := (C.length_info h).1
  have := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  by_contra! hn
  have he : d = 11 := by omega
  subst d
  have := C.count_eleven h hd
  omega

theorem length_three_base (hq : q ∈ pureSet x p) (h₃ : length x q = 3) :
    q = 3 ∧ val x p q = 1 ∧ x.factorization q = 2 := by
  have he : x.factorization q = 2 := by unfold length at h₃;omega
  obtain ⟨_,h3,hj,hb,_⟩ := C.pure_info hq
  have hu := pure_base C.side (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1) hb hj
  have hj1 : val x p q = 1 := by
    by_contra hh
    have hx := base_bound_sq h3 (by omega : 2 ≤ val x p q) hb hu
    rw [he] at hx
    have := C.seven
    nlinarith
  rw [hj1,pow_one] at hu
  exact ⟨by omega,hj1,he⟩

theorem three_sum (h : 3 ∈ lengths x p) :
    (∑ q ∈ pureSet x p, val x p q) = 1 ∧ 3 ≤ k ∧ x = 2*p^k+1 := by
  have hp := C.length_three h
  have hd : ∀ l ∈ lengths x p, 3 ≤ l := fun l hl => (C.length_info hl).2.1
  obtain ⟨hc,_⟩ := C.short h hd (by decide)
  have hl : lengths x p = {3} := card_eq_one.mp hc |>.elim (fun l hl => by
    rw [hl,mem_singleton] at h
    rwa [h])
  obtain ⟨q,hq,he⟩ := mem_image.mp h
  obtain ⟨rfl,hj,h2⟩ := C.length_three_base hq he
  have hset : pureSet x p = {3} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro hq'
      refine (C.length_three_base hq' ?_).1
      have hi : length x q ∈ lengths x p := mem_image_of_mem _ hq'
      rwa [hl,mem_singleton] at hi
    · rintro rfl;exact hq
  have h9 : 9 ∣ x := by
    have := Nat.ordProj_dvd x 3
    rw [h2] at this
    exact this
  have hmod : p^k ≡ 1 [MOD 3] := by
    rw [hp];simpa using (show 13 ≡ 1 [MOD 3] by decide).pow k
  have hx : x = 2*p^k+1 := by
    rcases C.side with hs|hs
    · unfold Nat.ModEq at hmod;omega
    · exact hs
  have hk : 3 ≤ k := by
    have hpos := C.pure_cost hq
    rw [hj,h2] at hpos
    by_contra! hh
    rw [hx,hp] at h9
    rw [show k = 2 by omega] at h9
    contradiction
  rw [hset,sum_singleton,hj]
  exact ⟨rfl,hk,hx⟩

end Context

end MO461219.OddPower

-- MO461219.Surplus
namespace MO461219

open Finset

theorem sigma_radical_bound {m : ℕ} (hm : 0 < m) :
    sigma m * predecessors m ≤ m * radical m := by
  have hprod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have he := prod_le_prod (s := m.primeFactors)
    (f := fun q => block q (m.factorization q) * (q - 1))
    (g := fun q => q ^ m.factorization q * q)
    (fun _ _ => Nat.zero_le _) (by
      intro q hq
      rw [mul_comm, mul_comm _ q]
      exact (block_bound (Nat.prime_of_mem_primeFactors hq).one_lt _).le)
  rwa [prod_mul_distrib,prod_mul_distrib,hprod,← sigma_blocks hm] at he

end MO461219

-- MO461219.Near.Search
namespace MO461219.Near

def step (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 =>
    if Nat.gcd x 2310 == 1 || x == 3 || x == 5 || x == 7 || x == 11 then x
    else step (x+1) t

end MO461219.Near

-- MO461219.Near.Bounds
namespace MO461219.Near

structure Upper (a b S M : ℕ) : Prop where
  pos : 0 < b
  ratio : b * S ≤ a * M

variable {a b c d S M T N : ℕ}

theorem Upper.exact (S : ℕ) (h : 0 < M) : Upper S M S M :=
  ⟨h, by rw [mul_comm]⟩

theorem Upper.mul (h : Upper a b S M) (g : Upper c d T N) :
    Upper (a * c) (b * d) (S * T) (M * N) := by
  refine ⟨mul_pos h.pos g.pos, ?_⟩
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]
  exact Nat.mul_le_mul h.ratio g.ratio

theorem step_le {q x : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hx : x ≤ q) (fuel : ℕ) :
    step x fuel ≤ q := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ f ih =>
    rw [step]
    split
    · exact hx
    next h =>
      apply ih
      by_contra! hgt
      have he : x = q := by omega
      subst x
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      have hd : ¬ q ∣ 2310 := by
        rw [show 2310 = 2 * 3 * 5 * 7 * 11 by decide]
        simp only [hq.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three,
          Nat.dvd_prime Nat.prime_five, Nat.dvd_prime (by decide : Nat.Prime 7),
          Nat.dvd_prime (by decide : Nat.Prime 11)]
        omega
      exact h (.inl (.inl (.inl (.inl (hq.coprime_iff_not_dvd.mpr hd)))))

end MO461219.Near

-- MO461219.Near.Families
namespace MO461219.Near

variable {xs : Bag} {p q e k S M T N : ℕ}

theorem step_ge (x fuel : ℕ) : x ≤ step x fuel := by
  induction fuel generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [step]
    split
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih _)

end MO461219.Near

-- MO461219.Parity
namespace MO461219

open Finset

theorem odd_sigma_square {x : ℕ} (hx : Odd x) (hs : Odd (sigma x)) :
    ∃ y : ℕ, x = y ^ 2 := by
  have hev (q : ℕ) (hq : q ∈ x.primeFactors) : Even (x.factorization q) := by
    obtain ⟨hp,h3,_⟩ := odd_block_facts hx hq
    have hd : block q (x.factorization q) ∣ sigma x := by
      rw [sigma_blocks hx.pos]
      exact dvd_prod_of_mem _ hq
    have hbo := Nat.odd_iff.mp (hs.of_dvd_nat hd)
    have ho : q ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hb := block_at_one ho (x.factorization q)
    unfold Nat.ModEq at hb
    rw [Nat.even_iff]
    omega
  refine ⟨∏ q ∈ x.primeFactors, q ^ (x.factorization q / 2), ?_⟩
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.pos.ne'
  rw [← prod_pow]
  apply hprod.symm.trans
  refine prod_congr rfl fun q hq => ?_
  rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hev q hq))]

theorem four_dvd_of_square {p y : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hd : p ∣ y ^ 2 + 1) :
    4 ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 < p) := ⟨h3⟩
  let z : ZMod p := y
  have h2 : z ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [z] using (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hne : z ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have h4 : z ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, h2]; simp
  have hno : ¬ orderOf z ∣ 2 := fun h =>
    ZMod.neg_one_ne_one (h2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hh : orderOf z = 4 := by
    obtain ⟨a,ha,h⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp
      (orderOf_dvd_of_pow_eq_one h4)
    rw [h] at hno ⊢
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> first | rfl | contradiction
  exact hh ▸ ZMod.orderOf_dvd_card_sub_one hne

theorem odd_square_mod_eight {y : ℕ} (hy : Odd y) : y ^ 2 ≡ 1 [MOD 8] := by
  have ho := Nat.odd_iff.mp hy
  have h : y ≡ y % 8 [MOD 8] := by simp [Nat.ModEq]
  apply (h.pow 2).trans
  rcases (by omega : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7) with h | h | h | h <;>
    rw [h] <;> decide

end MO461219

-- MO461219.PrimeUpper
namespace MO461219

namespace Near

def capN (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => step p 12 * capN (step p 12 + 1) k

def capD (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (step p 12 - 1) * capD (step p 12 + 1) k

end Near

end MO461219

-- MO461219.Quotient
namespace MO461219

open Finset

theorem odd_prime_count {s : Finset ℕ} {P : ℕ} (h : ∀ q ∈ s, q.Prime ∧ 3 ≤ q)
    (hmax : ∀ q ∈ s, q ≤ P) (hk : 6 ≤ s.card) : 2 * s.card + 5 ≤ P := by
  have h17 : 17 ≤ P := by
    by_contra! hsmall
    have hsub : s ⊆ {3,5,7,11,13} := by
      intro q hq
      have ht : ∀ x : Fin 17, x.val.Prime → 3 ≤ x.val →
          x.val ∈ ({3,5,7,11,13} : Finset ℕ) := by decide +kernel
      exact ht ⟨q,by have := hmax q hq; omega⟩ (h q hq).1 (h q hq).2
    have hsz := card_le_card hsub
    rw [show ({3,5,7,11,13} : Finset ℕ).card = 5 by decide] at hsz
    omega
  have h₉ : 9 ∉ s := fun hh => (by decide : ¬Nat.Prime 9) (h _ hh).1
  have h₁₅ : 15 ∉ insert 9 s := by
    simp only [mem_insert]
    rintro (hf|hh)
    · omega
    · exact (by decide : ¬ Nat.Prime 15) (h _ hh).1
  have hodd (q : ℕ) (hq : q ∈ insert 15 (insert 9 s)) :
      q % 2 = 1 ∧ 3 ≤ q ∧ q ≤ P := by
    simp only [mem_insert] at hq
    rcases hq with rfl|rfl|hq
    · omega
    · omega
    obtain ⟨hp,h3⟩ := h q hq
    exact ⟨Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)),h3,hmax _ hq⟩
  have hb : (insert 15 (insert 9 s)).card ≤ (range ((P - 1) / 2)).card := by
    refine card_le_card_of_injOn (fun q => (q-3)/2) ?_ ?_
    · intro q hq
      have := hodd q hq
      rw [mem_coe, mem_range]
      dsimp
      omega
    · intro q hq t ht he
      have := hodd q hq
      have := hodd t ht
      dsimp at he
      omega
  rw [card_range,card_insert_of_notMem h₁₅,card_insert_of_notMem h₉] at hb
  omega

namespace Near

theorem cap_finset {s : Finset ℕ} {p : ℕ} (hp : 3 ≤ p)
    (h : ∀ q ∈ s, p ≤ q ∧ q.Prime) :
    Upper (capN p s.card) (capD p s.card) (∏ q ∈ s, q) (∏ q ∈ s, (q - 1)) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hem | hne
    · subst s; simp only [card_empty, prod_empty]; exact Upper.exact _ (by decide : 0 < 1)
    let q := s.min' hne
    have hq : q ∈ s := s.min'_mem hne
    obtain ⟨h₁,h₂⟩ := h q hq
    let r := step p 12
    have hr : 3 ≤ r := hp.trans (step_ge _ _)
    have hle : r ≤ q := step_le h₂ (hp.trans h₁) h₁ 12
    have ht : ∀ t ∈ s.erase q, r + 1 ≤ t ∧ t.Prime := by
      intro t ht
      obtain ⟨hneq, hin⟩ := mem_erase.mp ht
      have hh : q < t := Nat.lt_of_le_of_ne (s.min'_le t hin) (Ne.symm hneq)
      exact ⟨by omega, (h t hin).2⟩
    have hh := ih _ (erase_ssubset hq) (by omega : 3 ≤ r+1) ht
    have hfrac : Upper r (r-1) q (q-1) := by
      refine ⟨by omega,?_⟩
      nlinarith only [hle,congrArg (q * ·) (Nat.sub_add_cancel (by omega : 1 ≤ r)),
        congrArg (r * ·) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
    rw [← card_erase_add_one hq, capN,capD,← mul_prod_erase _ (fun i => i) hq,
      ← mul_prod_erase _ (fun i => i - 1) hq]
    exact hfrac.mul hh

end Near

theorem odd_product_sq {s : Finset ℕ} (h : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) :
    (∏ q ∈ s, q) ^ 2 ≤ (s.card + 2) * (∏ q ∈ s, (q - 1)) ^ 2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hk : s.card < 6
    · have hc := Near.cap_finset (s := s) (p := 3) le_rfl (fun q hq => (h q hq).symm)
      have hb : ∀ k : Fin 6, Near.capN 3 k.val ^ 2 ≤
          (k.val + 2) * Near.capD 3 k.val ^ 2 := by decide +kernel
      have hi := Nat.pow_le_pow_left hc.ratio 2
      rw [mul_pow,mul_pow] at hi
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hc.pos 2)
      exact hi.trans (by
        have hh := Nat.mul_le_mul_right ((∏ q ∈ s, (q - 1)) ^ 2) (hb ⟨s.card,hk⟩)
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hh)
    have hne : s.Nonempty := card_pos.mp (by omega)
    let p := s.max' hne
    have hp : p ∈ s := s.max'_mem hne
    have hbig : 2 * s.card + 5 ≤ p := odd_prime_count h (fun q hq => s.le_max' q hq) (by omega)
    have ht := ih _ (erase_ssubset hp) (fun q hq => h q (mem_of_mem_erase hq))
    have hstep : ((s.erase p).card + 2) * p ^ 2 ≤ (s.card + 2) * (p - 1) ^ 2 := by
      have hk' : (s.erase p).card + 2 = s.card + 1 := by have := card_erase_add_one hp; omega
      have h₀ : p - 1 + 1 = p := by omega
      have hsq : (p - 1) ^ 2 + 2 * p = p ^ 2 + 1 := by
        nlinarith only [h₀,congrArg (· ^ 2) h₀]
      rw [hk']
      nlinarith only [congrArg (fun z => (s.card+2) * z) hsq,
        Nat.mul_le_mul_left p hbig, Nat.zero_le s.card]
    rw [← prod_erase_mul _ (fun i => i) hp,← prod_erase_mul _ (fun i => i - 1) hp,
      mul_pow, mul_pow]
    apply (Nat.mul_le_mul_right _ ht).trans
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      Nat.mul_le_mul_left ((∏ q ∈ s.erase p, (q - 1)) ^ 2) hstep

end MO461219

-- MO461219.Odd.Tail
namespace MO461219.OddPower

open Finset Near

variable {x p k a b c d N M : ℕ}

theorem upper_trans (h : Upper a b c d) (g : Upper c d N M) :
    Upper a b N M := by
  refine ⟨h.pos, Nat.le_of_mul_le_mul_left ?_ g.pos⟩
  nlinarith only [Nat.mul_le_mul_left b g.ratio,Nat.mul_le_mul_right M h.ratio]

def ratio (a b : ℕ) (s : Finset ℕ) :=
  Upper a b (∏ q ∈ s, q) (∏ q ∈ s, (q-1))

theorem telescope (hb : 3 ≤ b) : Upper (b-1) (b-2) (b*(b^2-1)) ((b-1)*(b^2-2)) := by
  refine ⟨by omega,?_⟩
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hb
  rw [ht,show (3+t)^2-1 = 8+6*t+t^2 by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
    show (3+t)^2-2 = 7+6*t+t^2 by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
    show 3+t-1 = 2+t by omega,show 3+t-2 = 1+t by omega]
  nlinarith only [Nat.zero_le t]

theorem squared (s : Finset ℕ) (hb : 3 ≤ b)
    (hl : ∀ q ∈ s, b ≤ q) (hs : ∀ q ∈ s, ∀ r ∈ s, q < r → q^2 ≤ r) :
    ratio (b-1) (b-2) s := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hz|hne
    · subst s
      simp only [ratio,prod_empty]
      exact ⟨by omega,by omega⟩
    let q := s.min' hne
    have hq : q ∈ s := s.min'_mem hne
    have hqb := hl q hq
    have htail : ∀ r ∈ s.erase q, b^2 ≤ r := by
      intro r hr
      obtain ⟨hne',hr'⟩ := mem_erase.mp hr
      exact (Nat.pow_le_pow_left hqb 2).trans (hs _ hq _ hr'
        (lt_of_le_of_ne (s.min'_le r hr') (Ne.symm hne')))
    have h₁ := ih _ (erase_ssubset hq) (by nlinarith : 3 ≤ b^2) htail
      (fun i hi j hj => hs _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj))
    have h₂ : Upper b (b-1) q (q-1) := by
      refine ⟨by omega, ?_⟩
      nlinarith only [hqb,congrArg (q * ·) (Nat.sub_add_cancel (by omega : 1 ≤ b)),
        congrArg (b * ·) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
    unfold ratio
    rw [← mul_prod_erase _ (fun r => r) hq, ← mul_prod_erase _ (fun r => r-1) hq]
    exact upper_trans (telescope hb) (h₂.mul h₁)

theorem linear_bound {r : ℕ} (hr : r < b) :
    Upper b (b-r) (b^r) ((b-1)^r) := by
  induction r with
  | zero => exact ⟨by omega,by simp⟩
  | succ r ih =>
    have hh := ih (by omega)
    have ht : Upper b (b-(r+1)) (b*b) ((b-r)*(b-1)) := by
      refine ⟨by omega,?_⟩
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
      rw [show b-(r+1) = 1+t by omega, show b-r = 2+t by omega,
        show b-1 = r+1+t by omega,ht]
      nlinarith only [Nat.zero_le (r*t), Nat.zero_le r, Nat.zero_le (r^2)]
    rw [pow_succ,pow_succ]
    exact upper_trans ht (hh.mul (Upper.exact b (by omega : 0 < b-1)))

def tail (x p : ℕ) := (pureSet x p).filter (fun q => p ≤ q)

def mainSet (x p : ℕ) := x.primeFactors \ tail x p

namespace Basic

variable (C : Basic x p)

include C

theorem tail_ratio (hr : (lengths x p).card < p-1) :
    ratio (p-1) (p-1-(lengths x p).card) (tail x p) := by
  let f (l : ℕ) := (tail x p).filter (fun q => length x q = l)
  have hd (l : ℕ) : ratio (p-1) (p-2) (f l) := by
    have h7 := C.three
    apply squared _ (by omega)
    · exact fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2
    intro q hq r hr hqr
    have hm (y : ℕ) (hy : y ∈ f l) : y ∈ group x p l :=
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    obtain ⟨hqp,_,_,hb,_,hl,_⟩ := C.pure_info (mem_filter.mp (hm q hq)).1
    have ht := (C.separate (hm q hq) (hm r hr) hqr).1
    unfold length at hl
    exact (Nat.pow_le_pow_right hqp.pos (show 2 ≤ x.factorization q by omega)).trans
      ((block_strict (show 0 < x.factorization q by omega)).le.trans (hb.le.trans ht))
  have hmap : ∀ q ∈ tail x p, length x q ∈ lengths x p :=
    fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1
  have hprod := prod_le_prod (s := lengths x p)
    (f := fun l => (p-2) * ∏ q ∈ f l, q)
    (g := fun l => (p-1) * ∏ q ∈ f l, (q-1))
    (fun _ _ => Nat.zero_le _) (fun l _ => (hd l).ratio)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at hprod
  unfold f at hprod
  rw [prod_fiberwise_of_maps_to hmap,prod_fiberwise_of_maps_to hmap] at hprod
  have h7 := C.three
  apply upper_trans (linear_bound hr)
  rw [show p-1-1 = p-2 by omega]
  exact ⟨pow_pos (by omega) _,hprod⟩

theorem main_card :
    (mainSet x p).card ≤ (lengths x p).card + (otherSet x p).card := by
  let s := (pureSet x p).filter (fun q => q < p)
  have hsub : mainSet x p ⊆ s ∪ otherSet x p := by
    intro q hq
    simp only [mainSet,mem_sdiff,tail,mem_filter,pureSet] at hq
    simp only [s,otherSet,mem_union,mem_filter,pureSet]
    by_cases ht : extra x p q = 1
    · exact .inl ⟨⟨hq.1,ht⟩,lt_of_not_ge (fun h => hq.2 ⟨⟨hq.1,ht⟩,h⟩)⟩
    · exact .inr ⟨hq.1,ht⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  have hlt (q : ℕ) (hq : q ∈ s) (r : ℕ) (hr : r ∈ s)
      (he : length x q = length x r) (hqr : q < r) : False := by
    obtain ⟨hm,_⟩ := mem_filter.mp hq
    have hsep := (C.separate (mem_filter.mpr ⟨hm,he⟩)
      (mem_filter.mpr ⟨(mem_filter.mp hr).1,rfl⟩) hqr).1
    have hj := (C.pure_info hm).2.2.1
    have := le_self_pow₀ C.prime.one_lt.le hj.ne'
    have := (mem_filter.mp hr).2
    omega
  apply card_le_card_of_injOn (length x)
  · exact fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1
  · intro q hq r hr he
    exact le_antisymm (le_of_not_gt (hlt r hr q hq he.symm)) (le_of_not_gt (hlt q hq r hr he))

end Basic

namespace Context

variable (C : Context x p k)

include C

theorem tail_ratio (hr : (lengths x p).card < p-1) :
    ratio (p-1) (p-1-(lengths x p).card) (tail x p) :=
  C.basic.tail_ratio hr

theorem main_card :
    (mainSet x p).card ≤ (lengths x p).card + (otherSet x p).card :=
  C.basic.main_card

end Context

end MO461219.OddPower

-- MO461219.Odd.Balance
namespace MO461219.OddPower

open Finset Near

variable {x p k q r d t : ℕ}

def extras (x p : ℕ) := ∏ q ∈ otherSet x p, extra x p q

def pureSum (x p : ℕ) := ∑ q ∈ pureSet x p, val x p q

def otherSum (x p : ℕ) := ∑ q ∈ otherSet x p, val x p q

theorem extras_pos (x p : ℕ) : 0 < extras x p :=
  prod_pos (fun _ _ => extra_pos _ _ _)

theorem extra_ge (h : q ∈ otherSet x p) : 2 ≤ extra x p q := by
  have := (mem_filter.mp h).2
  have := extra_pos x p q
  omega

theorem extra_dvd (h : q ∈ otherSet x p) : extra x p q ∣ extras x p :=
  dvd_prod_of_mem _ h

theorem extra_count (x p : ℕ) : 2^(otherSet x p).card ≤ extras x p := by
  have h := prod_le_prod (s := otherSet x p) (f := fun _ => 2) (g := extra x p)
    (fun _ _ => Nat.zero_le _) (fun _ hq => extra_ge hq)
  rwa [prod_const] at h

theorem extras_five (ht : extras x p = 5) : (otherSet x p).card ≤ 1 := by
  have hall (q : ℕ) (hq : q ∈ otherSet x p) : extra x p q = 5 := by
    have := extra_ge hq
    exact (Nat.dvd_prime Nat.prime_five).mp ((extra_dvd hq).trans (dvd_of_eq ht))
      |>.resolve_left (by omega)
  have he := prod_congr (s₁ := otherSet x p) (s₂ := otherSet x p)
    (f := extra x p) (g := fun _ => 5) rfl hall
  rw [prod_const] at he
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp
  rw [← he,pow_one]; exact ht.le

theorem split_sum (x p : ℕ) : pureSum x p + otherSum x p =
    ∑ q ∈ x.primeFactors, val x p q :=
  sum_filter_add_sum_filter_not x.primeFactors (fun q => extra x p q = 1) (val x p)

theorem split_prod (x p : ℕ) : extras x p = ∏ q ∈ x.primeFactors, extra x p q := by
  rw [← prod_filter_mul_prod_filter_not _ (fun q => extra x p q = 1),
    prod_eq_one (fun i hi => (mem_filter.mp hi).2),one_mul]
  rfl

theorem sigma_eq {x : ℕ} (hx : 0 < x) (p : ℕ) :
    sigma x = extras x p * p^(pureSum x p + otherSum x p) := by
  rw [split_sum, split_prod, sigma_blocks hx, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl (fun q _ => block_eq _ _ _)

structure Source (x p k : ℕ) : Prop extends Context x p k where
  divides : p^k ∣ sigma x
  nonempty : (pureSet x p).Nonempty

namespace Source

variable (S : Source x p k)

include S

theorem lengths_ne : (lengths x p).Nonempty := S.nonempty.image _

theorem exponent : k ≤ pureSum x p + otherSum x p := by
  rw [split_sum]
  have h := (S.prime.pow_dvd_iff_le_factorization (sigma_pos S.odd_x.pos).ne').mp S.divides
  rw [supply_eq S.odd_x.pos] at h
  exact h

theorem lower : extras x p * p^k ≤ sigma x := by
  rw [sigma_eq S.odd_x.pos p]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.prime.pos S.exponent)

theorem k_two : 2 ≤ k := by
  obtain ⟨q,hq⟩ := S.nonempty
  obtain ⟨_,_,hj,_,_,he,_⟩ := S.pure_info hq
  unfold length at he
  exact (Nat.mul_le_mul hj (by omega : 2 ≤ x.factorization q)).trans (S.pure_cost hq)

theorem p_lower : 11 ≤ p := S.eleven S.lengths_ne

theorem scale {A B : ℕ} (hB : 0 < B) (hr : (lengths x p).card < p-1)
    (hc : B * (2*p^2+1) * (p-1) ≤ A * p^2 * (p-1-(lengths x p).card)) :
    Upper A B (extras x p * ∏ q ∈ mainSet x p, (q-1)) (∏ q ∈ mainSet x p, q) := by
  let r := (lengths x p).card
  have hpow : p^2 ≤ p^k := Nat.pow_le_pow_right S.prime.pos S.k_two
  have hxp : x ≤ 2*p^k+1 := by have := S.side;unfold Neighbor at this;omega
  have hx : Upper (2*p^2+1) (p^2) x (p^k) := by
    refine ⟨pow_pos S.prime.pos _,?_⟩
    nlinarith only [hpow,Nat.mul_le_mul_left (p^2) hxp]
  have hb : Upper A B ((2*p^2+1)*(p-1)) (p^2*(p-1-r)) :=
    ⟨hB,by simpa only [mul_assoc,r] using hc⟩
  have hu := upper_trans hb (hx.mul (S.tail_ratio hr))
  have hsub : tail x p ⊆ x.primeFactors :=
    fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have hprod := sigma_radical_bound S.odd_x.pos
  unfold radical predecessors at hprod
  rw [← prod_sdiff hsub, ← prod_sdiff hsub (f := fun a => a)] at hprod
  have hle := (Nat.mul_le_mul_right _ S.lower).trans hprod
  have hpos : 0 < ∏ q ∈ tail x p, (q-1) := prod_pos (fun q hq =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (hsub hq)).one_lt)
  refine ⟨hB, Nat.le_of_mul_le_mul_left ?_ (mul_pos (pow_pos S.prime.pos k) hpos)⟩
  unfold mainSet
  nlinarith only [Nat.mul_le_mul_left B hle,
    Nat.mul_le_mul_right (∏ q ∈ x.primeFactors \ tail x p, q) hu.ratio]

end Source

end MO461219.OddPower

-- MO461219.Odd.Bounds
namespace MO461219.OddPower

open Finset Near

variable {x p k r i T A B u v : ℕ}

theorem coefficient (h : A*r + 1 ≤ (A-2*B)*(p-1)) (ha : 2*B ≤ A) (hbp : B ≤ p) :
    B*(2*p^2+1)*(p-1) ≤ A*p^2*(p-1-r) := by
  have ht : A*r+1 + 2*B*(p-1) ≤ A*(p-1) := by
    have hi := congrArg (· * (p-1)) (Nat.sub_add_cancel ha)
    rw [add_mul] at hi
    omega
  have hsub : A*(p-1) ≤ A*(p-1-r)+A*r := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left A (by omega)
  have hB : B * (p-1) ≤ p^2 := (Nat.mul_le_mul (show B ≤ p by exact hbp) (Nat.sub_le p 1)).trans (by rw [sq])
  nlinarith only [hB,Nat.mul_le_mul_right (p^2) (ht.trans hsub)]

theorem count_linear (hr : 3 ≤ r) : 201*r + 100 ≤ 2*9^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    rw [pow_succ]
    omega

theorem extract_sq {s : Finset ℕ} (hb : Upper A B (T*∏ q ∈ s, (q-1)) (∏ q ∈ s, q))
    (hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) (hc : s.card ≤ r+i) :
    (B*T)^2 ≤ A^2*(r+i+2) := by
  have hpos : 0 < ∏ q ∈ s, (q-1) := prod_pos (fun q hq => by have := (hs _ hq).2;omega)
  have h1 := hb.ratio
  rw [← mul_assoc] at h1
  have hi := Nat.pow_le_pow_left h1 2
  rw [mul_pow (B*T),mul_pow A] at hi
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 2)
  rw [mul_assoc (A^2)]
  exact hi.trans (Nat.mul_le_mul_left _ ((odd_product_sq hs).trans
    (Nat.mul_le_mul_right _ (show s.card+2 ≤ r+i+2 by omega))))

theorem extract_cap {s : Finset ℕ} (hb : Upper A B (T*∏ q ∈ s, (q-1)) (∏ q ∈ s, q))
    (hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) :
    B*T*capD 3 s.card ≤ A*capN 3 s.card := by
  have hpos : 0 < ∏ q ∈ s, (q-1) := prod_pos (fun q hq => by have := (hs _ hq).2;omega)
  have hi := cap_finset (p := 3) (s := s) le_rfl (fun q hq => (hs _ hq).symm)
  apply Nat.le_of_mul_le_mul_right _ hpos
  nlinarith only [Nat.mul_le_mul_right (capD 3 s.card) hb.ratio,Nat.mul_le_mul_left A hi.ratio]

theorem small_product (hi : 2^i ≤ T)
    (hs : (4*T)^2 ≤ 9^2 * (1+i+2))
    (hc : ∃ m ≤ 1+i, 4*T*capD 3 m ≤ 9*capN 3 m) : T ≤ 4 := by
  have h1 : i ≤ T := (Nat.lt_two_pow_self (n := i)).le.trans hi
  have h2 : T ≤ 7 := by nlinarith
  have h3 : i ≤ 2 := by
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  obtain ⟨m,hm,h⟩ := hc
  by_contra! h5
  have hn : ∀ l : Fin 4, 9*capN 3 l.val < 4*5*capD 3 l.val := by decide +kernel
  exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h5))).not_ge h

theorem double_product (hi : 2^i ≤ T) (hf : T=5 → i≤1)
    (hs : (10*T)^2 ≤ 21^2 * (2+i+2))
    (hc : ∃ m ≤ 2+i, 10*T*capD 3 m ≤ 21*capN 3 m) : T ≤ 4 := by
  have h1 : i ≤ T := (Nat.lt_two_pow_self (n := i)).le.trans hi
  have h2 : T ≤ 7 := by nlinarith
  have h3 : i ≤ 2 := by
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  have h4 : T ≤ 5 := by nlinarith
  obtain ⟨m,hm,h⟩ := hc
  by_contra! h5
  have := hf (by omega)
  have hn : ∀ l : Fin 4, 21*capN 3 l.val < 10*5*capD 3 l.val := by decide +kernel
  exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h5))).not_ge h

theorem many_product (hi : 2^i ≤ T) (hf : T=5 → i≤1)
    (hs : (100*T)^2 ≤ 201^2 * (r+i+2))
    (hc : ∃ m ≤ r+i, 100*T*capD 3 m ≤ 201*capN 3 m) :
    (r ≤ 3 → T ≤ 4) ∧ (r ≤ 5 → T ≤ 5) ∧
    (T = 7 → 9 ≤ r) ∧ (T = 8 → 10 ≤ r) ∧ (9 ≤ T → 2*T-2 ≤ r ∨ T=9 ∧ 14 ≤ r) := by
  have h1 : i ≤ T := (Nat.lt_two_pow_self (n := i)).le.trans hi
  have h2 : 2*i ≤ T := by
    suffices h : 2*i ≤ 2^i from h.trans hi
    clear * -
    induction i with
    | zero => decide
    | succ i ih =>
      by_cases hi : i = 0
      · subst i;decide
      rw [pow_succ];omega
  have h₈ : T < 8 → i ≤ 2 := by
    intro h
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  have h₁₆ : T < 16 → i ≤ 3 := by
    intro h
    by_contra! hh
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hi
    omega
  obtain ⟨m,hm,h⟩ := hc
  have h5 : r ≤ 5 → T ≤ 5 := by
    intro hr
    have h₇ : T < 8 := by nlinarith
    have := h₈ h₇
    by_contra! h6
    have hn : ∀ l : Fin 8, 201*capN 3 l.val < 100*6*capD 3 l.val := by decide +kernel
    exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 h6))).not_ge h
  refine ⟨?_,h5,?_,?_,?_⟩
  · intro hr
    have := h5 (by omega)
    by_contra! ht
    have := hf (by omega)
    have hn : ∀ l : Fin 5, 201*capN 3 l.val < 100*5*capD 3 l.val := by decide +kernel
    exact ((hn ⟨m,by omega⟩).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 ht))).not_ge h
  · intro ht
    subst T
    have := h₈ (by decide)
    omega
  · intro ht
    subst T
    have := h₁₆ (by decide)
    omega
  · intro ht
    by_cases h₉ : T=9
    · subst T
      have := h₁₆ (by decide)
      right;omega
    left
    by_cases h₁₀ : T = 10
    · subst T
      have := h₁₆ (by decide)
      omega
    have : 11 ≤ T := by omega
    by_contra! hh
    have hrr : r+3 ≤ 2*T := by omega
    nlinarith

structure Limits (r T : ℕ) : Prop where
  three : r ≤ 3 → T ≤ 4
  five : r ≤ 5 → T ≤ 5
  seven : T = 7 → 9 ≤ r
  eight : T = 8 → 10 ≤ r
  nine : 9 ≤ T → 2*T-2 ≤ r ∨ T=9 ∧ 14 ≤ r

theorem small_limit (r : ℕ) (h : T ≤ 4) : Limits r T :=
  ⟨fun _ => h,by omega,by omega,by omega,by omega⟩

namespace Source

variable (S : Source x p k)

include S

theorem limits : Limits (lengths x p).card (extras x p) := by
  let r := (lengths x p).card
  let i := (otherSet x p).card
  let T := extras x p
  let m := (mainSet x p).card
  have hs (q : ℕ) (hq : q ∈ mainSet x p) : q.Prime ∧ 3 ≤ q := by
    obtain ⟨ha,hb,_⟩ := odd_block_facts S.odd_x (mem_sdiff.mp hq).1
    exact ⟨ha,hb⟩
  have hmain : m ≤ r+i := S.main_card
  have hp := S.p_lower
  have hscl (A B : ℕ) (hB : 0 < B) (hab : 2*B ≤ A) (hc : A*r+1 ≤ (A-2*B)*(p-1))
      (hbp : B ≤ p) (hr : r < p-1) :
      (B*T)^2 ≤ A^2*(r+i+2) ∧ ∃ z ≤ r+i, B*T*capD 3 z ≤ A*capN 3 z := by
    have hu := S.scale hB hr (coefficient hc hab hbp)
    exact ⟨extract_sq hu hs hmain, m,hmain,extract_cap hu hs⟩
  have hi : 2^i ≤ T := extra_count _ _
  have hf : T=5 → i≤1 := extras_five
  have hrpos : 0 < r := card_pos.mpr S.lengths_ne
  by_cases h1 : r=1
  · have hu := hscl 9 4 (by decide) (by decide) (by omega) (by omega) (by omega)
    rw [h1] at hu
    exact small_limit _ (small_product hi hu.1 hu.2)
  let d := (lengths x p).min' S.lengths_ne
  have hd : d ∈ lengths x p := min'_mem _ _
  have hmin : ∀ l ∈ lengths x p, d ≤ l := fun l hl => min'_le _ _ hl
  have h7 : 7 ≤ d := by
    by_contra! h
    exact h1 (S.short hd hmin h).1
  have hl : 2*r+3 ≤ d := S.least_ge hd hmin h7
  have hpl : 2*d^r < p := S.count_lower hmin
  by_cases h2 : r=2
  · have hge : 2*7^2 < p := by
      rw [h2] at hpl
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h7 2)).trans_lt hpl
    have hu := hscl 21 10 (by decide) (by decide) (by omega) (by omega) (by omega)
    rw [h2] at hu
    exact small_limit _ (double_product hi hf hu.1 hu.2)
  have hr3 : 3 ≤ r := by omega
  have h9 : 9 ≤ d := by omega
  have ht := ((count_linear hr3).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 r))).trans_lt hpl
  have hu := hscl 201 100 (by decide) (by decide) (by omega) (by omega) (by omega)
  obtain ⟨ha,hb,hc,hd,he⟩ := many_product hi hf hu.1 hu.2
  exact ⟨ha,hb,hc,hd,he⟩

end Source

end MO461219.OddPower

-- MO461219.Odd.Impure
namespace MO461219.OddPower

open Finset

variable {a b c q k e t x j p : ℕ}

theorem power_diff (ha : a ≤ q) (hb : q ≤ a+b) (e : ℕ) :
    q^e * q ≤ a^e * q + e*b*q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hlo := Nat.pow_le_pow_left ha e
    rw [pow_succ q, pow_succ a]
    nlinarith only [Nat.mul_le_mul_right q ih, Nat.mul_le_mul_right (a^e*q) hb,
      Nat.mul_le_mul_right (b*q) hlo]

theorem double_power (hq : 0 < q) (hb : q ≤ a+b) (he : 2*e*b ≤ a) :
    q^e ≤ 2*a^e := by
  rcases le_total q a with ha|ha
  · exact (Nat.pow_le_pow_left ha e).trans (by omega)
  apply Nat.le_of_mul_le_mul_right _ hq
  nlinarith only [power_diff ha hb e,Nat.mul_le_mul_right (q^e) (he.trans ha)]

theorem little_term (ht : 2 ≤ t) (hk : 2 ≤ k) (hj : j < k) (he : e+1 ≤ t) :
    2*e*2^j ≤ t^k := by
  have hl : e*2^k ≤ t^k := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hk
    rw [hu,pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (by nlinarith [sq_nonneg (t-2 : ℤ)]) (Nat.pow_le_pow_left ht u)
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ'] at hi
  nlinarith only [Nat.mul_le_mul_left e hi,hl]

theorem impure_power (ht : 2 ≤ t) (hk : 2 ≤ k) (hj : j < k) (he : e+1 ≤ t)
    (hq : 3 ≤ q) (hbase : q ≤ 2^j + t^k) (hb : block q e = t*p^j) :
    p^j ≤ (t^k)^(t-1) := by
  by_cases h2 : t = 2
  · subst t
    have he' : e ≠ 0 := by
      intro hz
      rw [hz,show block q 0 = 1 by simp [block]] at hb
      omega
    rw [show e=1 by omega,show block q 1 = q+1 by simp [block,sum_range_succ,add_comm]] at hb
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
    rw [show 2-1=1 by decide,pow_one]
    omega
  have hpow := double_power (by omega : 0 < q) (hbase.trans_eq (Nat.add_comm _ _))
    (little_term ht hk hj he)
  have hsum := block_geometric_bound (by decide : 2 ≤ 3) hq e
  rw [hb] at hsum
  have ht3 := Nat.mul_le_mul_right (p^j) (show 3 ≤ t by omega)
  have h₁ : p^j ≤ (t^k)^e := by omega
  exact h₁.trans (Nat.pow_le_pow_right (pow_pos (by omega) _) (by omega))

theorem four_length (hp : p.Prime) (ho : Odd p) (hqo : Odd q) (hq : 3 ≤ q)
    (he : 0 < e) (ht : rest p (block q e) = 4) : e = 1 := by
  have hi := length_le_rest hp ho hq he (by omega : rest p (block q e) ≠ 1)
  have hv := part_rest p (block q e)
  rw [ht] at hv
  have h2 : 2 ∣ block q e := by omega
  have hmod := block_at_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp hqo) e
  have hlen := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h2.modEq_zero_nat)
  by_contra hno
  have he3 : e = 3 := by omega
  subst e
  have hf : block q 3 = (q+1)*(q^2+1) := by
    rw [block_odd_index q 1,show block (q^2) 1 = q^2+1 by simp [block,sum_range_succ,add_comm]]
  rw [hf,rest_mul] at ht
  have heven (y : ℕ) (hy : Odd y) : 2 ≤ rest p (y+1) := by
    have hd : 2 ∣ y+1 := by have := Nat.odd_iff.mp hy;omega
    rw [← part_rest p (y+1)] at hd
    have hr := (Nat.prime_two.dvd_mul.mp hd).resolve_left
      (show ¬ 2 ∣ part p (y+1) from (ho.pow).not_two_dvd_nat)
    exact Nat.le_of_dvd (rest_pos _ (by omega)) hr
  have hL := heven q hqo
  have hR := heven (q^2) hqo.pow
  by_cases hpq : p ∣ q+1
  · have hn : ¬p ∣ q^2+1 := by
      intro hd
      have h₂ : p ∣ q^2-1 := by
        rw [show q^2-1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1]
        exact dvd_mul_of_dvd_left hpq _
      have h := Nat.dvd_sub hd h₂
      rw [show q^2+1-(q^2-1)=2 by have := Nat.one_le_pow 2 q (by omega);omega] at h
      exact ho.not_two_dvd_nat (by
        rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h])
    have hr : rest p (q^2+1) = q^2+1 := by simp [rest,part,Nat.factorization_eq_zero_of_not_dvd hn]
    rw [hr] at ht
    nlinarith only [ht,Nat.mul_le_mul hL (show 10 ≤ q^2+1 by nlinarith)]
  · have hl : rest p (q+1) = q+1 := by simp [rest,part,Nat.factorization_eq_zero_of_not_dvd hpq]
    rw [hl] at ht
    nlinarith only [ht,Nat.mul_le_mul (show 4 ≤ q+1 by omega) hR]

namespace Source

variable (S : Source x p k)

include S

theorem impure_info (h : q ∈ otherSet x p) :
    3 ≤ q ∧ val x p q < k ∧ q ≤ 2^(val x p q)+(extra x p q)^k ∧
      x.factorization q + 1 ≤ extra x p q := by
  obtain ⟨r,hr⟩ := S.nonempty
  obtain ⟨hrp,h3,_⟩ := S.pure_info hr
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨hqp,hq,he⟩ := odd_block_facts S.odd_x hm
  have hne : r ≠ q := by
    rintro rfl
    exact ht (mem_filter.mp hr).2
  have hd := (((Nat.coprime_primes hrp hqp).mpr hne).pow_right (x.factorization q)
    ).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1)
      (Nat.ordProj_dvd _ _)
  have hx : x ≤ 2*p^k+1 := by have := S.side;unfold Neighbor at this;omega
  have hL := (Nat.mul_le_mul_right _ h3).trans (Nat.le_of_dvd S.odd_x.pos hd)
  have hsum := block_geometric_bound (by decide : 2 ≤ 3) hq (x.factorization q)
  rw [block_eq x p q] at hsum
  have hcost := Nat.mul_le_mul_right (p^(val x p q)) (extra_ge h)
  have hj : val x p q < k := by
    apply (Nat.pow_lt_pow_iff_right S.prime.one_lt).mp
    have := one_lt_pow₀ S.prime.one_lt S.pos.ne'
    omega
  have hneq := (Nat.pow_lt_pow_right (by decide : 1 < 2) hj).trans_le
    (Nat.pow_le_pow_left (extra_ge h) k)
  exact ⟨hq,hj,(base_mod S.side (Nat.dvd_of_mem_primeFactors hm) (block_eq x p q)).size hneq.ne,
    length_le_rest S.prime S.odd hq he ht⟩

theorem impure_all : p^(otherSum x p) ≤ ((extras x p)^(extras x p-1))^k := by
  rw [otherSum, ← prod_pow_eq_pow_sum,extras,← prod_pow,← prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro q hq
  obtain ⟨h3,hj,hbase,he⟩ := S.impure_info hq
  have hi := impure_power (extra_ge hq) S.k_two hj he h3 hbase (block_eq x p q)
  rw [← pow_mul, mul_comm k, pow_mul] at hi
  exact hi.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (extra_pos _ _ _)
    (Nat.sub_le_sub_right (Nat.le_of_dvd (extras_pos _ _) (extra_dvd hq)) 1)) k)

theorem impure_four (ht : extras x p = 4) : p^(otherSum x p) ≤ 4^k := by
  rw [otherSum, ← prod_pow_eq_pow_sum, ← ht,extras, ← prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro q hq
  obtain ⟨h3,hj,hbase,hlen⟩ := S.impure_info hq
  obtain ⟨hm,hn⟩ := mem_filter.mp hq
  have ht2 := extra_ge hq
  have hd : extra x p q ∣ 4 := ht ▸ extra_dvd hq
  have he : x.factorization q = 1 := by
    obtain ⟨hqp,_,he⟩ := odd_block_facts S.odd_x hm
    have h2 : extra x p q = 2 ∨ extra x p q = 4 := by
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      rcases (by omega : extra x p q = 2 ∨ extra x p q = 3 ∨ extra x p q = 4)
        with ha|ha|ha
      · exact .inl ha
      · rw [ha] at hd;contradiction
      · exact .inr ha
    rcases h2 with h|h
    · omega
    exact four_length S.prime S.odd (hqp.odd_of_ne_two (by omega)) h3 he h
  have hb := block_eq x p q
  rw [he,show block q 1 = q+1 by simp [block,sum_range_succ,add_comm]] at hb
  have hi := (Nat.pow_lt_pow_right (by decide : 1 < 2) hj).trans_le (Nat.pow_le_pow_left ht2 k)
  have := Nat.mul_le_mul_right (p^(val x p q)) ht2
  omega

end Source

end MO461219.OddPower

-- MO461219.Odd.Final
namespace MO461219.OddPower

open Finset

variable {x p k d r T B : ℕ}

theorem large_base (hlim : Limits r T) (hd : 2*r+3 ≤ d) (ht : 7 ≤ T) :
    (T^(T-1))^2 ≤ 2*d^r := by
  by_cases h7 : T=7
  · subst T
    have hr := hlim.seven rfl
    exact le_trans (by decide : (7^(7-1))^2 ≤ 2*21^9) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : 21 ≤ d) _).trans (Nat.pow_le_pow_right (by omega) hr)))
  by_cases h8 : T=8
  · subst T
    have hr := hlim.eight rfl
    exact le_trans (by decide : (8^(8-1))^2 ≤ 2*23^10) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : 23 ≤ d) _).trans (Nat.pow_le_pow_right (by omega) hr)))
  rcases hlim.nine (by omega) with hr | ⟨rfl,hr⟩
  · rw [← pow_mul]
    exact ((Nat.pow_le_pow_left (show T ≤ d by omega) _).trans (Nat.pow_le_pow_right
      (by omega : 0 < d) (by omega : (T-1)*2 ≤ r))).trans (by omega)
  · exact le_trans (by decide : (9^(9-1))^2 ≤ 2*31^14) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : 31 ≤ d) _).trans (Nat.pow_le_pow_right (by omega) hr)))

namespace Source

variable (S : Source x p k)

include S

theorem conflict {a b : ℕ} (hB : p^(otherSum x p) ≤ B^k)
    (hP : a*pureSum x p + b*k ≤ a*k) (hbig : B^a < p^b) : False := by
  have hi := Nat.mul_le_mul_left a S.exponent
  have hl : b*k ≤ otherSum x p*a := by
    rw [mul_add] at hi
    rw [mul_comm (otherSum x p)]
    omega
  have h₁ := Nat.pow_le_pow_right S.prime.pos hl
  rw [pow_mul,pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_left hB a
  rw [← pow_mul B,mul_comm k a,pow_mul] at h₂
  exact (h₁.trans h₂).not_gt (Nat.pow_lt_pow_left hbig S.pos.ne')

theorem three_parity (ht : extras x p = 3) : x+1 = 2*p^k ∧ 4 ∣ p-1 := by
  have hodd : Odd (sigma x) := by
    rw [sigma_eq S.odd_x.pos p,ht]
    exact (by decide : Odd 3).mul S.odd.pow
  obtain ⟨y,hy⟩ := odd_sigma_square S.odd_x hodd
  have hs : x+1 = 2*p^k := by
    rcases S.side with hs|hs
    · exact hs
    have ho : Odd y := by
      apply Nat.odd_iff.mpr
      have := Nat.odd_iff.mp S.odd_x
      by_contra hno
      have hd : 2 ∣ y := by omega
      have : 2 ∣ y^2 := hd.trans (dvd_pow_self _ (by decide))
      omega
    have := odd_square_mod_eight ho
    have := Nat.odd_iff.mp (S.odd.pow (n := k))
    unfold Nat.ModEq at *
    omega
  have hd : p ∣ y^2+1 := by
    rw [← hy,hs];exact dvd_mul_of_dvd_right (dvd_pow_self _ S.pos.ne') _
  exact ⟨hs,four_dvd_of_square S.prime (by have := S.seven;omega) hd⟩

theorem short_impossible (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l)
    (hs : d < 7) : False := by
  obtain ⟨hc,hpair⟩ := S.short h hd hs
  have ht := S.limits.three (by omega)
  have hP : 3*pureSum x p ≤ k := by
    rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩
    · obtain ⟨he,hk,_⟩ := S.three_sum h
      unfold pureSum; omega
    · have := S.pure_sum S.lengths_ne hd
      rw [hc,one_mul] at this
      exact this.le
  have hB : p^(otherSum x p) ≤ 4^k := by
    rcases (by omega : extras x p ≤ 2 ∨ extras x p = 3 ∨ extras x p = 4) with h₂|h₃|h₄
    · refine S.impure_all.trans (Nat.pow_le_pow_left ?_ _)
      have hn := extras_pos x p
      rcases (by omega : extras x p = 1 ∨ extras x p = 2) with hv|hv <;> rw [hv] <;> decide
    · obtain ⟨hx,h4⟩ := S.three_parity h₃
      rcases hpair with ⟨rfl,hp⟩|⟨_,hp⟩
      · have := (S.three_sum h).2.2
        omega
      · omega
    · exact S.impure_four h₄
  exact S.conflict (a := 3) (b := 2) hB (by omega)
    (lt_of_lt_of_le (by decide : 4^3 < 11^2) (Nat.pow_le_pow_left S.p_lower _))

theorem one_impossible (hd : ∀ l ∈ lengths x p, d ≤ l) (h7 : 7 ≤ d)
    (hr : (lengths x p).card = 1) : False := by
  have hi := S.pure_sum S.lengths_ne (d := 7) (fun l hl => h7.trans (hd l hl))
  rw [hr, one_mul] at hi
  have hP : 5*pureSum x p < k := hi
  have hp := S.count_lower (d := 7) (fun l hl => h7.trans (hd l hl))
  rw [hr,pow_one] at hp
  have h17 : 17 ≤ p := by
    have hl := S.prime
    by_contra! hn
    rcases (by omega : p=15 ∨ p=16) with rfl|rfl <;> contradiction
  have ht := S.limits.three (by omega)
  have hB : p^(otherSum x p) ≤ 9^k := by
    by_cases h4 : extras x p = 4
    · exact (S.impure_four h4).trans (Nat.pow_le_pow_left (by decide) _)
    refine S.impure_all.trans (Nat.pow_le_pow_left ?_ _)
    exact (Nat.pow_le_pow_left (show extras x p ≤ 3 by omega) _).trans
      (Nat.pow_le_pow_right (by decide) (show extras x p - 1 ≤ 2 by omega))
  exact S.conflict (a := 5) (b := 4) hB (by omega)
    (lt_of_lt_of_le (by decide : 9^5 < 17^4) (Nat.pow_le_pow_left h17 _))

theorem many_impossible (h : d ∈ lengths x p) (hd : ∀ l ∈ lengths x p, d ≤ l)
    (h7 : 7 ≤ d) (hr : 2 ≤ (lengths x p).card) : False := by
  let r := (lengths x p).card
  let T := extras x p
  have hl : Limits r T := S.limits
  have hr2 : 2 ≤ r := hr
  have hge : 2*r+3 ≤ d := S.least_ge h hd h7
  have hp : 2*d^r < p := S.count_lower hd
  have hP : 2*pureSum x p < k := by
    have hi := S.pure_sum S.lengths_ne (d := 2*r+2) (fun l hh => by have := hd l hh;omega)
    rw [Nat.add_sub_cancel] at hi
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    unfold pureSum
    rw [← mul_assoc, mul_comm r 2]
    exact hi
  have aux (B : ℕ) (hB : p^(otherSum x p) ≤ B^k) (hb : B^2 ≤ 2*d^r) : False :=
    S.conflict (a := 2) (b := 1) hB (by omega) (by rw [pow_one];exact hb.trans_lt hp)
  by_cases hs : T ≤ 4
  · have hB : p^(otherSum x p) ≤ 9^k := by
      by_cases h4 : T = 4
      · exact (S.impure_four h4).trans (Nat.pow_le_pow_left (by decide) _)
      refine S.impure_all.trans (Nat.pow_le_pow_left ?_ _)
      exact (Nat.pow_le_pow_left (show T ≤ 3 by omega) _).trans
        (Nat.pow_le_pow_right (by decide) (show T - 1 ≤ 2 by omega))
    exact aux 9 hB (le_trans (by decide : 9^2 ≤ 2*7^2) (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left h7 _).trans (Nat.pow_le_pow_right (by omega) hr2))))
  have hB : p^(otherSum x p) ≤ (T^(T-1))^k := S.impure_all
  by_cases ht : 7 ≤ T
  · exact aux _ hB (large_base hl hge ht)
  have hr4 : 4 ≤ r := by
    by_contra! hn
    exact hs (hl.three (by omega))
  have h13 : 13 ≤ d := S.count_four h hd hr4
  rcases (by omega : T = 5 ∨ T = 6) with h5|h6
  · rw [h5] at hB
    by_cases hh : r=4
    · have hi : (13-2)*pureSum x p < r*k :=
        S.pure_sum S.lengths_ne (fun l hh => h13.trans (hd l hh))
      rw [hh] at hi hp
      have hb := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h13 4)).trans_lt hp
      exact S.conflict (a := 11) (b := 7) hB (by omega) (lt_of_lt_of_le
        (by decide +kernel : (5^(5-1))^11 < (2*13^4)^7) (Nat.pow_le_pow_left hb.le _))
    exact aux _ hB (le_trans (by decide +kernel : (5^(5-1))^2 ≤ 2*13^5)
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h13 _).trans (Nat.pow_le_pow_right
        (by omega) (by omega : 5 ≤ r)))))
  · rw [h6] at hB
    have hr6 : 6 ≤ r := by
      by_contra! hn
      have := hl.five (by omega)
      omega
    have h15 : 15 ≤ d := by omega
    by_cases hh : r=6
    · have hi : (15-2)*pureSum x p < r*k :=
        S.pure_sum S.lengths_ne (fun l hh => h15.trans (hd l hh))
      rw [hh] at hi hp
      have hb := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h15 6)).trans_lt hp
      exact S.conflict (a := 13) (b := 7) hB (by omega) (lt_of_lt_of_le
        (by decide +kernel : (6^(6-1))^13 < (2*15^6)^7) (Nat.pow_le_pow_left hb.le _))
    exact aux _ hB (le_trans (by decide +kernel : (6^(6-1))^2 ≤ 2*15^7)
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h15 _).trans (Nat.pow_le_pow_right
        (by omega) (by omega : 7 ≤ r)))))

theorem impossible : False := by
  let d := (lengths x p).min' S.lengths_ne
  have h : d ∈ lengths x p := min'_mem _ _
  have hd : ∀ l ∈ lengths x p, d ≤ l := fun l hl => min'_le _ _ hl
  by_cases h7 : 7 ≤ d
  · have hr := card_pos.mpr S.lengths_ne
    by_cases hr1 : (lengths x p).card = 1
    · exact S.one_impossible hd h7 hr1
    · exact S.many_impossible h hd h7 (by omega)
  · exact S.short_impossible h hd (by omega)

end Source

end MO461219.OddPower

-- MO461219.AllPrimePowers
namespace MO461219

open Finset OddPower

theorem odd_neighbor {x p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hs : x + 1 = 2*p^k ∨ x = 2*p^k + 1) (hd : p^k ∣ sigma x) :
    (2*p^k-1).Prime := by
  by_contra hc
  have hne := one_lt_pow₀ hp.one_lt hk.ne'
  have hx : Odd x := Nat.odd_iff.mpr (by omega)
  have h5 : 5 ≤ p^k := by
    have := Nat.odd_iff.mp (ho.pow (n := k))
    by_contra! hn
    rw [show p^k = 3 by omega] at hc
    exact hc Nat.prime_five
  obtain ⟨q,hq,hb⟩ := needs_pure hp ho h5 hs hc hd
  obtain ⟨hqp,h3,he⟩ := odd_block_facts hx hq
  have ht : extra x p q = 1 := by
    unfold extra rest
    rw [hb]
    exact Nat.div_self (block_pos q _)
  obtain ⟨hl,hl3,hpred⟩ := prime_length hp ho h3 (hqp.odd_of_ne_two (by omega)) he ht
  have h7 : 7 ≤ p := by
    have := Nat.odd_iff.mp ho
    have := hp.two_le
    have hh := Nat.le_of_dvd (by omega : 0 < p-1) hpred
    have := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
    by_contra! hn
    rw [show x.factorization q+1 = 3 by omega] at hpred
    omega
  exact (show Source x p k from ⟨⟨hp,ho,h7,hk,hs⟩,hd,⟨q,mem_filter.mpr ⟨hq,ht⟩⟩⟩).impossible

end MO461219

theorem OMA.solution : OMA.R_mo_461219_R2_H1_R1.H1 := by
  intro q k hq h2 hk l u budget _
  have hn := one_lt_pow₀ hq.one_lt (show k ≠ 0 by omega)
  have pick : k ≤ l.factorization q ∨ k ≤ u.factorization q := by omega
  rcases pick with hl | hu
  · apply MO461219.odd_neighbor (x := 2*q^k-1) hq (hq.odd_of_ne_two h2) (by omega) (.inl (by omega))
    have hpos : 0 < ArithmeticFunction.sigma 1 (2*q^k-1) := ArithmeticFunction.sigma_pos_iff.mpr (by omega)
    rw [MO461219.sigma, ← ArithmeticFunction.sigma_one_apply]
    exact (hq.pow_dvd_iff_le_factorization hpos.ne').mpr hl
  · apply MO461219.odd_neighbor (x := 2*q^k+1) hq (hq.odd_of_ne_two h2) (by omega) (.inr rfl)
    have hpos : 0 < ArithmeticFunction.sigma 1 (2*q^k+1) := ArithmeticFunction.sigma_pos_iff.mpr (by omega)
    rw [MO461219.sigma, ← ArithmeticFunction.sigma_one_apply]
    exact (hq.pow_dvd_iff_le_factorization hpos.ne').mpr hu
