import OMAReductions.R_mo_461219_R2_H2_R2

-- Credit: @jdehorty
-- Adapted from Justin Dehorty, Lean proofs for MathOverflow 461219, v0.1
-- https://doi.org/10.5281/zenodo.25229233 (Apache-2.0)
-- Reading notes: https://doi.org/10.5281/zenodo.25229248
-- Proof development and formalization with OpenAI Codex.

-- MO461219.Statement
namespace MO461219

def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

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
    sigma (4 * n ^ 2 - 1) = sigma (2 * n - 1) * sigma (2 * n + 1) := by
  have hf : 4 * n ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by
    calc
      4 * n ^ 2 - 1 = (2 * n) ^ 2 - 1 ^ 2 := by
        rw [one_pow, show 4 * n ^ 2 = (2 * n) ^ 2 by ring]
      _ = (2 * n - 1) * (2 * n + 1) := by rw [Nat.sq_sub_sq, Nat.mul_comm]
  rw [hf]
  exact (neighbors_coprime hn).sum_divisors_mul

end MO461219

-- MO461219.Valuations
namespace MO461219

open Finset

def Covered (n : ℕ) : Prop :=
  n * (2 * n).totient ∣ sigma (2 * n - 1) * sigma (2 * n + 1)

def block (q e : ℕ) : ℕ := ∑ i ∈ range (e + 1), q ^ i

theorem block_pos (q e : ℕ) : 0 < block q e :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

theorem sigma_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) : sigma (q ^ e) = block q e := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_one_apply_prime_pow hq

theorem sigma_prime {q : ℕ} (hq : q.Prime) : sigma q = q + 1 := by
  simpa [block, sum_range_succ, add_comm] using sigma_prime_pow hq 1

theorem sigma_blocks {m : ℕ} (hm : 0 < m) :
    sigma m = ∏ q ∈ m.primeFactors, block q (m.factorization q) :=
  Nat.sum_divisors hm.ne'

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

theorem block_at_one {q d : ℕ} (h : q ≡ 1 [MOD d]) (e : ℕ) :
    block q e ≡ e + 1 [MOD d] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [one_pow] using ih.add (h.pow (e + 1))

end MO461219

-- MO461219.TwoPart
namespace MO461219

open Finset

def twoPart (x : ℕ) := 2 ^ x.factorization 2

theorem twoPart_pos (x : ℕ) : 0 < twoPart x := Nat.ordProj_pos x 2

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

theorem sigma_lower {x : ℕ} (hx : 1 < x) : x + 1 ≤ sigma x := by
  have h1 : 1 ∈ x.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hx⟩
  have hs := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h1
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem sigma_strict {x : ℕ} (hx : 1 < x) (hc : ¬x.Prime) : x + 1 < sigma x := by
  have h := sigma_lower hx
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h ⊢
  rw [← Nat.sum_properDivisors_eq_one_iff_prime] at hc
  omega

end MO461219

-- MO461219.OddPart
namespace MO461219

open Finset

theorem block_mod_base {q e : ℕ} : block q e ≡ 1 [MOD q] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [add_zero] using ih.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self q (by omega : e + 1 ≠ 0)))

end MO461219

-- MO461219.Completion
namespace MO461219

theorem prime_upper_iff {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime) :
    Covered n ↔ ∃ K : ℕ, 2 * sigma (2 * n - 1) = n * K ∧
      (2 * n).totient ∣ K * (n + 1) := by
  rw [Covered, sigma_prime hu,
    show sigma (2 * n - 1) * (2 * n + 1 + 1) =
      2 * sigma (2 * n - 1) * (n + 1) by ring]
  have hn' : 0 < n := by omega
  constructor
  · intro h
    have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨K, hK⟩ := hc.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) h)
    rw [hK, mul_assoc n K, Nat.mul_dvd_mul_iff_left hn'] at h
    exact ⟨K, hK, h⟩
  · rintro ⟨K, hK, h⟩
    rwa [hK, mul_assoc n K, Nat.mul_dvd_mul_iff_left hn']

end MO461219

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

abbrev Bag := List (ℕ × ℕ)

def addPair (q w : ℕ) : Bag → Bag
  | [] => [(q,w)]
  | ((r,z) :: xs) =>
    if q*w ≤ r*z then (q,w) :: (r,z) :: xs else (r,z) :: addPair q w xs

def step (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 =>
    if Nat.gcd x 2310 == 1 || x == 3 || x == 5 || x == 7 || x == 11 then x
    else step (x+1) t

def bump (p a b : ℕ) := step (max p ((a-3)/(2*b-a)+1)) 12

def sig (q w : ℕ) := w+(w-1)/(q-1)

def slo : Bag → ℕ
 | [] => 1
 | (q,w)::xs => sig q w * slo xs

def mlo : Bag → ℕ
 | [] => 1
 | (_,w)::xs => w * mlo xs

def shi : Bag → ℕ
 | [] => 1
 | (q,_)::xs => q * shi xs

def mhi : Bag → ℕ
 | [] => 1
 | (q,_)::xs => (q-1) * mhi xs

def chooseP (p k : ℕ) : Bag → Bool
 | [] => true
 | (q,w)::_ => decide ((if k == 1 then p*p else p) ≤ q*w)

def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bag → Bool
 | 0,_,_,_,_,_ => false
 | fuel+1,L,M,p,k,xs =>
   let a := L*slo xs
   let b := M*mlo xs
   if (decide (2*b+2 < a)) || (k != 0 && decide (2*b ≤ a) && decide (2 < a)) then true
   else
    let r := if k == 0 then p else bump p a b
    if L*shi xs*r^k ≤ 2*M*mhi xs*(r-1)^k then true
    else if k != 0 && chooseP r k xs then
      check fuel L M (r+1) k xs && check fuel L M (r+1) (k-1) (addPair r r xs)
    else
      match xs with
      | [] => false
      | (q,w)::ys =>
        check fuel (L*sig q w) (M*w) r k ys && check fuel L M r k (addPair q (w*q) ys)

end MO461219.Near

-- MO461219.Near.Bounds
namespace MO461219.Near

structure Lower (a b S M : ℕ) : Prop where
  pos : 0 < b
  size : b ≤ M
  ratio : a * M ≤ b * S

structure Upper (a b S M : ℕ) : Prop where
  pos : 0 < b
  ratio : b * S ≤ a * M

variable {a b c d S M T N : ℕ}

theorem Lower.exact (S : ℕ) (h : 0 < M) : Lower S M S M :=
  ⟨h, le_rfl, by rw [mul_comm]⟩

theorem Upper.exact (S : ℕ) (h : 0 < M) : Upper S M S M :=
  ⟨h, by rw [mul_comm]⟩

theorem Lower.mul (h : Lower a b S M) (g : Lower c d T N) :
    Lower (a * c) (b * d) (S * T) (M * N) := by
  refine ⟨mul_pos h.pos g.pos, Nat.mul_le_mul h.size g.size, ?_⟩
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]
  exact Nat.mul_le_mul h.ratio g.ratio

theorem Upper.mul (h : Upper a b S M) (g : Upper c d T N) :
    Upper (a * c) (b * d) (S * T) (M * N) := by
  refine ⟨mul_pos h.pos g.pos, ?_⟩
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]
  exact Nat.mul_le_mul h.ratio g.ratio

theorem Lower.bound (h : Lower a b S M) (he : S = 2 * M + 2) : a ≤ 2 * b + 2 := by
  apply Nat.le_of_mul_le_mul_right _ (h.pos.trans_le h.size)
  nlinarith only [h.ratio, h.size, congrArg (b * ·) he]

theorem Upper.bound (h : Upper a b S M) (he : S = 2 * M + 2) : 2 * b < a := by
  apply Nat.lt_of_mul_lt_mul_right (a := M)
  nlinarith only [h.ratio, h.pos, congrArg (b * ·) he]

theorem block_succ (q e : ℕ) : block q (e + 1) = q * block q e + 1 := by
  rw [block, Finset.sum_range_succ', block, Finset.mul_sum]
  simp only [pow_succ', pow_zero]

theorem block_formula {q : ℕ} (hq : 1 < q) (e : ℕ) :
    sig q (q ^ e) = block q e := by
  cases e with
  | zero => simp [sig, block]
  | succ e =>
    have h₁ := block_identity hq.le e
    have h₂ : q ^ (e + 1) - 1 = (q - 1) * block q e := by omega
    rw [sig, Nat.div_eq_of_eq_mul_right (Nat.sub_pos_of_lt hq) h₂,
      show block q (e + 1) = block q e + q ^ (e + 1) from Finset.sum_range_succ _ _, add_comm]

theorem lower_block {q i e : ℕ} (hq : 1 < q) (hle : i ≤ e) :
    Lower (block q i) (q ^ i) (block q e) (q ^ e) := by
  refine ⟨pow_pos (by omega) _, Nat.pow_le_pow_right (by omega) hle, ?_⟩
  induction e, hle using Nat.le_induction with
  | base => rw [mul_comm]
  | succ e _ ih =>
    rw [block_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right q ih, Nat.zero_le (q ^ i)]

theorem upper_block {q x : ℕ} (hx : 1 < x) (hq : x ≤ q) (e : ℕ) :
    Upper x (x - 1) (block q e) (q ^ e) :=
  ⟨Nat.sub_pos_of_lt hx, (block_geometric_bound hx hq e).le⟩

theorem next_bound {q : ℕ} (h : a * (q + 1) ≤ 2 * (b * q) + 2)
    (ha : 2 < a) : a < 2 * b ∧ (a - 3) / (2 * b - a) + 1 ≤ q := by
  have hlt : a < 2 * b := by
    by_contra! hge
    nlinarith only [h, ha, Nat.mul_le_mul_right q hge]
  refine ⟨hlt, Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hlt)).mpr ?_)⟩
  nlinarith only [h, congrArg (q * ·) (Nat.sub_add_cancel hlt.le),
    Nat.sub_add_cancel (show 3 ≤ a by omega)]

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

inductive Active : Bag → ℕ → ℕ → Prop
  | nil : Active [] 1 1
  | cons {q b e S M : ℕ} {xs : Bag} (hq : 1 < q) (hbe : b ≤ e)
      (h : Active xs S M) :
      Active ((q, q ^ b) :: xs) (block q e * S) (q ^ e * M)

inductive Tail : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (p : ℕ) : Tail p 0 1 1
  | cons {p q e k S M : ℕ} (hp : p ≤ q) (hq : q.Prime) (he : 0 < e)
      (h : Tail (q + 1) k S M) :
      Tail p (k + 1) (block q e * S) (q ^ e * M)

variable {xs : Bag} {p q e k S M T N : ℕ}

theorem Active.add {b : ℕ} (hq : 1 < q) (hbe : b ≤ e) (h : Active xs S M) :
    Active (addPair q (q ^ b) xs) (block q e * S) (q ^ e * M) := by
  induction h with
  | nil => exact .cons hq hbe .nil
  | @cons r i j S M ys hr hij h ih =>
    rw [addPair]
    split
    · exact .cons hq hbe (.cons hr hij h)
    · rw [mul_left_comm (block q e), mul_left_comm (q ^ e)]
      exact .cons hr hij ih

theorem Active.lower (h : Active xs S M) : Lower (slo xs) (mlo xs) S M := by
  induction h with
  | nil => exact Lower.exact _ (by decide : 0 < 1)
  | cons hq hbe _ ih =>
    rw [slo, mlo, block_formula hq]
    exact (lower_block hq hbe).mul ih

theorem Active.upper (h : Active xs S M) : Upper (shi xs) (mhi xs) S M := by
  induction h with
  | nil => exact Upper.exact _ (by decide : 0 < 1)
  | cons hq hbe _ ih => exact (upper_block hq le_rfl _).mul ih

theorem Tail.weaken {r : ℕ} (h : Tail p k S M) (hr : r ≤ p) : Tail r k S M := by
  cases h with
  | nil => exact .nil _
  | cons hp hq he h => exact .cons (hr.trans hp) hq he h

theorem Tail.lower (h : Tail p k S M) : Lower 1 1 S M := by
  induction h with
  | nil => exact Lower.exact _ (by decide : 0 < 1)
  | cons _ hq _ _ ih =>
    simpa [block] using (lower_block hq.one_lt (Nat.zero_le _)).mul ih

theorem Tail.upper (hp : 1 < p) (h : Tail p k S M) :
    Upper (p ^ k) ((p - 1) ^ k) S M := by
  induction k generalizing S M with
  | zero =>
    cases h with
    | nil => simp only [pow_zero]; exact Upper.exact _ (by decide : 0 < 1)
  | succ k ih =>
    cases h with
    | cons hle hq he h =>
      rw [pow_succ', pow_succ']
      exact (upper_block hp hle _).mul (ih (h.weaken (by omega)))

theorem Tail.first (hq : q.Prime) (he : 0 < e) (h : Tail p k S M) :
    Lower (q + 1) q (block q e * S) (q ^ e * M) := by
  have hl := (lower_block hq.one_lt (show 1 ≤ e from he)).mul h.lower
  simpa only [mul_one, pow_one, show block q 1 = q + 1 by
    simp [block, Finset.sum_range_succ, add_comm]] using hl

theorem Tail.raise {a b L Y : ℕ} (hp : 3 ≤ p) (h : Tail p k S M)
    (hl : Lower a b L Y) (he : L * S = 2 * (Y * M) + 2) :
    (k ≠ 0 → 2 < a → a < 2 * b) ∧
    Tail (if k == 0 then p else bump p a b) k S M := by
  cases h with
  | nil => exact ⟨by simp, .nil _⟩
  | @cons p q e k S M hle hq hx h =>
    have hbound := (hl.mul (h.first hq hx)).bound he
    have hs : (2 < a → a < 2 * b) ∧ (a - 3) / (2 * b - a) + 1 ≤ q := by
      by_cases hbig : 2 < a
      · have hn := next_bound hbound hbig
        exact ⟨fun _ => hn.1, hn.2⟩
      · exact ⟨by omega, by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]; exact hq.pos⟩
    refine ⟨fun _ => hs.1, .cons ?_ hq hx h⟩
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    exact step_le hq (hp.trans hle) (max_le hle hs.2) 12

theorem step_ge (x fuel : ℕ) : x ≤ step x fuel := by
  induction fuel generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [step]
    split
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih _)

theorem bump_ge (p a b : ℕ) : p ≤ bump p a b := (le_max_left _ _).trans (step_ge _ _)

theorem tail_of_finset {s : Finset ℕ} {v : ℕ → ℕ}
    (h : ∀ q ∈ s, p ≤ q ∧ q.Prime ∧ 0 < v q) :
    Tail p s.card (∏ q ∈ s, block q (v q)) (∏ q ∈ s, q ^ v q) := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hem | hne
    · subst s; simp only [Finset.card_empty, Finset.prod_empty]; exact .nil _
    let q := s.min' hne
    have hq : q ∈ s := s.min'_mem hne
    obtain ⟨hp,hq',he⟩ := h q hq
    have ht : ∀ r ∈ s.erase q, q + 1 ≤ r ∧ r.Prime ∧ 0 < v r := by
      intro r hr
      obtain ⟨hneq, hin⟩ := Finset.mem_erase.mp hr
      exact ⟨Nat.lt_of_le_of_ne (s.min'_le r hin) (Ne.symm hneq), (h r hin).2⟩
    have hh := ih _ (Finset.erase_ssubset hq) ht
    have hcard : s.card = (s.erase q).card + 1 := (Finset.card_erase_add_one hq).symm
    rw [hcard, ← Finset.mul_prod_erase _ (fun r => block r (v r)) hq,
      ← Finset.mul_prod_erase _ (fun r => r ^ v r) hq]
    exact .cons hp hq' he hh

theorem tail_of_odd {x : ℕ} (hx : Odd x) :
    Tail 3 x.primeFactors.card (sigma x) x := by
  have h : ∀ q ∈ x.primeFactors, 3 ≤ q ∧ q.Prime ∧ 0 < x.factorization q := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have h2 : q ≠ 2 := by rintro rfl; exact hx.not_two_dvd_nat hd
    have := hprime.two_le
    exact ⟨by omega, hprime, hprime.factorization_pos_of_dvd hx.pos.ne' hd⟩
  have ht := tail_of_finset (v := x.factorization) h
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.pos.ne'
  rwa [← sigma_blocks hx.pos, hprod] at ht

end MO461219.Near

-- MO461219.Near.Sound
namespace MO461219.Near

def Safe (L M p k : ℕ) (xs : Bag) : Prop :=
  ∀ ⦃S Y T N : ℕ⦄, 0 < M → 3 ≤ p → Active xs S Y → Tail p k T N →
    L * S * T = 2 * (M * Y * N) + 2 → False

variable {L M p k q w : ℕ} {xs : Bag}

theorem prime_split (h₀ : Safe L M (p+1) k xs)
    (h₁ : Safe L M (p+1) (k-1) (addPair p p xs)) (hk : k ≠ 0) :
    Safe L M p k xs := by
  intro S Y T N hm hp ha ht he
  cases ht with
  | nil => contradiction
  | @cons _ q e j T N hle hq hx ht =>
    rcases hle.eq_or_lt with rfl | hlt
    · have hb := ha.add hq.one_lt (show 1 ≤ e from hx)
      rw [pow_one] at hb
      refine h₁ hm (by omega) hb ht ?_
      simpa only [mul_comm, mul_left_comm, mul_assoc] using he
    · exact h₀ hm (by omega) ha (.cons hlt hq hx ht) he

theorem exponent_split (h₀ : Safe (L * sig q w) (M * w) p k xs)
    (h₁ : Safe L M p k (addPair q (w*q) xs)) :
    Safe L M p k ((q,w)::xs) := by
  intro S Y T N hm hp ha ht he
  cases ha with
  | @cons _ b e S Y _ hq hbe ha =>
    rcases hbe.eq_or_lt with rfl | hlt
    · refine h₀ (mul_pos hm (pow_pos (by omega) _)) hp ha ht ?_
      rw [block_formula hq]
      simpa only [mul_assoc] using he
    · rw [← pow_succ] at h₁
      exact h₁ hm hp (ha.add hq hlt) ht he

theorem check_sound {fuel : ℕ} (h : check fuel L M p k xs = true) : Safe L M p k xs := by
  induction fuel generalizing L M p k xs with
  | zero => simp [check] at h
  | succ fuel ih =>
    intro S Y T N hm hp ha ht he
    let a := L * slo xs
    let b := M * mlo xs
    let r := if k == 0 then p else bump p a b
    have hr : 3 ≤ r := by
      unfold r
      split
      · exact hp
      · exact hp.trans (bump_ge ..)
    have hlo : Lower a b (L * S) (M * Y) := (Lower.exact _ hm).mul ha.lower
    obtain ⟨hb,ht'⟩ := ht.raise hp hlo he
    have hc : Tail r k T N := ht'
    have hlow : a ≤ 2 * b + 2 := by
      have := (hlo.mul ht.lower).bound he
      simpa only [mul_one] using this
    have hhigh := (((Upper.exact L hm).mul ha.upper).mul
      (hc.upper (by omega : 1 < r))).bound he
    rw [check] at h
    dsimp only at h
    rw [show (if k == 0 then p else bump p (L * slo xs) (M * mlo xs)) = r from rfl] at h
    split at h
    next hbad =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hbad
      rcases hbad with hbad | ⟨⟨hk,hge⟩,hgt⟩
      · exact (not_lt_of_ge hlow) hbad
      · exact (not_le_of_gt (hb hk hgt)) hge
    next =>
      split at h
      next hbad =>
        apply (not_le_of_gt hhigh)
        simpa only [mul_assoc] using hbad
      next =>
        split at h
        next hbranch =>
          obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp h
          have hk := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hbranch).1
          exact prime_split (ih h₀) (ih h₁) hk hm hr ha hc he
        next =>
          cases xs with
          | nil => simp at h
          | cons x xs =>
            rcases x with ⟨q,w⟩
            obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp h
            exact exponent_split (ih h₀) (ih h₁) hm hr ha hc he

end MO461219.Near

-- Known six-factor bound for odd σ(x) = 2x+2, Li, Ma and Zhang (2013).
-- https://doi.org/10.5486/PMD.2013.5125
-- MO461219.Near.Six
namespace MO461219.Near

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_0 : Safe 1 1 4 5 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_1 : Safe 4 3 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_2 : Safe 13 9 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_3 : Safe 40 27 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_4 : Safe 121 81 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_5 : Safe 364 243 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_6 : Safe 1093 729 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_7 : Safe 3280 2187 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_8 : Safe 9841 6561 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_9 : Safe 29524 19683 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_10 : Safe 88573 59049 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_11 : Safe 265720 177147 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_12 : Safe 797161 531441 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_13 : Safe 2391484 1594323 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_14 : Safe 7174453 4782969 4 4 [] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem at3_large : Safe 1 1 4 4 [(3, 14348907)] :=
  check_sound (fuel := 160) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem five : Safe 1 1 3 5 [] := by
  apply prime_split at3_0 _ (by decide)
  apply exponent_split at3_1
  apply exponent_split at3_2
  apply exponent_split at3_3
  apply exponent_split at3_4
  apply exponent_split at3_5
  apply exponent_split at3_6
  apply exponent_split at3_7
  apply exponent_split at3_8
  apply exponent_split at3_9
  apply exponent_split at3_10
  apply exponent_split at3_11
  apply exponent_split at3_12
  apply exponent_split at3_13
  apply exponent_split at3_14
  exact at3_large

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem six_factors {x : ℕ} (hx : Odd x) (he : sigma x = 2 * x + 2) :
    6 ≤ x.primeFactors.card := by
  by_contra! hlt
  have hs : Safe 1 1 3 x.primeFactors.card [] := by
    have : x.primeFactors.card = 0 ∨ x.primeFactors.card = 1 ∨
        x.primeFactors.card = 2 ∨ x.primeFactors.card = 3 ∨
        x.primeFactors.card = 4 ∨ x.primeFactors.card = 5 := by omega
    rcases this with h|h|h|h|h|h <;> rw [h]
    · exact check_sound (fuel := 1) (by decide +kernel)
    · exact check_sound (fuel := 5) (by decide +kernel)
    · exact check_sound (fuel := 5) (by decide +kernel)
    · exact check_sound (fuel := 40) (by decide +kernel)
    · exact check_sound (fuel := 80) (by decide +kernel)
    · exact five
  exact hs (by decide) (by decide) .nil (tail_of_odd hx) (by simpa)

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

theorem multiplier_even {n K : ℕ} (hn : 1 < n)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    2 ∣ K := by
  rcases Nat.even_or_odd n with he | ho
  · have h₂ := (even_iff_two_dvd.mp (Nat.totient_even (by omega : 2 < 2 * n))).trans hd
    exact (Nat.prime_two.dvd_mul.mp h₂).resolve_right (by
      have h := even_iff_two_dvd.mp he
      omega)
  · exact (Nat.prime_two.dvd_mul.mp (show 2 ∣ n * K by rw [← hs]; exact dvd_mul_right _ _)
      ).resolve_left ho.not_two_dvd_nat

theorem odd_multiplier_power {n K : ℕ} (hn : 2 < n) (hk : K % 4 = 2)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 4 ∣ p - 1 ∧ n = p ^ (e + 1) ∧
      p ^ e ∣ K ∧ p - 1 ∣ 2 * K := by
  have ho : Odd n := by
    rw [Nat.odd_iff]
    by_contra h
    have he : 2 ∣ n := by omega
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two he] at hd
    have h4 : 4 ∣ K * (n + 1) :=
      (Nat.mul_dvd_mul_left 2 (even_iff_two_dvd.mp (Nat.totient_even hn))).trans hd
    rw [mul_add, mul_one] at h4
    have : 4 ∣ K * n := Nat.mul_dvd_mul (by omega : 2 ∣ K) he
    omega
  have hsodd : Odd (sigma (2 * n - 1)) := by
    obtain ⟨a,ha⟩ : ∃ a, K = 4 * a + 2 := ⟨K / 4, by omega⟩
    have ht := Nat.odd_iff.mp ho
    rw [ha, mul_add, ← mul_assoc, mul_comm n 4, mul_assoc 4 n a] at hs
    rw [Nat.odd_iff]; omega
  obtain ⟨y,hy⟩ := odd_sigma_square (Nat.odd_iff.mpr (by omega)) hsodd
  have hy' : y ^ 2 + 1 = 2 * n := by omega
  have hye : Odd (y ^ 2) := Nat.odd_iff.mpr (by omega)
  have hym := odd_square_mod_eight (hye.of_dvd_nat (dvd_pow_self y (by decide : 2 ≠ 0)))
  unfold Nat.ModEq at hym
  have h8 : ¬8 ∣ K * (n + 1) := by
    obtain ⟨a,ha⟩ : ∃ a, K = 4*a + 2 := ⟨K / 4, by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, n = 4*b + 1 := ⟨n / 4, by omega⟩
    rw [ha, hb, show (4*a+2)*(4*b+1+1) = 8 * (2*a*b+a+b) + 4 by ring]
    omega
  have hp4 (p : ℕ) (hp : p ∈ n.primeFactors) : 4 ∣ p - 1 := by
    obtain ⟨hprime,h3,_⟩ := odd_block_facts ho hp
    exact four_dvd_of_square hprime h3 (hy' ▸ dvd_mul_of_dvd_right
      (Nat.dvd_of_mem_primeFactors hp) 2)
  have hcard : n.primeFactors.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hne
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hcop := (Nat.coprime_primes hp' hq').mpr hne
    have hdiv := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hq)
    have hφ := (Nat.totient_dvd_of_dvd (hdiv.trans (dvd_mul_left n 2))).trans hd
    rw [Nat.totient_mul hcop, Nat.totient_prime hp', Nat.totient_prime hq'] at hφ
    exact h8 ((show 8 ∣ 4 * 4 by decide).trans
      ((Nat.mul_dvd_mul (hp4 p hp) (hp4 q hq)).trans hφ))
  have hn' := (Nat.nonempty_primeFactors.mpr (by omega : 1 < n)).card_pos
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
  have hmem : p ∈ n.primeFactors := hp.symm ▸ mem_singleton_self _
  obtain ⟨hprime,h3,he⟩ := odd_block_facts ho hmem
  obtain ⟨e,he'⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hnp : n = p ^ (e + 1) := by
    have hprod : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n :=
      Nat.prod_factorization_pow_eq_self (by omega)
    rw [hp,prod_singleton,he'] at hprod
    exact hprod.symm
  refine ⟨p,e,hprime,hprime.odd_of_ne_two (by omega),hp4 p hmem,hnp,?_⟩
  have hφ := hd
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul, hnp,
    Nat.totient_prime_pow_succ hprime] at hφ
  have hpe : p ^ e ∣ n := hnp ▸ Nat.pow_dvd_pow p (Nat.le_succ e)
  have hrel := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_left hpe)
  have hdiv : p ^ e ∣ K * (n + 1) := by
    rw [hnp]
    exact (dvd_mul_right _ _).trans hφ
  refine ⟨hrel.dvd_of_dvd_mul_right hdiv, ?_⟩
  have h₀ : p ≡ 1 [MOD p - 1] := ((Nat.modEq_iff_dvd' hprime.one_lt.le).mpr dvd_rfl).symm
  have h₁ : K * (p ^ (e + 1) + 1) ≡ 0 [MOD p - 1] :=
    Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left _ _).trans hφ)
  rw [mul_comm]
  have h₂ := (((h₀.pow (e + 1)).add_right 1).mul_left K).symm.trans h₁
  rw [one_pow] at h₂
  exact Nat.modEq_zero_iff_dvd.mp h₂

end MO461219

-- MO461219.OddMultiplier
namespace MO461219

open Finset

theorem block_cube {q e : ℕ} (hq : 3 ≤ q) (he : 0 < e) :
    block q e ^ 3 ≤ (q ^ e) ^ 4 := by
  by_cases ht : q ^ e = 3
  · have hq' := Nat.le_pow (a := q) he
    have : q = 3 := by omega
    subst q
    have : e = 1 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ e)
      omega
    subst e; decide +kernel
  have hb := block_geometric_bound (by decide : 2 ≤ 3) hq e
  have h4 : 4 ≤ q ^ e := by have := Nat.le_pow (a := q) he; omega
  have hi := Nat.pow_le_pow_left hb.le 3
  rw [mul_pow, mul_pow] at hi
  rw [pow_succ (q ^ e) 3]
  have := Nat.mul_le_mul_left ((q ^ e) ^ 3) h4
  omega

theorem sigma_cube {x : ℕ} (hx : Odd x) : sigma x ^ 3 ≤ x ^ 4 := by
  have hprod : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.pos.ne'
  have hi : (∏ q ∈ x.primeFactors, block q (x.factorization q) ^ 3) ≤
      ∏ q ∈ x.primeFactors, (q ^ x.factorization q) ^ 4 := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    obtain ⟨_,h3,he⟩ := odd_block_facts hx hq
    exact block_cube h3 he
  rwa [prod_pow, prod_pow, ← sigma_blocks hx.pos, hprod] at hi

theorem multiplier_size {n K : ℕ} (hn : 1 < n) (hs : 2 * sigma (2 * n - 1) = n * K) :
    K ^ 3 < 128 * n := by
  have hlo : Odd (2 * n - 1) := Nat.odd_iff.mpr (by omega)
  have hi := Nat.mul_le_mul_left 8 (sigma_cube hlo)
  have hlt := Nat.pow_lt_pow_left (by omega : 2 * n - 1 < 2 * n) (by decide : 4 ≠ 0)
  have hu := congrArg (· ^ 3) hs
  rw [mul_pow, mul_pow] at hu
  apply Nat.lt_of_mul_lt_mul_left (a := n ^ 3)
  nlinarith only [hi, hlt, hu]

theorem odd_multiplier_small {n K : ℕ} (hn : 2 < n) (hk : K % 4 = 2)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    n ≤ 44 := by
  obtain ⟨p,e,hp,_,h4,he,hdp,hdm⟩ := odd_multiplier_power hn hk hs hd
  have h5 : 5 ≤ p := by have := hp.one_lt; omega
  have hc : (p ^ e).Coprime (p - 1) := by
    apply Nat.Coprime.pow_left
    exact hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h₁ := Nat.le_of_dvd (by omega : 0 < 2 * K)
    (hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hdp _) hdm)
  have h₂ : 2 * n ≤ 5 * K := by
    rw [he, pow_succ]
    nlinarith only [h₁, Nat.mul_le_mul_left (p ^ e) h5,
      congrArg (p ^ e * ·) (Nat.sub_add_cancel hp.one_lt.le)]
  have h₃ := multiplier_size (by omega : 1 < n) hs
  have h₄ := Nat.pow_le_pow_left h₂ 3
  rw [mul_pow, mul_pow] at h₄
  have h₅ : n ^ 2 < 2000 := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    nlinarith only [h₃,h₄]
  by_contra! h
  have := Nat.pow_le_pow_left (by omega : 45 ≤ n) 2
  omega

theorem four_dvd_multiplier {n K : ℕ} (hn : 2 < n)
    (hs : 2 * sigma (2 * n - 1) = n * K) (hd : (2 * n).totient ∣ K * (n + 1)) :
    4 ∣ K := by
  have h2 := multiplier_even (by omega) hs hd
  by_contra h
  have hk : K % 4 = 2 := by omega
  have hsmall := odd_multiplier_small hn hk hs hd
  have ho : Odd n := by
    obtain ⟨p,e,_,hp,_,he,_⟩ := odd_multiplier_power hn hk hs hd
    rw [he]; exact hp.pow
  have hsodd : Odd (sigma (2 * n - 1)) := by
    obtain ⟨a,ha⟩ : ∃ a, K = 4 * a + 2 := ⟨K / 4, by omega⟩
    have ht := Nat.odd_iff.mp ho
    rw [ha, mul_add, ← mul_assoc, mul_comm n 4, mul_assoc 4 n a] at hs
    rw [Nat.odd_iff]; omega
  obtain ⟨y,hy⟩ := odd_sigma_square (Nat.odd_iff.mpr (by omega)) hsodd
  have hy' : Odd (y ^ 2) := Nat.odd_iff.mpr (by omega)
  have hyodd := Nat.odd_iff.mp (hy'.of_dvd_nat (dvd_pow_self y (by decide : 2 ≠ 0)))
  have hypos : 2 ≤ y := by
    by_contra! hbad
    have := Nat.pow_le_pow_left (by omega : y ≤ 1) 2
    omega
  have hyle : y < 10 := by
    by_contra! hbad
    have := Nat.pow_le_pow_left hbad 2
    omega
  have hn' : n = 5 ∨ n = 13 ∨ n = 25 ∨ n = 41 := by
    rcases (by omega : y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 9) with rfl|rfl|rfl|rfl <;> omega
  rcases hn' with rfl|rfl|rfl|rfl
  · rw [show 2 * 5 - 1 = 3 ^ 2 by decide, sigma_prime_pow Nat.prime_three,
      show block 3 2 = 13 by decide] at hs
    omega
  · rw [show 2 * 13 - 1 = 5 ^ 2 by decide, sigma_prime_pow Nat.prime_five,
      show block 5 2 = 31 by decide] at hs
    omega
  · rw [show 2 * 25 - 1 = 7 ^ 2 by decide, sigma_prime_pow (by decide : Nat.Prime 7),
      show block 7 2 = 57 by decide] at hs
    omega
  · rw [show 2 * 41 - 1 = 3 ^ 4 by decide, sigma_prime_pow Nat.prime_three,
      show block 3 4 = 121 by decide] at hs
    omega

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

theorem Tail.cap {p k S M : ℕ} (hp : 3 ≤ p) (h : Tail p k S M) :
    Upper (capN p k) (capD p k) S M := by
  induction k generalizing S M p with
  | zero =>
    cases h with
    | nil => exact Upper.exact _ (by decide : 0 < 1)
  | succ k ih =>
    cases h with
    | @cons p q e _ _ _ hle hq he h =>
      have h₁ := step_le hq (hp.trans hle) hle 12
      have h₂ := hp.trans (step_ge p 12)
      rw [capN, capD]
      exact (upper_block (by omega) h₁ e).mul (ih (by omega) (h.weaken (by omega)))

theorem upper_seven {x : ℕ} (hx : Odd x) (hk : x.primeFactors.card ≤ 7) :
    sigma x < 3 * x := by
  have h := (tail_of_odd hx).cap le_rfl
  have h₁ : ∀ i : Fin 8, capN 3 i.val < 3 * capD 3 i.val := by decide +kernel
  have h₂ := h₁ ⟨x.primeFactors.card,by omega⟩
  apply Nat.lt_of_mul_lt_mul_left (a := capD 3 x.primeFactors.card)
  apply h.ratio.trans_lt
  rw [← mul_assoc, mul_comm _ 3]
  exact Nat.mul_lt_mul_of_pos_right h₂ hx.pos

end Near

theorem prime_upper_obstruction {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (h : Covered n) (hc : ¬ (2 * n - 1).Prime) :
    ∃ j : ℕ, 2 ≤ j ∧ sigma (2 * n - 1) = 2 * n * j ∧
      (2 * n).totient ∣ 4 * j * (n + 1) := by
  have hn' : 2 < n := by
    by_contra! hh
    have : n = 2 := by omega
    subst n; exact hc Nat.prime_three
  obtain ⟨K,hK,hd⟩ := (prime_upper_iff hn hu).mp h
  obtain ⟨j,rfl⟩ := four_dvd_multiplier hn' hK hd
  have hs : sigma (2 * n - 1) = 2 * n * j := by nlinarith only [hK]
  refine ⟨j,?_,hs,hd⟩
  have hl := sigma_strict (by omega : 1 < 2 * n - 1) hc
  by_contra! hsmall
  have := Nat.mul_le_mul_left (2 * n) (by omega : j ≤ 1)
  omega

theorem prime_upper_seven {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (h : Covered n) (hc : ¬ (2 * n - 1).Prime)
    (hk : (2 * n - 1).primeFactors.card ≤ 7) :
    sigma (2 * n - 1) = 2 * (2 * n - 1) + 2 ∧
    (2 * n).totient ∣ 8 * (n + 1) ∧ 6 ≤ (2 * n - 1).primeFactors.card := by
  obtain ⟨j,hj,hs,hd⟩ := prime_upper_obstruction hn hu h hc
  have hx : Odd (2 * n - 1) := Nat.odd_iff.mpr (by omega)
  have hb := Near.upper_seven hx hk
  have hj' : j = 2 := by
    by_contra hne
    have := Nat.mul_le_mul_left (2 * n) (by omega : 3 ≤ j)
    omega
  subst j
  have he : sigma (2 * n - 1) = 2 * (2 * n - 1) + 2 := by omega
  exact ⟨he, hd, Near.six_factors hx he⟩

theorem prime_upper_five {n : ℕ} (hn : 1 < n) (hu : (2 * n + 1).Prime)
    (hk : (2 * n - 1).primeFactors.card ≤ 5) (h : Covered n) : (2 * n - 1).Prime := by
  by_contra hc
  have := (prime_upper_seven hn hu h hc (by omega)).2.2
  omega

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

-- MO461219.Upper.Count
namespace MO461219.Upper

open Finset ArithmeticFunction

open scoped ArithmeticFunction.Omega

variable {n m x j q t : ℕ}

theorem count_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ q ∈ s, f q ≠ 0) :
    Ω (∏ q ∈ s, f q) = ∑ q ∈ s, Ω (f q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have ht : ∀ y ∈ s, f y ≠ 0 := fun _ hy => hf _ (mem_insert_of_mem hy)
    rw [prod_insert hq,sum_insert hq,cardFactors_mul (hf _ (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr ht),ih ht]

theorem count_sigma (hx : 0 < x) : x.primeFactors.card ≤ Ω (sigma x) := by
  rw [sigma_blocks hx,count_prod (fun q _ => (block_pos q _).ne')]
  have hh : ∀ q ∈ x.primeFactors, 1 ≤ Ω (block q (x.factorization q)) := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    exact cardFactors_pos_iff_one_lt.mpr (block_gt_one hp.pos
      (hp.factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hq)))
  simpa using sum_le_sum hh

theorem count_power (hn : 0 < n) : 2^(Ω n) ≤ n := by
  have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rw [cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    ← prod_pow_eq_pow_sum]
  apply le_trans _ hprod.le
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)

def spent (n : ℕ) := ∏ p ∈ (2*n).primeFactors,
  p^((2*n).factorization p-1) * (if p=2 then 1 else 2)

theorem spent_dvd (hn : 0 < n) : spent n ∣ (2*n).totient := by
  rw [spent,Nat.totient_eq_prod_factorization (by omega),Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_dvd_prod_of_dvd
  intro p hp
  apply Nat.mul_dvd_mul_left
  split
  · exact one_dvd _
  · rename_i h
    have := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h)
    omega

theorem spent_lower (hn : 0 < n) : 2^(Ω n) ≤ spent n := by
  have h₂ : 2 ∈ (2*n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right _ _,by omega⟩
  have he : 2*2^(Ω n) = 2^(Ω (2*n)) := by
    rw [cardFactors_mul (by decide : 2 ≠ 0) hn.ne',cardFactors_apply_prime Nat.prime_two,
      pow_add,pow_one]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [he,cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    ← prod_pow_eq_pow_sum,spent,← mul_prod_erase _ _ h₂,← mul_prod_erase _ _ h₂,← mul_assoc]
  apply Nat.mul_le_mul
  · have h := Nat.prime_two.factorization_pos_of_dvd (by omega : 2*n ≠ 0) (dvd_mul_right _ _)
    simp only [if_true,mul_one,← pow_succ',Nat.sub_add_cancel h,le_refl]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm
  have hv := hpr.factorization_pos_of_dvd (by omega : 2*n ≠ 0) (Nat.dvd_of_mem_primeFactors hm)
  rw [if_neg hne]
  exact (show 2^(2*n).factorization p = 2^((2*n).factorization p-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel hv]).le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpr.two_le _))

theorem spent_support {p : ℕ} (hp : p.Prime) (hd : p ∣ spent n) : p ∣ 2*n := by
  obtain ⟨q,hq,h⟩ := hp.prime.exists_mem_finset_dvd hd
  rcases hp.dvd_mul.mp h with hh|hh
  · exact (hp.dvd_of_dvd_pow hh).trans (Nat.dvd_of_mem_primeFactors hq)
  · split at hh
    · exact False.elim (hp.not_dvd_one hh)
    exact dvd_mul_of_dvd_left hh _

theorem size (hn : 1 < n) (hj : 0 < j) (hs : sigma (2*n-1) = 2*n*j) :
    j^2 < (2*n-1).primeFactors.card+2 := by
  let x := 2*n-1
  have hx : Odd x := Nat.odd_iff.mpr (by unfold x;omega)
  have h₁ := sigma_radical_bound hx.pos
  have h₂ : ∀ q ∈ x.primeFactors, q.Prime ∧ 3 ≤ q := by
    intro q hq
    obtain ⟨hp,h3,_⟩ := odd_block_facts hx hq
    exact ⟨hp,h3⟩
  have h₃ : j*predecessors x < radical x := by
    apply Nat.lt_of_mul_lt_mul_left (a := x)
    have hlt : x*j < sigma x := by
      unfold x
      rw [hs]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hj
    have hpred : 0 < predecessors x :=
      prod_pos (fun q hq => Nat.sub_pos_of_lt (h₂ q hq).1.one_lt)
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right hlt hpred).trans_le h₁
  have h₄ := Nat.pow_lt_pow_left h₃ (by decide : 2 ≠ 0)
  rw [mul_pow] at h₄
  exact Nat.lt_of_mul_lt_mul_right (h₄.trans_le (odd_product_sq h₂))

end MO461219.Upper

namespace MO461219

end MO461219

-- MO461219.Odd.Gap
namespace MO461219.OddPower

variable {p q r e j i a b l : ℕ}

theorem block_strict {q : ℕ} (he : 0 < e) : q^e < block q e := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e+1) = block q e + q^(e+1) from Finset.sum_range_succ _ _]
  change q^(e+1) < block q e + q^(e+1)
  have := block_pos q e
  omega

end MO461219.OddPower

-- MO461219.Upper.Predecessor
namespace MO461219.Upper

open Finset ArithmeticFunction

open scoped ArithmeticFunction.Omega

variable {n p q j x t r : ℕ}

theorem spent_cancel (hn : 0 < n) (hd : (2*n).totient ∣ 4*j*(n+1)) :
    spent n ∣ 4*j*twoPart (n+1) := by
  have hc : (spent n).Coprime ((n+1)/twoPart (n+1)) := by
    apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    have hnot := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n+1 ≠ 0)
    rcases hp.dvd_mul.mp (spent_support hp h₁) with h|h
    · obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      exact hnot h₂
    exact hp.not_dvd_one ((Nat.dvd_add_right h).mp (h₂.trans (Nat.ordCompl_dvd _ _)))
  apply hc.dvd_of_dvd_mul_right
  rw [mul_assoc,show twoPart (n+1)*((n+1)/twoPart (n+1))=n+1 from
    Nat.ordProj_mul_ordCompl_eq_self _ _]
  exact (spent_dvd hn).trans hd

theorem spent_omega (hn : 0 < n) : Ω (spent n) = Ω n := by
  have h₂ : 2 ∈ (2*n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right _ _,by omega⟩
  have hf (p : ℕ) (hp : p ∈ (2*n).primeFactors) :
      p^((2*n).factorization p-1) * (if p=2 then 1 else 2) ≠ 0 := by
    have := Nat.pos_of_mem_primeFactors hp
    split <;> positivity
  have hsum : Ω (2*n) = ∑ p ∈ (2*n).primeFactors, (2*n).factorization p := by
    rw [cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  rw [cardFactors_mul (by decide : 2 ≠ 0) hn.ne',cardFactors_apply_prime Nat.prime_two] at hsum
  rw [spent,count_prod hf,← add_right_inj (a := 1),hsum,← add_sum_erase _ _ h₂,
    ← add_sum_erase _ _ h₂,← add_assoc]
  apply congrArg₂ (· + ·)
  · have h := Nat.prime_two.factorization_pos_of_dvd (by omega : 2*n ≠ 0) (dvd_mul_right _ _)
    simp only [if_true,mul_one,cardFactors_apply_prime_pow Nat.prime_two]
    omega
  apply sum_congr rfl
  intro p hp
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm
  have hv := hpr.factorization_pos_of_dvd (by omega : 2*n ≠ 0) (Nat.dvd_of_mem_primeFactors hm)
  rw [if_neg hne,cardFactors_mul (pow_ne_zero _ hpr.ne_zero) (by decide : 2 ≠ 0),
    cardFactors_apply_prime_pow hpr,cardFactors_apply_prime Nat.prime_two,Nat.sub_add_cancel hv]

theorem spent_count (hn : 0 < n) (hj : 0 < j) (hd : (2*n).totient ∣ 4*j*(n+1)) :
    Ω n ≤ 2 + Ω j + (n+1).factorization 2 := by
  have h₁ := spent_cancel hn hd
  have h₀ := (Nat.pow_pos (show 0 < 2 by decide) (n := Ω n)).trans_le (spent_lower hn)
  have he := spent_omega hn
  have ht := twoPart_pos (n+1)
  have hh : Ω (spent n) ≤ Ω (4*j*twoPart (n+1)) := by
    obtain ⟨a,ha⟩ := h₁
    have ha' : 0 < a := Nat.pos_of_mul_pos_left (show 0 < spent n*a by rw [← ha]; positivity)
    rw [ha,cardFactors_mul h₀.ne' ha'.ne']
    omega
  rw [he,cardFactors_mul (by positivity) ht.ne', cardFactors_mul (by decide : 4 ≠ 0) hj.ne',
    show Ω 4 = 2 by decide +kernel,twoPart,cardFactors_apply_prime_pow Nat.prime_two] at hh
  exact hh

theorem lower_offset (hn : 1 < n) (hq : q ∈ (2*n-1).primeFactors)
    (hd : (2*n).totient ∣ 4*j*(n+1)) (hpred : q ∣ (2*n).totient) :
    q ∣ 3*j := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have ho := (odd_block_facts (Nat.odd_iff.mpr (by omega : (2*n-1)%2=1)) hq).2.1
  have hh : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hdiv := hpred.trans hd
  rw [show 4=2^2 by decide] at hdiv
  rcases hp.dvd_mul.mp hdiv with h|h
  · exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp h).resolve_left
      (fun h => hh (hp.dvd_of_dvd_pow h))) _
  · have ht := Nat.dvd_sub (dvd_mul_of_dvd_right h 2) (Nat.dvd_of_mem_primeFactors hq)
    rw [show 2*(n+1)-(2*n-1)=3 by omega] at ht
    exact dvd_mul_of_dvd_left ht _

theorem prime_block (hn : 1 < n) (hq : q ∈ (2*n-1).primeFactors)
    (hs : sigma (2*n-1) = 2*n*j) (hd : (2*n).totient ∣ 4*j*(n+1))
    (hb : (block q ((2*n-1).factorization q)).Prime) :
    q ∣ 3*j ∨ block q ((2*n-1).factorization q) ∣ j := by
  let S := block q ((2*n-1).factorization q)
  have hσ : S ∣ 2*n*j := by
    rw [← hs,sigma_blocks (by omega : 0 < 2*n-1)]
    exact dvd_prod_of_mem _ hq
  rcases hb.dvd_mul.mp hσ with h|h
  · have hpred : q ∣ S-1 :=
      (Nat.modEq_iff_dvd' hb.one_lt.le).mp block_mod_base.symm
    have ht := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime hb] at ht
    exact .inl (lower_offset hn hq hd (hpred.trans ht))
  · exact .inr h

theorem small_blocks (hn : 1 < n) (hj : 2 ≤ j) (hj3 : j ≤ 3)
    (hs : sigma (2*n-1) = 2*n*j) (hd : (2*n).totient ∣ 4*j*(n+1)) :
    2*(2*n-1).primeFactors.card ≤ Ω (sigma (2*n-1)) + 1 := by
  let x := 2*n-1
  have hx : Odd x := Nat.odd_iff.mpr (by unfold x;omega)
  have hh (q : ℕ) (hq : q ∈ x.primeFactors) :
      2 ≤ Ω (block q (x.factorization q)) + (if q=3 then 1 else 0) := by
    obtain ⟨hpr,h3,he⟩ := odd_block_facts hx hq
    have hb := block_gt_one hpr.pos he
    have hpos := cardFactors_pos_iff_one_lt.mpr hb
    by_cases h : q=3
    · rw [if_pos h];omega
    rw [if_neg h,add_zero]
    by_contra! hl
    have hp := cardFactors_eq_one_iff_prime.mp
      (show Ω (block q (x.factorization q)) = 1 by omega)
    rcases prime_block hn hq hs hd hp with hu|hu
    · rcases hpr.dvd_mul.mp hu with hu|hu
      · exact h ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp hu)
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j < q) hu
    have hqS : q < block q (x.factorization q) :=
      (le_self_pow₀ hpr.one_lt.le he.ne').trans_lt (OddPower.block_strict he)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j < block q (x.factorization q)) hu
  have h := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_ite_eq'] at h
  change 2*x.primeFactors.card ≤ Ω (sigma x)+1
  rw [sigma_blocks hx.pos,count_prod (fun q _ => (block_pos q _).ne')]
  split at h <;> omega

theorem count_weak (hn : 1 < n) (hj : 0 < j)
    (hs : sigma (2*n-1) = 2*n*j) (hd : (2*n).totient ∣ 4*j*(n+1)) :
    (2*n-1).primeFactors.card ≤ 3+2*Ω j+(n+1).factorization 2 := by
  have h := count_sigma (by omega : 0 < 2*n-1)
  rw [hs,cardFactors_mul (by omega : 2*n ≠ 0) hj.ne',
    cardFactors_mul (by decide : 2 ≠ 0) (by omega : n ≠ 0),
    cardFactors_apply_prime Nat.prime_two] at h
  have hh := spent_count (by omega) hj hd
  omega

theorem count_strong (hn : 1 < n) (hj : 2 ≤ j) (hj3 : j ≤ 3)
    (hs : sigma (2*n-1) = 2*n*j) (hd : (2*n).totient ∣ 4*j*(n+1)) :
    2*(2*n-1).primeFactors.card ≤ 6+(n+1).factorization 2 := by
  have h := small_blocks hn hj hj3 hs hd
  have hjp : j.Prime := by
    rcases (show j=2 ∨ j=3 by omega) with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  rw [hs,cardFactors_mul (by omega : 2*n ≠ 0) hjp.ne_zero,
    cardFactors_mul (by decide : 2 ≠ 0) (by omega : n ≠ 0),
    cardFactors_apply_prime Nat.prime_two,cardFactors_apply_prime hjp] at h
  have hh := spent_count (by omega) hjp.pos hd
  rw [cardFactors_apply_prime hjp] at hh
  omega

theorem last_six (hn : 1 < n) (h6 : 6 ≤ (2*n-1).primeFactors.card) (hj : 2 ≤ j)
    (hs : sigma (2*n-1) = 2*n*j) (hd : (2*n).totient ∣ 4*j*(n+1)) :
    64 ∣ n+1 := by
  have hv : 6 ≤ (n+1).factorization 2 := by
    by_cases hj3 : j ≤ 3
    · have := count_strong hn hj hj3 hs hd
      omega
    have hc := count_weak hn (by omega) hs hd
    have hh := size hn (by omega) hs
    have ho := (Nat.lt_two_pow_self (n := Ω j)).trans_le (count_power (by omega : 0 < j))
    nlinarith
  exact dvd_trans (show 64 ∣ 2^((n+1).factorization 2) from
    pow_dvd_pow 2 hv) (Nat.ordProj_dvd _ _)

end MO461219.Upper

namespace MO461219

theorem residue_prime_upper {n : ℕ} (hn : 1 < n) (hu : (2*n+1).Prime)
    (h : Covered n) (hc : ¬ (2*n-1).Prime) : 64 ∣ n+1 := by
  obtain ⟨j,hj,hs,hd⟩ := prime_upper_obstruction hn hu h hc
  have h6 : 6 ≤ (2*n-1).primeFactors.card :=
    by_contra (fun hno => hc (prime_upper_five hn hu (by omega) h))
  exact Upper.last_six hn h6 hj hs hd

end MO461219

theorem OMA.solution : OMA.R_mo_461219_R2_H2_R2.H2 := by
  intro n hn hu h hc
  change Nat.totient (2*n^2) ∣ MO461219.sigma (4*n^2-1) at h
  rw [MO461219.totient_identity hn, MO461219.sigma_identity hn] at h
  refine ⟨MO461219.residue_prime_upper hn hu h hc, ?_⟩
  by_contra! hh
  exact hc (MO461219.prime_upper_five hn hu (by omega) h)
