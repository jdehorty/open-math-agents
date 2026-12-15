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

theorem sigma_mul {a b : ℕ} (h : a.Coprime b) :
    sigma (a * b) = sigma a * sigma b := h.sum_divisors_mul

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

theorem block_coprime {q e : ℕ} : q.Coprime (block q e) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, block_mod_base.gcd_eq, Nat.gcd_one_left]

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

-- MO461219.Parity
namespace MO461219

open Finset

theorem odd_square_mod_eight {y : ℕ} (hy : Odd y) : y ^ 2 ≡ 1 [MOD 8] := by
  have ho := Nat.odd_iff.mp hy
  have h : y ≡ y % 8 [MOD 8] := by simp [Nat.ModEq]
  apply (h.pow 2).trans
  rcases (by omega : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7) with h | h | h | h <;>
    rw [h] <;> decide

end MO461219

-- MO461219.Large.Block
namespace MO461219.Large

open Finset

variable {a p q e R x : ℕ}

structure Hit (a p q e R : ℕ) : Prop where
  ap : 0 < a
  pp : p.Prime
  po : Odd p
  qp : q.Prime
  ep : 0 < e
  rp : 0 < R
  fresh : ¬q ∣ R
  block : p ∣ MO461219.block q e
  side : R*q^e+1 = 2*(a*p) ∨ R*q^e = 2*(a*p)+1
  comp : ¬(2*(a*p)-1).Prime
  range : 3*a+1 < 4*p

theorem select (hx : 0 < x) (hp : p.Prime) (h : p ∣ sigma x) :
    ∃ q e R, q.Prime ∧ 0 < e ∧ 0 < R ∧ ¬q ∣ R ∧ R*q^e=x ∧ p ∣ block q e := by
  rw [sigma_blocks hx] at h
  obtain ⟨q,hq,hb⟩ := hp.prime.exists_mem_finset_dvd h
  have hq' := Nat.prime_of_mem_primeFactors hq
  refine ⟨q,x.factorization q,x/q^x.factorization q,hq',
    hq'.factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hq),
    Nat.ordCompl_pos _ hx.ne',Nat.not_dvd_ordCompl hq' hx.ne',?_,hb⟩
  rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self x q

theorem find (ha : 0 < a) (hp : p.Prime) (ho : Odd p) (h : 3*a+1 < 4*p)
    (hc : ¬(2*(a*p)-1).Prime) (hd : p ∣ sigma (2*(a*p)-1)*sigma (2*(a*p)+1)) :
    ∃ q e R, Hit a p q e R := by
  have hpos := Nat.mul_pos ha hp.pos
  rcases hp.dvd_mul.mp hd with hl|hu
  · obtain ⟨q,e,R,hq,he,hr,hf,hx,hb⟩ := select (by omega : 0 < 2*(a*p)-1) hp hl
    exact ⟨q,e,R,ha,hp,ho,hq,he,hr,hf,hb,.inl (by omega),hc,h⟩
  · obtain ⟨q,e,R,hq,he,hr,hf,hx,hb⟩ := select (by omega : 0 < 2*(a*p)+1) hp hu
    exact ⟨q,e,R,ha,hp,ho,hq,he,hr,hf,hb,.inr hx,hc,h⟩

namespace Hit

variable (H : Hit a p q e R)

include H

theorem three : 3 ≤ p := by
  have := H.pp.two_le
  have := Nat.odd_iff.mp H.po
  omega

theorem odd : Odd R ∧ Odd q := by
  have he : Odd (R*q^e) := Nat.odd_iff.mpr (by have := H.side;omega)
  exact ⟨(Nat.odd_mul.mp he).1,(Nat.odd_pow_iff H.ep.ne').mp (Nat.odd_mul.mp he).2⟩

theorem base : 3 ≤ q := by
  have := H.qp.two_le
  have := Nat.odd_iff.mp H.odd.2
  omega

theorem size : 3*(R*q^e) < 8*p^2 := by
  have h := H.range
  have hi := Nat.mul_le_mul_right p (show 3*a+2 ≤ 4*p by omega)
  have hlo : R*q^e ≤ 2*(a*p)+1 := by have := H.side;omega
  nlinarith only [hi,hlo,H.three]

theorem offsets :
    (R*q^e+1 = 2*(a*p) ∧ 2*p ∣ R+q) ∨ (R*q^e = 2*(a*p)+1 ∧ R ≡ q [MOD 2*p]) := by
  have hco := Nat.coprime_two_left.mpr H.po
  have ho := Nat.odd_iff.mp H.odd.1
  have ho' := Nat.odd_iff.mp H.odd.2
  have hd : p ∣ 2*(a*p) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rcases H.side with hl|hu
  · exact .inl ⟨hl,hco.mul_dvd_of_dvd_of_dvd (by omega)
      (lower_transfer H.qp.one_lt.le hl hd H.block)⟩
  · exact .inr ⟨hu,(Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨show R%2=q%2 by omega,upper_transfer H.qp.one_lt.le hu hd H.block⟩⟩

theorem repeated : 2 ≤ e := by
  by_contra! hno
  have he : e=1 := by have := H.ep;omega
  have ho := Nat.odd_iff.mp H.odd.2
  have hq := H.base
  have hp := H.three
  have hb := H.block
  rw [he,show MO461219.block q 1 = q+1 by simp [MO461219.block,sum_range_succ,add_comm]] at hb
  have hd := (Nat.coprime_two_left.mpr H.po).mul_dvd_of_dvd_of_dvd
    (by omega : 2 ∣ q+1) hb
  have hqlo := Nat.le_of_dvd (by omega : 0 < q+1) hd
  have hsize := H.size
  rw [he,pow_one] at hsize
  have hR : R+1 < 2*p := by
    by_contra! hhi
    have h₂ : (2*p-1)*(2*p-1) ≤ R*q := Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (2*p-1)*(2*p-1)+4*p = 4*p^2+1 := by
      have hh : 2*p-1+1=2*p := by omega
      nlinarith only [hh,congrArg (· ^ 2) hh]
    nlinarith only [hsize,h₂,h₃,hp,Nat.mul_le_mul_left p hp]
  rcases H.offsets with ⟨hl,hlo⟩|⟨_,hu⟩
  · have hs : R ≡ 1 [MOD 2*p] :=
      Nat.ModEq.add_right_cancel' q (hlo.modEq_zero_nat.trans
        ((show 2*p ∣ 1+q by rwa [add_comm]).zero_modEq_nat))
    have hr := hs.eq_of_lt_of_lt (by omega) (by omega)
    rw [he,pow_one,hr,one_mul] at hl
    exact H.comp (by rw [← hl, Nat.add_sub_cancel]; exact H.qp)
  · have h₁ := Nat.modEq_zero_iff_dvd.mp ((hu.add_right 1).trans hd.modEq_zero_nat)
    have := Nat.le_of_dvd (by omega : 0 < R+1) h₁
    omega

end Hit

end MO461219.Large

-- MO461219.Large.Shape
namespace MO461219.Large

variable {a p q e R : ℕ}

namespace Hit

variable (H : Hit a p q e R)

include H

theorem min_sum : 2*p ≤ R+q := by
  have hsize := H.size
  have hR := H.rp
  have hq : q < 2*p := by
    by_contra! hhi
    have h₁ := Nat.pow_le_pow_left hhi 2
    have h₂ := Nat.pow_le_pow_right H.qp.pos H.repeated
    have h₃ := Nat.le_mul_of_pos_left (q^e) hR
    nlinarith only [h₁,h₂,h₃,hsize]
  rcases H.offsets with ⟨_,hl⟩|⟨_,hu⟩
  · exact Nat.le_of_dvd (by omega) hl
  · by_contra! hh
    have he := hu.eq_of_lt_of_lt (by omega) hq
    exact H.fresh (dvd_of_eq he.symm)

theorem below : q < p := by
  have hb := H.min_sum
  have hsize := H.size
  have hsq := Nat.pow_le_pow_right H.qp.pos H.repeated
  have hp := H.three
  have hR := H.rp
  have hr : R ≠ 1 := by
    rintro rfl
    rw [one_mul] at hsize
    have hn : (2*p-1)^2+4*p = 4*p^2+1 := by
      have hi : 2*p-1+1 = 2*p := by omega
      nlinarith only [hi,congrArg (· ^ 2) hi]
    have hle := Nat.pow_le_pow_left (show 2*p-1 ≤ q by omega) 2
    have h4 : 4 ≤ p := by
      by_contra! hh
      have he : p=3 := by omega
      rw [he] at hsize hb
      nlinarith only [hsize,hsq,hb]
    nlinarith only [hsize,hsq,hn,hle,h4,Nat.mul_le_mul_left p h4]
  have ho := Nat.odd_iff.mp H.odd.1
  by_contra! hh
  have := Nat.mul_le_mul (show 3 ≤ R by omega) ((Nat.pow_le_pow_left hh 2).trans hsq)
  nlinarith only [this,hsize]

theorem twice_base : 2*q ≤ p := by
  have h₁ := H.below
  have h₂ := H.min_sum
  have hsize := H.size
  have hsq := Nat.pow_le_pow_right H.qp.pos H.repeated
  have hRp : p ≤ R := by omega
  have hi : 3*q^e < 8*p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith only [Nat.mul_le_mul_right (q^e) hRp,hsize]
  have hq := H.base
  by_contra! hh
  have hq5 : q ≤ 4 := by nlinarith only [hi,hsq,hh]
  have := Nat.odd_iff.mp H.odd.2
  have heq : q=3 := by omega
  have := Nat.odd_iff.mp H.po
  have hep : p=5 := by omega
  subst q p
  have he : e=2 := by
    have := H.repeated
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ e by omega)
    omega
  have := H.block
  rw [he] at this
  exact (by decide : ¬5 ∣ MO461219.block 3 2) this

theorem pure : MO461219.block q e = p := by
  have hq := H.base
  have hp := H.three
  have hbp := H.twice_base
  have hmin := H.min_sum
  have hsize := H.size
  have hr : 3*p ≤ 2*R := by omega
  have hi : 9*q^e < 16*p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith only [Nat.mul_le_mul_right (q^e) hr,hsize]
  have ht := block_geometric_bound (by decide : 2 ≤ 3) hq e
  obtain ⟨t,ht'⟩ := H.block
  have hs := block_pos q e
  have he : t=1 ∨ t=2 := by
    by_contra! hh
    have ht3 : 3 ≤ t := by
      by_contra! hn
      have ht0 : t=0 := by omega
      rw [ht0,mul_zero] at ht'
      omega
    have := Nat.mul_le_mul_left p ht3
    omega
  rcases he with h1|h2
  · rwa [h1,mul_one] at ht'
  rw [h2] at ht'
  have hodd := block_at_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp H.odd.2) e
  unfold Nat.ModEq at hodd
  obtain ⟨s,he⟩ : Odd e := Nat.odd_iff.mpr (by omega)
  have hd : q+1 ∣ p*2 := by
    rw [← ht',he,block_odd_index]
    exact dvd_mul_right _ _
  have hc : (q+1).Coprime p := (H.pp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_left hd)
  omega

theorem shape :
    (R*q^e+1 = 2*(a*p) ∧ R+q = 2*p ∧ 2*a+(q-1) = 2*q^e) ∨
    (R*q^e = 2*(a*p)+1 ∧ R = 2*p+q ∧ 2*a = 2*q^e+(q-1)) := by
  have hb := H.pure
  have hi := block_identity H.qp.one_lt.le e
  rw [hb,pow_succ'] at hi
  have hg := block_geometric_bound (by decide : 2 ≤ 3) H.base e
  rw [hb] at hg
  have hp := H.three
  have hq := H.base
  have hbp := H.twice_base
  have hR := H.min_sum
  have ht := H.range
  have hsize := H.size
  have hlt : R < 4*p := by
    by_contra! hh
    nlinarith only [hsize,Nat.mul_le_mul hh hg.le]
  rcases H.offsets with ⟨hl,hd⟩|⟨hu,hd⟩
  · have hr : R+q < 4*p := by
      by_contra! hh
      have h₁ : 4*q^e ≤ 2*a+(q-1) := by
        apply Nat.le_of_mul_le_mul_left _ H.pp.pos
        nlinarith only [hi,hl,Nat.mul_le_mul_right (q^e) hh]
      have h₄ : 4*p + 3*(q-1) ≤ 6*q^e+4 := by
        have hsq := Nat.pow_le_pow_right H.qp.pos H.repeated
        have hge : 2*(q-3)*q^e + 4 ≥ (3*(q-1)-4)*(q-1) := by
          have hh := Nat.mul_le_mul_left (2*(q-3)) hsq
          have hi' : (3*(q-1)-4)*(q-1) ≤ 2*(q-3)*q^2 + 4 := by
            obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hq
            rw [hz,show 3+z-3=z by omega,show 3+z-1=2+z by omega,
              show 3*(2+z)-4=2+3*z by omega]
            nlinarith only [Nat.zero_le z,Nat.zero_le (z^2),Nat.zero_le (z^3)]
          omega
        apply Nat.le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
        have hs : (q-1)*p+1=q*q^e := hi
        have h₅ : 3*(q-1)-4+4=3*(q-1) := by omega
        nlinarith only [hs,hge,congrArg (· * (q-1)) h₅,
          congrArg (· * (q^e)) (show q-3+3=q by omega),
          congrArg (· * (q^e)) (show q-1+1=q by omega),show 0 < q-1 by omega]
      omega
    have hh : R+q = 2*p := by
      obtain ⟨u,hu⟩ := hd
      by_cases h : u=1
      · rwa [h,mul_one] at hu
      by_cases hz : u=0
      · rw [hz,mul_zero] at hu;omega
      have := Nat.mul_le_mul_left (2*p) (show 2 ≤ u by omega)
      omega
    left
    refine ⟨hl,hh,Nat.eq_of_mul_eq_mul_left H.pp.pos ?_⟩
    nlinarith only [hl,hi,congrArg (· * q^e) hh]
  · right
    have hr : R = 2*p+q := by
      have hle : 2*p ≤ R := by
        by_contra! hh
        exact H.fresh (dvd_of_eq (hd.eq_of_lt_of_lt hh (by omega)).symm)
      change R%(2*p) = q%(2*p) at hd
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : R-2*p < 2*p),
        Nat.mod_eq_of_lt (by omega : q < 2*p)] at hd
      omega
    refine ⟨hu,hr,Nat.eq_of_mul_eq_mul_left H.pp.pos ?_⟩
    nlinarith only [hu,hi,congrArg (· * q^e) hr]

end Hit

end MO461219.Large

-- MO461219.Large.Interval
namespace MO461219.Large

variable {a p q e R : ℕ}

namespace Hit

variable (H : Hit a p q e R)

include H

theorem distance : (q-1)*(p-q^e)+1 = q^e ∧ q^e ≤ p := by
  have hi := block_identity H.qp.one_lt.le e
  rw [H.pure,pow_succ'] at hi
  have hs : q^e ≤ p := (OddPower.block_strict H.ep).le.trans H.pure.le
  refine ⟨?_, hs⟩
  have hl := congrArg ((q-1) * ·) (Nat.sub_add_cancel hs)
  have hm := congrArg (· * q^e) (Nat.sub_add_cancel H.qp.one_lt.le)
  nlinarith only [hi,hl,hm]

theorem outside : a < p ∧ p < 2*a ∧ 8 ≤ a := by
  have hq := H.base
  have hs := H.shape
  have hsq := Nat.pow_le_pow_right H.qp.pos H.repeated
  obtain ⟨hi,hle⟩ := H.distance
  let v := p-q^e
  have hv : p = q^e+v := by unfold v;omega
  have hv' : (q-1)*v+1=q^e := hi
  have hvq : q ≤ v := by
    by_contra! h
    have Hlt := Nat.mul_le_mul_left (q-1) h.le
    have hm := congrArg (· * q) (Nat.sub_add_cancel H.qp.one_lt.le)
    nlinarith only [hv',Hlt,hsq,hm,hq]
  have hv2 : 2*v+1 ≤ q^e := by
    have := Nat.mul_le_mul_right v (show 2 ≤ q-1 by omega)
    omega
  have ha : 8 ≤ a := by
    have hi : 2*q^2 ≥ q+15 := by nlinarith
    omega
  omega

end Hit

theorem dominant (ha : 0 < a) (hp : p.Prime) (ho : Odd p) (hl : 2*a ≤ p)
    (h : p ∣ sigma (2*(a*p)-1) * sigma (2*(a*p)+1)) : (2*(a*p)-1).Prime := by
  by_contra hc
  obtain ⟨q,e,R,H⟩ := find ha hp ho (by omega) hc h
  exact H.outside.2.1.not_ge hl

end MO461219.Large

-- MO461219.Dual.Plain
namespace MO461219.Dual

variable {a p q b R h k : ℕ}

structure Plain (a p q : ℕ) : Prop where
  source : ∃ b R, b.Prime ∧ 0 < R ∧ ¬ b ∣ R ∧ p ∣ b+1 ∧
    (R*b+1=2*(a*p*q) ∨ R*b=2*(a*p*q)+1)

structure Line (a p q h k : ℕ) : Prop where
  hp : 0 < h
  kp : 0 < k
  eq : (a*q+k = 2*h*k*p+h) ∨ (a*q+k+h = 2*h*k*p ∧ h ≠ k)

def Within (a p q B : ℕ) : Prop :=
  a*q ≤ B*p+B ∧ B*p ≤ a*q+B

theorem Line.within (l : Line a p q h k) : Within a p q (2*h*k) := by
  have hh := l.hp
  have hk := l.kp
  have h1 := Nat.le_mul_of_pos_left k hh
  have h2 := Nat.le_mul_of_pos_right h hk
  have h3 : h+k ≤ 2*h*k := by nlinarith
  unfold Within
  rcases l.eq with h|⟨h,_⟩ <;> omega

theorem simple_line_base (hp : p.Prime) (ho : Odd p)
    (hc : ¬(2*(a*p*q)-1).Prime) (f : Plain a p q) : ∃ h k b, b.Prime ∧ b+1=2*p*h ∧ Line a p q h k := by
  obtain ⟨b,R,hb,hR,hn,hd,he⟩ := f.source
  have hodd := Nat.odd_iff.mpr (by omega : (R*b)%2=1)
  have h₀ := Nat.odd_iff.mp (Nat.odd_mul.mp hodd).1
  have h₁ := Nat.odd_iff.mp (Nat.odd_mul.mp hodd).2
  have hcop := Nat.coprime_two_left.mpr ho
  obtain ⟨h,hh⟩ := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ b+1 by omega) hd
  have hh' : 0 < h := Nat.pos_of_mul_pos_left (show 0 < 2*p*h by omega)
  have h₃ : 2*p ∣ 2*(a*p*q) := by
    rw [show 2*(a*p*q)=2*p*(a*q) by ring]
    exact dvd_mul_right _ _
  have hr : 2*p ∣ R*(b+1) := dvd_mul_of_dvd_right ⟨h,hh⟩ _
  rw [mul_add,mul_one] at hr
  rcases he with hL|hU
  · have hne : R ≠ 1 := by
      intro h'
      rw [h',one_mul] at hL
      exact hc (by rw [← hL,Nat.add_sub_cancel];exact hb)
    have h₂ := Nat.dvd_sub hr h₃
    rw [show R*b+R-2*(a*p*q)=R-1 by omega] at h₂
    obtain ⟨k,hk⟩ := h₂
    have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < 2*p*k by omega)
    refine ⟨h,k,b,hb,hh,hh',hk',.inl ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*p from by have := hp.pos; omega)
    have ht : R = 2*p*k+1 := by omega
    nlinarith only [hL,congrArg (R * ·) hh,congrArg (fun z => z*(2*p*h)) ht,ht]
  · have h₂ := Nat.dvd_sub hr h₃
    rw [show R*b+R-2*(a*p*q)=R+1 by omega] at h₂
    obtain ⟨k,hk⟩ := h₂
    have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < 2*p*k by omega)
    refine ⟨h,k,b,hb,hh,hh',hk',.inr ⟨?_,?_⟩⟩
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*p from by have := hp.pos;omega)
      nlinarith only [hU,congrArg (R * ·) hh,congrArg (fun z => z*(2*p*h)) hk,hk]
    · intro heq
      rw [heq] at hh
      exact hn (by rw [show R=b by omega])

theorem simple_line (hp : p.Prime) (ho : Odd p)
    (hc : ¬(2*(a*p*q)-1).Prime) (f : Plain a p q) : ∃ h k, Line a p q h k := by
  obtain ⟨h,k,_,_,_,l⟩ := simple_line_base hp ho hc f
  exact ⟨h,k,l⟩

end MO461219.Dual

-- MO461219.Dual.Det
namespace MO461219.Dual

variable {a p q h k B D : ℕ}

theorem same (hh : 0 < h) (hd : h*k ∣ h^2+k^2) : h=k := by
  let g := h.gcd k
  let x := h/g
  let y := k/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hh
  have hx : g*x=h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h k)
  have hy : g*y=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right h k)
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hf : x*y ∣ x^2+y^2 := by
    apply (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (n := 2) hg)).mp
    rw [show g^2*(x*y)=g*x*(g*y) by ring,show g^2*(x^2+y^2)=(g*x)^2+(g*y)^2 by ring,
      hx,hy]
    exact hd
  have h₁ : x ∣ y^2 := (Nat.dvd_add_right (dvd_pow_self x (by decide : 2 ≠ 0))).mp
    ((dvd_mul_right _ _).trans hf)
  have h₂ : y ∣ x^2 := (Nat.dvd_add_left (dvd_pow_self y (by decide : 2 ≠ 0))).mp
    ((dvd_mul_left _ _).trans hf)
  rw [←hx,←hy,(hxy.pow_right 2).eq_one_of_dvd h₁,(hxy.symm.pow_right 2).eq_one_of_dvd h₂]

theorem Line.no_divisor (l : Line a p q h k)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (ha : a < p) :
    ¬ 2*h*k ∣ a^2 := by
  intro hd
  have h₁ : h*k ∣ a*q ^ 2 * a := by
    rw [show a*q^2*a=a^2*q^2 by ring]
    exact dvd_mul_of_dvd_left ((show h*k ∣ 2*h*k by rw [mul_assoc];exact dvd_mul_left _ _).trans hd) _
  have h₂ : h*k ∣ (a*q)^2 := by rw [show (a*q)^2=a*q^2*a by ring];exact h₁
  have h₃ : h*k ∣ 2*h*k*p := by
    rw [mul_assoc 2 h k]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₄ : h*k ∣ h^2+k^2 := by
    have hterm : h*k ∣ 2*h*k := by rw [mul_assoc];exact dvd_mul_left _ _
    rcases l.eq with hL|⟨hU,_⟩
    · have he : (a*q)*(a*q) + 2*h*k + 2*k*(2*h*k*p) =
          h^2+k^2 + (2*h*k*p)^2 + 2*h*(2*h*k*p) := by
        nlinarith only [congrArg (fun y => y^2) hL,congrArg ((2*k)* ·) hL]
      have hdiv := dvd_add (dvd_add (show h*k ∣ (a*q)*(a*q) by rw [←sq];exact h₂) hterm)
        (dvd_mul_of_dvd_right h₃ (2*k))
      rw [he,Nat.dvd_add_left (dvd_mul_of_dvd_right h₃ _),
        Nat.dvd_add_left (h₃.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))] at hdiv
      exact hdiv
    · have he : (a*q)^2 + (2*h*k*p)^2 = h^2+k^2 + 2*h*k + 2*(a*q)*(2*h*k*p) := by
        nlinarith only [congrArg (fun y => y^2) hU,congrArg ((2*(a*q))* ·) hU]
      have hdiv := dvd_add h₂ (h₃.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
      rw [he,Nat.dvd_add_left (dvd_mul_of_dvd_right h₃ _),
        Nat.dvd_add_left hterm] at hdiv
      exact hdiv
  have hh := same l.hp h₄
  rcases l.eq with hL|⟨_,hU⟩
  · rw [hh] at hL
    have hdiv : p ∣ a*q := (Nat.add_right_cancel hL).symm ▸ dvd_mul_left _ _
    have hpa : p ∣ a := (hp.dvd_mul.mp hdiv).resolve_right
      ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hne)
    have hpos := Nat.pos_of_mul_pos_right (show 0 < a*q by
      rw [Nat.add_right_cancel hL]
      have := l.kp
      have := hp.pos
      positivity)
    exact ha.not_ge (Nat.le_of_dvd hpos hpa)
  · exact hU hh

end MO461219.Dual

-- MO461219.Dual.Squarefree
namespace MO461219.Dual

variable {n a p q x : ℕ}

def Repeated (n p : ℕ) : Prop :=
  ∃ b e R, b.Prime ∧ 2 ≤ e ∧ 0 < R ∧ ¬ b ∣ R ∧ p ∣ block b e ∧
    (R*b^e+1=2*n ∨ R*b^e=2*n+1)

theorem select (hn : 1 < a*p*q) (hp : p.Prime)
    (hd : p ∣ sigma (2*(a*p*q)-1)*sigma (2*(a*p*q)+1)) :
    Plain a p q ∨ Repeated (a*p*q) p := by
  have h : ∃ b e R, b.Prime ∧ 0 < e ∧ 0 < R ∧ ¬b ∣ R ∧ p ∣ block b e ∧
      (R*b^e+1=2*(a*p*q) ∨ R*b^e=2*(a*p*q)+1) := by
    rcases hp.dvd_mul.mp hd with h|h
    · obtain ⟨b,e,R,hb,he,hr,hf,hx,ht⟩ := Large.select (by omega) hp h
      exact ⟨b,e,R,hb,he,hr,hf,ht,.inl (by omega)⟩
    · obtain ⟨b,e,R,hb,he,hr,hf,hx,ht⟩ := Large.select (by omega) hp h
      exact ⟨b,e,R,hb,he,hr,hf,ht,.inr hx⟩
  obtain ⟨b,e,R,hb,he,hr,hf,ht,hx⟩ := h
  by_cases h1 : e=1
  · subst e
    rw [pow_one] at hx
    rw [show block b 1 = b+1 by simp [block,Finset.sum_range_succ,add_comm]] at ht
    exact .inl ⟨b,R,hb,hr,hf,ht,hx⟩
  · exact .inr ⟨b,e,R,hb,by omega,hr,hf,ht,hx⟩

end MO461219.Dual

namespace MO461219

end MO461219

-- MO461219.PowerEnds
namespace MO461219

open Finset

theorem block_congr {x y d : ℕ} (h : x ≡ y [MOD d]) (e : ℕ) :
    block x e ≡ block y e [MOD d] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block x (e + 1) = block x e + x ^ (e + 1) from sum_range_succ _ _,
      show block y (e + 1) = block y e + y ^ (e + 1) from sum_range_succ _ _]
    exact ih.add (h.pow _)

theorem block_even_index (q s : ℕ) :
    block q (2 * s + 2) = q * (q + 1) * block (q ^ 2) s + 1 := by
  have aux (k : ℕ) : block q (k + 1) = q * block q k + 1 := by
    rw [block, sum_range_succ', block, mul_sum]
    simp only [pow_succ', pow_zero]
  rw [aux (2 * s + 1), block_odd_index, mul_assoc]

def alternating (A e : ℕ) : ℕ :=
  if Odd e then (A - 1) * block (A ^ 2) (e / 2)
  else if e = 0 then 1 else A * (A - 1) * block (A ^ 2) (e / 2 - 1) + 1

theorem lower_alternating {q A d e : ℕ} (ha : 0 < A)
    (hd : d ∣ A + q) (hs : d ∣ block q e) : d ∣ alternating A e := by
  have h₁ : A + q ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hd
  have h₂ : q ^ 2 ≡ A ^ 2 [MOD d] := by
    have ht := h₁.mul_left q
    have hu := h₁.mul_left A
    rw [mul_add, mul_zero] at ht hu
    rw [mul_comm A q, add_comm] at hu
    rw [sq, sq]
    exact Nat.ModEq.add_left_cancel' (q * A) (ht.trans hu.symm)
  have h₃ : A - 1 + (q + 1) ≡ 0 [MOD d] := by
    rw [show A - 1 + (q + 1) = A + q by omega]
    exact h₁
  unfold alternating
  split
  next he =>
    obtain ⟨s, rfl⟩ := he
    rw [block_odd_index] at hs
    rw [show (2 * s + 1) / 2 = s by omega, ← Nat.modEq_zero_iff_dvd]
    have ht := h₃.mul_right (block (q ^ 2) s)
    rw [add_mul, zero_mul] at ht
    have hh := Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr hs)
      (show (A - 1) * block (q ^ 2) s + (q + 1) * block (q ^ 2) s ≡ 0 + 0 [MOD d] from ht)
    exact ((block_congr h₂ s).symm.mul_left _).trans hh
  next he =>
    split
    next he' => subst e; simpa [block] using hs
    next he' =>
      have heven : e % 2 = 0 := by rw [Nat.odd_iff] at he; omega
      obtain ⟨s, rfl⟩ : ∃ s, e = 2 * s + 2 := ⟨e / 2 - 1, by omega⟩
      rw [block_even_index] at hs
      have hmul : q * (q + 1) ≡ A * (A - 1) [MOD d] := by
        have ht := h₁.mul_right (q + 1)
        have hu := h₃.mul_left A
        rw [add_mul, zero_mul] at ht
        rw [mul_add, mul_zero, add_comm] at hu
        exact Nat.ModEq.add_left_cancel' _ (ht.trans hu.symm)
      rw [show (2 * s + 2) / 2 - 1 = s by omega, ← Nat.modEq_zero_iff_dvd]
      exact ((hmul.mul (block_congr h₂ s)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hs)

end MO461219

-- MO461219.Double.Hit
namespace MO461219.Double

variable {a P b e R B H k : ℕ}

structure Hit (a P b e R : ℕ) : Prop where
  pp : P.Prime
  po : Odd P
  bp : b.Prime
  ep : 2 ≤ e
  rp : 0 < R
  fresh : ¬b ∣ R
  source : P ∣ block b e
  side : R*b^e+1 = 2*a*P ∨ R*b^e = 2*a*P+1

structure Row (a P b e H k : ℕ) : Prop where
  pp : P.Prime
  po : Odd P
  bp : b.Prime
  bo : Odd b
  ep : 2 ≤ e
  hp : 0 < H
  kp : 0 < k
  pure : block b e = H*P
  offset : 2*a+H*(b-1)=2*k*b^e ∨ 2*a=2*k*b^e+H*(b-1)

namespace Hit

variable (h : Hit a P b e R)

include h

theorem odd : Odd R ∧ Odd b := by
  have ho : Odd (R*b^e) := Nat.odd_iff.mpr (by have hh := h.side;rw [mul_assoc 2 a P] at hh;omega)
  exact ⟨(Nat.odd_mul.mp ho).1,(Nat.odd_pow_iff (by have := h.ep;omega)).mp
    (Nat.odd_mul.mp ho).2⟩

theorem offsets :
    (R*b^e+1 = 2*a*P ∧ 2*P ∣ R+b) ∨ (R*b^e = 2*a*P+1 ∧ R ≡ b [MOD 2*P]) := by
  have hco := Nat.coprime_two_left.mpr h.po
  have ho := Nat.odd_iff.mp h.odd.1
  have ho' := Nat.odd_iff.mp h.odd.2
  have hd : P ∣ 2*a*P := dvd_mul_left _ _
  rcases h.side with hl|hu
  · exact .inl ⟨hl,hco.mul_dvd_of_dvd_of_dvd (by omega)
      (lower_transfer h.bp.one_lt.le hl hd h.source)⟩
  · exact .inr ⟨hu,(Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨show R%2=b%2 by omega,upper_transfer h.bp.one_lt.le hu hd h.source⟩⟩

theorem below (hs : R*b^e < B*P^2) (hl : B^2+1 < P+B) : b < P := by
  by_contra! hge
  have h₁ := Nat.pow_le_pow_right h.bp.pos h.ep
  have h₂ := (Nat.pow_le_pow_left hge 2).trans h₁
  have h₃ := Nat.le_mul_of_pos_left (b^e) h.rp
  have hr : R < B := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left R h₂).trans_lt hs)
  have he : e = 2 := by
    by_contra hne
    have h₄ := Nat.pow_le_pow_right h.bp.pos (show 3 ≤ e by have := h.ep;omega)
    have h₅ := Nat.mul_le_mul_right (P^2) (show B ≤ P by nlinarith only [hl,sq_nonneg ((B:ℤ)-1)])
    nlinarith only [h₃,h₄,Nat.pow_le_pow_left hge 3,h₅,hs]
  have hi : R^2+R+1<P := by
    nlinarith only [hl,Nat.pow_le_pow_left (show R+1 ≤ B by omega) 2,hr,
      Nat.mul_le_mul_left B (show R+1 ≤ B by omega),
      Nat.mul_le_mul_left (R+1) (show R+1 ≤ B by omega)]
  have hpos := h.rp
  have hd := h.source
  rw [he] at hd
  rcases h.offsets with ⟨_,hd'⟩|⟨_,hm⟩
  · have ht := lower_alternating h.rp ((dvd_mul_left P 2).trans hd') hd
    rw [show alternating R 2 = R*(R-1)+1 by
      simp [alternating,show ¬ Odd 2 by decide,block]] at ht
    have := Nat.le_of_dvd (by omega) ht
    nlinarith only [this,hi,Nat.mul_le_mul_left R (Nat.sub_le R 1),Nat.zero_le R]
  · have ht := (block_congr (hm.of_dvd (dvd_mul_left P 2)) 2).trans hd.modEq_zero_nat
    have hle := Nat.le_of_dvd (block_pos R 2) (Nat.modEq_zero_iff_dvd.mp ht)
    rw [show block R 2 = 1+R+R^2 by simp [block,Finset.sum_range_succ]] at hle
    omega

theorem min_sum (hb : b < P) : 2*P ≤ R+b := by
  have hr := h.rp
  rcases h.offsets with ⟨_,hl⟩|⟨_,hu⟩
  · exact Nat.le_of_dvd (by omega) hl
  · by_contra! hh
    exact h.fresh (dvd_of_eq (hu.eq_of_lt_of_lt (by omega) (by omega)).symm)

theorem size (hs : R*b^e < B*P^2) (hb : b < P) : b^e < B*P := by
  have hm := h.min_sum hb
  apply Nat.lt_of_mul_lt_mul_left (a := P)
  nlinarith only [hs,Nat.mul_le_mul_right (b^e) (show P ≤ R by omega)]

theorem row (hb : b < P) : ∃ H k, Row a P b e H k := by
  have hm := h.min_sum hb
  obtain ⟨H,hH⟩ := h.source
  rw [mul_comm] at hH
  have hp : 0 < H := Nat.pos_of_mul_pos_right (hH ▸ block_pos b e : 0 < H*P)
  have hi := block_identity h.bp.one_lt.le e
  rw [hH,pow_succ'] at hi
  rcases h.offsets with ⟨hl,hd⟩|⟨hu,hd⟩
  · obtain ⟨k,hk⟩ := hd
    refine ⟨H,k,h.pp,h.po,h.bp,h.odd.2,h.ep,hp,
      Nat.pos_of_mul_pos_left (by have := h.rp;omega : 0 < 2*P*k),hH,.inl ?_⟩
    apply Nat.eq_of_mul_eq_mul_left h.pp.pos
    nlinarith only [hl,hi,congrArg (· * b^e) hk]
  · obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show b ≤ R by omega)).mp hd.symm
    refine ⟨H,k,h.pp,h.po,h.bp,h.odd.2,h.ep,hp,
      Nat.pos_of_mul_pos_left (by omega : 0 < 2*P*k),hH,.inr ?_⟩
    apply Nat.eq_of_mul_eq_mul_left h.pp.pos
    nlinarith only [hu,hi,congrArg (· * b^e) (show R = 2*P*k+b by omega)]

end Hit

namespace Row

variable (h : Row a P b e H k)

include h

theorem base : 3 ≤ b := by
  have := h.bp.two_le
  have := Nat.odd_iff.mp h.bo
  omega

theorem geom : (b-1)*(H*P)+1=b*b^e := by
  rw [←h.pure,block_identity h.bp.one_lt.le,pow_succ']

theorem sq : b^2 ≤ b^e := Nat.pow_le_pow_right h.bp.pos h.ep

theorem growth : 2*(H*P) < 3*b^e := by
  rw [←h.pure]
  exact block_geometric_bound (by decide : 2 ≤ 3) h.base e

theorem more : b^e < H*P := by
  rw [←h.pure]
  exact OddPower.block_strict (by have := h.ep;omega)

theorem coprime : b.Coprime H :=
  (show b.Coprime (H*P) by rw [←h.pure];exact block_coprime).of_dvd_right (dvd_mul_right _ _)

theorem parity : H%2 = (e+1)%2 := by
  have ho := block_at_one (show b ≡ 1 [MOD 2] from Nat.odd_iff.mp h.bo) e
  rw [h.pure] at ho
  change (H*P)%2=(e+1)%2 at ho
  rwa [Nat.mul_mod,Nat.odd_iff.mp h.po,mul_one,Nat.mod_mod] at ho

end Row

end MO461219.Double

-- MO461219.Double.Larger
namespace MO461219.Double

variable {p q b e R H k : ℕ}

theorem prime_gap (hp : Odd p) (hq : Odd q) (hpq : p < q) : p+2 ≤ q := by
  have := Nat.odd_iff.mp hp
  have := Nat.odd_iff.mp hq
  omega

theorem small_block (h : Hit (2*p) q b e R) (hl : 17 ≤ q) (hpq : p+2 ≤ q) :
    b < q ∧ b^e < 4*q ∧ 2*q ≤ R+b ∧ R*b^e+8*q ≤ 4*q^2+1 := by
  have hs : R*b^e+8*q ≤ 4*q^2+1 := by
    have h₁ := Nat.mul_le_mul_right q hpq
    rcases h.side with ht|ht <;> nlinarith only [h₁,ht]
  have hs' : R*b^e < 4*q^2 := by omega
  have hb := h.below hs' (by omega)
  exact ⟨hb,h.size hs' hb,h.min_sum hb,hs⟩

theorem pure (h : Hit (2*p) q b e R) (hl : 17 ≤ q) (hpq : p+2 ≤ q)
    (t : Row (2*p) q b e H k) : H=1 := by
  obtain ⟨hb,hsize,hmin,hmax⟩ := small_block h hl hpq
  have hsq := t.sq
  have h3 := t.base
  have hp := t.hp
  have hbq : b+1<q := by
    have := Nat.odd_iff.mp t.bo
    have := Nat.odd_iff.mp t.po
    omega
  by_cases h2 : H=2
  · subst H
    have hodd := t.parity
    obtain ⟨s,he⟩ : Odd e := Nat.odd_iff.mpr (by omega)
    have hd : b+1 ∣ 2*q := by
      rw [← t.pure,he,block_odd_index]
      exact dvd_mul_right _ _
    have hc : (b+1).Coprime q := (t.pp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hbq)).symm
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hd)
    omega
  by_contra h1
  have ht : 12*q < 5*b^e := by
    by_cases h4 : 4 ≤ H
    · have h₁ := Nat.mul_le_mul_right q h4
      have := t.growth
      omega
    have he : H=3 := by omega
    subst H
    have h5 : 5 ≤ b := by
      have hn : b ≠ 3 := by
        intro h
        have := t.coprime
        rw [h] at this
        exact (by decide : ¬ Nat.Coprime 3 3) this
      have := Nat.odd_iff.mp t.bo
      omega
    have h₁ := block_geometric_bound (by decide : 2 ≤ 5) h5 e
    rw [t.pure] at h₁
    omega
  have hR : 3*R+9 < 5*q := by
    nlinarith only [Nat.mul_le_mul_left R ht.le,hmax,hl]
  have h₁ : q+9 ≤ 3*b := by omega
  nlinarith only [Nat.pow_le_pow_left h₁ 2,hsq,hsize,sq_nonneg ((q:ℤ)-9)]

theorem two (hpq : p+2 ≤ q) (t : Row (2*p) q b e 1 k) : k=1 ∨ k=2 := by
  have hk := t.kp
  by_contra! hh
  have ht := Nat.mul_le_mul_right (b^e) (show 3 ≤ k by omega)
  have he := t.offset
  simp only [one_mul] at he
  have h₁ : 6*b^e ≤ 4*p+(b-1) := by
    rw [mul_assoc 2 k] at he
    omega
  have h3 := t.base
  by_cases hb : b=3
  · subst b
    have hi := t.geom
    simp only [one_mul] at hi
    omega
  have h5 : 5 ≤ b := by have := Nat.odd_iff.mp t.bo;omega
  have hs := t.more
  rw [one_mul] at hs
  have hsq := t.sq
  have h₂ := block_geometric_bound (by decide : 2 ≤ 5) h5 e
  rw [t.pure,one_mul] at h₂
  nlinarith only [h₂,h₁,hsq,h5,Nat.sub_le b 1,hpq,Nat.mul_le_mul_left b h5]

theorem not_plain (hq : q.Prime) (ho : Odd q) (hpq : p+2 ≤ q)
    (hc : ¬(2*(2*q*p)-1).Prime) (f : Dual.Plain 2 q p) : False := by
  obtain ⟨i,j,l⟩ := Dual.simple_line hq ho hc f
  have h₁ : 2 ≤ 2*i*j := by
    have hi := l.hp
    have hj := l.kp
    nlinarith only [Nat.mul_le_mul (show 1 ≤ i by omega) (show 1 ≤ j by omega)]
  have h₂ := l.within.2
  have h₃ := Nat.mul_le_mul_right (q-1) h₁
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,mul_one,mul_one] at h₃
  omega

theorem larger (hq : q.Prime) (ho : Odd q) (hl : 17 ≤ q) (hpq : p+2 ≤ q)
    (hn : 1 < 2*p*q) (hc : ¬(2*(2*p*q)-1).Prime)
    (hd : q ∣ sigma (2*(2*p*q)-1)*sigma (2*(2*p*q)+1)) :
    ∃ b e k, Row (2*p) q b e 1 k ∧ (k=1 ∨ k=2) := by
  have ht : 2*q*p=2*p*q := by ring
  rcases Dual.select (by rw [ht];exact hn : 1 < 2*q*p) hq (by rw [ht];exact hd) with f|f
  · exact (not_plain hq ho hpq (by rw [ht];exact hc) f).elim
  rw [ht] at f
  obtain ⟨b,e,R,hb,he,hr,hf,hs,hm⟩ := f
  have h : Hit (2*p) q b e R :=
    ⟨hq,ho,hb,he,hr,hf,hs,by rw [mul_assoc 2 (2*p) q];exact hm⟩
  obtain ⟨H,k,t⟩ := h.row (small_block h hl hpq).1
  have hH := pure h hl hpq t
  subst H
  exact ⟨b,e,k,t,two hpq t⟩

end MO461219.Double

-- MO461219.Double.Zones
namespace MO461219.Double

variable {p q a b e H k : ℕ}

inductive Zone (p q : ℕ) : Prop where
  | near (h : 8*q ≤ 9*p)
  | middle (lo : 4*p+4 < 2*q) (hi : 50*q ≤ 106*p)
  | seven (h : 6*q=14*p+20)
  | three (h : 2*q+4=6*p) (pow : ∃ e : ℕ, 2 ≤ e ∧ Even e ∧ 2*p=3^e+1)

theorem Row.prefix_bound (t : Row a p b e H k) : b^e+(b+1) ≤ H*p := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' t.ep
  rw [←t.pure,hd,block,Finset.sum_range_succ,add_comm]
  apply Nat.add_le_add_right
  rw [show b+1 = ∑ i ∈ Finset.range 2, b^i by simp [Finset.sum_range_succ,add_comm]]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem Row.prefix_bound_sq (t : Row a p b e H k) (ho : H%2=0) :
    b^e+(b^2+b+1) ≤ H*p := by
  have h₁ := t.parity
  have h₂ := t.ep
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ e by omega)
  rw [←t.pure,hd,block,Finset.sum_range_succ,add_comm]
  apply Nat.add_le_add_right
  rw [show b^2+b+1 = ∑ i ∈ Finset.range 3, b^i by
    simp [Finset.sum_range_succ];ring]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem Row.even (t : Row a p b e 1 k) : Even e := by
  have := t.parity
  rw [Nat.even_iff]
  omega

theorem Row.sq_mod (t : Row a p b e 1 k) : (b^e)%8=1 := by
  obtain ⟨i,hi⟩ := t.even
  rw [hi,←two_mul,pow_mul]
  simpa only [one_pow,Nat.ModEq,Nat.reduceMod] using (odd_square_mod_eight t.bo).pow i

theorem two_zone (ho : Odd p) (t : Row (2*p) q b e 1 2) : Zone p q := by
  have hb := t.base
  have h₁ := t.sq_mod
  have h₂ := Nat.odd_iff.mp ho
  have h₃ := t.offset
  simp only [one_mul] at h₃
  have h17 : 17 ≤ b := by
    have hn : b ≠ 9 := fun h => (by decide : ¬Nat.Prime 9) (h ▸ t.bp)
    omega
  have h₄ := block_geometric_bound (by decide : 2 ≤ 17) h17 e
  rw [t.pure,one_mul] at h₄
  have h₅ : 17*b ≤ b^e := by nlinarith only [t.sq,Nat.mul_le_mul_right b h17]
  exact .near (by omega)

theorem one_zone (hp : p.Prime) (ho : Odd p) (hl : 100000 ≤ p)
    (t : Row (2*p) q b e 1 1) : Zone p q := by
  have hb := t.base
  have h₁ := t.sq_mod
  have h₂ := Nat.odd_iff.mp ho
  have h₃ := t.offset
  simp only [one_mul] at h₃
  have hi := t.geom
  rw [one_mul] at hi
  have hc : b=3 ∨ b=7 ∨ b=11 ∨ 19 ≤ b := by
    have hn : b ≠ 15 := fun h => (by decide : ¬Nat.Prime 15) (h ▸ t.bp)
    omega
  rcases hc with h|h|h|h
  · subst b
    exact .three (by omega) ⟨e,t.ep,t.even,by omega⟩
  · subst b
    exact .seven (by omega)
  · subst b
    obtain ⟨i,hi'⟩ := t.even
    have hm : (11^e)%3=1 := by
      rw [hi',←two_mul,pow_mul]
      simpa only [one_pow,Nat.ModEq,Nat.reduceMod] using (show 11^2 ≡ 1 [MOD 3] by decide).pow i
    have hd : 3 ∣ p := by omega
    have := hp.eq_one_or_self_of_dvd _ hd
    omega
  · have hs := t.prefix_bound
    rw [one_mul] at hs
    have h₄ := block_geometric_bound (by decide : 2 ≤ 19) h e
    rw [t.pure,one_mul] at h₄
    have h₅ := t.sq
    have h₆ : 100*b ≤ p := by
      by_contra! hn
      have h₇ : 1000 ≤ b := by omega
      have h₈ : 1000*b ≤ b^e := by nlinarith only [h₅,Nat.mul_le_mul_right b h₇]
      omega
    exact .middle (by omega) (by omega)

theorem Zone.high (h : Zone p q) (hl : 100000 ≤ p) : q ≤ 3*p := by
  cases h <;> omega

end MO461219.Double

-- MO461219.Double.Estimate
namespace MO461219.Double

variable {p q b e R H k M S : ℕ}

structure Estimate (p q b M S : ℕ) : Prop where
  size : 100000 ≤ p
  three : 3 ≤ b
  high : M ≤ 9
  maxs : S ≤ M*p
  lower : ∀ c : ℕ, c ≤ b → (c-1)*(M*p) ≤ c*S
  upper : ∀ c : ℕ, b ≤ c → c*S ≤ (c-1)*(M*p)+9
  left : 400*q ≤ 200*S+M*p
  right : 200*S ≤ 400*q+M*p

theorem Row.estimate (t : Row (2*q) p b e H k) (hl : 100000 ≤ p)
    (hq : q ≤ 3*p) (hs : b^e < 13*p) : Estimate p q b (k*H) (k*b^e) := by
  have hb := t.base
  have hi := t.growth
  have hd := t.offset
  rw [mul_assoc 2 k] at hd
  have hh : H ≤ 19 := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show 20 ≤ H by omega)
    omega
  have h₁ : 75*b ≤ p := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_right b (show 1000 ≤ b by omega)
    nlinarith only [t.sq,h₂,hs,h]
  have h₂ := Nat.mul_le_mul_right (b-1) hh
  have h₃ : k*H ≤ 9 := by
    have h₄ := Nat.mul_le_mul_left k hi.le
    by_contra! h
    have h₅ := Nat.mul_le_mul_right p (show 10 ≤ k*H by omega)
    rcases hd with h₆|h₆ <;> nlinarith only [h₁,h₂,h₄,h₅,h₆,hq,hl,Nat.sub_le b 1]
  have hk := t.kp
  have h₄ := (Nat.le_mul_of_pos_left H hk).trans h₃
  have h₅ : 100*b ≤ p := by
    by_contra! h
    have h₆ := Nat.mul_le_mul_right b (show 1000 ≤ b by omega)
    nlinarith only [t.sq,h₆,t.more,Nat.mul_le_mul_right p h₄,h]
  have h₆ : 100*(H*(b-1)) ≤ k*H*p := by
    nlinarith only [Nat.mul_le_mul (Nat.le_mul_of_pos_left H hk)
      (show 100*(b-1) ≤ p by omega)]
  have h₇ : k*b^e ≤ k*H*p := by rw [mul_assoc];exact Nat.mul_le_mul_left k t.more.le
  have hk9 := (Nat.le_mul_of_pos_right k t.hp).trans h₃
  have h₈ : b*(k*b^e)+k*H*p=b*(k*H*p)+k := by
    nlinarith only [congrArg (k * ·) t.geom,
      congrArg (· * (k*H*p)) (Nat.sub_add_cancel (show 1 ≤ b by omega))]
  refine ⟨hl,hb,h₃,h₇,?_,?_,by omega,by omega⟩
  · intro c hc
    by_cases hz : c=0
    · simp [hz]
    nlinarith only [h₈,Nat.mul_le_mul hc h₇,congrArg (· * (k*H*p))
      (Nat.sub_add_cancel (show 1 ≤ c by omega)),Nat.zero_le k,
      Nat.mul_le_mul_left c h₇,Nat.mul_le_mul_right (k*b^e) hc,
      Nat.mul_le_mul_right (k*H*p-k*b^e) hc,
      congrArg (c* ·) (Nat.sub_add_cancel h₇),congrArg (b* ·) (Nat.sub_add_cancel h₇)]
  · intro c hc
    nlinarith only [h₈,hk9,congrArg (· * (k*H*p)) (Nat.sub_add_cancel (show 1 ≤ c by omega)),
      Nat.mul_le_mul_right (k*H*p-k*b^e) hc,
      congrArg (c* ·) (Nat.sub_add_cancel h₇),congrArg (b* ·) (Nat.sub_add_cancel h₇)]

theorem estimate (h : Hit (2*q) p b e R) (hl : 100000 ≤ p) (hz : Zone p q) :
    ∃ H k, Row (2*q) p b e H k ∧ Estimate p q b (k*H) (k*b^e) := by
  have hq := hz.high hl
  have hs : R*b^e < 13*p^2 := by
    rcases h.side with ht|ht <;>
      nlinarith only [ht,Nat.mul_le_mul_right p hq,hl,Nat.pow_le_pow_left hl 2]
  have hb := h.below hs (by omega)
  obtain ⟨H,k,t⟩ := h.row hb
  exact ⟨H,k,t,t.estimate hl hq (h.size hs hb)⟩

end MO461219.Double

-- MO461219.Double.Separation
namespace MO461219.Double

variable {p q b M S : ℕ}

namespace Estimate

variable (h : Estimate p q b M S)

include h

theorem near (hb : Odd b) (hz : 8*q ≤ 9*p) : M ≤ 2 ∨ (b=3 ∧ M=3) := by
  have h₁ := h.right
  have h₂ := h.lower 3 h.three
  have hl := h.size
  have h₃ : M ≤ 3 := by
    by_contra! hh
    have := Nat.mul_le_mul_right p (show 4 ≤ M by omega)
    omega
  by_cases h₄ : M ≤ 2
  · exact .inl h₄
  have hm : M=3 := by omega
  refine .inr ⟨?_,hm⟩
  by_contra hh
  have h₅ := h.lower 5 (by have := h.three;have := Nat.odd_iff.mp hb;omega)
  rw [hm] at h₁ h₅
  omega

theorem middle (hb : Odd b) (hlo : 4*p+4 < 2*q) (hhi : 50*q ≤ 106*p) :
    M ≤ 4 ∨ (b=3 ∧ M=6) ∨ (b=5 ∧ M=5) := by
  have h₁ := h.right
  have h₂ := h.lower 3 h.three
  have hl := h.size
  have h₃ : M ≤ 6 := by
    by_contra! hh
    have := Nat.mul_le_mul_right p (show 7 ≤ M by omega)
    omega
  have h₄ := h.left
  have h₅ := Nat.odd_iff.mp hb
  have h₆ := h.three
  rcases (by omega : M ≤ 4 ∨ M=5 ∨ M=6) with hm|hm|hm
  · exact .inl hm
  · right;right
    refine ⟨?_,hm⟩
    by_contra hh
    rw [hm] at h₁ h₄
    rcases (by omega : b=3 ∨ 7 ≤ b) with h3|h7
    · have hu := h.upper 3 h3.le
      rw [hm] at hu
      omega
    · have hd := h.lower 7 h7
      rw [hm] at hd
      omega
  · right;left
    refine ⟨?_,hm⟩
    by_contra hh
    have hd := h.lower 5 (by omega)
    rw [hm] at h₁ hd
    omega

theorem seven (hb : b.Prime) (ho : Odd b) (hz : 6*q=14*p+20) :
    b=3 ∧ M=7 := by
  have h₁ := h.right
  have h₂ := h.lower 3 h.three
  have hl := h.size
  have h₃ : M ≤ 7 := by
    by_contra! hh
    have := Nat.mul_le_mul_right p (show 8 ≤ M by omega)
    omega
  have h₄ := h.left
  have h₅ := Nat.odd_iff.mp ho
  have h₆ := h.three
  have h₇ : 5 ≤ M := by
    by_contra! hh
    have := Nat.mul_le_mul_right p (show M ≤ 4 by omega)
    have := h.maxs
    omega
  rcases (by omega : M=5 ∨ M=6 ∨ M=7) with hm|hm|hm
  · have hn : b≠15 := fun he => (by decide : ¬Nat.Prime 15) (he ▸ hb)
    rw [hm] at h₁ h₄
    rcases (by omega : b ≤ 13 ∨ 17 ≤ b) with hu|hd
    · have := h.upper 13 hu
      rw [hm] at this
      omega
    · have := h.lower 17 hd
      rw [hm] at this
      omega
  · rw [hm] at h₁ h₄
    rcases (by omega : b=3 ∨ 5 ≤ b) with h3|h5
    · have := h.upper 3 h3.le
      rw [hm] at this
      omega
    · have := h.lower 5 h5
      rw [hm] at this
      omega
  · refine ⟨?_,hm⟩
    by_contra hh
    have := h.lower 5 (by omega)
    rw [hm] at h₁ this
    omega

theorem three_line (ho : Odd b) (hz : 2*q+4=6*p) :
    M=6 ∨ (b=7 ∧ M=7) ∨ (b=3 ∧ M=9) := by
  have h₁ := h.right
  have h₂ := h.high
  have hl := h.size
  have h₄ := h.left
  have h₅ := Nat.odd_iff.mp ho
  have h₆ := h.three
  have h₇ : 6 ≤ M := by
    by_contra! hh
    have := Nat.mul_le_mul_right p (show M ≤ 5 by omega)
    have := h.maxs
    omega
  rcases (by omega : M=6 ∨ M=7 ∨ M=8 ∨ M=9) with hm|hm|hm|hm
  · exact .inl hm
  · right;left
    refine ⟨?_,hm⟩
    by_contra hh
    rw [hm] at h₁ h₄
    rcases (by omega : b ≤ 5 ∨ 9 ≤ b) with h5|h9
    · have := h.upper 5 h5
      rw [hm] at this
      omega
    · have := h.lower 9 h9
      rw [hm] at this
      omega
  · rw [hm] at h₁ h₄
    rcases (by omega : b=3 ∨ 5 ≤ b) with h3|h5
    · have := h.upper 3 h3.le
      rw [hm] at this
      omega
    · have := h.lower 5 h5
      rw [hm] at this
      omega
  · right;right
    refine ⟨?_,hm⟩
    by_contra hh
    have := h.lower 5 (by omega)
    rw [hm] at h₁ this
    omega

end Estimate

end MO461219.Double

-- MO461219.Double.Simple
namespace MO461219.Double

variable {p q b e h k : ℕ}

theorem no_three (hp : p.Prime) (hb : b.Prime) (hl : 100000 ≤ p)
    (he : 2 ≤ e) (ho : Even e) (ht : 2*p=3^e+1) (hh : b+1=2*p ∨ b+1=6*p) : False := by
  rcases hh with h|h
  · have hd : 3 ∣ b := by rw [show b=3^e by omega];exact dvd_pow_self _ (by omega)
    have := hb.eq_one_or_self_of_dvd _ hd
    omega
  have hm : 3^e%5=1 ∨ 3^e%5=4 := by
    have h₂ := Nat.even_iff.mp ho
    have h4 : (3^4)^(e/4)%5=1 := by
      simpa only [Nat.ModEq,one_pow,Nat.reduceMod] using
        (show 3^4 ≡ 1 [MOD 5] by decide).pow (e/4)
    by_cases h₁ : e%4=0
    · left
      rwa [←pow_mul,show 4*(e/4)=e by omega] at h4
    right
    have h₃ : (3^4)^(e/4)*3^2=3^e := by
      rw [←pow_mul,←pow_add,show 4*(e/4)+2=e by omega]
    rw [←h₃,Nat.mul_mod,h4]
    decide
  rcases hm with h₁|h₁
  · have := hb.eq_one_or_self_of_dvd 5 (by omega)
    omega
  · have := hp.eq_one_or_self_of_dvd 5 (by omega)
    omega

theorem simple (hp : p.Prime) (hq : q.Prime) (ho : Odd p) (hl : 100000 ≤ p)
    (hpq : p < q) (hc : ¬(2*(2*p*q)-1).Prime) (hz : Zone p q)
    (f : Dual.Plain 2 p q) : False := by
  obtain ⟨h,k,b,hb,hh,l⟩ := Dual.simple_line_base hp ho hc f
  have h₁ := l.hp
  have h₂ := l.kp
  have h₃ := l.no_divisor hp hq hpq.ne (by omega)
  have h₄ := l.within.2
  have hq' := hz.high hl
  have hu : 2*h*k ≤ 6 := by
    by_contra! hh'
    have h₅ := Nat.mul_le_mul_right (p-1) hh'
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,mul_one,mul_one] at h₅
    omega
  have h₅ : h*k=3 := by
    rw [mul_assoc] at hu h₃
    have h₆ := Nat.mul_pos h₁ h₂
    rcases (by omega : h*k=1 ∨ h*k=2 ∨ h*k=3) with h|h|h
    · rw [h] at h₃;exact (h₃ (by decide)).elim
    · rw [h] at h₃;exact (h₃ (by decide)).elim
    · exact h
  have h₆ : 6*p ≤ 2*q+6 := by rwa [mul_assoc 2 h k,h₅] at h₄
  cases hz with
  | near => omega
  | middle => omega
  | seven => omega
  | three ht he =>
    obtain ⟨e,he,he',ht'⟩ := he
    refine no_three hp hb hl he he' ht' ?_
    have := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd h ⟨k,h₅.symm⟩
    rcases this with rfl|rfl <;> omega

end MO461219.Double

-- MO461219.Double.Exact
namespace MO461219.Double

variable {p q b e R H k M : ℕ}

namespace Row

variable (t : Row (2*q) p b e H k)

include t

theorem intercept (hm : k*H=M) :
    4*b*q+b*(b-1)*H=2*(b-1)*M*p+2*k ∨
    4*b*q=2*(b-1)*M*p+2*k+b*(b-1)*H := by
  rw [←hm]
  rcases t.offset with h|h
  · left
    nlinarith only [congrArg (b* ·) h,congrArg (2*k* ·) t.geom]
  · right
    nlinarith only [congrArg (b* ·) h,congrArg (2*k* ·) t.geom]

theorem defect (hm : k*H=M) (h : M=2 ∨ M=4 ∨ M=6) :
    2*q+5 ≤ M*p ∨ (M=2 ∧ 2*q ≤ M*p) := by
  have hb := t.base
  have hk := t.kp
  have hH := t.hp
  have hd := t.offset
  rw [mul_assoc 2 k] at hd
  have h₁ : 2*(k*b^e)+2*(k*(b+1)) ≤ 2*(M*p) := by
    nlinarith only [Nat.mul_le_mul_left k t.prefix_bound,congrArg (· * p) hm]
  by_cases hk2 : 2 ≤ k
  · have hl : H ≤ 3 := by
      have := Nat.mul_le_mul_right H hk2
      omega
    have h₂ := Nat.mul_le_mul_right (b+1) hk2
    have h₃ := Nat.mul_le_mul_right (b-1) hl
    left;omega
  have hk1 : k=1 := by omega
  subst k
  rw [one_mul] at hm
  subst M
  have h₂ := t.prefix_bound_sq (by omega)
  have h₃ := Nat.mul_le_mul_right (b-1) (show H ≤ 6 by omega)
  have h₄ : 2*(b^2+b+1) ≥ 6*(b-1)+10 := by
    nlinarith only [hb,Nat.sub_add_cancel (show 1 ≤ b by omega),Nat.mul_le_mul_left b hb]
  rw [one_mul] at hd
  left;omega

theorem below_even (hs : Estimate p q b (k*H) (k*b^e)) (hm : k*H ≤ M)
    (h : M=2 ∨ M=4) : 2*q ≤ M*p := by
  by_cases he : k*H=M
  · have := t.defect he (by omega)
    omega
  have h₁ := hs.left
  have h₂ := hs.maxs
  have h₃ := hs.size
  have h₄ := Nat.mul_le_mul_right p (show k*H+1 ≤ M by omega)
  rw [add_mul,one_mul] at h₄
  rcases h with rfl|rfl <;> omega

theorem prime_split (hm : k*H=M) (hM : M.Prime) :
    (k=1 ∧ H=M) ∨ (k=M ∧ H=1) := by
  have hk := t.kp
  rcases hM.eq_one_or_self_of_dvd k ⟨H,hm.symm⟩ with h|h
  · rw [h,one_mul] at hm
    exact .inl ⟨h,hm⟩
  · rw [h] at hm
    exact .inr ⟨h,Nat.eq_of_mul_eq_mul_left hM.pos (by rwa [mul_one])⟩

theorem boundary (hs : Estimate p q b (k*H) (k*b^e)) (hgap : p+2 ≤ q)
    (hz : Zone p q) : False := by
  have hk := t.kp
  have hH := t.hp
  cases hz with
  | near hn =>
    rcases hs.near t.bo hn with h|⟨rfl,hm⟩
    · have := t.below_even hs h (.inl rfl)
      omega
    have := t.intercept hm
    rcases t.prime_split hm (by decide) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  | middle hlo hhi =>
    rcases hs.middle t.bo hlo hhi with h|⟨rfl,hm⟩|⟨rfl,hm⟩
    · have := t.below_even hs h (.inr rfl)
      omega
    · have ht := t.intercept hm
      have h₁ := Nat.le_mul_of_pos_left H hk
      have h₂ := Nat.le_mul_of_pos_right k hH
      have hd : H=1 ∨ H=2 ∨ H=3 ∨ H=6 := by
        have h₃ : H ∣ 6 := ⟨k,by rw [mul_comm,hm]⟩
        have hn : H≠4 := fun h => (by decide : ¬ 4 ∣ (6:ℕ)) (h ▸ h₃)
        have hn' : H≠5 := fun h => (by decide : ¬ 5 ∣ (6:ℕ)) (h ▸ h₃)
        omega
      rcases hd with rfl|rfl|rfl|rfl <;> omega
    · have := t.intercept hm
      rcases t.prime_split hm (by decide) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  | seven h =>
    obtain ⟨rfl,hm⟩ := hs.seven t.bp t.bo h
    have := t.intercept hm
    rcases t.prime_split hm (by decide) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  | three h _ =>
    rcases hs.three_line t.bo h with hm|⟨rfl,hm⟩|⟨rfl,hm⟩
    · have := t.defect hm (by omega)
      omega
    · have := t.intercept hm
      rcases t.prime_split hm (by decide) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    · have := t.intercept hm
      have hc := t.coprime
      have h₁ : H=1 := by
        have hd : H ∣ 3^2 := (show H ∣ k*H from dvd_mul_left _ _).trans (by rw [hm];decide)
        exact (hc.symm.pow_right 2).eq_one_of_dvd hd
      subst H
      omega

end Row

theorem unbounded (hp : p.Prime) (hq : q.Prime) (ho : Odd p) (ho' : Odd q)
    (hl : 100000 ≤ p) (hpq : p < q) (hn : 1 < 2*p*q) (hc : ¬(2*(2*p*q)-1).Prime)
    (hd : p*q ∣ sigma (2*(2*p*q)-1)*sigma (2*(2*p*q)+1)) : False := by
  have hgap := prime_gap ho ho' hpq
  obtain ⟨b,e,k,t,hk⟩ := larger hq ho' (by omega) hgap hn hc ((dvd_mul_left _ _).trans hd)
  have hz : Zone p q := by
    rcases hk with rfl|rfl
    · exact one_zone hp ho hl t
    · exact two_zone ho t
  rcases Dual.select hn hp ((dvd_mul_right _ _).trans hd) with f|f
  · exact simple hp hq ho hl hpq hc hz f
  obtain ⟨c,l,R,hb,he,hr,hf,hs,hm⟩ := f
  have h : Hit (2*q) p c l R :=
    ⟨hp,ho,hb,he,hr,hf,hs,by rw [show 2*(2*q)*p=2*(2*p*q) by ring];exact hm⟩
  obtain ⟨H,j,r,g⟩ := estimate h hl hz
  exact r.boundary g hgap hz

end MO461219.Double

-- MO461219.Double.Cases
namespace MO461219.Double

def Both (p q : ℕ) : Prop :=
  p*q ∣ sigma (2*(2*p*q)-1)*sigma (2*(2*p*q)+1)

theorem miss_5_11 : ¬ Both 5 11 := by
  unfold Both
  rw [show 2*(2*5*11)-1 = 3 * 73 by decide,
    show 2*(2*5*11)+1 = 13 * 17 by decide,
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_prime (by norm_num : Nat.Prime 3), sigma_prime (by norm_num : Nat.Prime 73),
    sigma_prime (by norm_num : Nat.Prime 13), sigma_prime (by norm_num : Nat.Prime 17)]
  decide +kernel

theorem miss_3_13 : ¬ Both 3 13 := by
  unfold Both
  rw [show 2*(2*3*13)-1 = 5 * 31 by decide,
    show 2*(2*3*13)+1 = 157 by decide,
    sigma_mul (by decide), sigma_prime (by norm_num : Nat.Prime 5),
    sigma_prime (by norm_num : Nat.Prime 31), sigma_prime (by norm_num : Nat.Prime 157)]
  decide +kernel

theorem miss_7_13 : ¬ Both 7 13 := by
  unfold Both
  rw [show 2*(2*7*13)-1 = 3 * 11^2 by decide,
    show 2*(2*7*13)+1 = 5 * 73 by decide,
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_prime (by norm_num : Nat.Prime 3), sigma_prime_pow (by norm_num : Nat.Prime 11) 2,
    sigma_prime (by norm_num : Nat.Prime 5), sigma_prime (by norm_num : Nat.Prime 73)]
  decide +kernel

theorem miss_293_307 : ¬ Both 293 307 := by
  unfold Both
  rw [show 2*(2*293*307)-1 = 19 * 29 * 653 by decide,
    show 2*(2*293*307)+1 = 3 * 5 * 17^2 * 83 by decide,
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_mul (by decide), sigma_prime (by norm_num : Nat.Prime 19),
    sigma_prime (by norm_num : Nat.Prime 29), sigma_prime (by norm_num : Nat.Prime 653),
    sigma_prime (by norm_num : Nat.Prime 3), sigma_prime (by norm_num : Nat.Prime 5),
    sigma_prime_pow (by norm_num : Nat.Prime 17) 2, sigma_prime (by norm_num : Nat.Prime 83)]
  decide +kernel

theorem miss_2503_5113 : ¬ Both 2503 5113 := by
  unfold Both
  rw [show 2*(2*2503*5113)-1 = 3 * 5 * 71^2 * 677 by decide,
    show 2*(2*2503*5113)+1 = 7 * 199 * 36749 by decide,
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_mul (by decide), sigma_prime (by norm_num : Nat.Prime 3),
    sigma_prime (by norm_num : Nat.Prime 5), sigma_prime_pow (by norm_num : Nat.Prime 71) 2,
    sigma_prime (by norm_num : Nat.Prime 677), sigma_prime (by norm_num : Nat.Prime 7),
    sigma_prime (by norm_num : Nat.Prime 199), sigma_prime (by norm_num : Nat.Prime 36749)]
  decide +kernel

theorem miss_13903_28057 : ¬ Both 13903 28057 := by
  unfold Both
  rw [show 2*(2*13903*28057)-1 = 3 * 17 * 167^2 * 1097 by decide,
    show 2*(2*13903*28057)+1 = 5 * 61 * 1523 * 3359 by decide,
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_mul (by decide), sigma_mul (by decide),
    sigma_prime (by norm_num : Nat.Prime 3), sigma_prime (by norm_num : Nat.Prime 17),
    sigma_prime_pow (by norm_num : Nat.Prime 167) 2, sigma_prime (by norm_num : Nat.Prime 1097),
    sigma_prime (by norm_num : Nat.Prime 5), sigma_prime (by norm_num : Nat.Prime 61),
    sigma_prime (by norm_num : Nat.Prime 1523), sigma_prime (by norm_num : Nat.Prime 3359)]
  decide +kernel

theorem small {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hpq : p<q)
    (hu : q<17) (hc : ¬(2*(2*p*q)-1).Prime) (hd : Both p q) : p=5 ∧ q=13 := by
  have ht : ∀ x y : Fin 17, 2<x.val → x.val<y.val → x.val.Prime → y.val.Prime →
      ¬(2*(2*x.val*y.val)-1).Prime →
      x.val=5 ∧ y.val=11 ∨ x.val=3 ∧ y.val=13 ∨ x.val=7 ∧ y.val=13 ∨
        x.val=5 ∧ y.val=13 := by decide +kernel
  rcases ht ⟨p,by omega⟩ ⟨q,hu⟩ hp2 hpq hp hq hc with h|h|h|h
  · exact (miss_5_11 (by rw [show p=5 from h.1,show q=11 from h.2] at hd;exact hd)).elim
  · exact (miss_3_13 (by rw [show p=3 from h.1,show q=13 from h.2] at hd;exact hd)).elim
  · exact (miss_7_13 (by rw [show p=7 from h.1,show q=13 from h.2] at hd;exact hd)).elim
  · exact h

theorem exception : Both 5 13 ∧ ¬(2*(2*5*13)-1).Prime ∧ ¬Covered (2*5*13) := by
  unfold Both Covered
  rw [show 2*(2*5*13)-1=7*37 by decide,show 2*(2*5*13)+1=3^2*29 by decide,
    show 2*(2*5*13)=2^2*(5*13) by decide,
    sigma_mul (by decide),sigma_mul (by decide),
    sigma_prime (by norm_num : Nat.Prime 7),sigma_prime (by norm_num : Nat.Prime 37),
    sigma_prime_pow Nat.prime_three 2,sigma_prime (by norm_num : Nat.Prime 29),
    Nat.totient_mul (by decide),Nat.totient_mul (by decide),
    Nat.totient_prime_pow Nat.prime_two (by decide),Nat.totient_prime Nat.prime_five,
    Nat.totient_prime (by norm_num : Nat.Prime 13)]
  decide +kernel

end MO461219.Double

-- MO461219.Double.Sieve
namespace MO461219.Double

def Pass (x : ℕ) : Prop :=
  x.gcd (Nat.factorial (min (x-1) 193)) = 1

instance (x : ℕ) : Decidable (Pass x) := by unfold Pass;infer_instance

theorem passes {x : ℕ} (hp : x.Prime) : Pass x :=
  hp.coprime_factorial_of_lt (by have := hp.pos;omega)

abbrev Remaining (p q : ℕ) : Prop :=
  (p=293 ∧ q=307) ∨ (p=2503 ∧ q=5113) ∨ (p=13903 ∧ q=28057)

abbrev Test (x q : ℕ) : Prop :=
  x%4=0 → 2<x/4 → x/4<q → Pass (x/4) → Remaining (x/4) q

abbrev Sieve (b e : ℕ) : Prop :=
  let r := b^e
  let q := (b*r-1)/(b-1)
  2 ≤ e → r<400000 → 17 ≤ q → q<400000 → Pass q →
    Test (2*r-(b-1)) q ∧ Test (2*r+(b-1)) q ∧
    Test (4*r-(b-1)) q ∧ Test (4*r+(b-1)) q

instance (p q : ℕ) : Decidable (Remaining p q) := by unfold Remaining;infer_instance

instance (x q : ℕ) : Decidable (Test x q) := by unfold Test;infer_instance

instance (b e : ℕ) : Decidable (Sieve b e) := by unfold Sieve;infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem sieve : ∀ b : Fin 633, 3 ≤ b.val → Pass b.val →
    ∀ j : Fin 6, Sieve b.val (2*j.val) := by decide +kernel

variable {p q b e k : ℕ}

theorem finite (hp : p.Prime) (hp2 : 2 < p) (hpq : p < q) (hl : 17 ≤ q)
    (hu : q < 400000) (t : Row (2*p) q b e 1 k) (hk : k=1 ∨ k=2) :
    Remaining p q := by
  have hs := t.more
  rw [one_mul] at hs
  have h₁ := t.sq
  have h₂ := t.base
  have h₃ : b < 633 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h₄ : e ≤ 10 := by
    by_contra! h
    have he := Nat.even_iff.mp t.even
    have h₅ := (Nat.pow_le_pow_left h₂ 12).trans (Nat.pow_le_pow_right t.bp.pos (by omega : 12 ≤ e))
    omega
  have h₅ : 2*(e/2)=e := Nat.mul_div_cancel' (even_iff_two_dvd.mp t.even)
  have hc := sieve ⟨b,h₃⟩ h₂ (passes t.bp) ⟨e/2,by omega⟩
  change Sieve b (2*(e/2)) at hc
  have hi := t.geom
  rw [one_mul] at hi
  have hq : (b*b^e-1)/(b-1)=q := by
    rw [←hi,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  rw [h₅,Sieve,hq] at hc
  obtain ⟨h₆,h₇,h₈,h₉⟩ := hc t.ep (by omega) hl hu (passes t.pp)
  have ht : Test (4*p) q → Remaining p q := by
    unfold Test
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    exact fun h => h (by omega) hp2 hpq (passes hp)
  apply ht
  have h := t.offset
  simp only [one_mul] at h
  rcases hk with rfl|rfl
  · rcases h with h|h
    · rwa [show 4*p=2*b^e-(b-1) by omega]
    · rwa [show 4*p=2*b^e+(b-1) by omega]
  · rcases h with h|h
    · rwa [show 4*p=4*b^e-(b-1) by omega]
    · rwa [show 4*p=4*b^e+(b-1) by omega]

end MO461219.Double

-- MO461219.Double.Distinct
namespace MO461219.Double

variable {p q : ℕ}

theorem classify (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q)
    (hc : ¬(2*(2*p*q)-1).Prime) (hd : Both p q) : p=5 ∧ q=13 := by
  have ho := hp.odd_of_ne_two (by omega)
  have ho' := hq.odd_of_ne_two (by omega)
  have hn : 1 < 2*p*q := lt_of_lt_of_le (by omega : 1 < 2*p) (Nat.le_mul_of_pos_right _ hq.pos)
  by_cases hl : 17 ≤ q
  · have hg := prime_gap ho ho' hpq
    have h₁ : p < 100000 := by
      by_contra! hh
      exact unbounded hp hq ho ho' hh hpq hn hc hd
    have h₂ : q < 400000 := by
      by_contra! hh
      exact hc (Large.dominant (by omega : 0 < 2*p) hq ho' (by omega) ((dvd_mul_left _ _).trans hd))
    obtain ⟨b,e,k,t,hk⟩ := larger hq ho' hl hg hn hc ((dvd_mul_left _ _).trans hd)
    rcases finite hp hp2 hpq hl h₂ t hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (miss_293_307 hd).elim
    · exact (miss_2503_5113 hd).elim
    · exact (miss_13903_28057 hd).elim
  exact small hp hq hp2 hpq (by omega) hc hd

theorem distinct (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q)
    (h : Covered (2*p*q)) : (2*(2*p*q)-1).Prime := by
  by_contra hc
  have hd : Both p q := (show p*q ∣ 2*p*q by rw [mul_assoc];exact dvd_mul_left _ _).trans
    ((dvd_mul_right _ _).trans h)
  obtain ⟨rfl,rfl⟩ := classify hp hq hp2 hpq hc hd
  exact exception.2.2 h

end MO461219.Double

-- MO461219.Double.Upper
namespace MO461219.Double

variable {p a b e R : ℕ}

theorem upper_one (hp : p.Prime) (ho : Odd p) (ha : a=1 ∨ a=2*p)
    (hr : 0 < R) (hf : ¬b ∣ R) (hd : p ∣ block b 1)
    (hx : R*b^1=2*a*p+1) : False := by
  rw [pow_one] at hx
  rw [show block b 1=b+1 by simp [block,Finset.sum_range_succ,add_comm]] at hd
  have h3 : 3 ≤ p := by have := hp.two_le;have := Nat.odd_iff.mp ho;omega
  have hx' : Odd (R*b) := Nat.odd_iff.mpr (by rw [hx,mul_assoc];omega)
  have h₁ := Nat.odd_iff.mp (Nat.odd_mul.mp hx').2
  have hc := Nat.coprime_two_left.mpr ho
  have h₂ : 2*p ∣ b+1 := hc.mul_dvd_of_dvd_of_dvd (by omega) hd
  have h₃ : 2*p ∣ R*(b+1) := dvd_mul_of_dvd_right h₂ _
  rw [mul_add,mul_one,hx,show 2*a*p=2*p*a by ring,add_assoc,
    Nat.dvd_add_right (dvd_mul_right _ _),add_comm 1 R] at h₃
  have h₄ := Nat.le_of_dvd (by omega : 0 < b+1) h₂
  have h₅ := Nat.le_of_dvd (by omega : 0 < R+1) h₃
  have h₆ : b ≠ R := fun he => hf (dvd_of_eq he)
  have h₇ : 4*p ≤ R+1 ∨ 4*p ≤ b+1 := by
    obtain ⟨i,hi⟩ := h₂
    obtain ⟨j,hj⟩ := h₃
    by_cases hi2 : 2 ≤ i
    · right;nlinarith only [hi,Nat.mul_le_mul_left (2*p) hi2]
    by_cases hj2 : 2 ≤ j
    · left;nlinarith only [hj,Nat.mul_le_mul_left (2*p) hj2]
    have hi1 : i=1 := by have := Nat.pos_of_mul_pos_left (show 0<2*p*i by omega);omega
    have hj1 : j=1 := by have := Nat.pos_of_mul_pos_left (show 0<2*p*j by omega);omega
    rw [hi1,mul_one] at hi
    rw [hj1,mul_one] at hj
    omega
  have h₈ := Nat.mul_le_mul_right p h3
  rcases h₇ with h|h
  · have h₉ := Nat.mul_le_mul (show 4*p-1 ≤ R by omega) (show 2*p-1 ≤ b by omega)
    have hh : (4*p-1)*(2*p-1)+6*p=8*p^2+1 := by
      nlinarith only [congrArg (· * (2*p-1)) (show 4*p-1+1=4*p by omega),
        congrArg (4*p* ·) (show 2*p-1+1=2*p by omega),show 2*p-1+1=2*p by omega]
    rcases ha with rfl|rfl <;> nlinarith only [h₈,h₉,hx,hh,h3]
  · have h₉ := Nat.mul_le_mul (show 2*p-1 ≤ R by omega) (show 4*p-1 ≤ b by omega)
    have hh : (2*p-1)*(4*p-1)+6*p=8*p^2+1 := by
      nlinarith only [congrArg (· * (2*p-1)) (show 4*p-1+1=4*p by omega),
        congrArg (4*p* ·) (show 2*p-1+1=2*p by omega),show 2*p-1+1=2*p by omega]
    rcases ha with rfl|rfl <;> nlinarith only [h₈,h₉,hx,hh,h3]

theorem upper_many (h : Hit a p b e R) (ha : a=1 ∨ a=2*p)
    (hx : R*b^e=2*a*p+1) : False := by
  have h3 : 3 ≤ p := by have := h.pp.two_le;have := Nat.odd_iff.mp h.po;omega
  have hb : 3 ≤ b := by have := h.bp.two_le;have := Nat.odd_iff.mp h.odd.2;omega
  have hsq := Nat.pow_le_pow_right h.bp.pos h.ep
  have h₁ : R*b^e ≤ 4*p^2+1 := by
    rcases ha with rfl|rfl <;> nlinarith only [hx,Nat.mul_le_mul_right p h3]
  have h₂ : b < 2*p := by
    have ho := Nat.odd_iff.mp h.odd.2
    by_contra! hh
    nlinarith only [h₁,hsq,Nat.le_mul_of_pos_left (b^e) h.rp,
      Nat.pow_le_pow_left (show 2*p+1 ≤ b by omega) 2,h3]
  have h₃ := h.offsets.resolve_left (by rintro ⟨ht,_⟩;omega)
  have h₄ : 2*p ≤ R := by
    by_contra! hh
    exact h.fresh (dvd_of_eq (h₃.2.eq_of_lt_of_lt hh h₂).symm)
  have h₅ : b^e ≤ 2*p := by
    by_contra! hn
    nlinarith only [h₁,Nat.mul_le_mul h₄ (show 2*p+1 ≤ b^e by omega),h3]
  have h₆ : b < p := by
    by_contra! hh
    nlinarith only [h₅,hsq,Nat.pow_le_pow_left hh 2,Nat.mul_le_mul_left p h3,h3]
  have h₇ : b+1 < p := by
    have := Nat.odd_iff.mp h.po
    have := Nat.odd_iff.mp h.odd.2
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show b ≤ R by omega)).mp h₃.2.symm
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < 2*p*k)
  obtain ⟨H,hH⟩ := h.source
  rw [mul_comm] at hH
  have hHp : 0 < H := Nat.pos_of_mul_pos_right (hH ▸ block_pos b e : 0 < H*p)
  have hi := block_identity h.bp.one_lt.le e
  rw [hH,pow_succ'] at hi
  have ht : 2*a=2*k*b^e+H*(b-1) := by
    apply Nat.eq_of_mul_eq_mul_left h.pp.pos
    nlinarith only [hx,hi,congrArg (· * b^e) (show R = 2*p*k+b by omega)]
  have t : Row a p b e H k := ⟨h.pp,h.po,h.bp,h.odd.2,h.ep,hHp,hk',hH,.inr ht⟩
  have hH1 : H=1 := by
    have hg := t.growth
    by_contra hh
    have h₂ : H=2 := by
      by_contra hh'
      have := Nat.mul_le_mul_right p (show 3 ≤ H by omega)
      omega
    subst H
    have ho := t.parity
    obtain ⟨s,he⟩ : Odd e := Nat.odd_iff.mpr (by omega)
    have hd : b+1 ∣ 2*p := by rw [←hH,he,block_odd_index];exact dvd_mul_right _ _
    have hc : (b+1).Coprime p :=
      (h.pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h₇)).symm
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hd)
    omega
  subst H
  have h₈ := t.prefix_bound
  have h₉ := t.growth
  rw [one_mul] at h₈ h₉ ht
  by_cases hk3 : 3 ≤ k
  · have hm := Nat.mul_le_mul_right (b^e) hk3
    rcases ha with rfl|rfl <;> nlinarith only [hm,h₉,ht,h3,Nat.zero_le (b-1)]
  rcases (by omega : k=1 ∨ k=2) with rfl|rfl <;> rcases ha with rfl|rfl <;> omega

theorem upper (hp : p.Prime) (ho : Odd p) (ha : a=1 ∨ a=2*p) :
    ¬p ∣ sigma (2*a*p+1) := by
  intro hd
  obtain ⟨b,e,R,hb,he,hr,hf,hx,ht⟩ := Large.select (by omega) hp hd
  by_cases he1 : e=1
  · subst e;exact upper_one hp ho ha hr hf ht hx
  exact upper_many ⟨hp,ho,hb,by omega,hr,hf,ht,.inr hx⟩ ha hx

end MO461219.Double

-- MO461219.Double.Full
namespace MO461219.Double

variable {p q : ℕ}

theorem equal_odd (hp : p.Prime) (ho : Odd p) :
    ¬ p*p ∣ sigma (2*(2*p*p)-1)*sigma (2*(2*p*p)+1) := by
  have h3 : 3 ≤ p := by have := hp.two_le;have := Nat.odd_iff.mp ho;omega
  have hu₁ := upper hp ho (a:=1) (.inl rfl)
  have hu₂ := upper hp ho (a:=2*p) (.inr rfl)
  rw [mul_one] at hu₁
  rw [mul_assoc 2 (2*p) p] at hu₂
  have he : 2*(2*p*p)-1 = (2*p-1)*(2*p+1) := by
    rw [show 2*(2*p*p)-1=(2*p)^2-1^2 by rw [one_pow];congr 1;ring,
      Nat.sq_sub_sq,mul_comm]
  rw [he,sigma_mul (neighbors_coprime hp.one_lt),mul_assoc (sigma _)]
  have hc := Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hu₁)
    (hp.coprime_iff_not_dvd.mpr hu₂)
  intro h
  rw [←sq] at h
  have hd := (hc.pow_left 2).dvd_of_dvd_mul_right h
  have h₁ := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  -- Reuse the prime-input lemma already imported by the parent reduction.
  have h₂ : (2*p-1).Prime := by
    by_cases h5 : 5 ≤ p
    · exact SigmaPrimeCase.neighbor hp h5 (.inl (by omega)) (Nat.odd_iff.mpr (by omega)) h₁
    have := Nat.odd_iff.mp ho
    rw [show p=3 by omega]
    exact Nat.prime_five
  rw [sigma_prime h₂,Nat.sub_add_cancel (by omega)] at hd
  have := Nat.le_of_dvd (by omega : 0 < 2*p) hd
  nlinarith only [this,h3,Nat.mul_le_mul_left p h3]

theorem four (hq : q.Prime) (hq2 : 2 < q) (h : Covered (2*2*q)) :
    (2*(2*2*q)-1).Prime := by
  have hd : q ∣ sigma (2*(2*2*q)-1)*sigma (2*(2*2*q)+1) :=
    (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans h)
  by_cases h8 : 8 ≤ q
  · exact Large.dominant (by decide : 0 < 2*2) hq (hq.odd_of_ne_two (by omega)) h8 hd
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  rcases (by omega : q=3 ∨ q=5 ∨ q=7) with rfl|rfl|rfl
  · decide +kernel
  · rw [show 2*(2*2*5)-1=3*13 by decide,show 2*(2*2*5)+1=41 by decide,
      sigma_mul (by decide),sigma_prime Nat.prime_three,
      sigma_prime (by norm_num : Nat.Prime 13),sigma_prime (by norm_num : Nat.Prime 41)] at hd
    exact ((by decide : ¬ 5 ∣ (3+1)*(13+1)*(41+1)) hd).elim
  · rw [show 2*(2*2*7)-1=5*11 by decide,show 2*(2*2*7)+1=3*19 by decide,
      sigma_mul (by decide),sigma_mul (by decide),
      sigma_prime Nat.prime_five,sigma_prime (by norm_num : Nat.Prime 11),
      sigma_prime Nat.prime_three,sigma_prime (by norm_num : Nat.Prime 19)] at hd
    exact ((by decide : ¬ 7 ∣ (5+1)*(11+1)*((3+1)*(19+1))) hd).elim

end MO461219.Double

namespace MO461219

end MO461219

theorem OMA.solution : OMA.R_mo_461219_R2_H2_R2.H1 := by
  intro p q hp hq hpq hq2 h
  have hn := (show 1 < 2*p by have := hp.pos;omega).trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  change Nat.totient (2*(2*p*q)^2) ∣ MO461219.sigma (4*(2*p*q)^2-1) at h
  rw [MO461219.totient_identity hn,MO461219.sigma_identity hn] at h
  rcases hpq.eq_or_lt with he|hl
  · subst q
    have hd : p*p ∣ 2*p*p := by rw [mul_assoc];exact dvd_mul_left _ _
    exact (MO461219.Double.equal_odd hp (hp.odd_of_ne_two (by omega))
      (hd.trans ((dvd_mul_right _ _).trans h))).elim
  by_cases hp2 : p=2
  · subst p
    exact MO461219.Double.four hq hq2 h
  have := hp.two_le
  exact MO461219.Double.distinct hp hq (by omega) hl h
