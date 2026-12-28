import OMAReductions.R_oeis_a350545_R1_H2_R1
import Mathlib

/-!
# Prime periods in A350545 up to p = 2017

Use a single scan of potential composite minima. At the first reflection,
equal denominators give the half-index of an odd period. Equal numerators
first rule out the odd period under consideration. An independently
checked table supplies a smaller nonsquare with the same period in every
relevant case. It is enough to test three of the eight
residues combined with two gcd conditions, as proved below.

The reduced-triple and reflection lemmas through odd_meet are adapted
from Left to Solve proofs/oeis-a350545.R1.H1.R2.H1.lean by @longvvy
and @jacobtop-tcg (Apache-2.0, copyright 2026 Guillaume Baud and the
Left to Solve contributors). Changes include generalizing primitivity
to arbitrary divisors and separating the odd-index equivalence. See
also the negative Pell filters of @tarnhold in oeis-a350545.R1.
-/

namespace PrimeReturn
open OMA.S_oeis_a350545

/-- A reduced triple `(e, m, d)` with `e * d + m^2 = k`. -/
def Red (s k e m d : ℕ) : Prop :=
  0 < e ∧ 0 < d ∧ e * d + m * m = k ∧ m ≤ s ∧ s < m + e ∧ s < m + d

/-- One forward step on the pair `(m, d)`. -/
def Fs (s k m d : ℕ) : ℕ × ℕ × ℕ :=
  (d, d * ((s + m) / d) - m,
    (k - (d * ((s + m) / d) - m) * (d * ((s + m) / d) - m)) / d)

lemma red_symm {s k e m d : ℕ} (h : Red s k e m d) : Red s k d m e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, by rw [mul_comm]; exact h3, h4, h6, h5⟩

lemma red_bound {s k e m d : ℕ} (hk : k < (s + 1) * (s + 1)) (h : Red s k e m d) :
    d ≤ s + m := by
  obtain ⟨he, hd, hk', hm, hse, hsd⟩ := h
  by_contra hcon
  push Not at hcon
  obtain ⟨p, rfl⟩ : ∃ p, s = m + p := ⟨s - m, by omega⟩
  have h1 : (p + 1) * (2 * m + p + 1) ≤ e * d := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma mod_unique {s d a1 a2 m1 m2 x : ℕ} (h1 : x + m1 = d * a1) (h2 : x + m2 = d * a2)
    (hm1 : m1 ≤ s) (hm2 : m2 ≤ s) (hs1 : s < m1 + d) (hs2 : s < m2 + d) : m1 = m2 := by
  rcases lt_trichotomy a1 a2 with h | h | h
  · have := Nat.mul_le_mul_left d (show a1 + 1 ≤ a2 from h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · subst h; omega
  · have := Nat.mul_le_mul_left d (show a2 + 1 ≤ a1 from h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

lemma fs_spec {s k e m d : ℕ} (hs1 : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (h : Red s k e m d) :
    ∃ a m' d', Fs s k m d = (d, m', d') ∧ m' + m = d * a ∧ Red s k d m' d' ∧
      (e : ℤ) = d' + a * ((m' : ℤ) - m) := by
  have hbd := red_bound hs2 h
  obtain ⟨he, hd, hk', hm, hse, hsd⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, a = (s + m) / d := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (s + m) d
  have hr := Nat.mod_lt (s + m) hd
  rw [← ha] at hdm
  have ha1 : 0 < a := by rw [ha]; exact Nat.div_pos hbd hd
  have hda1 : d * 1 ≤ d * a := Nat.mul_le_mul_left d ha1
  have hma : m ≤ d * a := by omega
  obtain ⟨m', hm'def⟩ : ∃ m', m' = d * a - m := ⟨_, rfl⟩
  have hsum : m' + m = d * a := by omega
  have hm's : m' ≤ s := by omega
  have hm'd : s < m' + d := by omega
  have hdle : d ≤ s + m' := by omega
  have hm'sq : m' * m' ≤ s * s := Nat.mul_le_mul hm's hm's
  have hm'k : m' * m' < k := lt_of_le_of_lt hm'sq hs1
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = (e : ℤ) + a * ((m : ℤ) - m') := ⟨_, rfl⟩
  have hsumz : (m' : ℤ) + m = d * a := by exact_mod_cast hsum
  have hkz : (e : ℤ) * d + m * m = k := by exact_mod_cast hk'
  have hdD : (d : ℤ) * D + m' * m' = k := by
    rw [hDdef]
    have : (m' : ℤ) = d * a - m := by linarith
    rw [this]
    linear_combination hkz
  have hm'kz : (m' : ℤ) * m' < k := by exact_mod_cast hm'k
  have hDpos : 0 < D := by
    by_contra hc
    push Not at hc
    have hdz : (0 : ℤ) < d := by exact_mod_cast hd
    nlinarith
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = D := ⟨D.toNat, Int.toNat_of_nonneg hDpos.le⟩
  have hdd'z : (d : ℤ) * d' + m' * m' = k := by rw [hd']; exact hdD
  have hdd' : d * d' + m' * m' = k := by exact_mod_cast hdd'z
  have hd'pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h0 | h0
    · rw [h0] at hdd'; omega
    · exact h0
  refine ⟨a, m', d', ?_, hsum, ⟨hd, hd'pos, hdd', hm's, hm'd, ?_⟩, ?_⟩
  · unfold Fs
    rw [← ha, ← hm'def]
    have : (k - m' * m') / d = d' := by
      have h2 : k - m' * m' = d * d' := by omega
      rw [h2]; exact Nat.mul_div_cancel_left d' hd
    rw [this]
  · by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ : ∃ t, s = m' + d' + t := ⟨s - m' - d', by omega⟩
    have h1 : d * d' ≤ (s + m') * d' := Nat.mul_le_mul_right d' hdle
    rw [ht] at h1 hs1
    nlinarith [Nat.zero_le (t * t), Nat.zero_le (m' * t), Nat.zero_le (d' * t)]
  · rw [hd', hDdef]; ring

lemma fs_fs {s k e m d m' d' : ℕ} (hs1 : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (h : Red s k e m d) (hF : Fs s k m d = (d, m', d')) : Fs s k m' d = (d, m, e) := by
  obtain ⟨a, m'', d'', hF', hsum, _, _⟩ := fs_spec hs1 hs2 h
  rw [hF] at hF'
  obtain ⟨hm'', hd''⟩ : m' = m'' ∧ d' = d'' :=
    ⟨congrArg (fun x => x.2.1) hF', congrArg (fun x => x.2.2) hF'⟩
  subst hm'' hd''
  obtain ⟨he, hd, hk', hm, hse, hsd⟩ := h
  have h1 : a ≤ (s + m') / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  have h2 : (s + m') / d < a + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a d]; omega)
  have hdiv : (s + m') / d = a := by omega
  unfold Fs
  rw [hdiv]
  have e1 : d * a - m' = m := by omega
  rw [e1]
  have : (k - m * m) / d = e := by
    have h3 : k - m * m = d * e := by have := Nat.mul_comm d e; omega
    rw [h3]; exact Nat.mul_div_cancel_left e hd
  rw [this]

lemma fs_inj {s k e1 m1 d1 e2 m2 d2 : ℕ} (hs1 : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (h1 : Red s k e1 m1 d1) (h2 : Red s k e2 m2 d2)
    (h : Fs s k m1 d1 = Fs s k m2 d2) : e1 = e2 ∧ m1 = m2 ∧ d1 = d2 := by
  obtain ⟨a1, x1, y1, hF1, q1, _, _⟩ := fs_spec hs1 hs2 h1
  obtain ⟨a2, x2, y2, hF2, q2, _, _⟩ := fs_spec hs1 hs2 h2
  rw [hF1, hF2] at h
  obtain ⟨hd, hx, hy⟩ : d1 = d2 ∧ x1 = x2 ∧ y1 = y2 :=
    ⟨congrArg (fun x => x.1) h, congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2) h⟩
  subst hd hx
  obtain ⟨he1, hd1, hk1, hm1, hse1, hsd1⟩ := h1
  obtain ⟨he2, hd2, hk2, hm2, hse2, hsd2⟩ := h2
  have hm : m1 = m2 := mod_unique q1 q2 hm1 hm2 hsd1 hsd2
  subst hm
  refine ⟨?_, rfl, rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)

lemma sqrt_bounds {k : ℕ} (hnsq : ¬ IsSquare k) :
    Nat.sqrt k * Nat.sqrt k < k ∧ k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) :=
  ⟨lt_of_le_of_ne (Nat.sqrt_le k) (fun h => hnsq ⟨Nat.sqrt k, h.symm⟩), Nat.lt_succ_sqrt k⟩

lemma cf_succ (k n : ℕ) :
    Fs (Nat.sqrt k) k (cfState k n).1 (cfState k n).2 =
      ((cfState k n).2, (cfState k (n + 1)).1, (cfState k (n + 1)).2) := by
  rfl

lemma cf_one (k : ℕ) :
    cfState k 1 = (Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
  simp [cfState]

def T (k n : ℕ) : ℕ × ℕ × ℕ :=
  ((cfState k n).2, (cfState k (n + 1)).1, (cfState k (n + 1)).2)

def Rr (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.2.2, x.2.1, x.1)

lemma T_succ (k n : ℕ) :
    T k (n + 1) = Fs (Nat.sqrt k) k (T k n).2.1 (T k n).2.2 :=
  (cf_succ k (n + 1)).symm

lemma T_zero (k : ℕ) : T k 0 = (1, Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
  show ((cfState k 0).2, (cfState k 1).1, (cfState k 1).2) = _
  rw [cf_one]
  rfl

lemma cf_red {k : ℕ} (hnsq : ¬ IsSquare k) (n : ℕ) :
    Red (Nat.sqrt k) k (cfState k n).2 (cfState k (n + 1)).1 (cfState k (n + 1)).2 := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  induction n with
  | zero =>
    show Red (Nat.sqrt k) k (cfState k 0).2 (cfState k 1).1 (cfState k 1).2
    rw [cf_one]
    have h0 : (cfState k 0).2 = 1 := rfl
    rw [h0]
    dsimp only
    refine ⟨by omega, by omega, by omega, le_refl _, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨a, m', d', hF, _, hred, _⟩ := fs_spec hs1 hs2 ih
    have hc := cf_succ k (n + 1)
    rw [hF] at hc
    have e2 : m' = (cfState k (n + 1 + 1)).1 := congrArg (fun x => x.2.1) hc
    have e3 : d' = (cfState k (n + 1 + 1)).2 := congrArg (fun x => x.2.2) hc
    rw [← e2, ← e3]
    exact hred

lemma refl_step {k : ℕ} (hnsq : ¬ IsSquare k) (c n : ℕ) (h : T k n = Rr (T k (c + 1))) :
    T k (n + 1) = Rr (T k c) := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  have hr := cf_red hnsq c
  have key := fs_fs hs1 hs2 hr (cf_succ k (c + 1))
  have h2 : (cfState k (n + 1)).1 = (cfState k (c + 1 + 1)).1 := congrArg (fun x => x.2.1) h
  have h3 : (cfState k (n + 1)).2 = (cfState k (c + 1)).2 := congrArg (fun x => x.2.2) h
  have e1 : Fs (Nat.sqrt k) k (cfState k (n + 1)).1 (cfState k (n + 1)).2 =
      Fs (Nat.sqrt k) k (cfState k (c + 1 + 1)).1 (cfState k (c + 1)).2 := by rw [h2, h3]
  exact (cf_succ k (n + 1)).symm.trans (e1.trans key)

lemma refl_back {k : ℕ} (hnsq : ¬ IsSquare k) (c n : ℕ) (h : T k (n + 1) = Rr (T k c)) :
    T k n = Rr (T k (c + 1)) := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  have hr := cf_red hnsq c
  have key := fs_fs hs1 hs2 hr (cf_succ k (c + 1))
  have hn := cf_red hnsq n
  have hr2 := red_symm (cf_red hnsq (c + 1))
  have heq : Fs (Nat.sqrt k) k (cfState k (n + 1)).1 (cfState k (n + 1)).2 =
      Fs (Nat.sqrt k) k (cfState k (c + 1 + 1)).1 (cfState k (c + 1)).2 := by
    rw [cf_succ k (n + 1), key]
    exact h
  obtain ⟨e, m, d⟩ := fs_inj hs1 hs2 hn hr2 heq
  exact Prod.ext e (Prod.ext m d)

lemma refl_fwd {k : ℕ} (hnsq : ¬ IsSquare k) :
    ∀ i c n : ℕ, T k n = Rr (T k (c + i)) → T k (n + i) = Rr (T k c) := by
  intro i
  induction i with
  | zero => intro c n h; exact h
  | succ i ih =>
    intro c n h
    have h' := refl_step hnsq (c + i) n h
    have := ih c (n + 1) h'
    have e : n + (i + 1) = n + 1 + i := by omega
    rw [e]; exact this

lemma refl_bwd {k : ℕ} (hnsq : ¬ IsSquare k) :
    ∀ i a c : ℕ, T k (a + i) = Rr (T k c) → T k a = Rr (T k (c + i)) := by
  intro i
  induction i with
  | zero => intro a c h; exact h
  | succ i ih =>
    intro a c h
    have h1 := refl_back hnsq c (a + i) h
    have h2 := ih a (c + 1) h1
    have e : c + 1 + i = c + (i + 1) := by omega
    rw [e] at h2; exact h2

lemma T_period {k p : ℕ} (hnsq : ¬ IsSquare k) (hp : 0 < p) (hd : (cfState k p).2 = 1) :
    ∀ n, T k (n + p) = T k n := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨he, hd0, hk, hm, hse, hsd⟩ := cf_red hnsq q
  rw [hd] at hk hsd
  have hms : (cfState k (q + 1)).1 = Nat.sqrt k := by omega
  have hF : Fs (Nat.sqrt k) k (Nat.sqrt k) 1 = (1, Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
    simp [Fs]
  have hT : T k (q + 1) = T k 0 := by
    have h1 : T k (q + 1) = Fs (Nat.sqrt k) k (Nat.sqrt k) 1 := by
      rw [T_succ k q]
      show Fs (Nat.sqrt k) k (cfState k (q + 1)).1 (cfState k (q + 1)).2 = _
      rw [hms, hd]
    rw [h1, hF, T_zero]
  intro n
  induction n with
  | zero => rw [Nat.zero_add]; exact hT
  | succ n ih =>
    have e : n + 1 + (q + 1) = (n + (q + 1)) + 1 := by omega
    rw [e, T_succ k (n + (q + 1)), T_succ k n, ih]

lemma d_mul {k p : ℕ} (hnsq : ¬ IsSquare k) (hp : 0 < p) (hd : (cfState k p).2 = 1) :
    ∀ q n, (cfState k (n + p * q)).2 = (cfState k n).2 := by
  intro q
  induction q with
  | zero => intro n; simp
  | succ q ih =>
    intro n
    have e : n + p * (q + 1) = (n + p * q) + p := by ring
    rw [e]
    have := congrArg (fun x => x.1) (T_period hnsq hp hd (n + p * q))
    exact this.trans (ih n)

lemma per_spec {k : ℕ} (h : ∃ p, 0 < p ∧ (cfState k p).2 = 1) :
    0 < OMA.S_oeis_a350545.period k ∧ (cfState k (OMA.S_oeis_a350545.period k)).2 = 1 ∧
      ∀ q, 0 < q → (cfState k q).2 = 1 → OMA.S_oeis_a350545.period k ≤ q := by
  have hne : {p : ℕ | 0 < p ∧ (cfState k p).2 = 1}.Nonempty := h
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun q hq hd => Nat.sInf_le ⟨hq, hd⟩⟩

lemma per_exists {k : ℕ} (hL : 0 < OMA.S_oeis_a350545.period k) :
    ∃ p, 0 < p ∧ (cfState k p).2 = 1 := by
  by_contra hne
  push Not at hne
  have hempty : {p : ℕ | 0 < p ∧ (cfState k p).2 = 1} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact hne p h1 h2
  unfold OMA.S_oeis_a350545.period at hL
  rw [hempty, Nat.sInf_empty] at hL
  exact lt_irrefl _ hL

lemma L_dvd {k : ℕ} (hnsq : ¬ IsSquare k) (hex : ∃ p, 0 < p ∧ (cfState k p).2 = 1)
    (n : ℕ) (hn : 0 < n) (hd : (cfState k n).2 = 1) :
    OMA.S_oeis_a350545.period k ∣ n := by
  obtain ⟨hL, hdL, hmin⟩ := per_spec hex
  have h1 : (cfState k (n % OMA.S_oeis_a350545.period k)).2 = 1 := by
    have := d_mul hnsq hL hdL (n / OMA.S_oeis_a350545.period k)
      (n % OMA.S_oeis_a350545.period k)
    calc (cfState k (n % OMA.S_oeis_a350545.period k)).2
        = (cfState k (n % OMA.S_oeis_a350545.period k +
            OMA.S_oeis_a350545.period k * (n / OMA.S_oeis_a350545.period k))).2 := this.symm
      _ = 1 := by rw [Nat.mod_add_div]; exact hd
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have hpos : 0 < n % OMA.S_oeis_a350545.period k := Nat.pos_of_ne_zero hne
  have hle := hmin _ hpos h1
  have hlt := Nat.mod_lt n hL
  omega

lemma primitive {k q : ℕ} (hq : 1 < q) (hnsq : ¬ IsSquare k) (n : ℕ) :
    ¬ (q ∣ (cfState k n).2 ∧ q ∣ (cfState k (n + 1)).1 ∧ q ∣ (cfState k (n + 1)).2) := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  induction n with
  | zero =>
    rintro ⟨h, _, _⟩
    have h0 : (cfState k 0).2 = 1 := rfl
    rw [h0] at h
    exact (Nat.not_le_of_lt hq) (Nat.le_of_dvd (by decide) h)
  | succ n ih =>
    rintro ⟨h1, h2, h3⟩
    apply ih
    obtain ⟨a, m', d', hF, hsum, hred, hid⟩ := fs_spec hs1 hs2 (cf_red hnsq n)
    have hc := cf_succ k (n + 1)
    rw [hF] at hc
    have e2 : m' = (cfState k (n + 1 + 1)).1 := congrArg (fun x => x.2.1) hc
    have e3 : d' = (cfState k (n + 1 + 1)).2 := congrArg (fun x => x.2.2) hc
    rw [← e2] at h2
    rw [← e3] at h3
    have hmeven : q ∣ (cfState k (n + 1)).1 := by
      have : q ∣ m' + (cfState k (n + 1)).1 := by
        rw [hsum]; exact dvd_mul_of_dvd_left h1 a
      exact (Nat.dvd_add_right h2).mp this
    have hez : (q : ℤ) ∣ ((cfState k n).2 : ℤ) := by
      rw [hid]
      refine dvd_add (by exact_mod_cast h3) (dvd_mul_of_dvd_right ?_ _)
      exact dvd_sub (by exact_mod_cast h2) (by exact_mod_cast hmeven)
    exact ⟨by exact_mod_cast hez, hmeven, h1⟩

lemma odd_meet {k : ℕ} (hnsq : ¬ IsSquare k) (j : ℕ) :
    (cfState k j).2 = (cfState k (j+1)).2 ↔ OMA.S_oeis_a350545.period k ∣ 2*j+1 := by
  have eqv : T k j = Rr (T k j) ↔ (cfState k j).2 = (cfState k (j + 1)).2 := by
    constructor
    · intro h; exact congrArg (fun x => x.1) h
    · intro h; exact Prod.ext h (Prod.ext rfl h.symm)
  have dvals : T k (j + j) = Rr (T k 0) ↔ (cfState k (j + j + 1)).2 = 1 := by
    constructor
    · intro h; exact congrArg (fun x => x.2.2) h
    · intro h1
      obtain ⟨he, hd0, hk, hm, hse, hsd⟩ := cf_red hnsq (j + j)
      rw [h1] at hk hsd
      have hm' : (cfState k (j + j + 1)).1 = Nat.sqrt k := by omega
      rw [hm'] at hk
      have he' : (cfState k (j + j)).2 = k - Nat.sqrt k * Nat.sqrt k := by omega
      rw [T_zero]
      show ((cfState k (j + j)).2, (cfState k (j + j + 1)).1, (cfState k (j + j + 1)).2) =
        (k - Nat.sqrt k * Nat.sqrt k, Nat.sqrt k, 1)
      rw [he', hm', h1]
  constructor
  · intro h
    have h' := eqv.mpr h
    have hb := refl_fwd hnsq j 0 j (by rw [Nat.zero_add]; exact h')
    have h2 := dvals.mp hb
    have := L_dvd hnsq ⟨j + j + 1, by omega, h2⟩ (j + j + 1) (by omega) h2
    have e2 : 2 * j + 1 = j + j + 1 := by omega
    rw [e2]; exact this
  · intro h
    have hL : 0 < OMA.S_oeis_a350545.period k := by
      rcases Nat.eq_zero_or_pos (OMA.S_oeis_a350545.period k) with h0 | h0
      · rw [h0] at h
        have := zero_dvd_iff.mp h
        omega
      · exact h0
    have hex := per_exists hL
    obtain ⟨hL', hdL, _⟩ := per_spec hex
    obtain ⟨t, ht⟩ := h
    have h1 : (cfState k (j + j + 1)).2 = 1 := by
      have := d_mul hnsq hL hdL t 0
      calc (cfState k (j + j + 1)).2
          = (cfState k (0 + OMA.S_oeis_a350545.period k * t)).2 := by
            rw [show j + j + 1 = 0 + OMA.S_oeis_a350545.period k * t by omega]
        _ = (cfState k 0).2 := this
        _ = 1 := rfl
    have hb := dvals.mpr h1
    have := refl_bwd hnsq j j 0 hb
    rw [Nat.zero_add] at this
    exact eqv.mp this

-- Run to the first reflection. Fuel 1008 suffices up to period 2017.
-- Use primitive natural operations to keep kernel evaluation inexpensive.
private noncomputable def meet (s k : Nat) : Nat → Nat → Nat → Nat := fun n =>
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ _ => 0)
    (fun i f m d =>
      let t := Nat.sub s (Nat.mod (Nat.add s m) d)
      let e := Nat.div (Nat.sub k (Nat.mul t t)) d
      Bool.rec (Bool.rec (f t e) (Nat.sub 1008 i) (Nat.beq e d))
        0 (Nat.beq t m)) n

-- Slot j contains a witness k for period 2*j+1, or zero if not needed.
private def witness (j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0xcfdf9000000000030bcd2000000000000000164c5a000004aa1eb57b1400000a2d1500000000001828220000000000000001b09020000000000435994000000000000000000000000000000000000000000000000000092400ac29240000000000000000000000000000000000002db4056aa32000000000000000000000000000000000000000000d41f100000000001bd8320000000000397fb400000000000000000000000000ad52100000000000000000000064d10ac2b3400000a08fd7a2508000015bd0200000000002b7bb40000000000000000000000000000000559ce80000000000000000000000000000000000006efdc80000000000000005d1b0800000000000000000000000001a7032000000000000000000000ac8a900000000000000000000000000265f252460a000004ab8680000000000b308900000000000000000000000000000000000000000045e5280000000000dc141000000000014170a00000000002968540000000000000001db5f400000000000000000000178ef26f415000000000000000000000000002452240000000000000000000014da9ac32890000025e60400000000000000000000000000000000000000000000000000000000022e635075fa000005973080000000000aab69000000000000000000000000000000000000000000000001ff7740000000000000000000011d242000000000020067545bf20000000000210394000007c4dd478388000000000072f9d0000022701400000000000000000000000000000003463e80000121f9a00000000000000010c622000003fd86800000000000000036546800000000006b9050000024a38400000000006956480000000000000000000000000143c120000000000000001390820000000000000000000000000040272800000000000000000000000000e590a00000000001bef14000007a761366ae800000dc84a7837900000000000000000000054f24800000000000000000000000000dd89a00000000001b60c4c514a00000452d680000000000000003e5d480000000000ac83d000001cd31547faa0000053d96800000000000000000000000000000006583900000000000000000000035196800000000000000000000000000000000000000000184b34000000000000000157d1400000000002d19e800000000004ead50000000000000000000000000000000000000000000000000000000000000000000000000000000000003c726800000000004aff52fe0e800000000000000000000000000b28f2000003330099d8b4000006709900000000000d7d325256d00000000000d65c20000035be69aec54000000000000000000000000000000000000000000ae31a000000000000000000000642e500000000000000000000000000156e44000000000021156926154000000000028068800000000005f15500000160324000000000000000000000000005759500000000000000004e0010000000000089dda0000000000170bb4000000000000000000000e9c1200000000000000008f6ea0000000000000000000006780d1bab68000000000000000000000000000000000000000000000000000047f7d0000000000096ab20000000000107e5400000000000000013d764000000000018c72800000000004bb7100000119e249838a0000022c688000000000000000000000000000000000000000001069b40000000000289e68d43740000000000000000000007870a4b0b5000000000000000000000233ca800000000003ac811fcec8000000000000000000001026647c02200000000000e0764000007974100000000000000000000000000107524000000000014b9e80000000000000001f22480000000000349a500000000000729c20000017cd6800000000000000000000000000000003d375000000000007134200000000000e21a4000003df5d00000000000000003a4890000000000000000000001b69c8000000000000000172fe8000005e99a00000000000000000000000000000000000000000000000171068000005cd6230f0d000000be0240000000000000000000000000000000173d080000060e1234525000000ee0e40000000000000000000000000000000186b48000000000000000000000a22149d7a20000011b568be7a40000000000000000000004144a21745000000000000000000000000000af144000000000000000000000485d200000000000000000000000000000000ca504000002f0110000000000000000276010000007faa400000000000f5fa8000000000000000108d880000064b0200000000000aa16400000000000fcfc8000000000000000160208000000000000000000000763e40000000000000000708040000000000000000000004458200000000000000004d50a0000000000057e14000002841d0000000000000000000000000006d9e43199a000000000009873400000000000c7aa8000005eaa217afd0000000000000000000000d2b480000000000000000000000000036b8a176890000007cda400000000000c594800000000001c0510be5080000000000235f90000000000049c22000000000000000000000145450000000000028bf20f92500000000000280b20000000000053344000000000000000000000259ca000000000004530400000000000000000000000000000000000000000031ffa15c790000000000000000000000000004017400000000000ef108000002580200000000000000001e1e2000000925e80000000000000000dcbc800000000000000000000000000285620000007b06847f74000000b005000000000000000009bdd000000000001c62200000080ac800000000000d49505f7c8000000000000000000000392d417a320000000000000000000000dd7d0000000000000000127210000002e0e400000000000000001f9540000000000067e68000001687a000000000003fe7400000000000a140800000000000000003c1e800000000000de610000002472412b7200000000000000000000007d1d00000000000161d200000000000000000000000000000000206740000007621043d48000000f3aa000000000000000000000000000000001a4040000000000000000000001696a043bd00000018ba400000000000238281cb34000000000002bb080000000000034450000000000006f1a000000000000000000000051250187e80000000000042850000000f2d4088ca0000001fbc8000000000000000000000000000f6aa0000000000000000000000000002cf480e1c40000004159016da8000000000000000000000081340646a000000000000921400000000000120c80000007b9200000000000075f4000000000000ec48062740000000000000000000000340a01dc500000000000040fa0000000d3e80000000000000000000000000000000017e9000000051640214a00000005fa8066c400000011d10000000000000000009550000000000002462000000032a8000000000000dd50074a80000000aca0000000000002014010b20000000000001a14000000000000216800000009020045d0000000069400000000000012c800cd4000000000000000000000002a20009d000000003040000000000000000000000000000000 (Nat.mul 21 j)) 2097152

-- Every number up to 1263 divides grid. Small rows use a shorter product
-- to keep the primes below 1264 out of the search.
private def grid : Nat := 0x39ed6853a3a5c5c5f911a190b6cc9f216375655de283cdad66557e61e8f51462f45e89c37848f84d045b8effac7637064449026638c72d1a8b20777e0a74a1e8669ecee452a476f3b9c98d4ceed7ecd5dc29856ca88fab441319751013dd646131ed4a6720ce6fbff08c318c66a94c55df219d404fe65c4b54339c397abd8add2534b4dee688867e7c56b96e8471045feaceb60b7b6242745621e35d9bfc620b45224377d0b38eb2dd167100fc5c633a8894510d91b4345bb87a2d22ea5b133c1a41f426407a9c6b39caca1e255f760546a547c66bd91a771874390d6c6fe660172400
private def bad : Nat := 0x1d4fb06d01ecfb812c94bb12b5e87c28d6d8fb9558123536bf092cbf382f276f008491f58b401c277ef01b2d8a649c463b65dac9ff281d71ab0a3d41b64f6b38a62eb717d470ae008cf0c252d7daecdbc643bc56caa7bba4734d4ccd81b3a695917ca3288a4edba746bb889cfc17
private noncomputable def fac : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i r => Nat.mul (Nat.succ i) r)
private noncomputable def mask (s : Nat) : Nat :=
  Bool.rec grid (fac s) (Nat.ble s 35)

private noncomputable def checkOne (s k : Nat) : Bool :=
  Bool.rec true
    (Bool.rec
      (Nat.ble (Nat.succ (witness (meet s k 1008 s (Nat.sub k (Nat.mul s s))))) k)
      true (Nat.beq (Nat.gcd k (mask s)) 1))
    (Nat.beq (Nat.gcd k bad) 1)

private noncomputable def walk (s step start : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i prev =>
    Bool.rec false prev (checkOne s (Nat.add start (Nat.mul step i))))

private noncomputable def row (s : Nat) : Bool :=
  let u := s*s
  let v := (s+1)*(s+1)
  let l := (u+3)/4
  let r := (u+6)/8
  walk s 4 (4*l+1) ((v+2)/4-l) && walk s 8 (8*r+2) ((v+5)/8-r)

private noncomputable def cells (a : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i prev =>
    Bool.rec false prev (row (Nat.add a i)))

private def AllRows (lo hi : Nat) : Prop :=
  ∀ s, lo ≤ s → s < hi → row s = true

private theorem cells_spec {a n : Nat} (h : cells a n = true) : AllRows a (a+n) := by
  induction n with
  | zero => intro s l u; omega
  | succ n ih =>
    change Bool.rec false (cells a n) (row (a+n)) = true at h
    cases e : row (a+n) with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e] at h
      intro s l u
      by_cases he : s = a+n
      · exact he ▸ e
      exact ih h s l (by omega)

private theorem checked {a b : Nat} (h : cells a (b-a) = true) : AllRows a b := by
  intro s l u
  exact cells_spec h s l (by omega)

private theorem joinRows {a b c : Nat} (l : AllRows a b) (r : AllRows b c) :
    AllRows a c := by
  intro s lo hi
  cases Nat.lt_or_ge s b with
  | inl h => exact l s lo h
  | inr h => exact r s h hi


-- An equal numerator would close the cycle at an even index.
private lemma even_return {k : ℕ} (hnsq : ¬ IsSquare k) (i : ℕ) (hi : 0 < i)
    (h : (cfState k (i+1)).1 = (cfState k i).1) : period k ≤ 2*i := by
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨_,hd,h1,_⟩ := cf_red hnsq j
    obtain ⟨_,_,h2,_⟩ := cf_red hnsq (j+1)
    rw [h] at h2
    have de : (cfState k (j+1+1)).2 = (cfState k j).2 := by
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [mul_comm (cfState k (j+1)).2 (cfState k j).2]
      omega
    have hh : T k (j+1) = Rr (T k j) :=
      Prod.ext rfl (Prod.ext h de)
    have h0 := refl_fwd hnsq j 0 (j+1) (by rw [Nat.zero_add]; exact hh)
    have hr : (cfState k (j+1+j+1)).2 = 1 := congrArg (fun t => t.2.2) h0
    rw [show 2*(j+1)=j+1+j+1 by omega]
    exact Nat.sInf_le ⟨by omega, hr⟩

private noncomputable def observe (k i r : ℕ) : ℕ :=
  meet k.sqrt k r (cfState k i).1 (cfState k i).2

private lemma advance (k i r : ℕ) :
    observe k i (r+1) =
      if (cfState k (i+1)).1 = (cfState k i).1 then 0
      else if (cfState k i).2 = (cfState k (i+1)).2 then 1008-r
      else observe k (i+1) r := by
  let s := Nat.sqrt k
  let m := (cfState k i).1
  let d := (cfState k i).2
  have em : Nat.sub s (Nat.mod (Nat.add s m) d) = (cfState k (i+1)).1 := by
    change s - (s+m)%d = d*((s+m)/d)-m
    have := Nat.mod_add_div (s+m) d
    omega
  have ed : Nat.div (Nat.sub k (Nat.mul (cfState k (i+1)).1 (cfState k (i+1)).1)) d =
      (cfState k (i+1)).2 := rfl
  let t := Nat.sub s (Nat.mod (Nat.add s m) d)
  let e := Nat.div (Nat.sub k (Nat.mul t t)) d
  change Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (meet s k r t e) (1008-r) (Nat.beq e d)) 0 (Nat.beq t m) = _
  unfold e t
  rw [em,ed]
  unfold m d
  cases hm : Nat.beq (cfState k (i+1)).1 (cfState k i).1 with
  | true =>
    rw [if_pos (Nat.eq_of_beq_eq_true hm)]
  | false =>
    rw [if_neg (show (cfState k (i+1)).1 ≠ (cfState k i).1 from
      fun eq => by rw [eq,Nat.beq_refl] at hm; contradiction)]
    cases hd : Nat.beq (cfState k (i+1)).2 (cfState k i).2 with
    | true =>
      rw [if_pos (Nat.eq_of_beq_eq_true hd).symm]
    | false =>
      rw [if_neg (show (cfState k i).2 ≠ (cfState k (i+1)).2 from
        fun eq => by rw [eq,Nat.beq_refl] at hd; contradiction)]
      rfl

private lemma meet_sound {k : ℕ} (hnsq : ¬ IsSquare k) (r i : ℕ) (sum : i+r=1009)
    (h : observe k i r ≠ 0) : period k ∣ 2 * observe k i r + 1 := by
  induction r generalizing i with
  | zero => exact (h rfl).elim
  | succ r ih =>
    rw [advance] at h ⊢
    split
    · exact (h (if_pos (by assumption))).elim
    · split
      · rw [show 1008-r=i by omega]
        exact (odd_meet hnsq i).mp (by assumption)
      · apply ih (i+1) (by omega)
        simpa [*] using h

private lemma meet_complete {k j : ℕ} (hnsq : ¬ IsSquare k) (hp : period k = 2*j+1)
    (r i : ℕ) (sum : i+r = 1009) (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ 1008) :
    observe k i r = j := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    have ne : (cfState k (i+1)).1 ≠ (cfState k i).1 := by
      intro h
      have := even_return hnsq i hi h
      omega
    rw [advance,if_neg ne]
    split
    · have hd := (odd_meet hnsq i).mp (by assumption)
      have := Nat.le_of_dvd (by omega : 0 < 2*i+1) hd
      omega
    · have ht : i < j := by
        apply lt_of_le_of_ne hij
        intro eq
        have h : (cfState k i).2 = (cfState k (i+1)).2 :=
          (odd_meet hnsq i).mpr (by rw [hp,eq])
        contradiction
      exact ih (i+1) (by omega) (by omega) ht

private lemma first_observation (k : ℕ) :
    observe k 1 1008 = meet k.sqrt k 1008 k.sqrt (k-k.sqrt*k.sqrt) := by
  unfold observe
  rw [cf_one]

-- Trial division to 44 suffices throughout the range of prime periods.
private noncomputable def every (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i prev => f i && prev)

private lemma every_iff (f : ℕ → Bool) (n : ℕ) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (f n && every f n) = true ↔ _
    rw [Bool.and_eq_true_iff,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases h : i=n
      · exact h ▸ a
      · exact b i (by omega)
    · intro h
      exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

private noncomputable def good (p : ℕ) : Bool :=
  Nat.ble 2 p && every (fun i =>
    !(Nat.beq (Nat.mod p (Nat.add 2 i)) 0) || Nat.ble p (Nat.add 2 i)) 43

private lemma good_iff {p : ℕ} (hp : p < 2025) : good p = true ↔ Nat.Prime p := by
  unfold good
  rw [Bool.and_eq_true_iff,Nat.ble_eq,every_iff]
  constructor
  · rintro ⟨hl,h⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hl,?_⟩
    intro m hm hu hd
    have small : p.sqrt < 45 := Nat.sqrt_lt.mpr hp
    have hlt : m < p := lt_of_le_of_lt hu (Nat.sqrt_lt_self hl)
    have e := h (m-2) (by omega)
    have e0 : Nat.add 2 (m-2)=m := by change 2+(m-2)=m; omega
    rw [e0] at e
    have h0 : Nat.mod p m = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [h0,Nat.beq_refl] at e
    exact (not_le_of_gt hlt) (Nat.le_of_ble_eq_true e)
  · intro h
    obtain ⟨h2,no⟩ := Nat.prime_def_lt'.mp h
    refine ⟨h2,?_⟩
    intro i _
    rw [Bool.or_eq_true,Bool.not_eq_true']
    by_cases he : p ≤ 2+i
    · exact Or.inr (Nat.ble_eq_true_of_le he)
    · left
      apply Bool.eq_false_iff.mpr
      intro hm
      exact no (2+i) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm))

private noncomputable def primeCount : ℕ → ℕ :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i z => if good i then Nat.succ z else z)

private lemma primeCount_eq (n : ℕ) (h : n ≤ 2025) :
    primeCount n = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [primeCount]
  | succ n ih =>
    change (if good n then Nat.succ (primeCount n) else primeCount n) = _
    rw [Nat.count_succ,ih (by omega)]
    by_cases e : n.Prime
    · rw [if_pos e, if_pos ((good_iff (by omega : n < 2025)).mpr e)]
    · rw [if_neg e, if_neg (fun h => e ((good_iff (by omega : n < 2025)).mp h)), Nat.add_zero]

-- At an odd reflection the radicand has a primitive representation
-- as a sum of two squares. This gives both gcd and residue filters.
private def banned : List ℕ := [3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151,163,167,179,191,199,211,223,227,239,251,263,271,283,307,311,331,347,359,367,379,383,419,431,439,443,463,467,479,487,491,499,503,523,547,563,571,587,599,607,619,631,643,647,659,683,691,719,727,739,743,751,787,811,823,827,839,859,863,883,887,907,911,919,947,967,971,983,991,1019,1031,1039,1051,1063,1087,1091,1103,1123,1151,1163,1171,1187,1223,1231,1259]

private lemma banned_valid : ∀ q ∈ banned, Nat.Prime q ∧ q%4=3 := by
  have test : ∀ q ∈ banned, q < 2025 ∧ good q = true ∧ q%4=3 := by decide +kernel
  intro q hq
  obtain ⟨a,b,c⟩ := test q hq
  exact ⟨(good_iff a).mp b,c⟩

set_option maxRecDepth 8000 in
private lemma banned_prod : banned.prod = bad := by decide +kernel

private lemma filters {k j : ℕ} (hnsq : ¬ IsSquare k) (hp : period k = 2*j+1) :
    (k%4=1 ∨ k%8=2) ∧ k.gcd bad = 1 := by
  have hm := (odd_meet hnsq j).mpr (show period k ∣ 2*j+1 by rw [hp])
  let x := (cfState k (j+1)).1
  let y := (cfState k j).2
  have hxy : k = x^2+y^2 := by
    have h := (cf_red hnsq j).2.2.1
    rw [← hm] at h
    unfold x y
    rw [sq,sq,add_comm]
    exact h.symm
  have co : x.Coprime y := by
    apply Nat.coprime_of_dvd'
    intro q hq hx hy
    exact (primitive hq.one_lt hnsq j ⟨hy,hx,hm ▸ hy⟩).elim
  constructor
  · have parity : ¬ (x%2=0 ∧ y%2=0) := by
      rintro ⟨a,b⟩
      have h := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero a) (Nat.dvd_of_mod_eq_zero b)
      change x.gcd y = 1 at co
      rw [co] at h
      omega
    have test : ∀ u v : Fin 8, ¬ (u.val%2=0 ∧ v.val%2=0) →
        (u.val*u.val+v.val*v.val)%8 = 1 ∨ (u.val*u.val+v.val*v.val)%8 = 2 ∨
        (u.val*u.val+v.val*v.val)%8 = 5 := by decide +kernel
    have t := test ⟨x%8,by omega⟩ ⟨y%8,by omega⟩ (by dsimp; omega)
    have h8 : k%8 = (x%8*(x%8)+y%8*(y%8))%8 := by
      rw [hxy,sq,sq,Nat.add_mod,Nat.mul_mod x,Nat.mul_mod y,← Nat.add_mod]
    dsimp only at t
    omega
  · have neg := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hxy co
    have aux (L : List ℕ) (pr : ∀ q ∈ L, Nat.Prime q ∧ q%4=3) :
        k.Coprime L.prod := by
      induction L with
      | nil => simp
      | cons q L ih =>
        obtain ⟨hq,h3⟩ := pr q (by simp)
        rw [List.prod_cons,Nat.coprime_mul_iff_right]
        refine ⟨Nat.coprime_comm.mpr (hq.coprime_iff_not_dvd.mpr ?_),
          ih (fun t ht => pr t (by simp [ht]))⟩
        intro hd
        let _ : Fact q.Prime := ⟨hq⟩
        have hq' : IsSquare (-1 : ZMod q) := by
          have z := neg.map (ZMod.castHom hd (ZMod q))
          rw [map_neg,map_one] at z
          exact z
        exact ZMod.exists_sq_eq_neg_one_iff.mp hq' h3
    rw [← banned_prod]
    exact aux banned banned_valid

private lemma fac_dvd (d : ℕ) (hd : 0 < d) (s : ℕ) (hs : d ≤ s) : d ∣ fac s := by
  induction s with
  | zero => omega
  | succ s ih =>
    change d ∣ (s+1)*fac s
    by_cases h : d=s+1
    · exact h.symm ▸ dvd_mul_right (s+1) (fac s)
    exact dvd_mul_of_dvd_right (ih (by omega)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma grid_ok : ∀ z : Fin 1263, z.val+1 ∣ grid := by
  have all : every (fun i => Nat.beq (Nat.mod grid (Nat.succ i)) 0) 1263 = true :=
    by decide +kernel
  intro z
  have h := (every_iff _ _).mp all z.val z.isLt
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)

private lemma mask_ok (s d : ℕ) (hs : s < 1264) (hd : 1 < d) (hb : d ≤ s) :
    d ∣ mask s := by
  unfold mask
  cases h : Nat.ble s 35 with
  | false =>
    have t := grid_ok ⟨d-1,by omega⟩
    dsimp only at t
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at t
    exact t
  | true => exact fac_dvd d (by omega) s hb

private lemma composite_filter (k s : ℕ) (hk : k < (s+1)*(s+1)) (hs : s < 1264)
    (d : ℕ) (hd : 1 < d) (hu : d < k) (div : d ∣ k) : k.gcd (mask s) ≠ 1 := by
  have small : ∃ f, 1 < f ∧ f ≤ s ∧ f ∣ k := by
    by_cases hb : d ≤ s
    · exact ⟨d,hd,hb,div⟩
    obtain ⟨b,rfl⟩ := div
    have h1 : 1 < b := by
      by_contra! h
      have := Nat.mul_le_mul_left d h
      omega
    refine ⟨b,h1,?_,dvd_mul_left _ _⟩
    by_contra! h
    exact (Nat.not_le_of_gt hk) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨f,hf,hle,hfk⟩ := small
  have h := Nat.dvd_gcd hfk (mask_ok s f hs hf hle)
  intro he
  rw [he] at h
  exact (Nat.not_le_of_gt hf) (Nat.le_of_dvd (by decide) h)

private lemma walk_spec (s step start n : ℕ) (h : walk s step start n = true) :
    ∀ i < n, checkOne s (start+step*i) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change Bool.rec (motive := fun _ => Bool) false (walk s step start n) (checkOne s (start+step*n)) = true at h
    cases e : checkOne s (start+step*n) with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e] at h
      intro i hi
      by_cases he : i = n
      · exact he ▸ e
      exact ih h i (by omega)

private lemma inspect {s k : ℕ} (h : row s = true) (hl : s*s < k)
    (hu : k < (s+1)*(s+1)) (hr : k%4 = 1 ∨ k%8 = 2) : checkOne s k = true := by
  unfold row at h
  obtain ⟨h4,h8⟩ := Bool.and_eq_true_iff.mp h
  rcases hr with h|h
  · have e := walk_spec _ _ _ _ h4 (k/4-(s*s+3)/4) (by omega)
    rw [show 4*((s*s+3)/4)+1+4*(k/4-(s*s+3)/4) = k by omega] at e
    exact e
  · have e := walk_spec _ _ _ _ h8 (k/8-(s*s+6)/8) (by omega)
    rw [show 8*((s*s+6)/8)+2+8*(k/8-(s*s+6)/8) = k by omega] at e
    exact e

private lemma dominates {k j : ℕ} (hnsq : ¬ IsSquare k) (hp : period k = 2*j+1)
    (hj : 0 < j) (hu : j ≤ 1008) (hs : k.sqrt < 1264) (h : row k.sqrt = true)
    (d : ℕ) (hd : 1 < d) (hlt : d < k) (div : d ∣ k) : witness j < k := by
  obtain ⟨rh,oh⟩ := filters hnsq hp
  obtain ⟨hl,hk⟩ := sqrt_bounds hnsq
  have c := inspect h hl hk rh
  have he : Nat.beq (k.gcd (mask k.sqrt)) 1 = false := by
    apply Bool.eq_false_iff.mpr
    exact fun e => composite_filter k _ hk hs d hd hlt div (Nat.eq_of_beq_eq_true e)
  unfold checkOne at c
  rw [oh,Nat.beq_refl,he] at c
  change Nat.ble (witness (meet k.sqrt k 1008 k.sqrt (k-k.sqrt*k.sqrt)) + 1) k = true at c
  rw [← first_observation, meet_complete hnsq hp 1008 1 (by decide) (by decide) hj hu,
    Nat.ble_eq] at c
  exact c

-- Check the period witnesses in small independent groups.
private def radical (j : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x39a00000277800000001ab00061aea000330000001bc800000001d680000106800000000000000000000000000088cd480000000000000000000d85ae80000000000000000000003a4000001dd800000f28000000000000034a00000000000718d480032a7d0001a5800000d30000000000000000068a0000000000000000000772000000006d200000000000001d10000000000034800000000000000c618280061c0000035800000000000000000000005e8000003b500000195800000cdc00000000ae400000000001b72a300000000000000c0c000000000019d37e000c4c000000000000000000000000000000bd16f0006b0000003440000000000000000000000000b4c000000000017e000000b5198000000b7c002c95fa000002ae000bbc000000000000000051e00181000000001728005a60000000053600000297000c1800000740000000000000019700000000190000000000000005a80000000000000156800000a90002c4536001502bd000000000006840000000000000150800000a753d8005e00000000059400000348000abd9980067800000000000000002840000000000052600000000000000000000009d800000000944000004be000002370000000000000000000000000000000000000000000057e0000022a4e4000000000000012e00050ea28002890000014c2440000014b00052ea6000000000000000000000012a80000000000280000000000000009400000041089000000478000002700009600000000000000256000000002350000010980000099800000000001598000000010e8000000000028b3b800000000000000000000000000021e0000011580000081c000000008e8000003840000022c0008651700042a00000000000000000000008180000048074800000000000f822a00000000000432000001ea3fc00000000000808fb80000077c002c10000000000000081c00000338000000003f2000001d0000000f200037200000000000000001f4000000f0800000784001f7000000001e8000000000003b200000000366000dc0000000000000000000000000364000da1bf0006e40000000000000000368000de9ce0007b4000000000000000037e0000000000065d1b8002f86e400000000000b69720000000000000069c00000000000c00000000000000000071c001b6000000001910005a4000002c4000000002e0000e3000000684000002ce000000003500000000000056c0000000054c00000000000bb000000000c68000004ac001960000000000000053c9f00000062c0000027e000dc1370000000000029000000000000000a71350005940000027c000001522700000017c000000c200000000000120000000900fc0000008f00000048c000000000008a80000042800000000000000000000009f92a00000000000000400000002ba0008a8000000007c000222000000002a0000000000000008f8001f443c000d4000000000c700000078800200000000e91ba000000000003c46e000000000000ee00000000112000364000000002cc000001cc0006b0000003fc0000023e0000000015e000000ee00030461800000000000b20000006a000000000000000002d8000ad174000580000000000000000028c000000000006b88300027c0000010c2ac0000012a000000730000003b800000000000900de000000820001f0420000fe00000000000000588000000000000012e1e0000810d80000000000016838800000180000000c00003e800000158000000ac13c00000000000288570000002d8000a4000000000000000004e0001202080006e1440004300000000030000000220000500000003b07a000128000000b4170000000a0000000400001082100005000000030070000000000000900c0000340000000000000000 (Nat.mul 11 j)) 2048
private def valid (j : ℕ) : Prop :=
  let k := witness j
  let s := radical j
  s*s+1 < k ∧ k < (s+1)*(s+1) ∧ k < 1264*1264 ∧ meet s k 1008 s (k-s*s) = j

private noncomputable instance (j : ℕ) : Decidable (valid j) := by
  unfold valid
  infer_instance

private def verified (a : ℕ) : Prop :=
  ∀ i : Fin 64, let j := a+i.val
                6 ≤ j → j ≤ 1008 → j ≠ 11 → good (2*j+1) = true → valid j

private noncomputable instance (a : ℕ) : Decidable (verified a) := by
  unfold verified
  infer_instance

private lemma use_verified {a j : ℕ} (h : verified a) (hl : a ≤ j) (hu : j < a+64)
    (lo : 6 ≤ j) (hi : j ≤ 1008) (ne : j ≠ 11) (pr : (2*j+1).Prime) : valid j := by
  have he := h ⟨j-a,by omega⟩
  dsimp only at he
  rw [show a+(j-a)=j by omega] at he
  exact he lo hi ne ((good_iff (by omega)).mpr pr)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert0 : verified 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert64 : verified 64 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert128 : verified 128 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert192 : verified 192 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert256 : verified 256 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert320 : verified 320 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert384 : verified 384 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert448 : verified 448 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert512 : verified 512 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert576 : verified 576 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert640 : verified 640 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert704 : verified 704 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert768 : verified 768 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert832 : verified 832 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert896 : verified 896 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem cert960 : verified 960 := by decide +kernel

private lemma all_valid (j : ℕ) (hj : 6 ≤ j) (hu : j ≤ 1008) (hne : j ≠ 11)
    (pr : (2*j+1).Prime) : valid j := by
  by_cases h0 : j < 64
  · exact use_verified cert0 (by omega) h0 hj hu hne pr
  by_cases h64 : j < 128
  · exact use_verified cert64 (by omega) h64 hj hu hne pr
  by_cases h128 : j < 192
  · exact use_verified cert128 (by omega) h128 hj hu hne pr
  by_cases h192 : j < 256
  · exact use_verified cert192 (by omega) h192 hj hu hne pr
  by_cases h256 : j < 320
  · exact use_verified cert256 (by omega) h256 hj hu hne pr
  by_cases h320 : j < 384
  · exact use_verified cert320 (by omega) h320 hj hu hne pr
  by_cases h384 : j < 448
  · exact use_verified cert384 (by omega) h384 hj hu hne pr
  by_cases h448 : j < 512
  · exact use_verified cert448 (by omega) h448 hj hu hne pr
  by_cases h512 : j < 576
  · exact use_verified cert512 (by omega) h512 hj hu hne pr
  by_cases h576 : j < 640
  · exact use_verified cert576 (by omega) h576 hj hu hne pr
  by_cases h640 : j < 704
  · exact use_verified cert640 (by omega) h640 hj hu hne pr
  by_cases h704 : j < 768
  · exact use_verified cert704 (by omega) h704 hj hu hne pr
  by_cases h768 : j < 832
  · exact use_verified cert768 (by omega) h768 hj hu hne pr
  by_cases h832 : j < 896
  · exact use_verified cert832 (by omega) h832 hj hu hne pr
  by_cases h896 : j < 960
  · exact use_verified cert896 (by omega) h896 hj hu hne pr
  exact use_verified cert960 (by omega) (by omega) hj hu hne pr


private lemma witness_spec (j : ℕ) (hj : 6 ≤ j) (hu : j ≤ 1008) (hne : j ≠ 11)
    (pr : (2*j+1).Prime) :
    ¬ IsSquare (witness j) ∧ period (witness j) = 2*j+1 ∧ witness j < 1264*1264 := by
  obtain ⟨lb,mid,ub,hm⟩ := all_valid j hj hu hne pr
  let k := witness j
  have hs : radical j = k.sqrt := by
    have lo : radical j ≤ k.sqrt := Nat.le_sqrt.mpr (by unfold k; omega)
    have hi : k.sqrt < radical j + 1 := Nat.sqrt_lt.mpr mid
    omega
  rw [hs] at lb hm
  change k.sqrt*k.sqrt+1 < k at lb
  have hn : ¬ IsSquare k := by
    rintro ⟨x,hx⟩
    rw [hx,Nat.sqrt_eq] at lb
    omega
  have hobs : observe k 1 1008 = j := (first_observation k).trans hm
  have hd := meet_sound hn 1008 1 (by decide) (by omega)
  rw [hobs] at hd
  have per : period k = 2*j+1 := by
    refine ((Nat.dvd_prime pr).mp hd).resolve_left ?_
    intro h1
    have h := (odd_meet hn 0).mpr (by rw [h1])
    rw [cf_one] at h
    change 1 = k-k.sqrt*k.sqrt at h
    omega
  exact ⟨hn,per,ub⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma count2017 : Nat.count Nat.Prime 2017 = 305 := by
  rw [← primeCount_eq 2017 (by decide)]
  decide +kernel

private lemma index_range {n : ℕ} (lo : 6 ≤ n) (hi : n ≤ 306) (hne : n ≠ 9) :
    ∃ j : ℕ, 6 ≤ j ∧ j ≤ 1008 ∧ j ≠ 11 ∧ Nat.nth Nat.Prime (n-1) = 2*j+1 := by
  have hp : Nat.Prime (Nat.nth Nat.Prime (n-1)) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have mon := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have l : 11 < Nat.nth Nat.Prime (n-1) := by
    rw [← Nat.nth_prime_four_eq_eleven]
    exact mon (by omega)
  have u : Nat.nth Nat.Prime (n-1) ≤ 2017 := by
    have e : Nat.nth Nat.Prime 305 = 2017 := by
      rw [← count2017,Nat.nth_count ((good_iff (p := 2017) (by decide)).mp (by decide +kernel))]
    rw [← e]
    exact mon.monotone (by omega)
  have ne : Nat.nth Nat.Prime (n-1) ≠ 23 := by
    intro h
    have e : Nat.nth Nat.Prime 8 = 23 := by
      rw [← show Nat.count Nat.Prime 23 = 8 by decide +kernel,
        Nat.nth_count (by decide : Nat.Prime 23)]
    have := mon.injective (h.trans e.symm)
    omega
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨j,by omega,by omega,by omega,hj⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone0 : AllRows 0 80 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone80 : AllRows 80 147 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone147 : AllRows 147 178 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone178 : AllRows 178 202 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone202 : AllRows 202 221 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone221 : AllRows 221 238 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone238 : AllRows 238 253 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone253 : AllRows 253 267 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone267 : AllRows 267 279 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone279 : AllRows 279 290 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone290 : AllRows 290 301 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone301 : AllRows 301 311 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone311 : AllRows 311 321 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone321 : AllRows 321 330 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone330 : AllRows 330 339 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone339 : AllRows 339 347 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone347 : AllRows 347 355 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone355 : AllRows 355 363 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone363 : AllRows 363 370 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone370 : AllRows 370 377 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone377 : AllRows 377 384 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone384 : AllRows 384 391 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone391 : AllRows 391 397 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone397 : AllRows 397 403 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone403 : AllRows 403 409 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone409 : AllRows 409 415 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone415 : AllRows 415 421 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone421 : AllRows 421 427 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone427 : AllRows 427 432 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone432 : AllRows 432 437 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone437 : AllRows 437 442 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone442 : AllRows 442 447 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone447 : AllRows 447 452 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone452 : AllRows 452 457 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone457 : AllRows 457 462 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone462 : AllRows 462 467 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone467 : AllRows 467 472 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone472 : AllRows 472 476 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone476 : AllRows 476 480 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone480 : AllRows 480 484 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone484 : AllRows 484 488 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone488 : AllRows 488 492 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone492 : AllRows 492 496 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone496 : AllRows 496 500 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone500 : AllRows 500 504 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone504 : AllRows 504 508 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone508 : AllRows 508 512 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone512 : AllRows 512 516 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone516 : AllRows 516 520 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone520 : AllRows 520 524 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone524 : AllRows 524 528 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone528 : AllRows 528 532 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone532 : AllRows 532 535 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone535 : AllRows 535 538 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone538 : AllRows 538 541 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone541 : AllRows 541 544 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone544 : AllRows 544 547 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone547 : AllRows 547 550 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone550 : AllRows 550 553 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone553 : AllRows 553 556 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone556 : AllRows 556 559 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone559 : AllRows 559 562 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone562 : AllRows 562 565 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone565 : AllRows 565 568 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone568 : AllRows 568 571 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone571 : AllRows 571 574 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone574 : AllRows 574 577 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone577 : AllRows 577 580 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone580 : AllRows 580 583 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone583 : AllRows 583 586 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone586 : AllRows 586 589 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone589 : AllRows 589 592 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone592 : AllRows 592 595 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone595 : AllRows 595 598 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone598 : AllRows 598 601 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone601 : AllRows 601 604 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone604 : AllRows 604 607 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone607 : AllRows 607 610 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone610 : AllRows 610 613 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone613 : AllRows 613 616 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone616 : AllRows 616 619 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone619 : AllRows 619 622 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone622 : AllRows 622 625 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone625 : AllRows 625 627 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone627 : AllRows 627 629 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone629 : AllRows 629 631 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone631 : AllRows 631 633 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone633 : AllRows 633 635 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone635 : AllRows 635 637 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone637 : AllRows 637 639 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone639 : AllRows 639 641 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone641 : AllRows 641 643 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone643 : AllRows 643 645 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone645 : AllRows 645 647 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone647 : AllRows 647 649 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone649 : AllRows 649 651 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone651 : AllRows 651 653 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone653 : AllRows 653 655 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone655 : AllRows 655 657 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone657 : AllRows 657 659 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone659 : AllRows 659 661 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone661 : AllRows 661 663 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone663 : AllRows 663 665 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone665 : AllRows 665 667 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone667 : AllRows 667 669 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone669 : AllRows 669 671 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone671 : AllRows 671 673 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone673 : AllRows 673 675 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone675 : AllRows 675 677 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone677 : AllRows 677 679 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone679 : AllRows 679 681 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone681 : AllRows 681 683 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone683 : AllRows 683 685 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone685 : AllRows 685 687 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone687 : AllRows 687 689 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone689 : AllRows 689 691 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone691 : AllRows 691 693 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone693 : AllRows 693 695 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone695 : AllRows 695 697 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone697 : AllRows 697 699 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone699 : AllRows 699 701 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone701 : AllRows 701 703 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone703 : AllRows 703 705 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone705 : AllRows 705 707 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone707 : AllRows 707 709 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone709 : AllRows 709 711 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone711 : AllRows 711 713 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone713 : AllRows 713 715 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone715 : AllRows 715 717 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone717 : AllRows 717 719 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone719 : AllRows 719 721 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone721 : AllRows 721 723 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone723 : AllRows 723 725 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone725 : AllRows 725 727 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone727 : AllRows 727 729 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone729 : AllRows 729 731 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone731 : AllRows 731 733 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone733 : AllRows 733 735 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone735 : AllRows 735 737 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone737 : AllRows 737 739 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone739 : AllRows 739 741 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone741 : AllRows 741 743 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone743 : AllRows 743 745 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone745 : AllRows 745 747 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone747 : AllRows 747 749 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone749 : AllRows 749 751 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone751 : AllRows 751 753 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone753 : AllRows 753 755 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone755 : AllRows 755 757 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone757 : AllRows 757 759 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone759 : AllRows 759 761 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone761 : AllRows 761 763 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone763 : AllRows 763 765 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone765 : AllRows 765 767 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone767 : AllRows 767 769 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone769 : AllRows 769 771 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone771 : AllRows 771 773 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone773 : AllRows 773 775 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone775 : AllRows 775 777 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone777 : AllRows 777 779 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone779 : AllRows 779 780 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone780 : AllRows 780 781 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone781 : AllRows 781 782 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone782 : AllRows 782 783 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone783 : AllRows 783 784 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone784 : AllRows 784 785 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone785 : AllRows 785 786 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone786 : AllRows 786 787 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone787 : AllRows 787 788 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone788 : AllRows 788 789 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone789 : AllRows 789 790 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone790 : AllRows 790 791 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone791 : AllRows 791 792 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone792 : AllRows 792 793 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone793 : AllRows 793 794 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone794 : AllRows 794 795 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone795 : AllRows 795 796 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone796 : AllRows 796 797 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone797 : AllRows 797 798 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone798 : AllRows 798 799 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone799 : AllRows 799 800 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone800 : AllRows 800 801 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone801 : AllRows 801 802 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone802 : AllRows 802 803 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone803 : AllRows 803 804 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone804 : AllRows 804 805 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone805 : AllRows 805 806 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone806 : AllRows 806 807 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone807 : AllRows 807 808 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone808 : AllRows 808 809 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone809 : AllRows 809 810 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone810 : AllRows 810 811 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone811 : AllRows 811 812 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone812 : AllRows 812 813 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone813 : AllRows 813 814 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone814 : AllRows 814 815 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone815 : AllRows 815 816 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone816 : AllRows 816 817 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone817 : AllRows 817 818 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone818 : AllRows 818 819 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone819 : AllRows 819 820 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone820 : AllRows 820 821 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone821 : AllRows 821 822 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone822 : AllRows 822 823 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone823 : AllRows 823 824 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone824 : AllRows 824 825 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone825 : AllRows 825 826 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone826 : AllRows 826 827 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone827 : AllRows 827 828 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone828 : AllRows 828 829 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone829 : AllRows 829 830 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone830 : AllRows 830 831 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone831 : AllRows 831 832 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone832 : AllRows 832 833 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone833 : AllRows 833 834 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone834 : AllRows 834 835 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone835 : AllRows 835 836 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone836 : AllRows 836 837 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone837 : AllRows 837 838 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone838 : AllRows 838 839 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone839 : AllRows 839 840 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone840 : AllRows 840 841 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone841 : AllRows 841 842 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone842 : AllRows 842 843 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone843 : AllRows 843 844 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone844 : AllRows 844 845 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone845 : AllRows 845 846 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone846 : AllRows 846 847 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone847 : AllRows 847 848 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone848 : AllRows 848 849 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone849 : AllRows 849 850 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone850 : AllRows 850 851 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone851 : AllRows 851 852 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone852 : AllRows 852 853 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone853 : AllRows 853 854 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone854 : AllRows 854 855 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone855 : AllRows 855 856 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone856 : AllRows 856 857 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone857 : AllRows 857 858 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone858 : AllRows 858 859 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone859 : AllRows 859 860 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone860 : AllRows 860 861 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone861 : AllRows 861 862 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone862 : AllRows 862 863 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone863 : AllRows 863 864 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone864 : AllRows 864 865 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone865 : AllRows 865 866 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone866 : AllRows 866 867 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone867 : AllRows 867 868 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone868 : AllRows 868 869 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone869 : AllRows 869 870 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone870 : AllRows 870 871 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone871 : AllRows 871 872 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone872 : AllRows 872 873 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone873 : AllRows 873 874 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone874 : AllRows 874 875 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone875 : AllRows 875 876 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone876 : AllRows 876 877 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone877 : AllRows 877 878 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone878 : AllRows 878 879 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone879 : AllRows 879 880 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone880 : AllRows 880 881 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone881 : AllRows 881 882 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone882 : AllRows 882 883 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone883 : AllRows 883 884 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone884 : AllRows 884 885 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone885 : AllRows 885 886 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone886 : AllRows 886 887 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone887 : AllRows 887 888 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone888 : AllRows 888 889 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone889 : AllRows 889 890 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone890 : AllRows 890 891 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone891 : AllRows 891 892 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone892 : AllRows 892 893 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone893 : AllRows 893 894 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone894 : AllRows 894 895 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone895 : AllRows 895 896 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone896 : AllRows 896 897 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone897 : AllRows 897 898 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone898 : AllRows 898 899 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone899 : AllRows 899 900 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone900 : AllRows 900 901 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone901 : AllRows 901 902 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone902 : AllRows 902 903 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone903 : AllRows 903 904 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone904 : AllRows 904 905 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone905 : AllRows 905 906 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone906 : AllRows 906 907 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone907 : AllRows 907 908 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone908 : AllRows 908 909 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone909 : AllRows 909 910 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone910 : AllRows 910 911 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone911 : AllRows 911 912 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone912 : AllRows 912 913 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone913 : AllRows 913 914 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone914 : AllRows 914 915 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone915 : AllRows 915 916 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone916 : AllRows 916 917 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone917 : AllRows 917 918 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone918 : AllRows 918 919 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone919 : AllRows 919 920 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone920 : AllRows 920 921 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone921 : AllRows 921 922 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone922 : AllRows 922 923 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone923 : AllRows 923 924 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone924 : AllRows 924 925 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone925 : AllRows 925 926 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone926 : AllRows 926 927 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone927 : AllRows 927 928 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone928 : AllRows 928 929 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone929 : AllRows 929 930 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone930 : AllRows 930 931 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone931 : AllRows 931 932 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone932 : AllRows 932 933 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone933 : AllRows 933 934 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone934 : AllRows 934 935 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone935 : AllRows 935 936 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone936 : AllRows 936 937 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone937 : AllRows 937 938 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone938 : AllRows 938 939 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone939 : AllRows 939 940 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone940 : AllRows 940 941 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone941 : AllRows 941 942 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone942 : AllRows 942 943 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone943 : AllRows 943 944 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone944 : AllRows 944 945 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone945 : AllRows 945 946 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone946 : AllRows 946 947 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone947 : AllRows 947 948 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone948 : AllRows 948 949 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone949 : AllRows 949 950 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone950 : AllRows 950 951 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone951 : AllRows 951 952 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone952 : AllRows 952 953 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone953 : AllRows 953 954 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone954 : AllRows 954 955 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone955 : AllRows 955 956 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone956 : AllRows 956 957 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone957 : AllRows 957 958 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone958 : AllRows 958 959 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone959 : AllRows 959 960 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone960 : AllRows 960 961 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone961 : AllRows 961 962 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone962 : AllRows 962 963 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone963 : AllRows 963 964 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone964 : AllRows 964 965 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone965 : AllRows 965 966 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone966 : AllRows 966 967 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone967 : AllRows 967 968 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone968 : AllRows 968 969 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone969 : AllRows 969 970 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone970 : AllRows 970 971 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone971 : AllRows 971 972 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone972 : AllRows 972 973 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone973 : AllRows 973 974 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone974 : AllRows 974 975 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone975 : AllRows 975 976 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone976 : AllRows 976 977 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone977 : AllRows 977 978 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone978 : AllRows 978 979 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone979 : AllRows 979 980 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone980 : AllRows 980 981 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone981 : AllRows 981 982 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone982 : AllRows 982 983 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone983 : AllRows 983 984 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone984 : AllRows 984 985 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone985 : AllRows 985 986 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone986 : AllRows 986 987 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone987 : AllRows 987 988 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone988 : AllRows 988 989 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone989 : AllRows 989 990 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone990 : AllRows 990 991 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone991 : AllRows 991 992 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone992 : AllRows 992 993 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone993 : AllRows 993 994 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone994 : AllRows 994 995 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone995 : AllRows 995 996 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone996 : AllRows 996 997 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone997 : AllRows 997 998 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone998 : AllRows 998 999 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone999 : AllRows 999 1000 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1000 : AllRows 1000 1001 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1001 : AllRows 1001 1002 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1002 : AllRows 1002 1003 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1003 : AllRows 1003 1004 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1004 : AllRows 1004 1005 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1005 : AllRows 1005 1006 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1006 : AllRows 1006 1007 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1007 : AllRows 1007 1008 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1008 : AllRows 1008 1009 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1009 : AllRows 1009 1010 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1010 : AllRows 1010 1011 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1011 : AllRows 1011 1012 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1012 : AllRows 1012 1013 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1013 : AllRows 1013 1014 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1014 : AllRows 1014 1015 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1015 : AllRows 1015 1016 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1016 : AllRows 1016 1017 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1017 : AllRows 1017 1018 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1018 : AllRows 1018 1019 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1019 : AllRows 1019 1020 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1020 : AllRows 1020 1021 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1021 : AllRows 1021 1022 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1022 : AllRows 1022 1023 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1023 : AllRows 1023 1024 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1024 : AllRows 1024 1025 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1025 : AllRows 1025 1026 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1026 : AllRows 1026 1027 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1027 : AllRows 1027 1028 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1028 : AllRows 1028 1029 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1029 : AllRows 1029 1030 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1030 : AllRows 1030 1031 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1031 : AllRows 1031 1032 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1032 : AllRows 1032 1033 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1033 : AllRows 1033 1034 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1034 : AllRows 1034 1035 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1035 : AllRows 1035 1036 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1036 : AllRows 1036 1037 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1037 : AllRows 1037 1038 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1038 : AllRows 1038 1039 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1039 : AllRows 1039 1040 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1040 : AllRows 1040 1041 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1041 : AllRows 1041 1042 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1042 : AllRows 1042 1043 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1043 : AllRows 1043 1044 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1044 : AllRows 1044 1045 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1045 : AllRows 1045 1046 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1046 : AllRows 1046 1047 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1047 : AllRows 1047 1048 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1048 : AllRows 1048 1049 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1049 : AllRows 1049 1050 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1050 : AllRows 1050 1051 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1051 : AllRows 1051 1052 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1052 : AllRows 1052 1053 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1053 : AllRows 1053 1054 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1054 : AllRows 1054 1055 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1055 : AllRows 1055 1056 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1056 : AllRows 1056 1057 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1057 : AllRows 1057 1058 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1058 : AllRows 1058 1059 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1059 : AllRows 1059 1060 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1060 : AllRows 1060 1061 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1061 : AllRows 1061 1062 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1062 : AllRows 1062 1063 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1063 : AllRows 1063 1064 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1064 : AllRows 1064 1065 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1065 : AllRows 1065 1066 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1066 : AllRows 1066 1067 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1067 : AllRows 1067 1068 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1068 : AllRows 1068 1069 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1069 : AllRows 1069 1070 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1070 : AllRows 1070 1071 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1071 : AllRows 1071 1072 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1072 : AllRows 1072 1073 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1073 : AllRows 1073 1074 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1074 : AllRows 1074 1075 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1075 : AllRows 1075 1076 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1076 : AllRows 1076 1077 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1077 : AllRows 1077 1078 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1078 : AllRows 1078 1079 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1079 : AllRows 1079 1080 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1080 : AllRows 1080 1081 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1081 : AllRows 1081 1082 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1082 : AllRows 1082 1083 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1083 : AllRows 1083 1084 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1084 : AllRows 1084 1085 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1085 : AllRows 1085 1086 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1086 : AllRows 1086 1087 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1087 : AllRows 1087 1088 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1088 : AllRows 1088 1089 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1089 : AllRows 1089 1090 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1090 : AllRows 1090 1091 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1091 : AllRows 1091 1092 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1092 : AllRows 1092 1093 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1093 : AllRows 1093 1094 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1094 : AllRows 1094 1095 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1095 : AllRows 1095 1096 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1096 : AllRows 1096 1097 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1097 : AllRows 1097 1098 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1098 : AllRows 1098 1099 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1099 : AllRows 1099 1100 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1100 : AllRows 1100 1101 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1101 : AllRows 1101 1102 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1102 : AllRows 1102 1103 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1103 : AllRows 1103 1104 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1104 : AllRows 1104 1105 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1105 : AllRows 1105 1106 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1106 : AllRows 1106 1107 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1107 : AllRows 1107 1108 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1108 : AllRows 1108 1109 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1109 : AllRows 1109 1110 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1110 : AllRows 1110 1111 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1111 : AllRows 1111 1112 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1112 : AllRows 1112 1113 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1113 : AllRows 1113 1114 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1114 : AllRows 1114 1115 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1115 : AllRows 1115 1116 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1116 : AllRows 1116 1117 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1117 : AllRows 1117 1118 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1118 : AllRows 1118 1119 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1119 : AllRows 1119 1120 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1120 : AllRows 1120 1121 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1121 : AllRows 1121 1122 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1122 : AllRows 1122 1123 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1123 : AllRows 1123 1124 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1124 : AllRows 1124 1125 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1125 : AllRows 1125 1126 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1126 : AllRows 1126 1127 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1127 : AllRows 1127 1128 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1128 : AllRows 1128 1129 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1129 : AllRows 1129 1130 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1130 : AllRows 1130 1131 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1131 : AllRows 1131 1132 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1132 : AllRows 1132 1133 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1133 : AllRows 1133 1134 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1134 : AllRows 1134 1135 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1135 : AllRows 1135 1136 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1136 : AllRows 1136 1137 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1137 : AllRows 1137 1138 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1138 : AllRows 1138 1139 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1139 : AllRows 1139 1140 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1140 : AllRows 1140 1141 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1141 : AllRows 1141 1142 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1142 : AllRows 1142 1143 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1143 : AllRows 1143 1144 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1144 : AllRows 1144 1145 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1145 : AllRows 1145 1146 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1146 : AllRows 1146 1147 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1147 : AllRows 1147 1148 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1148 : AllRows 1148 1149 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1149 : AllRows 1149 1150 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1150 : AllRows 1150 1151 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1151 : AllRows 1151 1152 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1152 : AllRows 1152 1153 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1153 : AllRows 1153 1154 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1154 : AllRows 1154 1155 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1155 : AllRows 1155 1156 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1156 : AllRows 1156 1157 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1157 : AllRows 1157 1158 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1158 : AllRows 1158 1159 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1159 : AllRows 1159 1160 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1160 : AllRows 1160 1161 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1161 : AllRows 1161 1162 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1162 : AllRows 1162 1163 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1163 : AllRows 1163 1164 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1164 : AllRows 1164 1165 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1165 : AllRows 1165 1166 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1166 : AllRows 1166 1167 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1167 : AllRows 1167 1168 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1168 : AllRows 1168 1169 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1169 : AllRows 1169 1170 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1170 : AllRows 1170 1171 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1171 : AllRows 1171 1172 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1172 : AllRows 1172 1173 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1173 : AllRows 1173 1174 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1174 : AllRows 1174 1175 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1175 : AllRows 1175 1176 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1176 : AllRows 1176 1177 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1177 : AllRows 1177 1178 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1178 : AllRows 1178 1179 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1179 : AllRows 1179 1180 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1180 : AllRows 1180 1181 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1181 : AllRows 1181 1182 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1182 : AllRows 1182 1183 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1183 : AllRows 1183 1184 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1184 : AllRows 1184 1185 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1185 : AllRows 1185 1186 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1186 : AllRows 1186 1187 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1187 : AllRows 1187 1188 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1188 : AllRows 1188 1189 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1189 : AllRows 1189 1190 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1190 : AllRows 1190 1191 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1191 : AllRows 1191 1192 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1192 : AllRows 1192 1193 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1193 : AllRows 1193 1194 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1194 : AllRows 1194 1195 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1195 : AllRows 1195 1196 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1196 : AllRows 1196 1197 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1197 : AllRows 1197 1198 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1198 : AllRows 1198 1199 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1199 : AllRows 1199 1200 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1200 : AllRows 1200 1201 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1201 : AllRows 1201 1202 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1202 : AllRows 1202 1203 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1203 : AllRows 1203 1204 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1204 : AllRows 1204 1205 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1205 : AllRows 1205 1206 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1206 : AllRows 1206 1207 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1207 : AllRows 1207 1208 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1208 : AllRows 1208 1209 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1209 : AllRows 1209 1210 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1210 : AllRows 1210 1211 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1211 : AllRows 1211 1212 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1212 : AllRows 1212 1213 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1213 : AllRows 1213 1214 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1214 : AllRows 1214 1215 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1215 : AllRows 1215 1216 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1216 : AllRows 1216 1217 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1217 : AllRows 1217 1218 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1218 : AllRows 1218 1219 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1219 : AllRows 1219 1220 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1220 : AllRows 1220 1221 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1221 : AllRows 1221 1222 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1222 : AllRows 1222 1223 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1223 : AllRows 1223 1224 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1224 : AllRows 1224 1225 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1225 : AllRows 1225 1226 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1226 : AllRows 1226 1227 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1227 : AllRows 1227 1228 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1228 : AllRows 1228 1229 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1229 : AllRows 1229 1230 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1230 : AllRows 1230 1231 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1231 : AllRows 1231 1232 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1232 : AllRows 1232 1233 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1233 : AllRows 1233 1234 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1234 : AllRows 1234 1235 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1235 : AllRows 1235 1236 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1236 : AllRows 1236 1237 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1237 : AllRows 1237 1238 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1238 : AllRows 1238 1239 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1239 : AllRows 1239 1240 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1240 : AllRows 1240 1241 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1241 : AllRows 1241 1242 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1242 : AllRows 1242 1243 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1243 : AllRows 1243 1244 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1244 : AllRows 1244 1245 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1245 : AllRows 1245 1246 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1246 : AllRows 1246 1247 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1247 : AllRows 1247 1248 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1248 : AllRows 1248 1249 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1249 : AllRows 1249 1250 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1250 : AllRows 1250 1251 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1251 : AllRows 1251 1252 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1252 : AllRows 1252 1253 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1253 : AllRows 1253 1254 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1254 : AllRows 1254 1255 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1255 : AllRows 1255 1256 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1256 : AllRows 1256 1257 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1257 : AllRows 1257 1258 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1258 : AllRows 1258 1259 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1259 : AllRows 1259 1260 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1260 : AllRows 1260 1261 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1261 : AllRows 1261 1262 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1262 : AllRows 1262 1263 := by apply checked; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem zone1263 : AllRows 1263 1264 := by apply checked; decide +kernel

private theorem span0_311 : AllRows 0 311 :=
  joinRows zone0 (joinRows zone80 (joinRows zone147 (joinRows zone178 (joinRows zone202 (joinRows zone221 (joinRows zone238 (joinRows zone253 (joinRows zone267 (joinRows zone279 (joinRows zone290 (zone301)))))))))))

private theorem span311_403 : AllRows 311 403 :=
  joinRows zone311 (joinRows zone321 (joinRows zone330 (joinRows zone339 (joinRows zone347 (joinRows zone355 (joinRows zone363 (joinRows zone370 (joinRows zone377 (joinRows zone384 (joinRows zone391 (zone397)))))))))))

private theorem span403_467 : AllRows 403 467 :=
  joinRows zone403 (joinRows zone409 (joinRows zone415 (joinRows zone421 (joinRows zone427 (joinRows zone432 (joinRows zone437 (joinRows zone442 (joinRows zone447 (joinRows zone452 (joinRows zone457 (zone462)))))))))))

private theorem span467_516 : AllRows 467 516 :=
  joinRows zone467 (joinRows zone472 (joinRows zone476 (joinRows zone480 (joinRows zone484 (joinRows zone488 (joinRows zone492 (joinRows zone496 (joinRows zone500 (joinRows zone504 (joinRows zone508 (zone512)))))))))))

private theorem span516_556 : AllRows 516 556 :=
  joinRows zone516 (joinRows zone520 (joinRows zone524 (joinRows zone528 (joinRows zone532 (joinRows zone535 (joinRows zone538 (joinRows zone541 (joinRows zone544 (joinRows zone547 (joinRows zone550 (zone553)))))))))))

private theorem span556_592 : AllRows 556 592 :=
  joinRows zone556 (joinRows zone559 (joinRows zone562 (joinRows zone565 (joinRows zone568 (joinRows zone571 (joinRows zone574 (joinRows zone577 (joinRows zone580 (joinRows zone583 (joinRows zone586 (zone589)))))))))))

private theorem span592_627 : AllRows 592 627 :=
  joinRows zone592 (joinRows zone595 (joinRows zone598 (joinRows zone601 (joinRows zone604 (joinRows zone607 (joinRows zone610 (joinRows zone613 (joinRows zone616 (joinRows zone619 (joinRows zone622 (zone625)))))))))))

private theorem span627_651 : AllRows 627 651 :=
  joinRows zone627 (joinRows zone629 (joinRows zone631 (joinRows zone633 (joinRows zone635 (joinRows zone637 (joinRows zone639 (joinRows zone641 (joinRows zone643 (joinRows zone645 (joinRows zone647 (zone649)))))))))))

private theorem span651_675 : AllRows 651 675 :=
  joinRows zone651 (joinRows zone653 (joinRows zone655 (joinRows zone657 (joinRows zone659 (joinRows zone661 (joinRows zone663 (joinRows zone665 (joinRows zone667 (joinRows zone669 (joinRows zone671 (zone673)))))))))))

private theorem span675_699 : AllRows 675 699 :=
  joinRows zone675 (joinRows zone677 (joinRows zone679 (joinRows zone681 (joinRows zone683 (joinRows zone685 (joinRows zone687 (joinRows zone689 (joinRows zone691 (joinRows zone693 (joinRows zone695 (zone697)))))))))))

private theorem span699_723 : AllRows 699 723 :=
  joinRows zone699 (joinRows zone701 (joinRows zone703 (joinRows zone705 (joinRows zone707 (joinRows zone709 (joinRows zone711 (joinRows zone713 (joinRows zone715 (joinRows zone717 (joinRows zone719 (zone721)))))))))))

private theorem span723_747 : AllRows 723 747 :=
  joinRows zone723 (joinRows zone725 (joinRows zone727 (joinRows zone729 (joinRows zone731 (joinRows zone733 (joinRows zone735 (joinRows zone737 (joinRows zone739 (joinRows zone741 (joinRows zone743 (zone745)))))))))))

private theorem span747_771 : AllRows 747 771 :=
  joinRows zone747 (joinRows zone749 (joinRows zone751 (joinRows zone753 (joinRows zone755 (joinRows zone757 (joinRows zone759 (joinRows zone761 (joinRows zone763 (joinRows zone765 (joinRows zone767 (zone769)))))))))))

private theorem span771_787 : AllRows 771 787 :=
  joinRows zone771 (joinRows zone773 (joinRows zone775 (joinRows zone777 (joinRows zone779 (joinRows zone780 (joinRows zone781 (joinRows zone782 (joinRows zone783 (joinRows zone784 (joinRows zone785 (zone786)))))))))))

private theorem span787_799 : AllRows 787 799 :=
  joinRows zone787 (joinRows zone788 (joinRows zone789 (joinRows zone790 (joinRows zone791 (joinRows zone792 (joinRows zone793 (joinRows zone794 (joinRows zone795 (joinRows zone796 (joinRows zone797 (zone798)))))))))))

private theorem span799_811 : AllRows 799 811 :=
  joinRows zone799 (joinRows zone800 (joinRows zone801 (joinRows zone802 (joinRows zone803 (joinRows zone804 (joinRows zone805 (joinRows zone806 (joinRows zone807 (joinRows zone808 (joinRows zone809 (zone810)))))))))))

private theorem span811_823 : AllRows 811 823 :=
  joinRows zone811 (joinRows zone812 (joinRows zone813 (joinRows zone814 (joinRows zone815 (joinRows zone816 (joinRows zone817 (joinRows zone818 (joinRows zone819 (joinRows zone820 (joinRows zone821 (zone822)))))))))))

private theorem span823_835 : AllRows 823 835 :=
  joinRows zone823 (joinRows zone824 (joinRows zone825 (joinRows zone826 (joinRows zone827 (joinRows zone828 (joinRows zone829 (joinRows zone830 (joinRows zone831 (joinRows zone832 (joinRows zone833 (zone834)))))))))))

private theorem span835_847 : AllRows 835 847 :=
  joinRows zone835 (joinRows zone836 (joinRows zone837 (joinRows zone838 (joinRows zone839 (joinRows zone840 (joinRows zone841 (joinRows zone842 (joinRows zone843 (joinRows zone844 (joinRows zone845 (zone846)))))))))))

private theorem span847_859 : AllRows 847 859 :=
  joinRows zone847 (joinRows zone848 (joinRows zone849 (joinRows zone850 (joinRows zone851 (joinRows zone852 (joinRows zone853 (joinRows zone854 (joinRows zone855 (joinRows zone856 (joinRows zone857 (zone858)))))))))))

private theorem span859_871 : AllRows 859 871 :=
  joinRows zone859 (joinRows zone860 (joinRows zone861 (joinRows zone862 (joinRows zone863 (joinRows zone864 (joinRows zone865 (joinRows zone866 (joinRows zone867 (joinRows zone868 (joinRows zone869 (zone870)))))))))))

private theorem span871_883 : AllRows 871 883 :=
  joinRows zone871 (joinRows zone872 (joinRows zone873 (joinRows zone874 (joinRows zone875 (joinRows zone876 (joinRows zone877 (joinRows zone878 (joinRows zone879 (joinRows zone880 (joinRows zone881 (zone882)))))))))))

private theorem span883_895 : AllRows 883 895 :=
  joinRows zone883 (joinRows zone884 (joinRows zone885 (joinRows zone886 (joinRows zone887 (joinRows zone888 (joinRows zone889 (joinRows zone890 (joinRows zone891 (joinRows zone892 (joinRows zone893 (zone894)))))))))))

private theorem span895_907 : AllRows 895 907 :=
  joinRows zone895 (joinRows zone896 (joinRows zone897 (joinRows zone898 (joinRows zone899 (joinRows zone900 (joinRows zone901 (joinRows zone902 (joinRows zone903 (joinRows zone904 (joinRows zone905 (zone906)))))))))))

private theorem span907_919 : AllRows 907 919 :=
  joinRows zone907 (joinRows zone908 (joinRows zone909 (joinRows zone910 (joinRows zone911 (joinRows zone912 (joinRows zone913 (joinRows zone914 (joinRows zone915 (joinRows zone916 (joinRows zone917 (zone918)))))))))))

private theorem span919_931 : AllRows 919 931 :=
  joinRows zone919 (joinRows zone920 (joinRows zone921 (joinRows zone922 (joinRows zone923 (joinRows zone924 (joinRows zone925 (joinRows zone926 (joinRows zone927 (joinRows zone928 (joinRows zone929 (zone930)))))))))))

private theorem span931_943 : AllRows 931 943 :=
  joinRows zone931 (joinRows zone932 (joinRows zone933 (joinRows zone934 (joinRows zone935 (joinRows zone936 (joinRows zone937 (joinRows zone938 (joinRows zone939 (joinRows zone940 (joinRows zone941 (zone942)))))))))))

private theorem span943_955 : AllRows 943 955 :=
  joinRows zone943 (joinRows zone944 (joinRows zone945 (joinRows zone946 (joinRows zone947 (joinRows zone948 (joinRows zone949 (joinRows zone950 (joinRows zone951 (joinRows zone952 (joinRows zone953 (zone954)))))))))))

private theorem span955_967 : AllRows 955 967 :=
  joinRows zone955 (joinRows zone956 (joinRows zone957 (joinRows zone958 (joinRows zone959 (joinRows zone960 (joinRows zone961 (joinRows zone962 (joinRows zone963 (joinRows zone964 (joinRows zone965 (zone966)))))))))))

private theorem span967_979 : AllRows 967 979 :=
  joinRows zone967 (joinRows zone968 (joinRows zone969 (joinRows zone970 (joinRows zone971 (joinRows zone972 (joinRows zone973 (joinRows zone974 (joinRows zone975 (joinRows zone976 (joinRows zone977 (zone978)))))))))))

private theorem span979_991 : AllRows 979 991 :=
  joinRows zone979 (joinRows zone980 (joinRows zone981 (joinRows zone982 (joinRows zone983 (joinRows zone984 (joinRows zone985 (joinRows zone986 (joinRows zone987 (joinRows zone988 (joinRows zone989 (zone990)))))))))))

private theorem span991_1003 : AllRows 991 1003 :=
  joinRows zone991 (joinRows zone992 (joinRows zone993 (joinRows zone994 (joinRows zone995 (joinRows zone996 (joinRows zone997 (joinRows zone998 (joinRows zone999 (joinRows zone1000 (joinRows zone1001 (zone1002)))))))))))

private theorem span1003_1015 : AllRows 1003 1015 :=
  joinRows zone1003 (joinRows zone1004 (joinRows zone1005 (joinRows zone1006 (joinRows zone1007 (joinRows zone1008 (joinRows zone1009 (joinRows zone1010 (joinRows zone1011 (joinRows zone1012 (joinRows zone1013 (zone1014)))))))))))

private theorem span1015_1027 : AllRows 1015 1027 :=
  joinRows zone1015 (joinRows zone1016 (joinRows zone1017 (joinRows zone1018 (joinRows zone1019 (joinRows zone1020 (joinRows zone1021 (joinRows zone1022 (joinRows zone1023 (joinRows zone1024 (joinRows zone1025 (zone1026)))))))))))

private theorem span1027_1039 : AllRows 1027 1039 :=
  joinRows zone1027 (joinRows zone1028 (joinRows zone1029 (joinRows zone1030 (joinRows zone1031 (joinRows zone1032 (joinRows zone1033 (joinRows zone1034 (joinRows zone1035 (joinRows zone1036 (joinRows zone1037 (zone1038)))))))))))

private theorem span1039_1051 : AllRows 1039 1051 :=
  joinRows zone1039 (joinRows zone1040 (joinRows zone1041 (joinRows zone1042 (joinRows zone1043 (joinRows zone1044 (joinRows zone1045 (joinRows zone1046 (joinRows zone1047 (joinRows zone1048 (joinRows zone1049 (zone1050)))))))))))

private theorem span1051_1063 : AllRows 1051 1063 :=
  joinRows zone1051 (joinRows zone1052 (joinRows zone1053 (joinRows zone1054 (joinRows zone1055 (joinRows zone1056 (joinRows zone1057 (joinRows zone1058 (joinRows zone1059 (joinRows zone1060 (joinRows zone1061 (zone1062)))))))))))

private theorem span1063_1075 : AllRows 1063 1075 :=
  joinRows zone1063 (joinRows zone1064 (joinRows zone1065 (joinRows zone1066 (joinRows zone1067 (joinRows zone1068 (joinRows zone1069 (joinRows zone1070 (joinRows zone1071 (joinRows zone1072 (joinRows zone1073 (zone1074)))))))))))

private theorem span1075_1087 : AllRows 1075 1087 :=
  joinRows zone1075 (joinRows zone1076 (joinRows zone1077 (joinRows zone1078 (joinRows zone1079 (joinRows zone1080 (joinRows zone1081 (joinRows zone1082 (joinRows zone1083 (joinRows zone1084 (joinRows zone1085 (zone1086)))))))))))

private theorem span1087_1099 : AllRows 1087 1099 :=
  joinRows zone1087 (joinRows zone1088 (joinRows zone1089 (joinRows zone1090 (joinRows zone1091 (joinRows zone1092 (joinRows zone1093 (joinRows zone1094 (joinRows zone1095 (joinRows zone1096 (joinRows zone1097 (zone1098)))))))))))

private theorem span1099_1111 : AllRows 1099 1111 :=
  joinRows zone1099 (joinRows zone1100 (joinRows zone1101 (joinRows zone1102 (joinRows zone1103 (joinRows zone1104 (joinRows zone1105 (joinRows zone1106 (joinRows zone1107 (joinRows zone1108 (joinRows zone1109 (zone1110)))))))))))

private theorem span1111_1123 : AllRows 1111 1123 :=
  joinRows zone1111 (joinRows zone1112 (joinRows zone1113 (joinRows zone1114 (joinRows zone1115 (joinRows zone1116 (joinRows zone1117 (joinRows zone1118 (joinRows zone1119 (joinRows zone1120 (joinRows zone1121 (zone1122)))))))))))

private theorem span1123_1135 : AllRows 1123 1135 :=
  joinRows zone1123 (joinRows zone1124 (joinRows zone1125 (joinRows zone1126 (joinRows zone1127 (joinRows zone1128 (joinRows zone1129 (joinRows zone1130 (joinRows zone1131 (joinRows zone1132 (joinRows zone1133 (zone1134)))))))))))

private theorem span1135_1147 : AllRows 1135 1147 :=
  joinRows zone1135 (joinRows zone1136 (joinRows zone1137 (joinRows zone1138 (joinRows zone1139 (joinRows zone1140 (joinRows zone1141 (joinRows zone1142 (joinRows zone1143 (joinRows zone1144 (joinRows zone1145 (zone1146)))))))))))

private theorem span1147_1159 : AllRows 1147 1159 :=
  joinRows zone1147 (joinRows zone1148 (joinRows zone1149 (joinRows zone1150 (joinRows zone1151 (joinRows zone1152 (joinRows zone1153 (joinRows zone1154 (joinRows zone1155 (joinRows zone1156 (joinRows zone1157 (zone1158)))))))))))

private theorem span1159_1171 : AllRows 1159 1171 :=
  joinRows zone1159 (joinRows zone1160 (joinRows zone1161 (joinRows zone1162 (joinRows zone1163 (joinRows zone1164 (joinRows zone1165 (joinRows zone1166 (joinRows zone1167 (joinRows zone1168 (joinRows zone1169 (zone1170)))))))))))

private theorem span1171_1183 : AllRows 1171 1183 :=
  joinRows zone1171 (joinRows zone1172 (joinRows zone1173 (joinRows zone1174 (joinRows zone1175 (joinRows zone1176 (joinRows zone1177 (joinRows zone1178 (joinRows zone1179 (joinRows zone1180 (joinRows zone1181 (zone1182)))))))))))

private theorem span1183_1195 : AllRows 1183 1195 :=
  joinRows zone1183 (joinRows zone1184 (joinRows zone1185 (joinRows zone1186 (joinRows zone1187 (joinRows zone1188 (joinRows zone1189 (joinRows zone1190 (joinRows zone1191 (joinRows zone1192 (joinRows zone1193 (zone1194)))))))))))

private theorem span1195_1207 : AllRows 1195 1207 :=
  joinRows zone1195 (joinRows zone1196 (joinRows zone1197 (joinRows zone1198 (joinRows zone1199 (joinRows zone1200 (joinRows zone1201 (joinRows zone1202 (joinRows zone1203 (joinRows zone1204 (joinRows zone1205 (zone1206)))))))))))

private theorem span1207_1219 : AllRows 1207 1219 :=
  joinRows zone1207 (joinRows zone1208 (joinRows zone1209 (joinRows zone1210 (joinRows zone1211 (joinRows zone1212 (joinRows zone1213 (joinRows zone1214 (joinRows zone1215 (joinRows zone1216 (joinRows zone1217 (zone1218)))))))))))

private theorem span1219_1231 : AllRows 1219 1231 :=
  joinRows zone1219 (joinRows zone1220 (joinRows zone1221 (joinRows zone1222 (joinRows zone1223 (joinRows zone1224 (joinRows zone1225 (joinRows zone1226 (joinRows zone1227 (joinRows zone1228 (joinRows zone1229 (zone1230)))))))))))

private theorem span1231_1243 : AllRows 1231 1243 :=
  joinRows zone1231 (joinRows zone1232 (joinRows zone1233 (joinRows zone1234 (joinRows zone1235 (joinRows zone1236 (joinRows zone1237 (joinRows zone1238 (joinRows zone1239 (joinRows zone1240 (joinRows zone1241 (zone1242)))))))))))

private theorem span1243_1255 : AllRows 1243 1255 :=
  joinRows zone1243 (joinRows zone1244 (joinRows zone1245 (joinRows zone1246 (joinRows zone1247 (joinRows zone1248 (joinRows zone1249 (joinRows zone1250 (joinRows zone1251 (joinRows zone1252 (joinRows zone1253 (zone1254)))))))))))

private theorem span1255_1264 : AllRows 1255 1264 :=
  joinRows zone1255 (joinRows zone1256 (joinRows zone1257 (joinRows zone1258 (joinRows zone1259 (joinRows zone1260 (joinRows zone1261 (joinRows zone1262 (zone1263))))))))

private theorem span0_747 : AllRows 0 747 :=
  joinRows span0_311 (joinRows span311_403 (joinRows span403_467 (joinRows span467_516 (joinRows span516_556 (joinRows span556_592 (joinRows span592_627 (joinRows span627_651 (joinRows span651_675 (joinRows span675_699 (joinRows span699_723 (span723_747)))))))))))

private theorem span747_907 : AllRows 747 907 :=
  joinRows span747_771 (joinRows span771_787 (joinRows span787_799 (joinRows span799_811 (joinRows span811_823 (joinRows span823_835 (joinRows span835_847 (joinRows span847_859 (joinRows span859_871 (joinRows span871_883 (joinRows span883_895 (span895_907)))))))))))

private theorem span907_1051 : AllRows 907 1051 :=
  joinRows span907_919 (joinRows span919_931 (joinRows span931_943 (joinRows span943_955 (joinRows span955_967 (joinRows span967_979 (joinRows span979_991 (joinRows span991_1003 (joinRows span1003_1015 (joinRows span1015_1027 (joinRows span1027_1039 (span1039_1051)))))))))))

private theorem span1051_1195 : AllRows 1051 1195 :=
  joinRows span1051_1063 (joinRows span1063_1075 (joinRows span1075_1087 (joinRows span1087_1099 (joinRows span1099_1111 (joinRows span1111_1123 (joinRows span1123_1135 (joinRows span1135_1147 (joinRows span1147_1159 (joinRows span1159_1171 (joinRows span1171_1183 (span1183_1195)))))))))))

private theorem span1195_1264 : AllRows 1195 1264 :=
  joinRows span1195_1207 (joinRows span1207_1219 (joinRows span1219_1231 (joinRows span1231_1243 (joinRows span1243_1255 (span1255_1264)))))

private theorem span0_1264 : AllRows 0 1264 :=
  joinRows span0_747 (joinRows span747_907 (joinRows span907_1051 (joinRows span1051_1195 (span1195_1264))))

private theorem allRows : AllRows 0 1264 := span0_1264


private lemma bounded
    : OMA.R_oeis_a350545_R1_H2_R1.H1 := by
  intro n lo hi ne
  obtain ⟨j,hj,hmax,hne,eq⟩ := index_range lo hi ne
  have hp : (2*j+1).Prime := by
    rw [← eq]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  obtain ⟨nw,wp,bw⟩ := witness_spec j hj hmax hne hp
  let S := {k : ℕ | ¬ IsSquare k ∧ period k = Nat.nth Nat.Prime (n-1)}
  have win : witness j ∈ S := ⟨nw,wp.trans eq.symm⟩
  have mem : a n ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨_,win⟩)
  have hmin : a n ≤ witness j := Nat.sInf_le win
  change ¬ IsSquare (a n) ∧ period (a n) = Nat.nth Nat.Prime (n-1) at mem
  have hs : (a n).sqrt < 1264 := Nat.sqrt_lt.mpr (lt_of_le_of_lt hmin bw)
  rintro ⟨d,_,hd,hu,div⟩
  exact (Nat.not_lt_of_ge hmin) (dominates mem.1 (mem.2.trans eq) (by omega)
    hmax hs (allRows _ (Nat.zero_le _) hs) d hd hu div)

end PrimeReturn

theorem OMA.solution : OMA.R_oeis_a350545_R1_H2_R1.H1 :=
  PrimeReturn.bounded
