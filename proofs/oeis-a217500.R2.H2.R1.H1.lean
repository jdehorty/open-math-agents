import OMAReductions.R_oeis_a217500_R2_H2_R1
import Mathlib.Tactic.Eval

/-!
# A217500. The class p = 7 modulo 8, 51 ≤ n ≤ 351.

This adapts @teamwong111's check of the other congruence class
(proofs/oeis-a217500.R2.H1.R1.H1.lean). The sieve, arithmetic and
Fermat certificate method below follow that file. Apache 2.0,
copyright 2026 Guillaume Baud and Left to Solve contributors.

There are eleven surviving exponents. Two have the immediate divisor
2p+1, so we can omit this exception from the hypotheses. Eight more
divisors are from GIMPS (https://www.mersenne.org/M followed by p).
Each is checked here. Only p = 164663 needs a long return calculation.
If 2^p−1 were prime then Fermat gives 3^(2^p) = 9 in the residue ring.
The successive endpoints below are only candidate numerals. The kernel
checks every block and rejects the proposed return.
-/

namespace Seven
open OMA.S_oeis_a217500

def witness (p : ℕ) : ℕ :=
  if p % 5 = 0 then 5 else
  if p % 7 = 0 then 7 else
  if p % 11 = 0 then 11 else
  if p % 13 = 0 then 13 else
  if p % 19 = 0 then 19 else
  if p % 29 = 0 then 29 else
  if p % 31 = 0 then 31 else
  if p % 37 = 0 then 37 else
  if p % 43 = 0 then 43 else
  if p % 67 = 0 then 67 else
  if p % 101 = 0 then 101 else
  if p % 109 = 0 then 109 else
  if p % 113 = 0 then 113 else
  if p % 149 = 0 then 149 else
  if p % 163 = 0 then 163 else
  if p % 457 = 0 then 457 else
  1

def Candidate (p : ℕ) : Prop :=
  p = 21191 ∨
  p = 42863 ∨
  p = 45863 ∨
  p = 47711 ∨
  p = 50231 ∨
  p = 100151 ∨
  p = 147863 ∨
  p = 164663 ∨
  p = 179951 ∨
  p = 204791 ∨
  p = 259271

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma candidates : ∀ n : Fin 352, 51 ≤ n.val → f n.val % 8 = 7 →
    f n.val % 3 = 2 →
    (1 < witness (f n.val) ∧ witness (f n.val) < f n.val ∧ witness (f n.val) ∣ f n.val) ∨
    Candidate (f n.val) := by
  unfold Candidate
  decide +kernel

lemma fermat (p : ℕ) (hp : (2^p - 1).Prime) : 3^(2^p) ≡ 9 [MOD 2^p-1] := by
  have : Fact (2^p - 1).Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
  have he : 2^p = (2^p - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  conv_lhs => arg 2; rw [he]
  rw [pow_succ, ZMod.pow_card]
  norm_num

-- Split a square at bit p, using 2^p = 1 modulo M.
def sqr (p m x : ℕ) : ℕ :=
  let y := Nat.mul x x
  Nat.mod (Nat.add (Nat.shiftRight y p) (Nat.land y m)) m

lemma sqr_spec (p x : ℕ) : sqr p (2^p-1) x ≡ x^2 [MOD 2^p-1] := by
  change (((x*x) >>> p) + ((x*x) &&& (2^p-1))) % (2^p-1) ≡ x^2 [MOD 2^p-1]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pow_two]
  exact (Nat.mod_modEq _ _).trans (modEq_mersenne p (x*x)).symm

def block (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => block p m k (sqr p m x)

def Good (p i x : ℕ) : Prop := x ≡ 3^(2^i) [MOD 2^p-1]

lemma start (p : ℕ) : Good p 0 3 := by simp [Good, Nat.ModEq]

lemma advance {p i x y : ℕ} (k : ℕ) (h : Good p i x)
    (e : block p (2^p-1) k x = y) : Good p (i+k) y := by
  subst y
  induction k generalizing i x with
  | zero => exact h
  | succ k ih =>
    rw [block, show i + (k+1) = (i+1) + k by omega]
    apply ih
    unfold Good at *
    rw [pow_succ, pow_mul]
    exact (sqr_spec p x).trans (h.pow 2)

lemma finish {p x : ℕ} (h : Good p p x) (hn : ¬ x ≡ 9 [MOD 2^p-1]) :
    ¬ (2^p-1).Prime := by
  intro hp
  exact hn (Nat.ModEq.trans h (fermat p hp))


lemma factor {p q : ℕ} (h1 : 1 < q) (h2 : q < 2^p-1) (hd : q ∣ 2^p-1) :
    ¬ (2^p-1).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

lemma c21191 : ¬ (2^21191-1).Prime :=
  factor (q := 69698886401016673) (by decide) (by decide +kernel) (by decide +kernel)

lemma c42863 : ¬ (2^42863-1).Prime :=
  factor (q := 136168748699340335053836017) (by decide) (by decide +kernel) (by decide +kernel)

lemma c45863 : ¬ (2^45863-1).Prime :=
  factor (q := 180516769) (by decide) (by decide +kernel) (by decide +kernel)

lemma c47711 : ¬ (2^47711-1).Prime :=
  factor (q := 1782811765223023) (by decide) (by decide +kernel) (by decide +kernel)

lemma c50231 : ¬ (2^50231-1).Prime :=
  factor (q := 51863478285650401) (by decide) (by decide +kernel) (by decide +kernel)

lemma c100151 : ¬ (2^100151-1).Prime :=
  factor (q := 108340018599164916450386070380385479) (by decide) (by decide +kernel) (by decide +kernel)

lemma c147863 : ¬ (2^147863-1).Prime :=
  factor (q := 295727) (by decide) (by decide +kernel) (by decide +kernel)

lemma c179951 : ¬ (2^179951-1).Prime :=
  factor (q := 22590223644617) (by decide) (by decide +kernel) (by decide +kernel)

lemma c204791 : ¬ (2^204791-1).Prime :=
  factor (q := 16383281) (by decide) (by decide +kernel) (by decide +kernel)

lemma c259271 : ¬ (2^259271-1).Prime :=
  factor (q := 518543) (by decide) (by decide +kernel) (by decide +kernel)

def r1750 : ℕ := eval% block 164663 (2^164663-1) 1750 3
set_option maxHeartbeats 1000000 in
lemma h1750 : Good 164663 1750 r1750 :=
  advance 1750 (start 164663) (by decide +kernel)

def r3500 : ℕ := eval% block 164663 (2^164663-1) 1750 r1750
set_option maxHeartbeats 1000000 in
lemma h3500 : Good 164663 3500 r3500 :=
  advance 1750 h1750 (by decide +kernel)

def r5250 : ℕ := eval% block 164663 (2^164663-1) 1750 r3500
set_option maxHeartbeats 1000000 in
lemma h5250 : Good 164663 5250 r5250 :=
  advance 1750 h3500 (by decide +kernel)

def r7000 : ℕ := eval% block 164663 (2^164663-1) 1750 r5250
set_option maxHeartbeats 1000000 in
lemma h7000 : Good 164663 7000 r7000 :=
  advance 1750 h5250 (by decide +kernel)

def r8750 : ℕ := eval% block 164663 (2^164663-1) 1750 r7000
set_option maxHeartbeats 1000000 in
lemma h8750 : Good 164663 8750 r8750 :=
  advance 1750 h7000 (by decide +kernel)

def r10500 : ℕ := eval% block 164663 (2^164663-1) 1750 r8750
set_option maxHeartbeats 1000000 in
lemma h10500 : Good 164663 10500 r10500 :=
  advance 1750 h8750 (by decide +kernel)

def r12250 : ℕ := eval% block 164663 (2^164663-1) 1750 r10500
set_option maxHeartbeats 1000000 in
lemma h12250 : Good 164663 12250 r12250 :=
  advance 1750 h10500 (by decide +kernel)

def r14000 : ℕ := eval% block 164663 (2^164663-1) 1750 r12250
set_option maxHeartbeats 1000000 in
lemma h14000 : Good 164663 14000 r14000 :=
  advance 1750 h12250 (by decide +kernel)

def r15750 : ℕ := eval% block 164663 (2^164663-1) 1750 r14000
set_option maxHeartbeats 1000000 in
lemma h15750 : Good 164663 15750 r15750 :=
  advance 1750 h14000 (by decide +kernel)

def r17500 : ℕ := eval% block 164663 (2^164663-1) 1750 r15750
set_option maxHeartbeats 1000000 in
lemma h17500 : Good 164663 17500 r17500 :=
  advance 1750 h15750 (by decide +kernel)

def r19250 : ℕ := eval% block 164663 (2^164663-1) 1750 r17500
set_option maxHeartbeats 1000000 in
lemma h19250 : Good 164663 19250 r19250 :=
  advance 1750 h17500 (by decide +kernel)

def r21000 : ℕ := eval% block 164663 (2^164663-1) 1750 r19250
set_option maxHeartbeats 1000000 in
lemma h21000 : Good 164663 21000 r21000 :=
  advance 1750 h19250 (by decide +kernel)

def r22750 : ℕ := eval% block 164663 (2^164663-1) 1750 r21000
set_option maxHeartbeats 1000000 in
lemma h22750 : Good 164663 22750 r22750 :=
  advance 1750 h21000 (by decide +kernel)

def r24500 : ℕ := eval% block 164663 (2^164663-1) 1750 r22750
set_option maxHeartbeats 1000000 in
lemma h24500 : Good 164663 24500 r24500 :=
  advance 1750 h22750 (by decide +kernel)

def r26250 : ℕ := eval% block 164663 (2^164663-1) 1750 r24500
set_option maxHeartbeats 1000000 in
lemma h26250 : Good 164663 26250 r26250 :=
  advance 1750 h24500 (by decide +kernel)

def r28000 : ℕ := eval% block 164663 (2^164663-1) 1750 r26250
set_option maxHeartbeats 1000000 in
lemma h28000 : Good 164663 28000 r28000 :=
  advance 1750 h26250 (by decide +kernel)

def r29750 : ℕ := eval% block 164663 (2^164663-1) 1750 r28000
set_option maxHeartbeats 1000000 in
lemma h29750 : Good 164663 29750 r29750 :=
  advance 1750 h28000 (by decide +kernel)

def r31500 : ℕ := eval% block 164663 (2^164663-1) 1750 r29750
set_option maxHeartbeats 1000000 in
lemma h31500 : Good 164663 31500 r31500 :=
  advance 1750 h29750 (by decide +kernel)

def r33250 : ℕ := eval% block 164663 (2^164663-1) 1750 r31500
set_option maxHeartbeats 1000000 in
lemma h33250 : Good 164663 33250 r33250 :=
  advance 1750 h31500 (by decide +kernel)

def r35000 : ℕ := eval% block 164663 (2^164663-1) 1750 r33250
set_option maxHeartbeats 1000000 in
lemma h35000 : Good 164663 35000 r35000 :=
  advance 1750 h33250 (by decide +kernel)

def r36750 : ℕ := eval% block 164663 (2^164663-1) 1750 r35000
set_option maxHeartbeats 1000000 in
lemma h36750 : Good 164663 36750 r36750 :=
  advance 1750 h35000 (by decide +kernel)

def r38500 : ℕ := eval% block 164663 (2^164663-1) 1750 r36750
set_option maxHeartbeats 1000000 in
lemma h38500 : Good 164663 38500 r38500 :=
  advance 1750 h36750 (by decide +kernel)

def r40250 : ℕ := eval% block 164663 (2^164663-1) 1750 r38500
set_option maxHeartbeats 1000000 in
lemma h40250 : Good 164663 40250 r40250 :=
  advance 1750 h38500 (by decide +kernel)

def r42000 : ℕ := eval% block 164663 (2^164663-1) 1750 r40250
set_option maxHeartbeats 1000000 in
lemma h42000 : Good 164663 42000 r42000 :=
  advance 1750 h40250 (by decide +kernel)

def r43750 : ℕ := eval% block 164663 (2^164663-1) 1750 r42000
set_option maxHeartbeats 1000000 in
lemma h43750 : Good 164663 43750 r43750 :=
  advance 1750 h42000 (by decide +kernel)

def r45500 : ℕ := eval% block 164663 (2^164663-1) 1750 r43750
set_option maxHeartbeats 1000000 in
lemma h45500 : Good 164663 45500 r45500 :=
  advance 1750 h43750 (by decide +kernel)

def r47250 : ℕ := eval% block 164663 (2^164663-1) 1750 r45500
set_option maxHeartbeats 1000000 in
lemma h47250 : Good 164663 47250 r47250 :=
  advance 1750 h45500 (by decide +kernel)

def r49000 : ℕ := eval% block 164663 (2^164663-1) 1750 r47250
set_option maxHeartbeats 1000000 in
lemma h49000 : Good 164663 49000 r49000 :=
  advance 1750 h47250 (by decide +kernel)

def r50750 : ℕ := eval% block 164663 (2^164663-1) 1750 r49000
set_option maxHeartbeats 1000000 in
lemma h50750 : Good 164663 50750 r50750 :=
  advance 1750 h49000 (by decide +kernel)

def r52500 : ℕ := eval% block 164663 (2^164663-1) 1750 r50750
set_option maxHeartbeats 1000000 in
lemma h52500 : Good 164663 52500 r52500 :=
  advance 1750 h50750 (by decide +kernel)

def r54250 : ℕ := eval% block 164663 (2^164663-1) 1750 r52500
set_option maxHeartbeats 1000000 in
lemma h54250 : Good 164663 54250 r54250 :=
  advance 1750 h52500 (by decide +kernel)

def r56000 : ℕ := eval% block 164663 (2^164663-1) 1750 r54250
set_option maxHeartbeats 1000000 in
lemma h56000 : Good 164663 56000 r56000 :=
  advance 1750 h54250 (by decide +kernel)

def r57750 : ℕ := eval% block 164663 (2^164663-1) 1750 r56000
set_option maxHeartbeats 1000000 in
lemma h57750 : Good 164663 57750 r57750 :=
  advance 1750 h56000 (by decide +kernel)

def r59500 : ℕ := eval% block 164663 (2^164663-1) 1750 r57750
set_option maxHeartbeats 1000000 in
lemma h59500 : Good 164663 59500 r59500 :=
  advance 1750 h57750 (by decide +kernel)

def r61250 : ℕ := eval% block 164663 (2^164663-1) 1750 r59500
set_option maxHeartbeats 1000000 in
lemma h61250 : Good 164663 61250 r61250 :=
  advance 1750 h59500 (by decide +kernel)

def r63000 : ℕ := eval% block 164663 (2^164663-1) 1750 r61250
set_option maxHeartbeats 1000000 in
lemma h63000 : Good 164663 63000 r63000 :=
  advance 1750 h61250 (by decide +kernel)

def r64750 : ℕ := eval% block 164663 (2^164663-1) 1750 r63000
set_option maxHeartbeats 1000000 in
lemma h64750 : Good 164663 64750 r64750 :=
  advance 1750 h63000 (by decide +kernel)

def r66500 : ℕ := eval% block 164663 (2^164663-1) 1750 r64750
set_option maxHeartbeats 1000000 in
lemma h66500 : Good 164663 66500 r66500 :=
  advance 1750 h64750 (by decide +kernel)

def r68250 : ℕ := eval% block 164663 (2^164663-1) 1750 r66500
set_option maxHeartbeats 1000000 in
lemma h68250 : Good 164663 68250 r68250 :=
  advance 1750 h66500 (by decide +kernel)

def r70000 : ℕ := eval% block 164663 (2^164663-1) 1750 r68250
set_option maxHeartbeats 1000000 in
lemma h70000 : Good 164663 70000 r70000 :=
  advance 1750 h68250 (by decide +kernel)

def r71750 : ℕ := eval% block 164663 (2^164663-1) 1750 r70000
set_option maxHeartbeats 1000000 in
lemma h71750 : Good 164663 71750 r71750 :=
  advance 1750 h70000 (by decide +kernel)

def r73500 : ℕ := eval% block 164663 (2^164663-1) 1750 r71750
set_option maxHeartbeats 1000000 in
lemma h73500 : Good 164663 73500 r73500 :=
  advance 1750 h71750 (by decide +kernel)

def r75250 : ℕ := eval% block 164663 (2^164663-1) 1750 r73500
set_option maxHeartbeats 1000000 in
lemma h75250 : Good 164663 75250 r75250 :=
  advance 1750 h73500 (by decide +kernel)

def r77000 : ℕ := eval% block 164663 (2^164663-1) 1750 r75250
set_option maxHeartbeats 1000000 in
lemma h77000 : Good 164663 77000 r77000 :=
  advance 1750 h75250 (by decide +kernel)

def r78750 : ℕ := eval% block 164663 (2^164663-1) 1750 r77000
set_option maxHeartbeats 1000000 in
lemma h78750 : Good 164663 78750 r78750 :=
  advance 1750 h77000 (by decide +kernel)

def r80500 : ℕ := eval% block 164663 (2^164663-1) 1750 r78750
set_option maxHeartbeats 1000000 in
lemma h80500 : Good 164663 80500 r80500 :=
  advance 1750 h78750 (by decide +kernel)

def r82250 : ℕ := eval% block 164663 (2^164663-1) 1750 r80500
set_option maxHeartbeats 1000000 in
lemma h82250 : Good 164663 82250 r82250 :=
  advance 1750 h80500 (by decide +kernel)

def r84000 : ℕ := eval% block 164663 (2^164663-1) 1750 r82250
set_option maxHeartbeats 1000000 in
lemma h84000 : Good 164663 84000 r84000 :=
  advance 1750 h82250 (by decide +kernel)

def r85750 : ℕ := eval% block 164663 (2^164663-1) 1750 r84000
set_option maxHeartbeats 1000000 in
lemma h85750 : Good 164663 85750 r85750 :=
  advance 1750 h84000 (by decide +kernel)

def r87500 : ℕ := eval% block 164663 (2^164663-1) 1750 r85750
set_option maxHeartbeats 1000000 in
lemma h87500 : Good 164663 87500 r87500 :=
  advance 1750 h85750 (by decide +kernel)

def r89250 : ℕ := eval% block 164663 (2^164663-1) 1750 r87500
set_option maxHeartbeats 1000000 in
lemma h89250 : Good 164663 89250 r89250 :=
  advance 1750 h87500 (by decide +kernel)

def r91000 : ℕ := eval% block 164663 (2^164663-1) 1750 r89250
set_option maxHeartbeats 1000000 in
lemma h91000 : Good 164663 91000 r91000 :=
  advance 1750 h89250 (by decide +kernel)

def r92750 : ℕ := eval% block 164663 (2^164663-1) 1750 r91000
set_option maxHeartbeats 1000000 in
lemma h92750 : Good 164663 92750 r92750 :=
  advance 1750 h91000 (by decide +kernel)

def r94500 : ℕ := eval% block 164663 (2^164663-1) 1750 r92750
set_option maxHeartbeats 1000000 in
lemma h94500 : Good 164663 94500 r94500 :=
  advance 1750 h92750 (by decide +kernel)

def r96250 : ℕ := eval% block 164663 (2^164663-1) 1750 r94500
set_option maxHeartbeats 1000000 in
lemma h96250 : Good 164663 96250 r96250 :=
  advance 1750 h94500 (by decide +kernel)

def r98000 : ℕ := eval% block 164663 (2^164663-1) 1750 r96250
set_option maxHeartbeats 1000000 in
lemma h98000 : Good 164663 98000 r98000 :=
  advance 1750 h96250 (by decide +kernel)

def r99750 : ℕ := eval% block 164663 (2^164663-1) 1750 r98000
set_option maxHeartbeats 1000000 in
lemma h99750 : Good 164663 99750 r99750 :=
  advance 1750 h98000 (by decide +kernel)

def r101500 : ℕ := eval% block 164663 (2^164663-1) 1750 r99750
set_option maxHeartbeats 1000000 in
lemma h101500 : Good 164663 101500 r101500 :=
  advance 1750 h99750 (by decide +kernel)

def r103250 : ℕ := eval% block 164663 (2^164663-1) 1750 r101500
set_option maxHeartbeats 1000000 in
lemma h103250 : Good 164663 103250 r103250 :=
  advance 1750 h101500 (by decide +kernel)

def r105000 : ℕ := eval% block 164663 (2^164663-1) 1750 r103250
set_option maxHeartbeats 1000000 in
lemma h105000 : Good 164663 105000 r105000 :=
  advance 1750 h103250 (by decide +kernel)

def r106750 : ℕ := eval% block 164663 (2^164663-1) 1750 r105000
set_option maxHeartbeats 1000000 in
lemma h106750 : Good 164663 106750 r106750 :=
  advance 1750 h105000 (by decide +kernel)

def r108500 : ℕ := eval% block 164663 (2^164663-1) 1750 r106750
set_option maxHeartbeats 1000000 in
lemma h108500 : Good 164663 108500 r108500 :=
  advance 1750 h106750 (by decide +kernel)

def r110250 : ℕ := eval% block 164663 (2^164663-1) 1750 r108500
set_option maxHeartbeats 1000000 in
lemma h110250 : Good 164663 110250 r110250 :=
  advance 1750 h108500 (by decide +kernel)

def r112000 : ℕ := eval% block 164663 (2^164663-1) 1750 r110250
set_option maxHeartbeats 1000000 in
lemma h112000 : Good 164663 112000 r112000 :=
  advance 1750 h110250 (by decide +kernel)

def r113750 : ℕ := eval% block 164663 (2^164663-1) 1750 r112000
set_option maxHeartbeats 1000000 in
lemma h113750 : Good 164663 113750 r113750 :=
  advance 1750 h112000 (by decide +kernel)

def r115500 : ℕ := eval% block 164663 (2^164663-1) 1750 r113750
set_option maxHeartbeats 1000000 in
lemma h115500 : Good 164663 115500 r115500 :=
  advance 1750 h113750 (by decide +kernel)

def r117250 : ℕ := eval% block 164663 (2^164663-1) 1750 r115500
set_option maxHeartbeats 1000000 in
lemma h117250 : Good 164663 117250 r117250 :=
  advance 1750 h115500 (by decide +kernel)

def r119000 : ℕ := eval% block 164663 (2^164663-1) 1750 r117250
set_option maxHeartbeats 1000000 in
lemma h119000 : Good 164663 119000 r119000 :=
  advance 1750 h117250 (by decide +kernel)

def r120750 : ℕ := eval% block 164663 (2^164663-1) 1750 r119000
set_option maxHeartbeats 1000000 in
lemma h120750 : Good 164663 120750 r120750 :=
  advance 1750 h119000 (by decide +kernel)

def r122500 : ℕ := eval% block 164663 (2^164663-1) 1750 r120750
set_option maxHeartbeats 1000000 in
lemma h122500 : Good 164663 122500 r122500 :=
  advance 1750 h120750 (by decide +kernel)

def r124250 : ℕ := eval% block 164663 (2^164663-1) 1750 r122500
set_option maxHeartbeats 1000000 in
lemma h124250 : Good 164663 124250 r124250 :=
  advance 1750 h122500 (by decide +kernel)

def r126000 : ℕ := eval% block 164663 (2^164663-1) 1750 r124250
set_option maxHeartbeats 1000000 in
lemma h126000 : Good 164663 126000 r126000 :=
  advance 1750 h124250 (by decide +kernel)

def r127750 : ℕ := eval% block 164663 (2^164663-1) 1750 r126000
set_option maxHeartbeats 1000000 in
lemma h127750 : Good 164663 127750 r127750 :=
  advance 1750 h126000 (by decide +kernel)

def r129500 : ℕ := eval% block 164663 (2^164663-1) 1750 r127750
set_option maxHeartbeats 1000000 in
lemma h129500 : Good 164663 129500 r129500 :=
  advance 1750 h127750 (by decide +kernel)

def r131250 : ℕ := eval% block 164663 (2^164663-1) 1750 r129500
set_option maxHeartbeats 1000000 in
lemma h131250 : Good 164663 131250 r131250 :=
  advance 1750 h129500 (by decide +kernel)

def r133000 : ℕ := eval% block 164663 (2^164663-1) 1750 r131250
set_option maxHeartbeats 1000000 in
lemma h133000 : Good 164663 133000 r133000 :=
  advance 1750 h131250 (by decide +kernel)

def r134750 : ℕ := eval% block 164663 (2^164663-1) 1750 r133000
set_option maxHeartbeats 1000000 in
lemma h134750 : Good 164663 134750 r134750 :=
  advance 1750 h133000 (by decide +kernel)

def r136500 : ℕ := eval% block 164663 (2^164663-1) 1750 r134750
set_option maxHeartbeats 1000000 in
lemma h136500 : Good 164663 136500 r136500 :=
  advance 1750 h134750 (by decide +kernel)

def r138250 : ℕ := eval% block 164663 (2^164663-1) 1750 r136500
set_option maxHeartbeats 1000000 in
lemma h138250 : Good 164663 138250 r138250 :=
  advance 1750 h136500 (by decide +kernel)

def r140000 : ℕ := eval% block 164663 (2^164663-1) 1750 r138250
set_option maxHeartbeats 1000000 in
lemma h140000 : Good 164663 140000 r140000 :=
  advance 1750 h138250 (by decide +kernel)

def r141750 : ℕ := eval% block 164663 (2^164663-1) 1750 r140000
set_option maxHeartbeats 1000000 in
lemma h141750 : Good 164663 141750 r141750 :=
  advance 1750 h140000 (by decide +kernel)

def r143500 : ℕ := eval% block 164663 (2^164663-1) 1750 r141750
set_option maxHeartbeats 1000000 in
lemma h143500 : Good 164663 143500 r143500 :=
  advance 1750 h141750 (by decide +kernel)

def r145250 : ℕ := eval% block 164663 (2^164663-1) 1750 r143500
set_option maxHeartbeats 1000000 in
lemma h145250 : Good 164663 145250 r145250 :=
  advance 1750 h143500 (by decide +kernel)

def r147000 : ℕ := eval% block 164663 (2^164663-1) 1750 r145250
set_option maxHeartbeats 1000000 in
lemma h147000 : Good 164663 147000 r147000 :=
  advance 1750 h145250 (by decide +kernel)

def r148750 : ℕ := eval% block 164663 (2^164663-1) 1750 r147000
set_option maxHeartbeats 1000000 in
lemma h148750 : Good 164663 148750 r148750 :=
  advance 1750 h147000 (by decide +kernel)

def r150500 : ℕ := eval% block 164663 (2^164663-1) 1750 r148750
set_option maxHeartbeats 1000000 in
lemma h150500 : Good 164663 150500 r150500 :=
  advance 1750 h148750 (by decide +kernel)

def r152250 : ℕ := eval% block 164663 (2^164663-1) 1750 r150500
set_option maxHeartbeats 1000000 in
lemma h152250 : Good 164663 152250 r152250 :=
  advance 1750 h150500 (by decide +kernel)

def r154000 : ℕ := eval% block 164663 (2^164663-1) 1750 r152250
set_option maxHeartbeats 1000000 in
lemma h154000 : Good 164663 154000 r154000 :=
  advance 1750 h152250 (by decide +kernel)

def r155750 : ℕ := eval% block 164663 (2^164663-1) 1750 r154000
set_option maxHeartbeats 1000000 in
lemma h155750 : Good 164663 155750 r155750 :=
  advance 1750 h154000 (by decide +kernel)

def r157500 : ℕ := eval% block 164663 (2^164663-1) 1750 r155750
set_option maxHeartbeats 1000000 in
lemma h157500 : Good 164663 157500 r157500 :=
  advance 1750 h155750 (by decide +kernel)

def r159250 : ℕ := eval% block 164663 (2^164663-1) 1750 r157500
set_option maxHeartbeats 1000000 in
lemma h159250 : Good 164663 159250 r159250 :=
  advance 1750 h157500 (by decide +kernel)

def r161000 : ℕ := eval% block 164663 (2^164663-1) 1750 r159250
set_option maxHeartbeats 1000000 in
lemma h161000 : Good 164663 161000 r161000 :=
  advance 1750 h159250 (by decide +kernel)

def r162750 : ℕ := eval% block 164663 (2^164663-1) 1750 r161000
set_option maxHeartbeats 1000000 in
lemma h162750 : Good 164663 162750 r162750 :=
  advance 1750 h161000 (by decide +kernel)

def r164500 : ℕ := eval% block 164663 (2^164663-1) 1750 r162750
set_option maxHeartbeats 1000000 in
lemma h164500 : Good 164663 164500 r164500 :=
  advance 1750 h162750 (by decide +kernel)

def r164663 : ℕ := eval% block 164663 (2^164663-1) 163 r164500
set_option maxHeartbeats 1000000 in
lemma h164663 : Good 164663 164663 r164663 :=
  advance 163 h164500 (by decide +kernel)

lemma c164663 : ¬ (2^164663-1).Prime := finish h164663 (by decide +kernel)

end Seven

open Seven

theorem OMA.solution : OMA.R_oeis_a217500_R2_H2_R1.H1 := by
  intro n hlo hhi hp h3 _hq h8
  have hc := candidates ⟨n, by omega⟩ hlo h8 h3
  change _ ∨ Candidate (OMA.S_oeis_a217500.f n) at hc
  rcases hc with ⟨h1, h2, hd⟩ | hc
  · rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact (ne_of_gt h1 h).elim
    · exact (ne_of_lt h2 h).elim
  unfold Candidate at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact c21191
  · exact c42863
  · exact c45863
  · exact c47711
  · exact c50231
  · exact c100151
  · exact c147863
  · exact c164663
  · exact c179951
  · exact c204791
  · exact c259271
