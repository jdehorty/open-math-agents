import OMAReductions.R_oeis_a213653_R1_H1_R1_H2_R1
-- Credit: @jdehorty
-- Credit: @ddanila, @survexman, @Pampasgras, @Alienchisel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93b4c3a1ebb8c52ec9f7a8b918868eef3ce3b386/proofs/oeis-a213653.R1.H1.R1.H1.lean
-- Source: https://github.com/ddanila/lefttosolve/blob/0d972d4b2a526e049c7d499b66571f38fb73f92d/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @William7743 for the ThreeCheck verification lemmas
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9289d5f5d5ea1fec90605f4218844031f6394ea/proofs/oeis-a247342.R1.H1.lean
-- Source: https://oeis.org/A213653

/-!
# Move one unit along the decimal powers

The Number Rosette calculation reads the possible changes as the orbit
10, 100, ..., 10^k. A position j is useful when subtracting that power
from the block c*10^k-1 leaves exactly two prime factors, with multiplicity.
The interval 301 through 600 has 1800 positions (k,c) to check. Of these,
1488 have a proper divisor of the antecedent and 302 fail the base-two
Fermat test. Each of the remaining ten has an explicit digit change.
The antecedent need not be certified prime in those ten cases.

The classification and terminal tests adapt @ddanila's previous interval.
The long certificates were generated with PARI/GP. They use @William7743's
integer-coordinate checker, with the same value in the two input coordinates.
No computation outside Lean is trusted.
-/

namespace SemiprimeCert

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := prodF fs
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

/-- Entries checked in order; every factor is a small prime or an earlier entry (`acc`). -/
def seqOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => pockOK x.1 x.2.1 x.2.2 && x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK r (x.1 :: acc)

theorem seq_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := pock_sound _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

end SemiprimeCert

/-!
# A size bound for a point of prime order from its first coordinate
-/

namespace ThreeCheck
open WeierstrassCurve Affine


theorem point_bound {p q : ℕ} [Fact p.Prime] (qr : q.Prime)
    {W : Affine (ZMod p)} (P : W.Point) (pn : P≠0) (zero : q • P=0) :
    q ≤ 2*p+2 := by
  by_contra! large
  let _ : Fact q.Prime := ⟨qr⟩
  have order : addOrderOf P=q := addOrderOf_eq_prime zero pn
  have away (n : ℕ) (lo : 0 < n) (hi : n < q) : n • P ≠ 0 := by
    intro bad
    have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr bad
    rw [order] at div
    exact hi.not_ge (Nat.le_of_dvd lo div)
  have pick (i : Fin (p+1)) : ∃ x : ZMod p, ((i.val+1) • P).xRep = ![x,1] := by
    have ne := away (i.val+1) (by omega) (by omega)
    generalize he : (i.val+1) • P = T at ne ⊢
    cases T with
    | zero => exact (ne rfl).elim
    | some x y h => exact ⟨x,Point.xRep_some h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j e
    have eq := hf i
    rw [e,← hf j] at eq
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep eq with he|he
    · have r := nsmul_eq_nsmul_iff_modEq.mp he
      rw [order,Nat.ModEq,Nat.mod_eq_of_lt (by omega : i.val+1 < q),
        Nat.mod_eq_of_lt (by omega : j.val+1 < q)] at r
      exact Fin.ext (by omega)
    have z := away (i.val+1+(j.val+1)) (by omega) (by omega)
    exact (z (by rw [add_smul,he,neg_add_cancel])).elim
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,ZMod.card] at bound
  omega

end ThreeCheck

/-!
# Coordinate identities for checking affine addition in a prime field
-/

namespace ThreeCheck
open WeierstrassCurve Affine


variable {F : Type} [Field F] {a b : F}

def cubic (a b : F) : Affine F := ⟨0,0,0,a,b⟩

def Represents {W : Affine F} (P : W.Point) (X Y Z : F) : Prop :=
  ∃ x y : F, ∃ h : W.Nonsingular x y, X=x*Z ∧ Y=y*Z ∧ P=Point.some x y h

lemma neg_formula (x y : F) : (cubic a b).negY x y = -y := by
  simp [cubic,negY]

lemma start_point (x y : F) (regular : 2*y ≠ 0) :
    (cubic a (y^2-x^3-a*x)).Nonsingular x y := by
  rw [nonsingular_iff]
  refine ⟨?_,.inr ?_⟩
  · rw [equation_iff]
    simp only [cubic]
    ring
  simp only [cubic]
  intro eq
  apply regular
  linear_combination eq

variable [DecidableEq F]

lemma affine_step {u v x y : F} (h₁ : (cubic a b).Nonsingular u v)
    (h₂ : (cubic a b).Nonsingular x y)
    (good : ¬(u=x ∧ v=(cubic a b).negY x y))
    (Z H L : F) (line : (cubic a b).slope u x v y * H=L) :
    let T := L*L*Z-H*H*(u*Z+x*Z)
    Represents (Point.some u v h₁+Point.some x y h₂)
      (T*H) (L*(u*Z)*H*H - (L*T+v*Z*H*H*H)) (Z*H*H*H) := by
  intro T
  rw [Point.add_some good]
  refine ⟨_,_,nonsingular_add h₁ h₂ good,?_,?_,rfl⟩
  · unfold T
    rw [← line]
    simp only [addX,cubic]
    ring
  unfold T
  rw [← line]
  simp only [addY,negAddY,negY,addX,cubic]
  ring

lemma doubling {P : (cubic a b).Point} {X Y Z H L : F}
    (h : Represents P X Y Z) (den : H=2*Y*Z)
    (num : L=3*X*X+a*Z*Z) (hn : H≠0) :
    let T := L*L*Z-H*H*(X+X)
    Represents (P+P) (T*H) (L*X*H*H - (L*T+Y*H*H*H)) (Z*H*H*H) := by
  obtain ⟨u,v,hu,rfl,rfl,rfl⟩ := h
  have ne : v ≠ (cubic a b).negY u v := by
    rw [neg_formula]
    intro bad
    apply hn
    rw [den]
    linear_combination Z^2*bad
  have e : (cubic a b).slope u u v v * H=L := by
    have nz : v- -v ≠ 0 := sub_ne_zero.mpr (by rwa [neg_formula] at ne)
    have eH : H=(v- -v)*Z^2 := by rw [den];ring
    rw [slope_of_Y_ne rfl ne,neg_formula,eH,← mul_assoc,div_mul_cancel₀ _ nz,num]
    simp only [cubic]
    ring
  exact affine_step hu hu (fun bad => ne bad.2) Z H L e

lemma mixed_add {P : (cubic a b).Point} {X Y Z H L x y : F}
    (h : Represents P X Y Z) (base : (cubic a b).Nonsingular x y)
    (den : H=X-x*Z) (num : L=Y-y*Z) (hn : H≠0) :
    let T := L*L*Z-H*H*(X+x*Z)
    Represents (P+Point.some x y base) (T*H) (L*X*H*H-(L*T+Y*H*H*H)) (Z*H*H*H) := by
  obtain ⟨u,v,hu,rfl,rfl,rfl⟩ := h
  have ne : u ≠ x := by
    intro bad
    apply hn
    rw [den,bad,sub_self]
  have line : (cubic a b).slope u x v y * H=L := by
    rw [slope_of_X_ne ne,den,num]
    have nz := sub_ne_zero.mpr ne
    field_simp
  exact affine_step hu base (fun bad => ne bad.1) Z H L line

end ThreeCheck

/-!
# Integer coordinates for a finite primality certificate
-/

namespace ThreeCheck
open WeierstrassCurve Affine


abbrev Triple := ℕ × ℕ × ℕ

def minusMod (n u v : ℕ) := (u%n+n-v%n)%n

def advance (n : ℕ) (R : Triple) (w h l : ℕ) : Triple :=
  let X := R.1
  let Y := R.2.1
  let Z := R.2.2
  let T := minusMod n (l*l*Z) (h*h*(X+w))
  ((T*h)%n,minusMod n (l*X*h*h) (l*T+Y*h*h*h),(Z*h*h*h)%n)

def twice (n a : ℕ) (R : Triple) : Triple :=
  advance n R R.1 ((2*R.2.1*R.2.2)%n) ((3*R.1*R.1+a*R.2.2*R.2.2)%n)

def plusBase (n x y : ℕ) (R : Triple) : Triple :=
  advance n R ((x*R.2.2)%n) (minusMod n R.1 (x*R.2.2)) (minusMod n R.2.1 (y*R.2.2))

def multiple (n a x y k : ℕ) : Triple :=
  Nat.binaryRec (motive:=fun _ => Triple) (x,y,1)
    (fun b t R => if t=0 then (x,y,1) else
      let D := twice n a R
      if b then plusBase n x y D else D) k

variable {n p : ℕ} [Fact p.Prime]

lemma red (dvd : p ∣ n) (u : ℕ) :
    ((u%n:ℕ):ZMod p)=(u:ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq u n).of_dvd dvd)

lemma red_sub (dvd : p ∣ n) (np : 0 < n) (u v : ℕ) :
    (minusMod n u v:ZMod p)=(u:ZMod p)-v := by
  have le : v%n ≤ u%n+n := (Nat.mod_lt _ np).le.trans (Nat.le_add_left _ _)
  rw [minusMod,red dvd,Nat.cast_sub le,Nat.cast_add,red dvd,red dvd,
    (ZMod.natCast_eq_zero_iff _ _).mpr dvd,add_zero]

def Models {W : Affine (ZMod p)} (P : W.Point) (R : Triple) : Prop :=
  (R.2.2:ZMod p)≠0 → Represents P R.1 R.2.1 R.2.2

lemma verify_twice (dvd : p ∣ n) (np : 0 < n) {a : ℕ} {b : ZMod p}
    {P : (cubic (a:ZMod p) b).Point} {R : Triple} (old : Models P R) :
    Models (P+P) (twice n a R) := by
  unfold Models
  simp only [twice,advance,red dvd,red_sub dvd np,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  intro nz
  have z : (R.2.2:ZMod p)≠0 := by intro zero;simp [zero] at nz
  have h : 2*(R.2.1:ZMod p)*R.2.2 ≠ 0 := by intro zero;simp only [zero,mul_zero,ne_eq,not_true_eq_false] at nz
  exact doubling (old z) rfl rfl h

lemma verify_plus (dvd : p ∣ n) (np : 0 < n) {x y : ℕ} {a b : ZMod p}
    {P : (cubic a b).Point} {R : Triple}
    (base : (cubic a b).Nonsingular (x:ZMod p) y) (old : Models P R) :
    Models (P+Point.some _ _ base) (plusBase n x y R) := by
  unfold Models
  simp only [plusBase,advance,red dvd,red_sub dvd np,Nat.cast_mul,Nat.cast_add]
  intro nz
  have z : (R.2.2:ZMod p)≠0 := by intro zero;simp [zero] at nz
  have h : (R.1:ZMod p)-(x:ZMod p)*R.2.2 ≠ 0 := by intro zero;simp [zero] at nz
  exact mixed_add (old z) base rfl rfl h

end ThreeCheck

/-!
# Checking a point-order certificate for one candidate
-/

namespace ThreeCheck
open WeierstrassCurve Affine


variable {p n q a x y : ℕ} [Fact p.Prime]

lemma multiple_correct (dvd : p ∣ n) (np : 0 < n) (k : ℕ) (kp : 0 < k)
    {b : ZMod p} (base : (cubic (a:ZMod p) b).Nonsingular (x:ZMod p) y) :
    Models (k • Point.some _ _ base) (multiple n a x y k) := by
  induction k using Nat.binaryRec' with
  | zero => omega
  | bit e k hb ih =>
    have m : multiple n a x y (Nat.bit e k) =
        if k=0 then (x,y,1) else
          let D := twice n a (multiple n a x y k)
          if e then plusBase n x y D else D := by
      unfold multiple
      rw [Nat.binaryRec_eq e k (Or.inr hb)]
    rw [m]
    by_cases z : k=0
    · subst k
      have b1 := hb rfl
      subst e
      rw [if_pos rfl,Nat.bit_true_apply,mul_zero,zero_add,one_nsmul]
      intro _
      exact ⟨_,_,base,by simp,by simp,rfl⟩
    rw [if_neg z]
    have doubled := verify_twice dvd np (ih (by omega))
    cases e with
    | false =>
      rw [Nat.bit_false_apply,two_mul,add_smul]
      exact doubled
    | true =>
      rw [Nat.bit_true_apply,two_mul,add_smul,add_smul,one_nsmul]
      exact verify_plus dvd np base doubled

lemma coprime_cast {v : ℕ} (dvd : p ∣ n) (good : Nat.gcd n v=1) :
    (v:ZMod p)≠0 := by
  intro zero
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
  exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_gcd dvd dv).trans (dvd_of_eq good))

lemma order_witness (dvd : p ∣ n) (np : 0 < n) (qr : q.Prime)
    (regular : Nat.gcd n (2*y)=1)
    (checked :
      let R := multiple n a x y (q-1)
      Nat.gcd n R.2.2=1 ∧ R.1%n=(x*R.2.2)%n ∧ (R.2.1+y*R.2.2)%n=0) :
    q ≤ 2*p+2 := by
  have good : 2*(y:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using coprime_cast dvd regular
  have base := start_point (a:=(a:ZMod p)) (x:ZMod p) _ good
  let P := Point.some _ _ base
  let R := multiple n a x y (q-1)
  have hq := qr.two_le
  have nz : (R.2.2:ZMod p)≠0 := coprime_cast dvd checked.1
  have model : Represents ((q-1) • P) (R.1:ZMod p) R.2.1 R.2.2 :=
    multiple_correct dvd np (q-1) (by omega) base nz
  obtain ⟨u,v,h,hx,hy,rep⟩ := model
  have xeq : (R.1:ZMod p)=(x:ZMod p)*R.2.2 := by
    have c := congrArg (fun z : ℕ => (z:ZMod p))
      (show R.1%n=(x*R.2.2)%n from checked.2.1)
    simpa only [red dvd,Nat.cast_mul] using c
  have yeq : (R.2.1:ZMod p)+(y:ZMod p)*R.2.2=0 := by
    have c := congrArg (fun z : ℕ => (z:ZMod p))
      (show (R.2.1+y*R.2.2)%n=0 from checked.2.2)
    simpa only [red dvd,Nat.cast_mul,Nat.cast_add,Nat.cast_zero] using c
  have eu : u=(x:ZMod p) := mul_right_cancel₀ nz (hx.symm.trans xeq)
  have ev : v=(cubic (a:ZMod p) ((y:ZMod p)^2-(x:ZMod p)^3-a*x)).negY x y := by
    rw [neg_formula]
    apply mul_right_cancel₀ nz
    rw [← hy,neg_mul]
    exact eq_neg_of_add_eq_zero_left yeq
  subst u
  subst v
  have neg : (q-1) • P = -P := by
    exact rep
  apply point_bound qr P (Point.some_ne_zero base)
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ q),add_smul,one_nsmul,neg,neg_add_cancel]

theorem certify_point (n q a x y : ℕ) (qr : q.Prime)
    (data :
      let R := multiple n a x y (q-1)
      1 < n ∧ 4*n < (q-2)^2 ∧ Nat.gcd n (2*y)=1 ∧
      Nat.gcd n R.2.2=1 ∧ R.1%n=(x*R.2.2)%n ∧ (R.2.1+y*R.2.2)%n=0) :
    Nat.Prime n := by
  obtain ⟨hn,large,regular,checks⟩ := data
  by_contra comp
  let p := n.minFac
  let _ : Fact p.Prime := ⟨Nat.minFac_prime hn.ne'⟩
  have le := order_witness (Nat.minFac_dvd n) (by omega) qr regular checks
  have sq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) comp
  have upper := Nat.pow_le_pow_left (show q-2 ≤ 2*p by unfold p;omega) 2
  nlinarith

end ThreeCheck


namespace ThreeCheck

theorem repeatCoordinate {n q : ℕ} (hq : q.Prime) (a v : ℕ)
    (data :
      let R := multiple n a v v (q-1)
      1 < n ∧ 4*n < (q-2)^2 ∧ Nat.gcd n (2*v)=1 ∧
      Nat.gcd n R.2.2=1 ∧ R.1%n=(v*R.2.2)%n ∧ (R.2.1+v*R.2.2)%n=0) :
    Nat.Prime n := certify_point n q a v v hq data

end ThreeCheck

namespace OnePosition

open SemiprimeCert

/-- Composite check: `w > 0` is a proper factor, `w = 0` means base-2 Fermat failure. -/
def compOK (N w : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 2048) && (powMod N 2048 2 (N - 1) 1 != 1)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w : ℕ) (h : compOK N w = true) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hbig⟩, hf⟩ := h
    apply hf
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd with rfl
      omega
    have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    unfold Nat.ModEq at this
    rw [this, Nat.one_mod_eq_one.2 (by omega)]
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

-- Each row lists the small divisors for c = 3, 4, 6, 7, 9, 10, respectively.
def factors : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(31087, 0, 44669, 479, 979, 7), (123821, 0, 1079, 877757, 0, 0), (901, 0, 0, 55721, 4829, 337), (0, 7, 8413, 31, 359, 19),
   (2623, 379, 7, 13, 11, 31), (211, 8287, 13561, 365567, 7, 0), (816529, 2489, 223, 577, 8261, 52423), (263, 0, 27781, 153899, 527, 71),
   (99779, 31, 17, 0, 11, 5857), (541847, 119, 42481, 242993, 569, 0), (241, 102659, 7, 247, 11, 881), (0, 0, 31981, 38237, 2681, 181),
   (7, 61, 63487, 1163, 965789, 119), (479, 0, 187499, 47, 0, 483269), (16937, 0, 0, 3823, 11, 23), (53, 7, 59, 241481, 47, 10111),
   (0, 255419, 7, 299, 11, 0), (437, 0, 46177, 983, 7, 29), (316183, 0, 19, 13423, 11, 3521), (29, 0, 21697, 1613, 23, 31),
   (773, 71, 103, 17, 319, 367), (0, 161, 0, 56279, 449, 66709), (22543, 84311, 7, 13, 20801, 5711), (1031, 18631, 1321, 33367, 7, 1039),
   (7, 551, 17, 367391, 11, 7), (14491, 17, 13, 0, 71, 811), (13723, 136931, 0, 29, 11, 1217), (1103, 7, 0, 1693, 863, 0),
   (53, 456299, 7, 13, 1529, 84031), (2137, 127, 0, 223, 7, 0), (7, 0, 0, 43, 31141, 7), (643, 129793, 13, 0, 25799, 1021),
   (0, 2441, 65033, 0, 11, 457), (47, 7, 0, 31, 16249, 471271), (1207, 5021, 7, 13, 96151, 31), (4009, 1433, 1117, 0, 7, 0),
   (2219, 0, 551, 1819, 11, 161), (163, 47, 127153, 0, 6169, 251), (233, 3379, 1709, 23, 11, 0), (1541, 7, 277, 659, 17, 19),
   (14219, 6199, 8449, 13, 11, 127), (53, 17, 4957, 6863, 18193, 131), (7, 19, 83, 1381, 11, 44233), (0, 99521, 13, 129361, 151, 143729),
   (907, 2411, 757, 9241, 979, 17), (911, 7, 0, 2633, 15607, 1769), (5633, 0, 3353, 316901, 11, 285287), (29, 1753, 577, 2677, 2359, 6079),
   (31199, 761, 776267, 8153, 11, 7), (383347, 313, 13, 349, 0, 31), (17, 401, 6211, 0, 1441, 47), (0, 7, 683, 43, 2351, 0),
   (0, 144971, 7, 221, 341, 1607), (19, 210521, 871907, 928679, 3143, 3449), (7, 0, 1957, 229303, 11, 7), (1201, 71, 13, 0, 17, 0),
   (191, 13229, 17, 157, 1991, 0), (6869, 119, 337, 0, 2081, 19), (566149, 2969, 15967, 5837, 11, 9913), (23399, 89, 7547, 7661, 7, 4999),
   (5803, 19, 409, 23, 85129, 119), (23, 0, 13, 0, 47, 0), (14657, 569, 0, 1657, 183139, 0), (10781, 30863, 0, 31, 19711, 1279),
   (61, 119929, 7, 63479, 49291, 31), (211, 23, 0, 0, 7, 529421), (191947, 0, 2963, 0, 12331, 7), (2279, 263, 75959, 10589, 31, 439),
   (0, 12989, 113, 24293, 5951, 1609), (71, 7, 359, 0, 78473, 9029), (241, 0, 1631, 13, 5071, 37159), (1843, 127, 757, 144481, 7, 59),
   (7, 250771, 323, 43, 14509, 131047), (673, 17, 634309, 67, 0, 29), (0, 210491, 0, 149, 11, 2719), (29, 7, 1633, 13619, 2207, 19),
   (173809, 8311, 7, 13, 319, 17), (0, 0, 61, 199, 1337, 71), (7, 19, 1321, 31, 77759, 7), (47, 156089, 13, 0, 474871, 31),
   (16271, 532121, 127051, 0, 47729, 23), (0, 7, 97, 202843, 41617, 2969), (17, 0, 7, 164749, 20801, 127), (23, 1457, 584569, 61, 12761, 0),
   (7, 4211, 107, 17, 106381, 7), (503, 0, 11843, 0, 10327, 12391), (1429, 1319, 0, 59, 4631, 10057), (253109, 161, 2557, 0, 17, 251),
   (4687, 3061, 12257, 13, 979, 40841), (3743, 17, 8831, 264611, 27503, 0), (7, 71, 107711, 449, 11, 7), (19919, 0, 13, 0, 0, 187909),
   (0, 4759, 29, 0, 9691, 17), (53, 131047, 131, 489211, 0, 19), (677, 0, 7, 181571, 11, 31), (211, 113, 47, 10369, 497, 38561),
   (19621, 19, 29753, 63281, 11, 329), (846173, 199, 299, 0, 31, 13259), (1003, 31, 757, 0, 30679, 0), (0, 7, 159503, 0, 0, 0),
   (582497, 0, 1337, 13, 11, 1399), (0, 0, 174469, 3313, 7, 29), (7, 0, 2027, 0, 209, 7), (29, 89, 1417, 0, 17, 0),
   (377933, 1181, 17, 23, 11, 0), (1541, 7, 1777, 47, 0, 61), (53, 181, 7, 13, 11, 0), (19, 2879, 92269, 0, 7567, 0),
   (7, 29, 5263, 9641, 11, 17969), (43, 8441, 13, 0, 223, 23591), (429917, 263801, 71, 29, 11, 6089), (571, 7, 0, 48781, 0, 2831),
   (0, 631, 7, 13, 341, 71), (2659, 3937, 263, 1481, 7, 911), (119, 19, 37061, 23521, 11, 7), (98587, 0, 13, 0, 3313, 109),
   (5641, 0, 0, 1649, 11, 167), (376633, 7, 0, 0, 257, 0), (163, 9239, 7, 13, 11, 102199), (53, 0, 4439, 293, 119, 850121),
   (7, 33749, 493, 937, 29051, 7), (293, 49759, 13, 499, 479, 0), (557, 0, 266873, 449, 11, 5297), (0, 1337, 0, 297197, 52321, 613439),
   (11041, 17291, 149317, 13, 649, 17), (188423, 71, 757, 0, 7, 3061), (7, 145529, 191767, 23, 11, 7), (23, 0, 13, 113, 31, 913079),
   (0, 7099, 0, 151901, 13849, 0), (4273, 329, 0, 0, 23, 19), (17, 151121, 7, 13, 11, 20737), (151873, 5911, 59, 0, 5257, 184571),
   (371, 19, 0, 17, 11, 7), (1993, 953, 17173, 359519, 14489, 0), (503989, 0, 0, 131, 11, 0), (0, 7, 288061, 78389, 17, 0),
   (6299, 3799, 119, 13, 2189, 0), (302399, 17, 6527, 22853, 7, 251), (301567, 59, 260809, 899, 11, 7), (11857, 34217, 13, 67, 5839, 31),
   (0, 509, 0, 163, 11, 8279), (873571, 7, 1081, 3011, 0, 139729), (523, 0, 7, 1391, 11, 47), (19, 31, 0, 71431, 7, 479),
   (7, 3121, 7087, 59, 11, 7), (7897, 11497, 519649, 0, 193, 0), (17, 109, 269, 709, 11, 23), (0, 623, 0, 266797, 2039, 540949),
   (1621, 2741, 988813, 5083, 11, 0), (23, 0, 347, 193411, 7, 379), (16751, 13129, 0, 65651, 11, 7), (8213, 476401, 13, 16309, 196673, 2819),
   (1097, 0, 12869, 12277, 11, 0), (0, 2737, 0, 31, 5311, 0), (20333, 3881, 7, 110903, 3839, 31), (516317, 127, 146917, 2383, 7, 0),
   (413, 378229, 103, 43, 11, 119), (409, 921887, 13429, 0, 31, 29), (53, 31, 5623, 2953, 11, 15241), (29, 4151, 229, 0, 263, 23029),
   (241, 71, 7, 13793, 319, 223), (19, 2143, 0, 0, 7, 8011), (119, 122299, 19, 313, 11, 7), (0, 0, 299, 0, 24623, 0),
   (50651, 112781, 0, 216869, 11, 0), (0, 7, 83, 412169, 6887, 485621), (0, 0, 1589, 377, 411301, 127), (97, 84793, 0, 5657, 119, 691),
   (7, 19, 17, 309163, 1199, 7), (1297, 17, 13, 105883, 2143, 238421), (221503, 6029, 0, 23, 25421, 118897), (23, 70049, 181, 0, 0, 131),
   (43, 4079, 7, 16549, 65131, 17), (0, 57257, 0, 0, 50393, 14489), (682381, 149, 234361, 36151, 209, 643559), (62591, 1081, 13, 379, 401, 0),
   (131, 491, 29, 199, 979, 1297), (2333, 7, 97, 43, 233, 619), (17, 44449, 7, 13, 11, 0), (9671, 4513, 431, 5557, 7, 0),
   (10843, 2459, 152437, 17, 1441, 11879), (36931, 983, 2327, 0, 449, 229), (6121, 811, 12479, 0, 11, 71), (937, 7, 0, 31, 17, 19),
   (3233, 0, 18683, 13, 11, 14167), (243283, 36601, 56557, 401, 7, 29), (1603, 19, 311, 449, 11, 84287), (29, 0, 13, 167, 31, 59),
   (0, 31, 926021, 0, 11, 799), (0, 7, 59, 0, 367, 709), (596957, 23399, 77147, 247, 11, 23), (0, 89, 0, 28961, 6503, 181),
   (7, 1769, 1151, 23, 209, 7), (989, 0, 13, 547991, 151, 0), (5389, 499, 997, 29, 11, 0), (907, 115801, 191, 107, 23, 0),
   (109, 11741, 64673, 13, 166771, 1481), (724033, 2921, 61, 47, 7, 0), (7, 0, 19, 1333, 11, 777553), (163, 431, 13, 569, 799, 31),
   (1091, 47251, 17, 1777, 781, 38791), (11257, 124831, 0, 0, 4799, 9329), (569771, 0, 7, 767, 11, 44279), (0, 31, 0, 61, 7, 409),
   (7, 19, 81113, 0, 11, 119), (0, 5953, 13, 36649, 9433, 2129), (0, 439, 83, 2371, 11, 1721), (4271, 791, 16307, 0, 33329, 20959),
   (5237, 659, 60739, 247, 11, 127), (71, 16879, 661, 0, 7, 0), (6307, 120229, 331249, 487, 890131, 7), (0, 157127, 1417, 0, 0, 0),
   (0, 3359, 0, 258893, 750739, 23), (773, 2681, 251353, 53413, 449, 29), (43, 409, 46907, 177307, 11, 31), (19, 0, 71, 0, 119, 0),
   (37849, 16421, 191539, 2963, 319, 6671), (47, 17, 20579, 0, 713, 71), (839, 31, 42227, 449, 11, 89), (0, 161, 204241, 43, 0, 19),
   (241, 122699, 7, 13, 979, 17), (3797, 47, 0, 163, 3073, 0), (7, 19, 1913, 29, 19349, 7), (53, 0, 13, 135271, 10289, 109),
   (0, 5821, 103, 3517, 23551, 191), (108649, 7, 0, 0, 0, 67649), (14569, 0, 7, 247, 4631, 99041), (0, 2657, 0, 310697, 25249, 0),
   (6671, 0, 511339, 527, 209, 117103), (313, 487, 13, 229, 26921, 285851), (6299, 71, 2549, 0, 11, 631), (0, 7, 9059, 773, 10217, 839),
   (174359, 0, 3451, 14963, 11, 0), (5833, 527, 47, 27893, 7, 0), (16079, 24469, 19, 0, 11, 7567), (43, 27679, 24791, 0, 14129, 0),
   (53, 200789, 619, 23, 1991, 17), (1541, 7, 0, 1913, 0, 19), (0, 31489, 7, 871, 11, 0), (13751, 127, 0, 54127, 153433, 0),
   (7, 19, 686141, 29369, 649, 7), (28463, 23, 13, 1801, 1361, 37729), (17, 1699, 499, 224669, 11, 0), (29, 7, 141347, 1457, 652417, 0),
   (61, 0, 7, 457691, 319, 31), (211, 0, 0, 439, 147721, 59), (298151, 12589, 434059, 18679, 209, 7), (0, 723479, 63661, 16433, 527, 311),
   (0, 899, 17, 290933, 24629, 0), (53, 419951, 0, 0, 0, 7459), (270643, 401, 7, 169273, 6589, 127), (19, 0, 23, 223, 7, 437729),
   (3353, 61, 27493, 0, 11, 8449), (0, 0, 123383, 38237, 0, 8501), (179, 6431, 529183, 0, 11, 0), (323069, 7231, 0, 0, 0, 19),
   (98341, 1361, 7, 13, 8261, 16537), (11117, 1657, 95831, 461, 7, 0), (73423, 19, 103, 713, 1529, 1057), (23207, 0, 13, 827, 431617, 4619),
   (463, 251, 29, 1003, 38401, 901513), (399499, 7, 0, 43, 23, 0), (53, 0, 1099, 247, 20801, 89), (47, 713, 6047, 18971, 7, 0),
   (7, 151, 17, 829099, 18601, 7), (599, 1207, 13, 293, 120119, 1709), (0, 131, 0, 0, 11, 0), (82919, 7, 157439, 1129, 191, 0),
   (0, 55411, 15869, 57863, 1661, 17), (19, 0, 404977, 0, 7, 46661), (7, 0, 19, 2677, 272569, 7), (29, 0, 9997, 67, 809, 2251),
   (59, 0, 0, 83933, 319, 165721), (371207, 7, 2231, 31, 593, 19), (66419, 20411, 7, 13, 101629, 18631), (11183, 89087, 1621, 199, 112777, 1291),
   (7, 551, 4457, 17, 1199, 7), (43, 76319, 90623, 727, 13919, 6301), (487, 31, 0, 29, 183601, 36409), (798821, 7, 47, 26479, 18751, 599),
   (39283, 1109, 7, 13, 11, 114727), (45701, 2159, 7331, 349, 6209, 38431), (2933, 0, 227021, 43, 209, 1169), (161471, 0, 13, 179, 210473, 0),
   (6967, 0, 21997, 389, 11, 5321), (197, 7, 34009, 0, 4759, 61), (0, 181, 15967, 101699, 33451, 439), (19, 0, 757, 0, 7, 71),
   (7, 0, 45733, 31, 16181, 52759), (13421, 689233, 13, 47, 74209, 28489), (17, 0, 191, 157, 5489, 51143), (0, 7, 0, 0, 47, 19),
   (0, 1549, 81473, 221, 106051, 127), (703727, 31, 0, 20509, 3983, 0), (11333, 19, 0, 743, 11, 7), (0, 199, 299, 1861, 17, 0),
   (772801, 0, 17, 547, 11, 0), (673, 119, 78623, 147977, 2711, 53099), (279113, 0, 7, 13, 649, 0), (18763, 0, 3889, 155723, 7, 0)]

def exceptional (k c : ℕ) : Bool :=
  ((k == 386) && (c == 4)) ||
  ((k == 390) && (c == 10)) ||
  ((k == 392) && (c == 7)) ||
  ((k == 401) && (c == 4)) ||
  ((k == 474) && (c == 3)) ||
  ((k == 490) && (c == 7)) ||
  ((k == 520) && (c == 3)) ||
  ((k == 546) && (c == 4)) ||
  ((k == 592) && (c == 3)) ||
  ((k == 594) && (c == 10))

def row (k : ℕ) : Bool :=
  let w := factors.getD (k - 301) (0, 0, 0, 0, 0, 0)
  [3, 4, 6, 7, 9, 10].all fun c =>
    exceptional k c || compOK ((c * 10^k - 2) / 2) (if c == 3 then w.1 else if c == 4 then w.2.1 else if c == 6 then w.2.2.1 else if c == 7 then w.2.2.2.1 else if c == 9 then w.2.2.2.2.1 else w.2.2.2.2.2)

theorem row_mem {l k : ℕ} (h : (List.range' l 6).all row = true)
    (lo : l ≤ k) (hi : k < l + 6) : row k = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨k - l, by omega, by omega⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_301 : (List.range' 301 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_307 : (List.range' 307 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_313 : (List.range' 313 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_319 : (List.range' 319 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_325 : (List.range' 325 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_331 : (List.range' 331 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_337 : (List.range' 337 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_343 : (List.range' 343 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_349 : (List.range' 349 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_355 : (List.range' 355 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_361 : (List.range' 361 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_367 : (List.range' 367 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_373 : (List.range' 373 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_379 : (List.range' 379 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_385 : (List.range' 385 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_391 : (List.range' 391 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_397 : (List.range' 397 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_403 : (List.range' 403 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_409 : (List.range' 409 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_415 : (List.range' 415 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_421 : (List.range' 421 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_427 : (List.range' 427 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_433 : (List.range' 433 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_439 : (List.range' 439 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_445 : (List.range' 445 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_451 : (List.range' 451 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_457 : (List.range' 457 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_463 : (List.range' 463 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_469 : (List.range' 469 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_475 : (List.range' 475 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_481 : (List.range' 481 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_487 : (List.range' 487 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_493 : (List.range' 493 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_499 : (List.range' 499 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_505 : (List.range' 505 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_511 : (List.range' 511 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_517 : (List.range' 517 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_523 : (List.range' 523 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_529 : (List.range' 529 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_535 : (List.range' 535 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_541 : (List.range' 541 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_547 : (List.range' 547 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_553 : (List.range' 553 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_559 : (List.range' 559 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_565 : (List.range' 565 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_571 : (List.range' 571 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_577 : (List.range' 577 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_583 : (List.range' 583 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_589 : (List.range' 589 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_595 : (List.range' 595 6).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem table (k : ℕ) (lo : 300 < k) (hi : k ≤ 600) : row k = true := by
  by_cases h301 : k < 307
  · exact row_mem row_301 (by omega) h301
  by_cases h307 : k < 313
  · exact row_mem row_307 (by omega) h307
  by_cases h313 : k < 319
  · exact row_mem row_313 (by omega) h313
  by_cases h319 : k < 325
  · exact row_mem row_319 (by omega) h319
  by_cases h325 : k < 331
  · exact row_mem row_325 (by omega) h325
  by_cases h331 : k < 337
  · exact row_mem row_331 (by omega) h331
  by_cases h337 : k < 343
  · exact row_mem row_337 (by omega) h337
  by_cases h343 : k < 349
  · exact row_mem row_343 (by omega) h343
  by_cases h349 : k < 355
  · exact row_mem row_349 (by omega) h349
  by_cases h355 : k < 361
  · exact row_mem row_355 (by omega) h355
  by_cases h361 : k < 367
  · exact row_mem row_361 (by omega) h361
  by_cases h367 : k < 373
  · exact row_mem row_367 (by omega) h367
  by_cases h373 : k < 379
  · exact row_mem row_373 (by omega) h373
  by_cases h379 : k < 385
  · exact row_mem row_379 (by omega) h379
  by_cases h385 : k < 391
  · exact row_mem row_385 (by omega) h385
  by_cases h391 : k < 397
  · exact row_mem row_391 (by omega) h391
  by_cases h397 : k < 403
  · exact row_mem row_397 (by omega) h397
  by_cases h403 : k < 409
  · exact row_mem row_403 (by omega) h403
  by_cases h409 : k < 415
  · exact row_mem row_409 (by omega) h409
  by_cases h415 : k < 421
  · exact row_mem row_415 (by omega) h415
  by_cases h421 : k < 427
  · exact row_mem row_421 (by omega) h421
  by_cases h427 : k < 433
  · exact row_mem row_427 (by omega) h427
  by_cases h433 : k < 439
  · exact row_mem row_433 (by omega) h433
  by_cases h439 : k < 445
  · exact row_mem row_439 (by omega) h439
  by_cases h445 : k < 451
  · exact row_mem row_445 (by omega) h445
  by_cases h451 : k < 457
  · exact row_mem row_451 (by omega) h451
  by_cases h457 : k < 463
  · exact row_mem row_457 (by omega) h457
  by_cases h463 : k < 469
  · exact row_mem row_463 (by omega) h463
  by_cases h469 : k < 475
  · exact row_mem row_469 (by omega) h469
  by_cases h475 : k < 481
  · exact row_mem row_475 (by omega) h475
  by_cases h481 : k < 487
  · exact row_mem row_481 (by omega) h481
  by_cases h487 : k < 493
  · exact row_mem row_487 (by omega) h487
  by_cases h493 : k < 499
  · exact row_mem row_493 (by omega) h493
  by_cases h499 : k < 505
  · exact row_mem row_499 (by omega) h499
  by_cases h505 : k < 511
  · exact row_mem row_505 (by omega) h505
  by_cases h511 : k < 517
  · exact row_mem row_511 (by omega) h511
  by_cases h517 : k < 523
  · exact row_mem row_517 (by omega) h517
  by_cases h523 : k < 529
  · exact row_mem row_523 (by omega) h523
  by_cases h529 : k < 535
  · exact row_mem row_529 (by omega) h529
  by_cases h535 : k < 541
  · exact row_mem row_535 (by omega) h535
  by_cases h541 : k < 547
  · exact row_mem row_541 (by omega) h541
  by_cases h547 : k < 553
  · exact row_mem row_547 (by omega) h547
  by_cases h553 : k < 559
  · exact row_mem row_553 (by omega) h553
  by_cases h559 : k < 565
  · exact row_mem row_559 (by omega) h559
  by_cases h565 : k < 571
  · exact row_mem row_565 (by omega) h565
  by_cases h571 : k < 577
  · exact row_mem row_571 (by omega) h571
  by_cases h577 : k < 583
  · exact row_mem row_577 (by omega) h577
  by_cases h583 : k < 589
  · exact row_mem row_583 (by omega) h583
  by_cases h589 : k < 595
  · exact row_mem row_589 (by omega) h589
  exact row_mem row_595 (by omega) (by omega)

theorem classify (k c : ℕ) (lo : 300 < k) (hi : k ≤ 600)
    (hc : c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 7 ∨ c = 9 ∨ c = 10) (hp : ((c * 10^k - 2) / 2).Prime) :
    (k = 386 ∧ c = 4) ∨
    (k = 390 ∧ c = 10) ∨
    (k = 392 ∧ c = 7) ∨
    (k = 401 ∧ c = 4) ∨
    (k = 474 ∧ c = 3) ∨
    (k = 490 ∧ c = 7) ∨
    (k = 520 ∧ c = 3) ∨
    (k = 546 ∧ c = 4) ∨
    (k = 592 ∧ c = 3) ∨
    (k = 594 ∧ c = 10) := by
  have hr := table k lo hi
  simp only [row, List.all_eq_true, Bool.or_eq_true] at hr
  have hcm : c ∈ [3, 4, 6, 7, 9, 10] := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hr c hcm with he | h
  · simpa only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using he
  · exact absurd hp (comp_sound _ _ h)

open ArithmeticFunction in
theorem twoFactors {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s = p * q) : cardFactors s = 2 := by
  rw [hs, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end OnePosition

namespace DigitCertificates

open SemiprimeCert

theorem terminalPrime (p : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : seqOK rows [] = true) (hp : (rows.map Prod.fst).contains p = true) : p.Prime := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact seq_sound rows [] h (by simp) entry he

-- Case 1, k = 386, c = 4, j = 45, smaller prime 29.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_0 : Nat.Prime 1337418500703079 :=
  terminalPrime _ [(1379291, 7, [(2, 1), (5, 1), (11, 1), (12539, 1)]), (4057874123, 2, [(2, 1), (1471, 1), (1379291, 1)]), (1337418500703079, 3, [(2, 1), (3, 1), (163, 1), (337, 1), (4057874123, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_1 : Nat.Prime 15993278877976451206417398859 :=
  ThreeCheck.repeatCoordinate c1_0
    0
    11884195598512008854921263256
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_2 : Nat.Prime 250326800998087402031236716721549 :=
  ThreeCheck.repeatCoordinate c1_1
    0
    47284375286203684159728395440123
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_3 : Nat.Prime 1578999880302889802433055719592527351317 :=
  ThreeCheck.repeatCoordinate c1_2
    902582502735866569687646693472575619957
    991250106089909343393741649756420548523
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_4 : Nat.Prime 964078831283378812510000951723531612437998860573 :=
  ThreeCheck.repeatCoordinate c1_3
    635183833808545912376007823924702611547487011778
    747732867307558716286197587593501038172238058848
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_5 : Nat.Prime 2892236493850136437529999501163547290225262720957 :=
  ThreeCheck.repeatCoordinate c1_4
    0
    1022653867077845588498037961072870262136708278974
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_6 : Nat.Prime 112797223260155321063669959442179227259534956459769 :=
  ThreeCheck.repeatCoordinate c1_5
    0
    107275808122813642914512074871320382694526637435338
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_7 : Nat.Prime 779847109437040046249228524548998594083417205291206695944805360241 :=
  ThreeCheck.repeatCoordinate c1_6
    0
    576892256508767829496405797035109221954493849248260132716177613669
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_8 : Nat.Prime 32385916945587012164149157278361022593418007606565579294222412583295577052633 :=
  ThreeCheck.repeatCoordinate c1_7
    24595261796813482644941953001635616306524016081116339859774592205124182393007
    15461549608827470639165891425244741954632876378341421740527377453914351705254
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_9 : Nat.Prime 1661103178236275319863086760948209855664979370039164480984880415742555394415447585534839 :=
  ThreeCheck.repeatCoordinate c1_8
    0
    1224015789987388471288652918667831772246779833342038311367528392243610057261360567767100
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_10 : Nat.Prime 1755786059395743013095282706322257817437883195099294841667837427356706659694129319888033637 :=
  ThreeCheck.repeatCoordinate c1_9
    0
    458295966255240363016200508447179659380252002399798525564921974766400955808703989112194467
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_11 : Nat.Prime 1355466837853513606109558249280783035062045826662342026267484736593103068729704860008522128323 :=
  ThreeCheck.repeatCoordinate c1_10
    95748122263781174658001228333436185636247346296484340253795931415848708388795227061524193243
    320523250408020218734608326944992371022976621445415157722990925344196657691434037743431952334
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_12 : Nat.Prime 2988945346018134266886611333722051793747457500556377046931998561800518377120370238900028410950444249 :=
  ThreeCheck.repeatCoordinate c1_11
    1282637369956891142768641441876254465707095528588060927705000996760454036554719606445027435823024177
    1590613192378128334430335157160055316413095401091641279130294026394740236362046237178701424191494495
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_13 : Nat.Prime 16931860667473872599212234166465345991622417672192449425269280664103147340520987043574575924606451443969694446509107 :=
  ThreeCheck.repeatCoordinate c1_12
    13374508202958756182795449425407785531517222312178327387085942585198683390319332729091968268661083903666531148328197
    6788449133963874513370453826736673084672348415650589917026582894285238150001766005709844725950078881952669455430503
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_14 : Nat.Prime 52806782276225499332716330098157124702444147032515711803440178673654545938935723271911149561874347322240738716027062247351 :=
  ThreeCheck.repeatCoordinate c1_13
    37192700084260082323669160723975635615595630074826483254209643808032790043249835850495756739791400807000684854905649813014
    15946576520935853818424036917550290060534581997806488154204955677678676942761006846343064131190560146566065825701481238296
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_15 : Nat.Prime 155111473851248208209960985050520848673477290844489700908716974443809945995589225469024991999919600650731663987137577412554493873 :=
  ThreeCheck.repeatCoordinate c1_14
    102941888736861373382650698826291251213326028006190043006931576075529696637664742914191347399776589554549665756896011309853344944
    101872393732988161742660618448492069160281410502578588004419967764965836931375055627455279893983077794215911222427317043535453518
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_16 : Nat.Prime 160695486909893143705519580512339599225722473314891330141430785524239492580046935027534402452019343817734699165090252733185574890157 :=
  ThreeCheck.repeatCoordinate c1_15
    0
    9884705404601141704035238301180019658655813510251057449218807078506062346279994959460645690895334111612842925904792528423892830541
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_17 : Nat.Prime 45850586137017896957590613154389937261913186816678688458725488231102717157033691994332645198521061055631982166384123906671130767025200803531757 :=
  ThreeCheck.repeatCoordinate c1_16
    17265437891507332133068411908543672634777471653408739603819833344638336378347648670147050804134448657592802670562368042576896731141815877274969
    36563341265655330770551097633933212486478880763235296514933021801906002908852847477912491692413800677061186261649385785320102344950654350911583
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_18 : Nat.Prime 29718103255294286930959313506630992226246293948417108603211383922477457227797752588130967031547556547305389781745813963085773921657371054489042662067 :=
  ThreeCheck.repeatCoordinate c1_17
    0
    303275303509453559882381162575700262418880219465164622939274085746734713870842206943012006771480641522361770133682261049529680660663687250879522168
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_19 : Nat.Prime 30789906025399797840999440133720045284292798052250425992941011777463924178020393859204900419387288615612634789249843442567536253326616994297705948019930760843 :=
  ThreeCheck.repeatCoordinate c1_18
    23896157449387687913978523265006166622280863220439437939698903507682378209240827209963380952662556833148602463070615365605887124121704577401642758153449060169
    19640184067303266151848010572561048894040852004625885792169858683055225535333098601378363171348053001741256983859506511712914400754722477031744143063018361525
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_20 : Nat.Prime 664045903249797440036834925363940216646342775592884937389758801004564452747365834450699966530655290848990808491671840314415558172334164063169244324897175018124481 :=
  ThreeCheck.repeatCoordinate c1_19
    0
    473981919499728479829313018106407250561088537279294721323186215191539588076227994228150866100177942579991205052198386460084811440067849713200792253964237729971177
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_21 : Nat.Prime 9307742836815887774523344687707546657710259124137199788070030422181494637855246649597366198053118987566239378480647928947685153051825250321357581749389910023812864232087 :=
  ThreeCheck.repeatCoordinate c1_20
    4591524569835061348841114135431061093118013615568528871967676513933882285032192805049964687086805488866012031372816831986954929251729172947739985283020708862975191493141
    6452988777809080578325547252132534978066180903835098242808138155965105841772972494398248645738888617841840682496286463056885942367439272720111878441253607602224012699184
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_22 : Nat.Prime 828389112476614011932577677205971652536213062048210781138232707574153022769116951814215803285894131773766878428040633621033964042512881461893592168867114562033895707974489 :=
  ThreeCheck.repeatCoordinate c1_21
    129702318842681817789411130748556898603180243874951663013588713780430866244215525289701459426601814239896779132503387981018752539588966275998205931235259683048043144609591
    822478871907657146377451325971700577192545578077350177477403814829286493681778709500483171256157475491627929393172639504680633379221480715542082615544819440162409703489367
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_23 : Nat.Prime 1555712832196729281141487206145181322814745899048448957176799565262610512299541833924886023855760080515667113575402471832173528121064635694084701930700896374009428080838970872011479 :=
  ThreeCheck.repeatCoordinate c1_22
    1000458440342894360147230538494788780648124748488474278888461388370269154451875164530857405006951424477186255766220935503940927257875293835717358904440630431730998755778476182360977
    1261833755417405328179637101772293614907296088097953518728122591071998912935042734217212923400055316434837128489187172504524255980483013076927890780217134379478213607154779086662006
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_24 : Nat.Prime 169572698709443491644422105469824764186807302996280936332271152613624545840650059897812576612539993176846992631974591841872403602821257128660150452289528146612728779563040735986794349 :=
  ThreeCheck.repeatCoordinate c1_23
    18690234721591117734907398244627580287520807816753080249171538382567286201567382450874406690012867524973522084870021040887179945306607050597112394065809474308711600746112345369094948
    50542644825195835948735102129328126066011132891019293766948268353002258520641652459705999118684981905666950304707620802011976188391626440282043414426943666993019292891811942344892152
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_25 : Nat.Prime 27640349889639289138040803191581436562449590388393792622160197876020800972025959763343449987784377750952501250354438103026663433456059378315812745286959978978292934946850354316216038139 :=
  ThreeCheck.repeatCoordinate c1_24
    16018060206587188193412329485945136296908586158641133257229971656146533382868501362814497015690316421129556735511410713357499784650079511738698371867098253775330367470594143850066546639
    9647435034869648657219640863456429653488918148576334371574577954767782233706099637496218059465394885120658215835818694075198754532043338845499633956611581957961791169762476376203257472
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_26 : Nat.Prime 93866628225215025912786567638610558566078808958985319744856031986966640101000159356314356158497544075616021796390195974894356562756588173826990682027865058155973829857163994809095441022671 :=
  ThreeCheck.repeatCoordinate c1_25
    0
    79436673627082544618871861455695588002699014756344070159056453702600023105870202559423852387291522678134041158873913267690573305586936254884204410456999637960707949431062485578008601647596
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_27 : Nat.Prime 740513830068721339425973232100998696527795723877435187467169236345179823756790257161963955734386331068568410126142235094016937477581243816982267074460895511641394352854364492342702492338573771 :=
  ThreeCheck.repeatCoordinate c1_26
    459198562384552341206562378146390609923440643608552155151198888004356563693167878209523698555075459438708837857528487366630987977620070838772099662223155315265599953056877222288250792465933200
    137679659159189515757210357255619486757908372757451386339538544280110068337168809970814376756071265385844249175878392266735751847822614521626201163728417612173306169458836168823017297143511301
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_28 : Nat.Prime 165875097935393580031418003990623708022226242148545481992645908941320280521521017604279926084502527513656257124144462669054218568203118073042400846522060203044135443284931861373123031748015708049 :=
  ThreeCheck.repeatCoordinate c1_27
    100171802491625499179331401378749615481278419136407281038696015129063025887193906449593453689221337661858590198640315565930068472425161575486080599447739470023458734535350617653153627130438409817
    85664740899515621114411969958546438168449435437289726805825755154118884592688717576081821142667695056126987402227395252373684913696426383936536453330641996392864427725680187684016601758916686918
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_29 : Nat.Prime 2781842454414165694825754019362207862458454358423621773128405670987382808659558235122402123283663445866160707901158301269494763409912287676901566148057880108075610503110926784743438882528644883277844261429 :=
  ThreeCheck.repeatCoordinate c1_28
    741082183471012208134169546211537962809648505346053265570349292718575916827861590060150695028900736375103078563491820442514985223693850645281617256145324939400637208181429254253119984283310359216292608751
    202888448657969037429514933816714068476329679099560497434470137026262091676957342274856017678812251329988354350898336900844595656828261893441794382183795046422222359913264393403695359440073197172116142582
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_30 : Nat.Prime 77470598595757871689694657057621640421971571845529370846558971515427843065119136337915010726615443276672357478058514352760734935583250833529691719297583823529270853668774842687135618117520818582421091348241637613 :=
  ThreeCheck.repeatCoordinate c1_29
    18135134698558307058023005697200250429142945998951551990776644854316354854556828509451156361562139359289421729153756532932487768328195613963748075504155025496911078793511933138504799241040716476840780443358190829
    315868926203207053417759606084564568759431904122790618065042594986265775475926256467788947136071966251950638391515543764960794191636048292403724657937131771609325086120151994432194299014660874454818860918743791
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_31 : Nat.Prime 546661389946525271681767029693828357292864172478803495400084190092461601740273766175862874679157633747119666595030293173688872390914016341734543129491817918242211636180585910019117073149780621701082760234437572991813517489 :=
  ThreeCheck.repeatCoordinate c1_30
    0
    38208053477048187860044875301735849670787311857231262801991406309440999034902111707420717182157625257138659411071116673050440073095068499608660437470776317229236388570077170546263737617508434984443896769421771523715379683
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_32 : Nat.Prime 761828055743321810003019549210549353827519549714268391101223103701638178646906262541271084262506680981996851018509561623843404436090957562517166767508452656430345890377896604012580430375190245113886221185388888057369864583507574167287 :=
  ThreeCheck.repeatCoordinate c1_31
    600364313166492449701599033263219718547297728749268312717326478298456019606644909370971688415009779328498106071682827566515868118438377998960602988607164303400627907235546247266806170413456947046047444469280295361145574382442683711888
    126979469377590823313002532864057207363445841142610681600697740403846172933041350596004405491195163593743757691927873364273006321267072710517931852486908539770080390196326868994654193746378884063144281288418843431513479189811714653376
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_33 : Nat.Prime 2148693734530384295886625270902982282770394386083693860919925824083752967921920637261958801791801839338793997832537670909127470001643481491410759117516019356207984821092434090193485734624987819504198220174568815491547322323404786174073894746241 :=
  ThreeCheck.repeatCoordinate c1_32
    415865169240086254051405431901193580180064320506632744353506185431308917414735248643154615015311659574981568655293369051623995913200624415373233947974425858529520591821884593411109969472942697554007029824736690177164727190877182489674104089114
    851842651635894103784271676385909092748176180092103016279925104384145193896180403484608253533774498800110341498523655679602240822462755521861668252521239220683073454060729260826704593896888526405318194825850917118720867561650898420284040576264
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_34 : Nat.Prime 5054374420429557509598404511370356126743081484779059152735802435918036190195701836951942951413657258478484459895476195817211341105714393327992919437730206899360916588020355784772606538115177204557896683265255419765101859833405656339210567352938571207 :=
  ThreeCheck.repeatCoordinate c1_33
    3429648751109192092183994195930314368655834260038105260312410700370292802317019207270562023654083386035461181374412501795832299738344033493152928588646416290163813636506870499677157753479784062787341931388270859065783434760909793356618616339783204000
    2437872268150102453920816558308814081968255109460561338403981081667580276822533508056213026759647698661118306984204490608512386060631351850361885909887162706219630332171880928978681777267920335969839338891905280136240872561946568044802811476273421465
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_35 : Nat.Prime 22720479492833571642279353541961649934852894064275159273028659203765551380565811050186580426567137658542326607451203445675682409598078687031880732914455050390391927409608328869888005571818794686855056059084229985663102161607226022872804962126940965464562327 :=
  ThreeCheck.repeatCoordinate c1_34
    7260127934028527986256406262615809838477883901839095726643278264144516552916241883103860005643164091412534159347527820502233725380197009183468486376072544733297320366554416590588621289967676245170404895890030470557677584765924627509233189699713643884663603
    5826406971394218314182647517376884217734540749880724689095678543591714883944991302432334296005056198812208797151336242810764104265165258467751975734533437874790779853726165180149594827613772402029030486234470169707380052136757825257292290091594484125285898
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_36 : Nat.Prime 469886962251025604516880904706845610325879151545239938158634490954189751336168696017607108610563699880946833372632688310335488454840425016777786413345970075893028981487224061663580127649546695270990365717436901833295947249775415310037816419629215019813959441032237 :=
  ThreeCheck.repeatCoordinate c1_35
    295952746384588033063247503197014961015632293979704320265201358069153980110804453599730735911856737733357573889339537028861768348988090434949615638971824343189986479580409478315899953996459782410244453908974528763239665445229135071280643273794955728986496085864274
    169369604973220283580928855144852319651115014279418773810647823273622000220035671625262085771962674817518364994063816134558075420179726726138781623036429811455888265060622383073249795707944690422558085923740154733187614701347519129874424169880270326246946327619747
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_37 : Nat.Prime 941731674900460218909078878429985943018240747552222242426784558501469616679919035777578003259012550159403631247147586237194487351617033953215116407861173879202998338566487950995496061674039159654361933668182692687788321495220987018356631345271582013753591239435575008239827207 :=
  ThreeCheck.repeatCoordinate c1_36
    39404146310243340972437590882756113424606696368823056910493662101569884310625743740939983182449273135591987454210322398978511317782675737769586519292605574645272252166464081007603163681622186695615057709557034940422570774545654274979752206419111858208173743192872766496575791
    631066518242339447675130576320739963543892113779685510418876396907169285938655006631488716127004342613907002132087422108786545052703157970379833355677699423703097767925944065973201604186146571228543030775752328999264923026135684832259322461093386751933474579480491075060160741
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_38 : Nat.Prime 1222483569618370318361955454722061724628330366372511335259118669678432647248657338798753748986471226866876723831128116020527689197010855405258307922732020832749679248065585564171329064510096064169381564770957092791564058605393697278510057475854805974360355595746381932390835084695544373 :=
  ThreeCheck.repeatCoordinate c1_37
    1039931266841615840712413815281933445599131163132867681400409780441580611378450426316293080886463919130303288776462647640907940472824352836455056870221882052019025965178219291085227575650445212456134649200462371961774080869028111001716317640121195913395114126173057664677725958914323630
    167114693241783064753548053240735457329844619407484866035485482795263522085972920165472225175574557477587691701044491970120642812020874962276804824154669039863463126961214268591984182858325948306705409714561070564315033174109310796009590702841222113483420722482892698402144431391046412
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_39 : Nat.Prime 7736267253763833053281818219528960430039536049825518749510448640786366701452129072787650014125579955176893537746393787847471451016510656703262656206271901763397014641498082863542764379789106318400539868688596665918572516452015566595003395274013731739105354404451324764704020378303848993591894604553143677 :=
  ThreeCheck.repeatCoordinate c1_38
    0
    4999101649912458708067582060199122375247413884708147800281583376417400341585010780460728612227804667225904934078846551501654872200630125242617769687616875228282045543379024554213915746286208560048964655760304082559120129803296095429452509439405925284384299627753804073552129950778900558671569328124213220
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_40 : Nat.Prime 32412548182151979201100784905196406878088720684275183551140032411760981426565310545688651610622576673402916540488655363238207263178697176752677734842985399651312811625943189983058588264426427256525298221643830235259702327866692104868304871695479762617446195588699739510153082814285723194192599714843683954407568169 :=
  ThreeCheck.repeatCoordinate c1_39
    8616416395839696265388905157649829826025620242033116166458675371665582228194098187865547547861492974404594842324115494684697491408165892409387879649058349960289585334769019389221305878037419172114289291548114382080546453166511788495778223584381805859102208352058725229930624743001830274088506182141837618963660347
    22116248043710061834267936256165737107709318120511999189525240495640049453150400203367902325764401869247737950768627289165994991502101781909104349836963415061208148238263034076065396099483585983624213480615453500026729930885235825039257293329081152759581896282568148866354756554778831094879521084448833730715017721
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_41 : Nat.Prime 113825834000308608095531571752046768725819460244505317666660212136743282224616399794535874565428351677584450878900181519323132770461244253329197092382283193182360651903190241268697723524341092436750335591300578454782554871842825739443932006910585989679730665867827702762079651809281412166033031371539532562765580031256566554121 :=
  ThreeCheck.repeatCoordinate c1_40
    58536586590454734067040571346186238552863100578760424705717591771600833356249862087732464464486167684641548278272879412020651583680709143732388256073997123432206672983480520024983004109896088868817282211359702016220898815614599565747502094403582631774794185194598757622018122463641802770481053662138537880308068180623655332607
    107530047456420302735353479120626290174028574297282682697235734475097067797329768632512375681423611584290981820441372841488902084074585398805716646931504661521440079807331694978594578936151833251096459708001700487564664420192021638147434794935129188593819993361767980930315616419807765268600087702134509212806236437662658310511
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_42 : Nat.Prime 205443677747380333206115591433157878623013764891450743373924142251265569276852759110227628967481808277686974048396936092117273567156585282922647159421744284900611283358293323149413372087133544663533402612615842912479397253031530769570676908447996460367979990781693532272829532842678648122339573155262208615721782054332945656580095291769 :=
  ThreeCheck.repeatCoordinate c1_41
    123191200339364144821997533809062532686037185561961736984083917956845511160375922803310363631221090427692528176246614454410940110925469902812554779342326325837219335968957642467301613631526173856817886598403793114819689160276343036536956055320987205166045635315724870367934018030837489813561811048903100131803428443684855418264647728657
    80426903596146728166058964358275010727354587692986505063383117707389821604262764885125116832770929359395734386049243022350184336134622243703776769910575578784316242786930087487484062696893906916825653911042904188589006843904019611581671719254939493327753298960922535472739501240186115476866994124896095276037980703538404103117487580060
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_43 : Nat.Prime 22644413048671755086644472718945527697585823193865483836160666807218993576833264814647509720053779871983213653562407089945350127119133143054300015205783498570315176874317767207406172766791093525826302613339715367163573587635061884669961412516172879532925883732651939781138508002845883891342967686695748850167090290195201773712057844135642987 :=
  ThreeCheck.repeatCoordinate c1_42
    19861498047078807601446501444300923026052639053670860442866683699326191009650844207610865412113698899579551157993906729524647786805997015932009983322493816817440610425282421427925880149271297450524557010166012530792712589190312815837818909554473330434990196026168953096805030330267305497428110443614239591358523931395280351572476041512803080
    11234682440554209389418151449694604970427888521154069224256536700738519833453618649821111809841903843384866233906777487579469700289931052227574241971874126431850365696135547882631006778666727058236318140459514815160542796519333892055535470902214031680181757876435194710962171066388068002588332899371982672568592692852000034397952286320858615
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_44 : Nat.Prime 30092879777515973344270411971238156343063586558415771413102481927533785068365700144008648130478215860142346299017574538127180808030053845950015266992648687757140426039559116672506890753077511229856490156939920047049584678811007145058911736840864822426706093603727834030965636738533503222539920369018106076993258663627864407168630573675950757134206897 :=
  ThreeCheck.repeatCoordinate c1_43
    15605919997777543357718041401688876413525519890441575525067545608325821843009550517752475619687150035665358406291240098662104978537709853590452009068493087939756582696656386773506808884204046383169589254328632347207168490656062978825246775801881781843413900075850985030654179513881866606172542772859845213416429123926868871078791387562411833400481105
    786864820681630069601865476686289877114170232850321553973523213901928256378502020332235833940906993282815665417418077111892499952236819487835861181644181456757381223070579639872715964476408049255926507783733928267745589012446216001488452362856659509731617653304399502877323301893441924517887429688007813286165354788385409818767318576966536591490334
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_45 : Nat.Prime 2326916097293486245022324865143497314488197620993374180681798238788037638017458717261011355467550374361881497004854193602930641728626978723117222368574778152258038665016454397125023299131417864948550411601953051250065083719570059327324288697232770619225779606458315174546351982470410078356376163666691548651607935837524745131435855659287521344509911590801998813 :=
  ThreeCheck.repeatCoordinate c1_44
    980790957865005468917494782865936916501165247819430356572499389136774365245710955792998754743500998776429351621893890673379020480191927034728212687931752811115342287045934877969251586662294272044974388846215973796356731628158206943757780318458022256219825291210969566682020021602583008324729866757062043843064052040056076976872055241317630285734644727535981671
    1137287193164820892419150885036907131558767208275925382185291139980067261284876583979597955868323066908872171757982283992433324271335569141629064697490627501506588470065817593724934500835106928044573645235175206391113235886662993314238549972305320666925701830043971251523079187873984958159199127665098333853685033169659029163935813963758878332035806465472594387
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_46 : Nat.Prime 3099452241594923678369736720371138422898279231163174408668155254065666133839255011391667125482777098650026154010465785879103614782531135659192140194941604498807707501801917256970531142210521969885075571224907098723451767380680611135268187882728537313827432124985805435201897302846290103748111443457444037272339049600715642283431991420883714647467717086696786699809 :=
  ThreeCheck.repeatCoordinate c1_45
    1030977925529298925754272057070520563943616040833770342742495111825769307786734674945298175637684861784090710715815391851091317822443222537872526705367989008413593733193650502056362469763671435997081492241007916867479006821617268997549877660218928103328124831847220836073945006932246005007343691252547644961052760152543653394857071001307786331146269919185831014710
    1027869679698693347094180987520914328099106493317549796704453999587741511434518899832012230939906672787348629729176652840607236356589323236121187145352439448129902302687623826967273523995083200943271725834820089925266406451802085185370491181006032160677547419761936365524971778646299058708205470468145931149965981801676102686554108516470089857475293674310188882979
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_47 : Nat.Prime 67946192040243916877221368383976096506776077305559109386823299479627532986024148359728126724833439556605873348217430958041709443262647555920810097353509853822862563854501630107307983705401182483726316146683787447644094402758612753068436239775510640114216320026786070411411229421585421511105178938468278648444483147494904412306358252926699299584951899161146494484497053 :=
  ThreeCheck.repeatCoordinate c1_46
    42464138509051443727272494106631138918069270961519897519633673184352498722470103078918585432134478609597114517225550802714409417150540734516416884086143733480722146950004161287524867689635679553460875936543245149352072357480542250331733937305913593100765799969720836578456869060554983694145236164119245896504526154221283454170497609708946416152264464325709703951938995
    4721496218251076057986004508205698323005305748217075693446906883885920973172066328802806934140011599018733985132686818237605675801228073152447956153586016527305530839604813967384213837901905441440220356348531738937768850242255188396498607112795272801195760469906281250830864275094402523289363463183422173238704965434155115493512122999980366207176908079417649972415248
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_48 : Nat.Prime 456302218085082111584144410525979566786674150023043262013296646634999292731561968122727044576163684731671480655067464282943879390197715751096266078949409773080906946288665909204984645430361432598794379201084011384266927155547655476196531401102363773278205463128712466692389320084806954077159488204952305075412058880308261377490314381769002234398004977904073253678560143543845884829 :=
  ThreeCheck.repeatCoordinate c1_47
    411436070606200964739361636706485903102622026420340689882753105334747936351747881979867673882830509096782634564363799967622937936453999686655842710489988690171102159029715009490681199812220226227351909935595488482023450210042044420663089607879162128073450523671629929364135117460581378723123653640386008247582627304579231375659276851026437363622392459241672650928374062775683620342
    103411090542092956587449296119512803300670298759090853114024320300059458426540990863025202604738711321277765112214911332790602707216130137270816154329480951035688318993430235712295711503736016896609724613821790473454381064316451568026597194450419877057437675959285627816282697001045444406088817431168412343638970096743071303127864058955489782953989212814371440140007973995988432905
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_49 : Nat.Prime 5019324398935903227425588515785775234653415650253475882146263112984992220047181649349997490337800532048386287205742107112382673292174873262058926868443507503889976409175325001254831099733975808894421692209059375807315871858122491589932789120689121350061404801249654347061699198763269722945503390787657280010406668679983024690690719990387227161905884766781431866757239821007492339671 :=
  ThreeCheck.repeatCoordinate c1_48
    170388805425825284190634170182801856465050695422724889570248395551313614597861240368365501824265917267760738955414163829900852754256766462911747608166876573693188315315607178052037630660115917276184029382394114884967908067213748182279962670516965008123382925034877090064242978365799873517140591687567664433059777773975232155825238014866431698992807554731050168831879472493712648526
    2439934115427187518522112698386896834089338736715794941587676234085495749251450363433851268680163008076724275289959782607256887535694596345769045037905918300440220770960188819658433380303589745761593364373470196503630617876015555544892172433548823340845869821277518260157963752435937703668602396241271996433441378243329799727097670343739616784881866000812797617661715345496534618398
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_50 : Nat.Prime 13793103448275862068965517241379310344827586206896551724137931034482758620689655172413793103448275862068965517241379310344827586206896551724137931034482758620689655172413793103448275862068965517241379310344827586206896551724137931034482758620689655172413793103448275862068965517241379310344827586206896551724137931034482758620689655172413793068965517241379310344827586206896551724137931 :=
  ThreeCheck.repeatCoordinate c1_49
    0
    3471128357988236872296051791501228423482125496253099644022029317733277233517643433615374379144048710842955444794032990963676864464682598059163946069493615062328481422735269546715997999537373782656915587744190634090943463906559412496793811526067870230381982375743020185567617738101810671238363972847782122662020090083571204686881558059252341885250730656217574311379936706512148343677216
    (by decide +kernel)

-- Case 2, k = 390, c = 10, j = 42, smaller prime 213079.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_0 : Nat.Prime 2560336228945037633 :=
  terminalPrime _ [(7219236301, 2, [(2, 2), (3, 1), (5, 2), (1487, 1), (16183, 1)]), (54577426435561, 17, [(2, 3), (3, 3), (5, 1), (7, 1), (7219236301, 1)]), (2560336228945037633, 3, [(2, 6), (733, 1), (54577426435561, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_1 : Nat.Prime 517187918243388469109 :=
  ThreeCheck.repeatCoordinate c2_0
    46654964481579004438
    239326479824724424726
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_2 : Nat.Prime 54246023109473163222048728584798587393677 :=
  ThreeCheck.repeatCoordinate c2_1
    40304382431641870303882430281098088650867
    23156510412889613529448511783160462372541
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_3 : Nat.Prime 3734838691087227287838173603267202511080210181 :=
  ThreeCheck.repeatCoordinate c2_2
    3633625712763724867459522233975826000658271430
    1411789074648343507835234099894013328848099855
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_4 : Nat.Prime 1483313595197438840728657724301805411800194377960433 :=
  ThreeCheck.repeatCoordinate c2_3
    104667562743954165008083183370512286402243232624500
    1208016948104007055820262469385093230836953960339889
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_5 : Nat.Prime 6483742835017552998971761515488174269155685927473861414491811642317 :=
  ThreeCheck.repeatCoordinate c2_4
    3077537619591341262697102016256349601838278065331494353081697493028
    1932059904410075352496421088091081628573065108476227023792002696378
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_6 : Nat.Prime 25934971340070211995887046061952688283900622714014699694764273504057 :=
  ThreeCheck.repeatCoordinate c2_5
    10418945372480646165505632019792210211930677205308001553134176555820
    15108984045353930324590895289873670580100737731541147758380791799703
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_7 : Nat.Prime 103739885360280847983548184247810757780466109208309137713077592733241 :=
  ThreeCheck.repeatCoordinate c2_6
    53804528383905475419005478914606606862581425923144600450401359747886
    86217028655527332799394304671253559029166934026478929235228669442851
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_8 : Nat.Prime 829919082882246783868385473982486013137290864506918050501330189718893 :=
  ThreeCheck.repeatCoordinate c2_7
    677881520420718916886690278189530610830608414820299179617658576918051
    158098798980100120318923680013461518997906317675316025310529840007686
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_9 : Nat.Prime 54644362174215774990246104763428826561515644240725674257982733036965721517 :=
  ThreeCheck.repeatCoordinate c2_8
    37272555363918100160498194795502455387306497071674043428990530993345146793
    44753221397431180492486218772498001708786656339723982989120623858061091598
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_10 : Nat.Prime 127430652590271187277253916308316023541765543817520312618177993460065631863157 :=
  ThreeCheck.repeatCoordinate c2_9
    97549414054442264028608584690786903871394705401477208951539739254769016753762
    4260427823256504760792874791965544280914802749023165619799339114530652438477
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_11 : Nat.Prime 31662941427233525819933140585489523024171560444131668309820482839934591647434712115160277 :=
  ThreeCheck.repeatCoordinate c2_10
    0
    273388063424454094224566910287471113707985043895963046118418596908390389081414818636305
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_12 : Nat.Prime 6902521231136908628745424647636716019269400182074691058509560581320031402164350336355474377 :=
  ThreeCheck.repeatCoordinate c2_11
    3199945425225254795143425719947307342058702919582973909030233266722788642505350814538059751
    3254570460932913847741021086710402874954219127920914848412951288343099646223401227648300224
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_13 : Nat.Prime 17090642568294985764773671427548508863711034850791930800944532306139142060913101043409514619693 :=
  ThreeCheck.repeatCoordinate c2_12
    0
    15432367470362792237682895857726830576368734206683819451412236384142232632348570546636197337709
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_14 : Nat.Prime 680733609549711872071029056011934182469452116513869311887858637413907392374441319279025567602865233161839 :=
  ThreeCheck.repeatCoordinate c2_13
    613660549456019258798072254983091104660924579966663236001703121869288182474821631740658494675500471445886
    591363678342296594481586900441134737858655268112489402844003863359327114813389380239661656235952193623340
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_15 : Nat.Prime 133423787471743526925921694978339099764012614836718384416319449153998369294911863906087095814346170496821363 :=
  ThreeCheck.repeatCoordinate c2_14
    0
    102618697231272680520258136528997264741423921806073675789029195021434155069762310305971148628351605990240237
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_16 : Nat.Prime 547406818592841389714873934700786271057761255653852600741095314624951389576037273968731928921454185954615339675769049 :=
  ThreeCheck.repeatCoordinate c2_15
    525744524191386272225590778041355813127443164708455533814964629388832780267410675078239983223266905869053939096916621
    181230717776219727186104889608715614159239819574863111378453990787722175427162184055182106298147332223522940171283684
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_17 : Nat.Prime 27092805672615498901158255650146014913461777826076126768479036584557464842582127216386871763609287442562803958993103491053 :=
  ThreeCheck.repeatCoordinate c2_16
    6995908354631852735446325167275785393800139178660054183357734703707415882680159812250328265558709789989481210404861148946
    18384934095751409114877073223847330445775635626333427838274194299568755482917080325323978480586491727504021913759583385901
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_18 : Nat.Prime 419656862424480017952799659600330414134742696703868979530243180537464227606235001396549252985499519273219403940772986021921380662854193 :=
  ThreeCheck.repeatCoordinate c2_17
    403926157360152155777251009403118267631161274488939696911679658300096732707092041768693598958354645013065104330439281082413120997977309
    297163708002772601327487344374780627706891362853157301790040554591759735639546477858975005593172048179935664688023323896203623188044842
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_19 : Nat.Prime 61689558776398562639061549961248570877807176415468739990945747539007714690576024284818413248927454377343259788623460082148757990308302001 :=
  ThreeCheck.repeatCoordinate c2_18
    0
    12915512614449764559727644009567636531594266336887877908791966624929938909859245565925885346566421659011995485798247214533556710838376870
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_20 : Nat.Prime 987032940422377002224984799379977134044914822647499839855131960624121495891760184145411218699977965932908473670935375331290814225679735513 :=
  ThreeCheck.repeatCoordinate c2_19
    598033765134413649538032847293009221498126842495295285318754140941062489666407096521438157126264382857370535848272057896988048613684831486
    181328668305422118027583073071435399145100801263884159788808142551207886343260654472573467365742672900380033606743594066087654039849598562
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_21 : Nat.Prime 68431775565573748499366987500298753197482347548149142060886951763428318582917231473784110699355125862751493415541817776697934657531258236484543008977 :=
  ThreeCheck.repeatCoordinate c2_20
    43111988687121469268340620673068390669651835624708207735504556194813650226145121506314253952708494566717986327474874239080382398226216465590103032381
    11893989530107986012956693910189453051305066772691425681988872578254743959788933586961345896514806584668935415075426401934506148508436599891293198134
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_22 : Nat.Prime 409427313208827737271712686214287440380536885380576316950286632400591630081603682997908315453052507672947389949659591696336257897165503159203348353346323 :=
  ThreeCheck.repeatCoordinate c2_21
    174368681610430225734679301902984851180152709228149050208121435661006437846503171194820161978919392040326441917746709701150254512677790351275360125164701
    347895410478611047328622211174191836016542718504964403437583352845445825603646661511846889092939390269595793757636789316782417175750944840830373434853738
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_23 : Nat.Prime 45927918286513460256191642288773907912127105654451528930215353276168766696033987166586263054185231434769569572734486134895298494712964772528563649817826504521 :=
  ThreeCheck.repeatCoordinate c2_22
    38203062686189982853573838817630028160042891912203162652341168739191419663162243598937011811377824584532334500572626881644712092302481318264153933567386337485
    29779545378575839100650950936944290652268945224402239706989251963536055136617761757130790872503819521468962640244613969084406526570599495375396945671025068711
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_24 : Nat.Prime 1473438920230226795713960192713325205447812032805278201612392198690898768778915076613622146080929937418551051924054475074791174417116416535966638302710094754494999081046467 :=
  ThreeCheck.repeatCoordinate c2_23
    53647607768229545074349403317827653138857563305946493127739109544251814112590808802089661899130276619541334012357838002991212102830521128838040666498911079521315705342907
    880830733644724571206967282976254472228091180939979920231422762408495497894252475021530488990472835980440513550332238285018667136905420238400875415086862846074808774089529
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_25 : Nat.Prime 24058570014769103640333587683617091499788033686562356204890623601251964694805430460000706393230025957590901935143063383784667566099753308944090498946415210239098629491847093097613 :=
  ThreeCheck.repeatCoordinate c2_24
    23807437748232009435091373996458155694626601669359648261142584005919138341647555397015794702640645406650529386368075451094923421081062459633985739313079722288296502734330116600591
    9110691777884942262073059791974776978944883575324265864464687740605275499802639015443175405229827689622293861976169729305415148986667793920108354374583182372823814832523567562388
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_26 : Nat.Prime 3906544365542139404090560245528562508237551956194203390046217142309546062912212533810078689344217054692336419559728865996006198400023817986835175562111822949823098966140184719185198351622125937 :=
  ThreeCheck.repeatCoordinate c2_25
    3480777017516674449419578763219422666540260658465040137948985698056891133590292534456618451209686892923385988118367697590280677776139349873262888848627247367622237961225912948211828332844513443
    1101499699709776933437894391262440258276298035025400796568885250737748321927723768301904480299405502620404451524323815444624992465828025441105787522697208668987752079958796609968029098253736549
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_27 : Nat.Prime 7484939004378739098237513430432725765783149548068093695328552044665090256539799214780110768783519747323466724076307441065586651018986575590880552120606869679536723687661140025238415955431555646779 :=
  ThreeCheck.repeatCoordinate c2_26
    3136429637057315100301171733377097341062947166277399689120669852371057875224626207852794599603888019365793437310722594606561061683279358201878426957716948376191125413279381650276134996639571393728
    2525028888559453008765477698099045264172166422985940057032217126615813575152591455245291310603330957648771834163346038926178260906120235116778962618878487302555713360289275243106243935667497653928
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_28 : Nat.Prime 1384713715810066733173939984630054266669882666392597333635782128263041697459862854734320492224951151004437027993431085582495034074038350708730989683539443838087640668189145121025678280717174563861891 :=
  ThreeCheck.repeatCoordinate c2_27
    535592357500622020794633847721491732376321959275252422945346855236094700720385902211615694477503361190534064373926555782375321340903720085385902203377520654637053724314286816859030675486894880844030
    1296228966962539759985251057578051888411683600583336372894794134356593813596441457013013259037633846218076561641221537964610227357561898780809067784978887831231819227200261042885128550079985889559207
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_29 : Nat.Prime 56626482694336868986415101731461439181198181759458875361701674353188827175923631581505302209047152369348337655348173729589554986082255361538425052876412552935895514689799781045400027092303043136481827651 :=
  ThreeCheck.repeatCoordinate c2_28
    48382308139194460313445345955869230291847922613108314389359806853801466711425582419518042604245080889771535267551775011319158709166704941772393572615136126636813796789362018970025898911091360314312929392
    28558322911976632618735612576148623608183907921068930003582970905393764969275493002881069788697059145545652522628262215268887927630198864044716370595847479320067420551210064487239923981181090695448301323
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_30 : Nat.Prime 354534387668971838806246916468457136951299950925067097059463502306436170541728366753962410254387378636671454388515141567944904583515350251173617892425937602948927880277289287998370829801448601359762598638607801 :=
  ThreeCheck.repeatCoordinate c2_29
    0
    140757314967713715621581977643898756329154656531693469949623212710643825770511060865987161552060421998342816060677168360554074657560285780825858441825512141467641796977070273695648208291483388483349414892604374
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_31 : Nat.Prime 184392811745221154366102042076595750812627592739841430211193854887350880072771161415001828460916137281302351817625003102426670037388638590256877364791584163094413170079454361917615595394197487759847372266810941709315090929 :=
  ThreeCheck.repeatCoordinate c2_30
    143419185393161835565268886162932128391453317112902403674640739895317622332433202772129251723090966579516241267238310766647581847718919480192259989595005327372650674354217535252973543487641896779567013392533856696598199483
    113103098211478957312865327255665718988855906402008650139242135280241079879344878150380813171606353416565703569806554435273743104730122377875278767188753255692672579583047384608248135839235932791278145665913477065897576926
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_32 : Nat.Prime 35338144799724653349645991955811269260236827638219650734254457513741246762426302000539440417220734045412470516440661143941616014763559760966938456776725143626462561342374473334896135014181358778151778043456903346546864163508963 :=
  ThreeCheck.repeatCoordinate c2_31
    21875270666811765598057157564013122144939960301432332556391452053130601009138053614435017937152915848037153739290393075208454423907209764107686657056584588328733012675397756986481809713544793888229882721732381730634671669042957
    1562086051007432832366088714991818439904302259176609868701032641040243691931611172939597721580866870478567131772863852294594862914579706445405345578276134499778995972167013526988529223162941850959608415957307341805631985014480
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_33 : Nat.Prime 233125741243783538147614608932486943309782351929335035893876656218151004891726314297558688432405182497586067996959037676857289577710175663118872922055387806742313745276144850396758171162504631204540393563848769887704655174093676267 :=
  ThreeCheck.repeatCoordinate c2_32
    125388702987104325296036707430927145725298256564204840103991734435311827268719192728228951018802678525740872655330163498784107117197298836397384374875551460402266337198514194740368938473840697379112968367424994321095440641553699843
    16076425887942705409012696546440359057129710105639573991266154083389291781127143387802781079279673349833754604336342071956664297267998907155741797499472618220964056371834179226395392207460365199354780812020799172681765541977950692
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_34 : Nat.Prime 136744229937457438053693414677413959320683230045299369627928601030877018856927923638723340283103151622950108025209621610341083076019488875512754299683612393291922157756370252086476367039326675367216445989870481249433728898580342671089492304913 :=
  ThreeCheck.repeatCoordinate c2_33
    118693535771568114016185534502455384203937895856480475656093236006058586941832894636172408909856356919662720916708596155790559360927310039693253598838849174834847685387683406789726030482410920760256130934566945240893365184844285608462924281754
    62693457234730835143114429181114604460228376732907768608292517345568409317858707934872790264000227685933735714334949316863461321027780268831651866403798136702046834298126581279375348756644044907345752707850795960771305679317226113496238315882
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_35 : Nat.Prime 1462675147717482684617533203740816039189160417786248477465856969102777073458022425454474238977397011409556896481627238773300078953054373428386386477081853384171711993684398919759996175043464975107666285339194612969460999872623532293711034258561930820536397 :=
  ThreeCheck.repeatCoordinate c2_34
    830682620313246831759753300858958729553297538164331420055503443949288354112676770233885437171267900166683038932457325087667959800657086230835474699652413691108697451319230494433163408869143072568649877379086928429778429578091539170604513243931431128798433
    97030186420169015037569942422600769739888738470775719458600809333232215292776292942003399037746245946000481700055349272439221616570057085190527542149960392789815770663056809081035638589748182423705665912356534437270833053769073808506211976794500343032096
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_36 : Nat.Prime 7035686247469687294070299800609940699763003524167147643658031364269796116727735717430420569737945863924935313597202740301949089990006531748860709401051948161864526463104204476069139677981371194988292297303128432352951664267730860034549723202974007294231492589126023 :=
  ThreeCheck.repeatCoordinate c2_35
    6696921211644082628576089015379099923923923401234461196550200335983237403682078253695127932396693665489483338997738303533435317624836684576537442034612710345514012102732859984150329663090143994721364200896676569650645086324252510811673988439021368908575642604302025
    2016964748071781147860571384885620180927107265417046560570444729730967362086794578783275953529568429120916685104004696593965213389749345843796690731034588069824906120860309740302250995740676522710437090323214758490147835012379392005926086678574390416301226581378444
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_37 : Nat.Prime 2804441001747236434484689625024655790186770650161271601887577461591333123450588599869344426281678408153800800348478829738769213830887180092322938284616575401962459662639692496837489550086982619435518894780373876044730821447206625649015484223900049111381217781717071119662527 :=
  ThreeCheck.repeatCoordinate c2_36
    522565956030872550342255262405807054801335690656328931221970764394653703161826974336996262504614369377267671637500906268163583709014352485823528238102066568757874517040702981147003155043495942782120926218363861668104153381946613359547423556877099966605844160290951797164256
    1217571783331025510411845781803698699117197587918718058188208860261615151124116745089721941722382404656911200727992480871567493846216219200436362653166913114199570806034142395445035865950108146597090204387232267145380975626890578742096883558189594566579140731014819103519000
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_38 : Nat.Prime 1454239177252230892136183787955813253960603070472546973328121452671157236110188593166995074335211960791290487455790154822330871877346337841120069917214590759290711394610539716499595684027518247016349760814996159997088430995025367535115868517869764543041514719336335291519966952656326304686627 :=
  ThreeCheck.repeatCoordinate c2_37
    0
    505873343067847197075509321012729763157126808533483852557338327406134780856343727777167654356240403468679228125906180883815344053675435495048952493070788660165623172911961348429213494061568101497710433706969030486510922386194485786152930654599641119165804384529559042334746581169313632949640
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_39 : Nat.Prime 175962940447519937948478238342653403729232971527178183772702695773210025569332819773206403994560647255746148982150608733502035497158906878775528459165738957697132655446604749834552969396681046146144719975908562429413489737562791443969347895000683217271267314714790304066628782699198529810636593 :=
  ThreeCheck.repeatCoordinate c2_38
    156931934569654535691039246653008269349322917487266718651384410361080771405334799405288441719362140963134216113671293467972273697576534743762664188385978971467826225537185621186879519440230234993053564004737389677334185953312736826098402380097684727147113322757900385217532302563093746882429169
    134251803232957232309944517254700117858860919326590077725279807014855423512509140263034952224953993537046431296604174340292128756837499880454679261267787719786818455350034252972192995374793343165068091537805874136758507539292931362913198338375160421672728362235822306991313256971444430351623976
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_40 : Nat.Prime 6229296783889576562022536532520604878951670062366338938879629855768821932244707048695757724202584461781058988900824379787929990013524933972211935231224693910607644206750973659955035068094673070826296972228912434155678674406976279236372054364904982583445249593346588507721399671992613345139515875538883 :=
  ThreeCheck.repeatCoordinate c2_39
    760556543911084754812431419363572248899041047175940404925610305997720879914809426437605375190715848579962569689134636163812337649795011033983186398158963261794499678743893167239405119340881874495550124711655351575291347584832121250653471022816681798481433186756319359055159553714163687818672293567987
    508240901291913565633705803781766909408717307945446593062395986768699395428678913218205121430123929140147394166887853881608444972780129314489818466606180873982606156846650065383851258997415037838932823322781527882408580139644092437059560277776807257244978245399112646480886292930172048132451384759447
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_41 : Nat.Prime 2869588815778277058056092230541567851711027689486867300000486876821463299706424314737073252377852085362069748110138049520062316540848858166478981804253993194679594584446373402342973979065867664552676556154161802623803325169147659945516605896500454383522768166358963450208952290503963890053210017343789428175279 :=
  ThreeCheck.repeatCoordinate c2_40
    50315858117705485180463319106633614343964048453201220681654446870408307665170638407599478107280645943330280814388957785975476593693420240255983633274486558831657299314615172803124635752934398329842849116403175437153884974451153656029748433080619541767763036686955646349105814185342265331108755714368861654670
    2083023623324871124858998650323399461098625633527755446754994118326747031081217023039571427004486679886369151912807529459360694818986182175401899651669799856123721543885310454137091860838660520810759145865021178581785233853932866632557616598924574767708821477373646540318918071923414991587654513906596485534760
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_42 : Nat.Prime 6085904308989411776482985973115012263808595432639053802125432581995510366989776466575197591694015282494267659744927859287534722664695402167497286021952387879170221331850627933175781140787945590194286498309627859270785108578782153900247387742055728651661576523841121637509616254188092144352657288786952113797510179009 :=
  ThreeCheck.repeatCoordinate c2_41
    4296174271435655310519139709712557674762555202745350331739468436532086293092348256519817374000095190046396041474483943061380761796439251399653265420759506108675818476069691944122160562222916769723566811965657711486947205079411943488817651592261689872593845218501443197851378802384919762830973030985756029371654129302
    743338780456784968257086874533983549494213378666906476508705912808850023815833588284645054899672434354983853398185207571435048369910689733030530601167730340071026036760211575683298524065941801046928353730801165427535612581405508122025138792953275024943398037861720972302669769470290898132358937519808224847263842744
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_43 : Nat.Prime 4922522889970230293205792586358234304379042440204535738423565306624709261200093733142894552667368054644785713862228727665552459380390010406721722165974257587807148248037262255844570929780435084797961178979493560469910587810541497696497151481994325823164791001219150348808249642980647461406192089247787203503574340523291025501 :=
  ThreeCheck.repeatCoordinate c2_42
    4064486320140934891291093099065751586885388589062481348142583405218176957934211902049401003113681842050050929490088263376913467306990448475563592144041316880197760362497554411807156130358728038851725173910140546946811217768624796932151394363476663401316838299553635542177822073941821770483395934064869502656681302213703996012
    2716713118841114763679507129082116607774334452310068779353889863850252019816395616242109247078136317355766154351905275375214327290623373548778677333451743675259289133915892716553205813773291931449219142611437782416034710931377422482935566639242591686892854593024181809766521415250647852751579010447538529808323637247914042598
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_44 : Nat.Prime 260893713168422205539907007076986418132089249330840394136448961251109590843604967856573411291370506896173642834698122566274280347160670551556251274796635652153778878244205952602973169206352166367953181726941509717982593960922755421227311744067698325300896574923247816567765723834873618918798385400752442385450182802339260748847 :=
  ThreeCheck.repeatCoordinate c2_43
    31194326618675256800624326829209201654453082246741735064436009444967675556407393904433336580294325242277179092150426389014292172455816184803683922430788519959902689105512398293996773200934041903933253090029655858557796798869233637447766358076253816455034271126179197140483035204920254378786063402733007828320763853527057294359
    122429685352490689838585395123363031130638901153619124231970769694047645773131069803840050579416077982668819259261860472058734857097400231427655077213103554539359192736765999588277521552374620945328112762448619511013884459861009239521951430954355163364268359836371882871224502643981525551384454804642458591580013336884131550456
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_45 : Nat.Prime 1043574852673688822159628028307945672528356997323361576545795845004438363374419871426293645165482027584694571338792490265097121388642682206225005099186542608615115570097238898852212567065318897449961348743984544486985077287872813340120547623426334928391871231432223280108851570464586959270276647287981642493851964687709425602779 :=
  ThreeCheck.repeatCoordinate c2_44
    946582766431250378035961790003881554174552717454109651827321230604786379350401350125653190250537561184959616475388711738590034770808220290089990391145721342862556941748408325422668756644323825774648058813113848722917794790771235896904258218890430468956954027771633340701231984820042015520472476041729827503776864642571061185145
    699621581066986198011312272359920168883913910480738983325799951961734319950476602378382573343400502636435493794582280071107076064349793920256511053987513238271385623223115551481997636113394234434569365570133621510452199042737772961908229934464639484980614977339283268749068113580664412832190200772857417603628846246964172689559
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_46 : Nat.Prime 79311688803200350484131730151403871112155131796575479817480484220337315616455910228398317032576634096436787421748229260147381225536843847673100387538177238254748783787105263136370260843119260983056049945069942761059218499271025811179151934664912176390108447941956669571221527488380476404588270008108036139034960460980352028216969 :=
  ThreeCheck.repeatCoordinate c2_45
    70322762380412952426496546101748582646237202715426460906182322282690433285930058246520686555316475795181898522596629963154290443532062350849272337739539895148463979669242365101468094796823098972799781721343286717972909590665812681353842063539244753592625271532637356739945505060116571334496505910929711413577844957210164828225501
    19445900282079179296354363851867725158624193213677905641643135031871721493090762401966592468913360600473821276281100604994864760795867779972829933435134500858993532411770412702300826740410422035939140156498611876789205098586438317116496499683669141079691659149863053269561950083536759303142451855639319313449309509815756069586416
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_47 : Nat.Prime 9977406406546475127685896962328369264311688860097473735689574223413739067347057067481086634383971907923408939379768731766848290656092453658239797424182932125408246008231148700885754473472718560197273443901286604310863416215166497740661987261224845384882487716047618234470156269495669856531482377479842412863406690245004999838525070089903 :=
  ThreeCheck.repeatCoordinate c2_46
    9309946650823191033086558024681427148977239966203291603606509458013071391664153523465179483086087501850498273506834771262992040589369188881163293075347603591800826427759864700653031781568611114975747209063668062423234065278567410500477989234940671619523435899732744854395296072358061921313350126925295098265011048566845460639435131141146
    9239003563384245624702408965843409517799777224802158907242205993053293319289857604550260097618108303039896249580624268480383026751599254179614980429810590887595263323403132294846859297231911850203393349427927318552803315383340961327659660671473932120294284239771760077620278078974448585372078914787387855802740478585609861685031637238312
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_48 : Nat.Prime 2803830793554877347432035392559593673918342180086871874256012769115282125227735282989400003821315017620820533326623849463656172943593789142131231392549039220017974476741104020630742213267354111450442182218123319670071788387094511981486928222949156996928590840234018387528096836382142192704109745986155002495219029895299830665358740527912409541 :=
  ThreeCheck.repeatCoordinate c2_47
    692216690097165542364277504852372950888241154755504956260255300898439694986356764671350826433479457951550572147583002486410629224338404707021379399989930161015601581605004086329710889575792864422366442881547659256075223613108583560304993181837837548142570626217030624765485544597438253943919471557683139642914413940789030950270621553245755524
    2520875568789493595577790927128076925127517576488781896581356505923765987044438721463862360475287724327893390278937243066286888086861848655614944769027265997341197765995176355021839917041122333796913153995923119786421502675491667121197045440418368523492755884192816479334581881656773887671904657157365990790468800140165392353905273058241041001
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_49 : Nat.Prime 1003799462400581639154142990890260131199505683892900999702395131470962153652781508663035095368068989458429959136264604346483546475536012450774402150846481531158635042418082649677642700125911954042371967965015048931035194239881855053366016426235241643684800157347472810639790859484331122607621275619271845338121581966855198675397355392466173566100679 :=
  ThreeCheck.repeatCoordinate c2_48
    568038214618649028511701017935759886844204268789609663089627120335577875835002693411142829242671568832831137080263712139239500436612266018661796327040405805838152949723605061654685467816018980364589402235998706847334913083973631883664121502734878946635171182238547319896533891679509799741677859368536021355503633066007210002925661386147576466982148
    396919098650601675227110069075789703072495826153188250037426885717145340624560776636269269728314403406131065795350487011666306916652766634044725878123600287291785474855839767303436164053689928080156804313040118246007217807575770817441612997975229500934255807149440431376539339376639791868068130899900730233207208453839145032350591751671257522925885
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_50 : Nat.Prime 36136780646420939009549147672049364723182204620144435989286224732954637531500134311869263433250483620503478528905525756473407673119296448227878477430473335121710861527050975398989473005718694376810093552226787256898157150221454894626770871210722732932376089277151938665570225709528782605458113287167153182685800049008699289940376197539857259275607579 :=
  ThreeCheck.repeatCoordinate c2_49
    5181046872963021857138946085880358645474530705448766373320511647711368612381597589196792285739000207502435809769985404653843787017329167086830405847381017731565302217637784891428315534541618342921055430844354209167699693101697568044075975648638731000811216502725669153729466603191822116163514768348674754174047537642444229269512923097205778089112619
    10239169955202733908652448655441954544865233917710326207653391758364435571335305918773376991110389167881211248946444745689329210319639398960922308667541573443977560007330604304761854162101171198377539200393780460820258125512781276469809218827496149266659659044190435954764188704491692930711084920825885904347827791059752900413433359128097273391703039
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_51 : Nat.Prime 574351920615065805900020548842743698616984465622199481348469055819825872546557842730285678971826400583034043154031570245061254024069013706330598236695734868904171985686211658427687152754380215031730692301156207227024687729866370287162609816754976957934652812396713501224671398778731142546052608394315780090704429925708262205575746236921106836128432484594289 :=
  ThreeCheck.repeatCoordinate c2_50
    201006941618765807039252352889690983762605250356803759210436717266951688976055432935583582299080530410189948060606275021628971040794310396790584455062802168528109074575362849903314849614832371818670293116727649599615582395783420604767182164922417718205676518833994945901071247525407220699474434174266077223922285010009154324079244879318833691726881014681906
    559209225993359529817090612431326179365259278733443993232049573991148566607295118689438309530788823429407588598568283144263358032409917339791732595674203356753337475312715335555077029141503113297623890005530967018648193451457002473172621202608683329368845349790562591868819068934103620817134567906434162774598148366498855835927817894528865967919704726629951
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_52 : Nat.Prime 241802158578942704283908651062795097117750460026945981647705472500146692342100851789450270847138914645457332167847291073170787944133054770365181857648904379808656405973895108198056471722336911795279985194279693262614113400474086657684251349647527356889493956064468489012433357982196469315654501310418590746366659128448321126329901594900331339075044065990924443 :=
  ThreeCheck.repeatCoordinate c2_51
    98804335673690424292394366503235262251180714429812133056024644779025365000866763353583126123888473619416773798080519901002313295427920190501716844374982459039540613773801491440563094964720784122869963638932816775316237419231588955679130080165929163203285525880908731039553494006776848126256031061824156841690898756749031951368654617576016673444038067503688416
    178547874830163482693009424133437961298344308803243461255669868300833456407562498616366886659096534767725795476403437432028258569952450734510895352693557320796694700581397862748845492655404067686881438737906478897555770397201233947384221107540753594091753075401477025437642873496268858325640180566830634186732435126974937497627854031054784630587664236463406908
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_53 : Nat.Prime 19483471486921388391137730015890019579942178043301689970396364717800401184749775649092266037348115788265358821395685942194664294659585297334898600590589507320009878862053086661218266419429042569919434492469826716636784463600808195127248639426381399854703687309603227388633581293590509124633043792850046997723075200256070800779556160509465619488176692247249316173360156457 :=
  ThreeCheck.repeatCoordinate c2_52
    13814943126020664720547449986903022807573785292041933240944496822501602557037276596973381033266154070445677649131912609850788548946083329409893186393679203165584531705853512438391861665397142310108464777945368024834011457196616283445593555886191395554587557177898069636335513153484857184674234826741114433071454376681572820071777712295354960038673491006070096192989128767
    19201907946073683775558642025410277852948508726959941296487627597534013710775885578979355372255857249388144904177949175905912812901574460484566380940787181818838547022059371897029147739087669375884143959850305669429244512960181405543831656872214277914577785043101708194528040423730377736276092759685439394472524155092564266902648391247717938684765544147306525471536035780
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_54 : Nat.Prime 127529756773207406030463900202762110888857918995955164210375535344412982570049034681360271154789089247772361220588322314422268776818232551837785414146253573638844298817931785659411481799871327543990786133523020403549510446626389696731758769143509454000568453833846631553279415253297650577237615650292952791960209323934900824002987578360537844177547277246516103728069220779774660092453 :=
  ThreeCheck.repeatCoordinate c2_53
    99865647551121080058933348476950243352658798701833991034202953870819759358736655942976607792180696759182782762348957137661537022764470893936765120357927042099237986550920177625010426073911697340165464514608202151276765465949457106175320103405234884378240816387115804272304150830236746084027534905044392386868205431552117982960667394444510823408416670355216033026747268634137978741115
    107752734469392725188034604667700955180916998618107051257926944210444830793772885967805354520385469103137535870073550299169679021610513864154594524157026474001438343920282045219535671012138785198770979262295825992932893063864623309998428594094767215321967865962710179151916430449579806725281806873234167768733063602351944883655127237166249599667662204778702714314179090883194210219149
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_55 : Nat.Prime 46930950492540325419210715274616456807099714190511500429418197006743977585778044762740579784962384843180228929176502611707394909869109579076305032405821315099094701964998897122663425302352648548191046513265033156716522979739908672370341516526734215948075596375053383956185264620164352188624876219618075924891706831738463199095171274503822525917617404812299663505084968485866744259171481 :=
  ThreeCheck.repeatCoordinate c2_54
    23773457441537795745501644196503860024091925938956681132902320671733603881809196957836412077335422324123242545645909559694412571283437588166259081092693395505013051597320817632221056016147246413940836773958339156213945831607733113614110188091896563209065378236091932051252987847120859676147644678516192162853160715460185286617944626409984815099520426888534431293602752394487207007166654
    40204072098455994881490284038711473528330313962762306058831561483576152131649247457593957838259961824291974037030425763167513803309644389511936475628494131681648595367587562099383142215588887618306166126430678836452289778187997579722488952060264425072439338594311484135194935533949077296626627725653444306750649104430470353370627356633196750905865256102561932126320980089609945253742039
    (by decide +kernel)

-- Case 3, k = 392, c = 7, j = 324, smaller prime 113.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_0 : Nat.Prime 110921213527669 :=
  terminalPrime _ [(110921213527669, 6, [(2, 2), (3, 2), (331, 1), (21803, 1), (426941, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_1 : Nat.Prime 6800177068456068078163 :=
  ThreeCheck.repeatCoordinate c3_0
    0
    5255937393750338556695
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_2 : Nat.Prime 41112900830234906605476384265933 :=
  ThreeCheck.repeatCoordinate c3_1
    0
    18710552607601475036467515134285
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_3 : Nat.Prime 127586669287957863326679123346628451299299 :=
  ThreeCheck.repeatCoordinate c3_2
    87023951227282643138593278133020588603241
    99650113519084389728140050928447247961545
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_4 : Nat.Prime 1829169122260610452040468538403006944559909697203 :=
  ThreeCheck.repeatCoordinate c3_3
    0
    1605820022866071676253888033590582068776365040289
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_5 : Nat.Prime 147621264842920305921473972229252574690774083601090729 :=
  ThreeCheck.repeatCoordinate c3_4
    0
    44462093498748775625365223842858475794475539616057928
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_6 : Nat.Prime 732349094885727637676432376177998945754840177877847079391 :=
  ThreeCheck.repeatCoordinate c3_5
    391275423748206116120453092585178496323111243947639443985
    146990795065208476707527720639207543310872311023274797561
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_7 : Nat.Prime 163313848159517263201844419888497683456999638310573736044117 :=
  ThreeCheck.repeatCoordinate c3_6
    77927679070704712461937577203613863818820754666657736642470
    100413462893977400973729734921269957430674304642132016338639
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_8 : Nat.Prime 1633138481595172632018444198882599782830732995548071819995653 :=
  ThreeCheck.repeatCoordinate c3_7
    476477808196233337177398346072959394093607378273033337228652
    1614741696011953581247000255932954916322712003434659601880912
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_9 : Nat.Prime 423829824642338319186606213874963346262551349052315778004514169940230551 :=
  ThreeCheck.repeatCoordinate c3_8
    0
    62718188572743581201750411555853632849196287930827299111974681142175256
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_10 : Nat.Prime 11734523322317953021452701381080386635432420424951340516959635791552726680415113637 :=
  ThreeCheck.repeatCoordinate c3_9
    0
    2908717900356646975153470556519551811734526898017310474895082352940278822236802759
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_11 : Nat.Prime 31739822329103346401985701250244013246623362433107234048527712337082440480406088367694409931 :=
  ThreeCheck.repeatCoordinate c3_10
    0
    4267376294500182243716658916744168733119558092162739046180109507566144546400992274758821536
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_12 : Nat.Prime 1516243052483595960969258934425406756804444646789722370831238778873382090813614091899409382261011 :=
  ThreeCheck.repeatCoordinate c3_11
    1352403314071977827142981743729269605524224969540254691794639336300253986857666177207326503876992
    862280603790638738869919971289392643520733364368648036316858212307775206724874557062424803297052
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_13 : Nat.Prime 13646187472352363648723330409828660811240001821101298650656959306760374791927563984124641878452571 :=
  ThreeCheck.repeatCoordinate c3_12
    6550719214469152519094086446948382695201949009684255110609936986334063707138137049212539115266811
    1177629017158481286670144358392187455879669270633650472550520879929636588257932966197718422678683
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_14 : Nat.Prime 2477038103552009456984488590215481858172990834136886098926454146352513781645239977365506655509094591795000077 :=
  ThreeCheck.repeatCoordinate c3_13
    1422188883709889632167399056932250093902207237111259552013641009285341578945868726119425935222799048308559999
    870233255193678414985590998273795153947292543532563842171331685594773958564128597043845766365954480381552239
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_15 : Nat.Prime 2759420447356938535080720289500046790004711789228491114206499925849283871007813313247257995459633617079724906613 :=
  ThreeCheck.repeatCoordinate c3_14
    505251659536666447329620008672534923148163097435222040390165199170568798496132723504698027371965694038337674784
    907885255260365603596375615171759272968799422527452963390948818925210615706469869833612541504878498327029518343
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_16 : Nat.Prime 14958818245121963798672584689379753648615542609407650330110842644020174395544941764826013920808908432234618877151691 :=
  ThreeCheck.repeatCoordinate c3_15
    2430125650220248813467641159635805324520889024966022265922270400806612551515187514943808250888409132703060389634729
    4973967085187545988325825898969301795858689429940741203134186897617004654072928429391887982070802812661569011432961
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_17 : Nat.Prime 23365674098880507453526577284811175199137477555894749815633145857843333170904571920880103866915497426279057293117088469353 :=
  ThreeCheck.repeatCoordinate c3_16
    9969536212879197724881513791549215845678183856980891004751335346075444739532603025160560409364715117460298259906003842330
    14027873599705414919857592208318810136708200304567629432872418957062658308210488023790384657955180291011825855914876400483
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_18 : Nat.Prime 80542693633894250978693695282762931092537240284002109141477866685124379725091316183684813547979577863308299509824547483936476039 :=
  ThreeCheck.repeatCoordinate c3_17
    0
    41919293918997726913881496480212092683079664320000247475320355129206766352627659347972517842220720332111676315548897155797509106
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_19 : Nat.Prime 421776845447031653523893171336052195622168299306660922720939958364311416951118804170416992026682262737139468796482506082968567520748271641 :=
  ThreeCheck.repeatCoordinate c3_18
    132187101169444899390793724431845508236937815088999326990562377137199965329339868258847846421483023118153874547799944500838036288896937883
    4632908671976312873691911533549399944540377232668428322536547297693197881988508138205369004368204740009088830354065038310270018745008397
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_20 : Nat.Prime 2952437918129221574667252199352365369355178095146626459046579708550178690469975782587371807173684246444375736063707379934319768356388252457 :=
  ThreeCheck.repeatCoordinate c3_19
    0
    1783935558050089380435154420063022529722336976290611862122193593179561632609024259026780181696675843519762996199997721575500089593856954166
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_21 : Nat.Prime 103934376788111174170853812448581382860873398965637176575170840822121085407968848762672651444088440486080824752449372929658423912837199900649179281 :=
  ThreeCheck.repeatCoordinate c3_20
    0
    2321351828019317709821957297928974511398140798469339859314737315963722818361020774434060761204412833133046629137458734336182845294848951167306565
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_22 : Nat.Prime 3125822567985811951886928471831928142242881776148803538214216833388416414694703787696280740373773627796629128583435628728735005667861205163993131992561371708285197795519 :=
  ThreeCheck.repeatCoordinate c3_21
    356297343020476633222486277568000179401891839720434006102574713212046394944054430667908003229438434972027018306959234764241390502429827213126892135846271325671736165649
    1490563139183331203781776291959895708918531942586260839543150805259225955622266726056932261758415976262374286800456394957527137810673447192581469231382546082028572192673
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_23 : Nat.Prime 49242967784488991122681772034636878677421889077383119866022100949118256995783729673963490852901401638223157628996305576093261777465880652531205055134562734610996322445092317159 :=
  ThreeCheck.repeatCoordinate c3_22
    0
    37729019554746930890124133477265076122429511439444374557924732459356518585374880868135511814542969459944993069184405433428366921854169114163832928303797979330793210859643223590
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_24 : Nat.Prime 20835426968948225674885855237536560317537610348393090445660189070522289439517567008394015388437574596693601232564910727350348410220501207563600937451462863233845560654033285918070369400263 :=
  ThreeCheck.repeatCoordinate c3_23
    9022591562084917289112341953565190722000069863494695592172342802591902579566050166744131609409536176612167122986496543875649286366674588293935189719726421417782950332284164740705672734133
    7194438549817375146432065230871107864170804875737066915022996778101847034993972498256438397851438230358713789979017310850677609114157646700128273434946395718342035967833472574538931288389
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_25 : Nat.Prime 1130802211327929437360815115371294090014855238394076314198018615754287881909987769160052833665472624514071898722299706818650213124510678461685617884486023752606719780365026381819684907594475641311 :=
  ThreeCheck.repeatCoordinate c3_24
    901910328260057504457911276941995181919944613522515279881165249050467755469187549858289152197218614214045228529867683627636335648990779157838219690937167214981322474428543245897230382615091421028
    835023644756802369165457545396604937950022843144560577789823264217536733924566823867970432278169087492478722826405436689653874340288956316849893368045182151553240517839277264110918591285424981146
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_26 : Nat.Prime 7915615479295506061525705807599058630103986668758534199386130310280015173369914384120369835658308549520274673426484003904851290294730780809258842161877234566238717069469508966805682662318971649877 :=
  ThreeCheck.repeatCoordinate c3_25
    1099959018687374819464384301123474445879257869198509113068865558106912049796418923100796641764267615082834614621690324410767396628295823055832522843505020270553820360457220236367201954205870664459
    7822381871259405116396554290141007124411557870394624732713092783724439300763702203288200567175087296683219477952340828192647071882670841899698182653103403891668894068067526395861853682739800054691
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_27 : Nat.Prime 1587503113431251016970238135253863727035424160032649136360331301141794168835122906980888368167275678069495697332041067588078179609412347581543503426646098428320531122499028428132259123949140814451556308575353381 :=
  ThreeCheck.repeatCoordinate c3_26
    0
    1268379937160012087579918275408061595273641495715327808442237009771988093259955945779949918011589954897570631248333547737872497211011801981511956008708198857588688836179346305272250181407818047859293439417107920
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_28 : Nat.Prime 228600448334100146443714291476556376693101079044701475635887707364418360312257698605247925016087697642007379980401969064311283949366748406373241482082066851215676843704034467560975510477741030869239888732403902293 :=
  ThreeCheck.repeatCoordinate c3_27
    0
    12422088426549408612597852978227815754402529808220542786908631567453037332469190417847920438909657167259526850037742781362937295094328208591087509180934636258888464648928302958440064788266074704453882648457496403
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_29 : Nat.Prime 98684527541347692218287022487514622254644804812807180017256364392145761963198525910899476750194898195078165851048459929465292223710138958559776689831132398928879552392343913458613589748817494622814190208603754559520757 :=
  ThreeCheck.repeatCoordinate c3_28
    6250339591933093025821313156920910009838482050506505906262136891046976458587589142951900632123365736197490829793345087640231204238129257950861152714684513676665946916573845714193699804416098965875320442475212157168937
    19065290571832736439083983858647893179716931097396430409584017684299040198910619051496323163177403107340803070407942942442369009449718396937536733678485210640851119443870922709546731644755321155310909923511917071426602
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_30 : Nat.Prime 6699478231988275017512007837264524823108298710225426034176537097759316039086563856892687002907230215144976969851312540212114563177258665707656596252695339495109874531546337029875676410335884968477886751131948820174461411760107 :=
  ThreeCheck.repeatCoordinate c3_29
    1375699068655157174181714351958591365598161174111341611151209847517753033437980441884497958933410859329817117771633913483843684683385530392625658626645986244613602241130890635304474393589159515625414326708013780897425532600974
    3098868647067981140862490892162375791833380316686969011264522773711183722441175979819959803399108285774843079264521167146868541294510281687228273298197062892141919279700261779662118262980093441721385094744286991211813623502876
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_31 : Nat.Prime 151079367919024637293947360059234536343968230595767088482191614293130875396313393145508036297855797101029469235551568813753362729331370749298232747651243427934848136698851847974234191889624504585698517232651558715800583696480970341236069 :=
  ThreeCheck.repeatCoordinate c3_30
    54318893226003538150520130506957331675200586525659364565587309075666640147153587330509774379674867565601806367087060571236963610085560293503332952352080456538070428973965099158518352033653073002109483557289957094026139404403374592099219
    51618899125221597764485665659873559081764949092769840621358708795734697342834302632147309221816960983434362083403785743959046526787970206148577315428162766533430423473096856105310089820713935797864877387681295763362666907281736011618930
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_32 : Nat.Prime 1079915321885188107377135729703408465786684912298543148470705658967299497332848134204091443457073237678158646095722613878643758031882291851172081038392684782810829150211190151025740717889432754436350374537242928720161431748533072072701059077 :=
  ThreeCheck.repeatCoordinate c3_31
    735497600198867651439607264418436583738704473426764188142901013318611691117437898347365953396999045698196852308713611844295412869982013977779780682992614714387290632068805708520874022331303943419733124112489696494251721810686162382111578179
    543172680006574320587994271611631203857376944441920192498254019217878576693487614727816286002585765361731960567051849648414548949806536924369257144177210742144247775562179997044138362554284094176013901956957298393758339102488438890823920915
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_33 : Nat.Prime 2465163742049550529857868061351699234372965543330551789653721694539695319942591084176779293454312448430964511471257648160110352857748961093702158656167346389766641473116801935830913451731129882094058962676985984971089677046755948652403289927579971 :=
  ThreeCheck.repeatCoordinate c3_32
    727876232408221812274014504952148206754615315125656180631476400324300453412248680754645761175513840393948258731238330763469756329453379102592253206629135745911656031087339145467525079919696828082219479295721939902188160928780786316247173856496300
    1343210232309927388220421912492306756556299101984998780577315593614723494857039077321748609313927289192602679603641428215148159571094149577706705745113855274970677099851024347356988955024149363040688800749318430201590227104952472874845981108819464
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_34 : Nat.Prime 6213884010981976930501071149151878522700778039831368624040763893548930119682250608880555675865829393886066762846346786048930640638748514380918480081848395043602898015430779227040641564973560241092568470063741674103762082303874680646534525577228486854439 :=
  ThreeCheck.repeatCoordinate c3_33
    2214289034849731970766944295857664959944305351090690051540288603551271496047395709276132802162164623962788822465770354361130653986417243646458017176418487659496929173676708000838478536530737565200828815487818593599805188399983819092527386267391816228159
    2628403821456424416128888085578930655059890459332558508139579649282807126995022459736650446019266399559863065260214693165157918726753798454517529097910602031487976826586341802099188792525399676847186671891712173183799102941145941250200483056341554351821
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_35 : Nat.Prime 11943085069107359660423058748669910520630895392555890495406348203401043690029285670268428009014124095049020318190678522786044691209039657683338330714873898907887824328525946508124628658875076545204718133645945709380489480010461289960756044933830610687368699 :=
  ThreeCheck.repeatCoordinate c3_34
    5664461209871952334276135782993160332936274016605020232526908212433506040172591851938699117206721111576158533186776396636216581675162116160213455529463459458270182482206615341036313181096173354562735514070656118195584903864326763430061532484923162418141949
    4324488183189083660712367903642955886457206182465845022561946557024842122429326674237560125947746701116774779078994467949301229349616248194042960420067994190082290678482230274853809961980250482410377280172699813757152837272555241874818800986274165053023
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_36 : Nat.Prime 1516432724311587453857289530336584226547154163281318389531005559345537726964877655855203467074872128067532828014046340018684440636390179380425734671613989734408495388027430815148023372213967638170807919840886729251477468264304251044683658521083934873525918994348574181219 :=
  ThreeCheck.repeatCoordinate c3_35
    304328944019260093943915376917630666366526206072367527027479996898923291276847604696789926682834086535350937368042870110158219391855898117574791685101057879573610975357412577050369804660259771390980518548761875129492959646715665482245975572390639207921880822300744458777
    618470319380313456459899920096939881574602398477334251672970662715869831003612668913697392352732725592683894143744941574654784120212441125015110171285271509144275952706400997888072599957271614024932642678407065497567411768058417461728404025175210729559393534659937293201
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_37 : Nat.Prime 4897869992219745793513902896182907319469213557145759592724015505323617740448554722154907055577748261347877496446383766319112044029021872399379449681843484280673494549253022212911166982541838152047171139613077891031780810584417774304753827214679534144771689101053313082894053942529 :=
  ThreeCheck.repeatCoordinate c3_36
    1057661334977377591118872129286099030998528813750912119126280498068030033343116876901698137293620436542147397884395364666403424704717062449071482687431854356667025728599546053794538967871919909529040084536677265329079185608635015018073242475775471775973882840991214325309845659850
    1767065131584474705494348831916963305679784741125414368060345342321654840504332088365772551753008848976270070020765834925599402683862153140485751710912698045746733744680680834671404140198825326465089493317032990463326417193976669450404675130276100453059719347417543982596768671959
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_38 : Nat.Prime 1116714358226102040921169860329702868838980691029233187141075535213784844822270476651318808671726603587316069189775498720757546038616986907056460129161773540991157575065032133982105186791883791643139034612679567478139374669550772398870598134498418956600465293896719361598710721507729 :=
  ThreeCheck.repeatCoordinate c3_37
    0
    1116384761734271262649173377327237296527821753632345038333947978481471268343563492598703356011963891172765126162989502693848900982113360907330488025541506277506083352224527673966002878529651693648974051497692075381773031253599307082368886608108360276481314033371132982967978481716438
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_39 : Nat.Prime 241210301376838040838972689831215819669219829262314368422472315606177526481610422956684862673092946374860270944991507723683629944341269171924167505931934179961687156114596651124550822446596893825822658564147064689138653107869783828585686437906112031989486042203830603306709295926495449 :=
  ThreeCheck.repeatCoordinate c3_38
    85513079565157002947157542784195145337554501222261720034040870593573380859359005700877589423467818908644429031987242723194216160442937776378940288876582269377827292743238758925358138332571059011211970782613857418894487613597532463715652906405800550870414039401434535519854760323034405
    19885820412413722692972681323322254132342465872052206568027206488634751363341576566505224084451602599520005628476247703932640652236879094646773990833840486514205714077388771023926707697147547851438290242560510966647198312996619413894617846049408189570985710639454867055574659329042539
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_40 : Nat.Prime 814325977448205225872371800870184607203286143589573307794266537486455329401916787901768096384361786961528274710291330075155934692096124724415987772105411155799555388729550549607484845619137223182247654200053644773852376226008341452945021033406468726149803701936313273576881909113155643539 :=
  ThreeCheck.repeatCoordinate c3_39
    288952181317829945799042908981524594988493460913683288057640425242166598819058976457014047075672827498559334515898488680273349658753434320701662384186411490037565071632948520303718122152528524747613993301441027025835864153366911359653325371729890665435538460492638685184715608861513366645
    6919589803048003595619931303556138747218054450842226910855435659399660446897122087804831968534671218659520259664162153046940928662504475918493564694114699326590122324563566601596411493633863622554521961001206573092675598735713247956768214680328279827904694328043995000146652686136695031
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_41 : Nat.Prime 4426676013408443607842213109530323524757063476552920501169632897776371170628819659034011371945390673922867701325143670288547660986234534001925309660526085233442266364361017836591039024768365507568188624962483381315201354847233341975637206639862619266124503058061971156039031975135665733625333 :=
  ThreeCheck.repeatCoordinate c3_40
    2018786505526587888856253684870589701277933960687665935262315086648919186813195119066810789455336328295804231294462017137895374200198324207394682665802900974936797334564620866072833264977950278715454463987337929967476179629436651819592643958696446957369773606259513198117340869708356545557990
    146774053214251290398034850057583913637482351576225346719348006223474674988011253079986451050813359557827877370269733137121771915831461496212094905833713029429744785264841287071344964706987474133843158757563927862889962970109428219562910949758613826106706120808678517590257527791318076624896
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_42 : Nat.Prime 72110552258423546371749651554248970218292564033047074964053319904777086369543472245664045248990414078203514854586590389000441397465760558891363294353001233907197226126585920596166577416295323349409301125069103443058552340417646367107598904673090645792908467314496609291384553281744609059559850033 :=
  ThreeCheck.repeatCoordinate c3_41
    52750061375011795114228752433741516606831740113882127878023414619286843875257888476459719800749045060569923719147197224867587578774174262324780203040258257195741045851421618685860286484128045101961639192977426118769985778993304400141480261717420708037550201839703819093200676870476190666172912823
    8310602558206550569913952564787029912749571226061626554116720194317656066903905169251407647685804904668311250173008574977740102842861931688167633166805068633211557900322597067311873735064627768833709626904073314647539511444138461069985208276060505207172533040479072862473975432423255958272952354
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_43 : Nat.Prime 770450292748189121146102698013228789939377088525855552648261609657864789370043466214666678205222743256955218021823082165025783815578717797425430350032742974408465541670875776321165931423293913826401379472016521493845643578788696781088967155916267814609328980773706371396427791692923445640308057630742829755809 :=
  ThreeCheck.repeatCoordinate c3_42
    768938582827935246845045703522969710139964987278684697452240697186928339337268714057813572775508651360854498674931949539727089386649574895789901037570975558413020098447798036287620886633143840988851774122953016733832986757640212104018169126505967812314677036212883357487424349008374034755733468004782158838221
    695714078414740305394516999399531267026609615774187078558950543532837345549748949416698648866018390468909687181158457532806783940943170736043094448361711107345160243906516480112148887753305829607137183516215776393578263465057003369418317307078905868202072877624638803530112147994360472148321075062368130111660
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_44 : Nat.Prime 55150372855500873669880323329182943241440490750857792169667862542529277352686451398578270159286254407819368416438139867536875657086755777375307155316043807584752643315994101894327029473169148933887664482875368782679135766430891567000499065531172095520892351493078254201099938443048451470178125793979321969647791501 :=
  ThreeCheck.repeatCoordinate c3_43
    36610185427847649585066592375831112719205108949876381254437639512811904088191769269310694863256078708062618920348319768086583109742345837816205213007702725867548347456431960735701728762872200458105714719381932010425917775864754232955610597613604933627481060883759788772003749301920935019415985110378096678749058406
    48737082092725273182771847453973034529903473299900660603011444290819581263724034091755914726673341584630836925671446253049598243819218665305430759228833717824543193199088526555065140166259495649956736909060217704799993732620218518499541936378844618486613121754709564324020959642316902312655196202965412620790069872
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_45 : Nat.Prime 89715758741940335240730476215101694552126835447976411696422856055334416874927979439734403825078595785411341932703911153235877401414565787333726164296063631900880942507194418705643531589534390342758957858580446880274293314364117114622890733123184183354793531497725292171287129868517598048655778114548262328263016859319181 :=
  ThreeCheck.repeatCoordinate c3_44
    29956897538556932804300914997385912686077042401768877588193795986922430585712530007766474594516742681775475279340422364097732936710046761944231533164832000573786854836045107927617964523933009882348817016325556233659274289313640241013472947737785752333182056777198676425255504896542138043445828331111941989607191149425590
    33601710639319493431243443971238701501042003721115794087063130783720097761985616845951594768244482753770599958077345306317913776629390570883349130378635561827978095304113595431841092990146745178834438932252674520431980826149821976262179546735606026425607140519855521540677680199392477337805328395059924309603730296139448
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_46 : Nat.Prime 581896411200225014371377868731149590865094654715575006262998644374899027850782874646117343209459772264177963775517567739887900825574873696646547901624268716509115316236835254848472654589528332052766296385839804131616872712705436854315944643980944000638991784862471956555293877800531555013192615974894084351907099233551909529 :=
  ThreeCheck.repeatCoordinate c3_45
    202366873148376723733395733323953672906845207530306192329447437439904942657355428274787700917611412332932407482869162964261084165167617617155362734469234988783730777124767629129985702695547730981683109571496889391053365981345728216303067331405734857899584110477393476114984425296979140798235095481295132841352786101303968196
    174584385847489585909697137074980777679344729501047072179981268457923379949949441638451022512012592998264790388645224017297953147283360620646963029011726664081423909465943910521573137498614895769039480745890393505309961920364180435266494246196414099263125424478244997109747943355482984954364963982288005766595055231238220429
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_47 : Nat.Prime 29196652431971290096083884563585430721656124300353975939245956981510558722413030735368937695534644073355129332436593961348875423923219287729240540963997682850844861330337860498058829334116325973738566438416516902819739533311971215983935484098649988831610988631256780076894082245718288520886195542547464021760191878020648483045171 :=
  ThreeCheck.repeatCoordinate c3_46
    21574718290812652033082678312954309952359262612604250604999887134985733590026514941430633053190723377264602397675118775867259538071333555071412239636560318874003828070882623805855545823229414682496457393318447642634634101134211482510142502615528111104845862081449199770146669466225680923906241623664807138729950847896961806695803
    13232666626723549600260958249797657048582250160995200182463041003778944931644693300009196262935942179274810806557466417181539967871918821834507404100070556868767530269763323265521772528034187722356327686161795015604295782513738618605053036321882237349440271310151365584342093039980699482308491572281758229967301418014604221508987
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_48 : Nat.Prime 838676760773618505139019192477447856022644336140097994252434038889588950357186549176546272198002204471533425587174405199142581439736866361951207463244929839658803726200249864467526429328065496861581073831867301378889179906791039437378511426654964717821599805958484275232231082504952982610936395491460825708074250616028793832506068104681 :=
  ThreeCheck.repeatCoordinate c3_47
    812684369956223168329239247966417131239549972023785913454572218442110094096483250767609654652378269596440907592944801365004490225405167219982093081031787719763083498314166364966544355944724900069051666362349494275839359983444275119646253947671270872397524366337018723969278269137033517867379262909235969666654194652880756936936230040481
    732700188930098470969902833529301679473354840292149464467834773853797070251936013434624668492900033762781541450780309279503301317801997589847162118665284559484507026023244344360414423459966637112718672823673033071753840252600112700211358868807086931129921061633492643226319988774501858295658832103841184613299922486293917798198862207580
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_49 : Nat.Prime 42567877669825780846836058133385343380285335925126813796276542077879976764329360490004782591681799890157150549102624110287680863555284389067195486004459658941722241927019956088612532335134409013813261568377825997185162706972148021596484550497551694933399133587611254786979580547612975253597853730879813927032663183233029386439821475758759827 :=
  ThreeCheck.repeatCoordinate c3_48
    42301362537578017197423826188610665360298722792920433555637101304377512811728377913302885901384487359323275441088877184707328987630445077859972316943598333940980244823897873403307591049097478830028670341308354135528624138430092782119572270921868183029058176803692794401226193433068775763298434569844513731047398953560888941554526218832426212
    9700380020036806040711879704772895266015514659166781650721470824114061320654572096167083024529972240063710357314893519256781649522817276340442179450738198335806635072234201672009826462407899585640098511927068317781195083954395418577913908509768214794287647147161102635812569792343520840671561986333347970646414103476470107268077108798638533
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_50 : Nat.Prime 101882086118594033356159962044618881002405063859206291520449664638824170027676184384858916669278994902501794595673867853434866241875808322646592877789531761090094838994855344480555737026175488928539707885668276212882783478826626829964789609878714554266513953498365621932745139995981881161905987800689250975732405755428012383237010904981028824785327 :=
  ThreeCheck.repeatCoordinate c3_49
    23285103256690283550262394082225886573385158696632360942054714485938952772895339480052907264586727422545345522061577141097309267407430625059407580595041061376442414968631111793122089767424003271394016683802721954365736061548521433897942572159474220528718917205511875788053753616550094867552977965461590644869463186862643250979521899915608185959637
    40667425740069850824906443464067530170763373033320543922135064948649846263446004501232616531459920871785609695321427621767404580098915747588845069505502697371258144328891660711284354596885407808025755803149017104848395555265458649225997557729734577921897750634418167298874020061329362921317074730779986655155438107801575413824015920667793012471754
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_51 : Nat.Prime 1018820861185940333561599620446188810024050638592062915204496646388241700276761843848589166692789949025017945956738678534348662418758083226465928777895317610900948389948553443097542746836650047289430137483493777162579637745633608596241947328652291767090674600640763806335946114854504544720212059310442813875918337309451657046448148300456599196849761 :=
  ThreeCheck.repeatCoordinate c3_50
    766893695163305832008939989989122168333839169002111548028338804165026731608172215834769854522887771793098189436650212036540658877827359973686222549890789063436420258167675662608071875850698049474029491631595377558242806754080788097261918837075012809775116705443426403744244529541760412568919950114956808796432190084172683647030573026574023637754556
    871457943972892388980944930366095666653637414642901535863971569905050228335277477777985057054884193037310608078724818438594421747037586247870319916280716491211949907163235530117717617500831001733576317084755353734247136687988380338834805164164638558156067806412265761969687131595609086750859194704481702636141408423913788039923854554590888462829497
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_52 : Nat.Prime 1371973061295178969165806161264417646861066114496512749196282884905836963144657803068471869988157746940623532543693759092961369413175912769422746283375839039013777434932309595869719600778297057261344881555338101371174225693662840885908683377769890442438791280714057445428906438623116807148582323734030448602195078482341305684180653137378096919113046329121597503 :=
  ThreeCheck.repeatCoordinate c3_51
    1051480546305834829480951398633255129431953762732217836041788753951131428637135580391878034386376897300362802893441957001461588599902349569953664779472746560953924127853959288860816360518565943041405271791821807487468440381799451647701917653964595014167227620122552174310009075839815272011280014667882929183741499690545783101584497609662153524961073874022350459
    529646086623649012894771594148678863953074761313638470136305001810253835245365292801579767216843906902704674222723805203896395449198615186490210864716704910082920230396448452598803625613142204556834832960623772749163184922745345393695057588253292214431019399565417918656011922657486992611760451642991036144203076785668594744488478719792140069536063447001805330
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_53 : Nat.Prime 98383537797744438937843899760554844898760191882599236509108281204414926698104249512379523489569724307311128414022724085131561491306910567432227582506477902103154686129362013540619763463015087217215038832795745056477732295163896164965665115353491607068127984469099386113480974373148552362654388288424750457372595208919630483778063857702073355895340753606359179365502942859 :=
  ThreeCheck.repeatCoordinate c3_52
    669061002338348418724771051838988289467001163978432121621620276636257385157436465016091110908041953927243952786514666854416200195732242561150835269582144381722645798099235232114015225396263027271642506552567927388260994918225104432074938215944295619272868890213411046842338036373460095567288065918077233972538757674155337413280274358363541144770822006839401941881318729
    1208289440817828861667347106992496332025282635130236320088063815117779678363415338079751623516307261706693460614948969763892260069629065410363051651652512491331452901968744673027376853439694732681771560560630584829865562755770570338071777290196053618237570285396158580776386129497701709593404474253285459659342226090654619735494084798993326738116394327336092265556988465
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_54 : Nat.Prime 27153856432177465146844916333913137192057812959597389276513885612418519768676772865416748483121243908817871442270271847496310971600707316611294812771787900980470693371703915737211054715789671205677900929079006899676640618278609270629812688641621305706766475671593731556959637752282472020909002988661770696990868887676883105778407910587608412260084572086786189203892932531429 :=
  ThreeCheck.repeatCoordinate c3_53
    25918186182647002731422870530152608402810438939640660197436622644462260350040802846527529705741671532611177001630694364825659362519507627727071159138004432808536488752447816207779834445387227724922311312168648146375776366798344773420698008641277235039566608626557580178079709454709256530942643111602562531154210985769925045028057700863424765364548657934408406622589382913020
    652173195650367438146575337756791261724979461388349770216054417857337601374522230286534755563098872724672226274790910459893694391814399285410718984231124203993854611089690443226517141754480180624190987087757056442523224190097461354287938719312073376299648029197169859067875430712375535176965635687473485276157661931946027092361987005955120578169559018464827595717159857857
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_55 : Nat.Prime 3258462771861295817621389960069576463046937555151686713181666273490222372241212743850009817974549269058144573072432621699557316592084877993355377532614548117656483204604469888465326565894709393458887196450669861359603177863702532841703182611509922853974518259030365410095198043964158613968257144587564743687021990276953536932310856556224918073278033757181849298430628465808553 :=
  ThreeCheck.repeatCoordinate c3_54
    858125077530792242235516365715987861467300437394082529526935256225271261679121657454127864024320543755463653890549177557765154238965591355710284714595858140755882023683228526828228519400051332539420947875737233914652803883400435959657242597965496400220848362626759306072684762330058637504498924344630520680140848597916293098803356017245403666977441814207040829009384955174412
    452290494881889587336269041674009618550048748330131178556214703986785161557800986945527321413389385313722702755486264115158536742300379172563289812395493299084081150961386196163805712737947446210339907453998058475948262470252458474075734783366730697919961931684754433115402820988114962559542553975085950124057267643448503493925499830094282150000409818671360393085787481801072
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_56 : Nat.Prime 16900111661678994735672050048209700343310369990983322536831394395778969550077844891147647571209721045898869514432790892990783309667029390173999472878853799634120762178694016606152181728483321062293681259051614146898752898769945311745533135736107270628927632779040540478115142561951393582162462923326686656568028671508369336089376426390920391363721640773234265524700169882419266469649 :=
  ThreeCheck.repeatCoordinate c3_55
    10142141800138623615536664194072836249836636620225524439205745979151003831466857774760160011237313496682835699234822879471153120337268101912604570246624554619187303624750481564250909059345262335030699988944652289307644368590411878508217498822205872693973097487862848233326258881356128017177027348433175167501178906528885435804796589779439988768910341618975568231843291329733039016777
    8246655506384967082055838531648599742953133888367032709732121158739471857177206714575670821134003452741496272566092359846558406923156406521379448728360615747848006524730018676797415203706818043832671638129206128675381471262251614002479157122363277689908588273191095061922517393813934088162853034713453478061350882493294731349237725985324442659415113597873060201064127061203721256702
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_57 : Nat.Prime 6194690265486725663716814159292035398230088495575221238938053097345123893805309734513274336283185840707964601769911504424778761061946902654867256637168141592920353982300884955752212389380530973451327433628318584070796460176991150442477876106194690265486725663716814159292035398230088495575221238938053097345132743362831858407079646017699115044247787610619469026548672566371681415929203539823 :=
  ThreeCheck.repeatCoordinate c3_56
    5410122288599650060937439567630350480592817860978044494563699858417304335589146439518691608106280845475921769146965576367733106322980975623505126258837921676868876484904225050759759243519070553037663773772779727608859791757756375750293461950728404885188355294376579996962289754676084666511272168364916121291369872962777777084747943494032819798993899162918409844937675240957716966392594109714
    4314175008578932716696646195430574730206689973503326861111817973934724744052597569103323512342846423488159058306213435228196339123390542590970511712497927019844513100277075805067102638448981001047057820405504252924416832725646999324779617316435004911905364131531353821317372744411467781417810299888858440031277147934450467300008899445118751848318828797075660222419939613193426862488857869488
    (by decide +kernel)

-- Case 4, k = 401, c = 4, j = 377, smaller prime 7.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_0 : Nat.Prime 94336062883 :=
  terminalPrime _ [(3033509, 2, [(2, 2), (41, 1), (53, 1), (349, 1)]), (94336062883, 2, [(2, 1), (3, 1), (71, 1), (73, 1), (3033509, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_1 : Nat.Prime 244271530685669027119 :=
  ThreeCheck.repeatCoordinate c4_0
    0
    219393666553677413269
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_2 : Nat.Prime 4087712343138606301145829949 :=
  ThreeCheck.repeatCoordinate c4_1
    0
    1353244811729240991530417924
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_3 : Nat.Prime 28009004975185740875965714749067 :=
  ThreeCheck.repeatCoordinate c4_2
    0
    1854492717806991290117139105052
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_4 : Nat.Prime 5531264023494458659645776773008578542638438459 :=
  ThreeCheck.repeatCoordinate c4_3
    0
    2235893956925093536933046162207765958822717593
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_5 : Nat.Prime 337407105433161978238391299551256925180265879511 :=
  ThreeCheck.repeatCoordinate c4_4
    0
    157275928649479571312424880412418715734453615684
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_6 : Nat.Prime 7506116639013936231416145546067109147418898675490927809445955007 :=
  ThreeCheck.repeatCoordinate c4_5
    0
    4883326516597222794747703768702971455870931724376156796303087225
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_7 : Nat.Prime 2251834991704180869424843663820135258391439868775201583721190746677 :=
  ThreeCheck.repeatCoordinate c4_6
    534845477055691088017506614334873528220074046569112994747407779540
    1137373445507602239040178933292823016882291846481037205363685005852
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_8 : Nat.Prime 5109413596176786392724970273207886809275026659330397699343588309362287 :=
  ThreeCheck.repeatCoordinate c4_7
    0
    1348728881652622555783736512954058897071143401660049038811468520115623
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_9 : Nat.Prime 899256792927114405119594768084588077352327180779504957843125499727982313 :=
  ThreeCheck.repeatCoordinate c4_8
    884350846264120187362389954322680996353310067420498213780402935697368294
    320811709247164980279728193186945726646380500666710799943490679774800027
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_10 : Nat.Prime 14388108686833830481913516289353409244363116203697280071762159258613237109 :=
  ThreeCheck.repeatCoordinate c4_9
    10659179162934613946641693131987985568970475001908829528287304932620913464
    3634970359773714026951272324582711645348414124895685308832075238384517641
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_11 : Nat.Prime 323732445453761185843054116510451707997061020775185903107904915839750846733501 :=
  ThreeCheck.repeatCoordinate c4_10
    44104620496093876441422657312817073232922917301892116262000451991822171919241
    23950531123723021473484355404933196046054174733576781768922767227184718553604
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_12 : Nat.Prime 7379609292166885920722012435285884822669367394473883617390918276486808951691172395469 :=
  ThreeCheck.repeatCoordinate c4_11
    571432116668328030656558070430004876816694501691898378695174521618552057272998666328
    2773302274826381560927843979080791176085137482575520676194115186046697492695605630025
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_13 : Nat.Prime 34322562817868186417278079836514650310235227807908610746602461816257269765991535385551719 :=
  ThreeCheck.repeatCoordinate c4_12
    13892676483077160214615928600861071297833546321884820706314131567174267869284276026339207
    5290085948000974104820737342608724120857372540358547247417258259228352695353645602130591
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_14 : Nat.Prime 5863529341553329494782118046950816800399345377653215348284941160970006725173307295668302988237 :=
  ThreeCheck.repeatCoordinate c4_13
    0
    5407658951987476313169795553228307197159294181399882511522291422721917352213003070201502964193
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_15 : Nat.Prime 812075359687769921709344221030500323588107737423406018903068289323887278322014607238479510395108253 :=
  ThreeCheck.repeatCoordinate c4_14
    730634490560852772142438943930646242838220499701771722575746683922238479062405078247610419179826797
    688975229685558371913190269588097390578831071023998195001030296593242432248778820875847334801226583
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_16 : Nat.Prime 22738110071257557807861638188854009060467016647855086093020233151071192008326469192413593578880719249 :=
  ThreeCheck.repeatCoordinate c4_15
    4116817493365208776985155769914723079843348441168142636389334114371054380182232565026883077903132842
    16802203424160509148737526207182429749078650213436352852116606052980382238629403712534489805777883481
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_17 : Nat.Prime 1500715264702998815318868120464364597990823098758438125878435231572933486411851721362601007093987824507 :=
  ThreeCheck.repeatCoordinate c4_16
    685754666796301361037722550426409719358762140316814151146657980196451235041964655593568340076101367352
    75745597393536505561778564481339701524899709337001565371319120496425347659423186175377161765619880865
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_18 : Nat.Prime 3426919324115650666752203005915267704262396325769263663308889346972335847262110464195388727299808376779967243 :=
  ThreeCheck.repeatCoordinate c4_17
    3181479535170653398362850838952438638474022281783970428742420154012393341117463585614581450933789943821478625
    1239097840422629284699558307790258011575433833347592606569414397406196681498697899986075231828855627160769080
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_19 : Nat.Prime 68538386482313013335044060118305354085247926515385273269218845465211288036905774293307571488542311856981993517 :=
  ThreeCheck.repeatCoordinate c4_18
    12482713348382594831441480818547917546374226834474469223448887954160608206394586631882309236292063850599104173
    47911151825985778416301278319848357500167714383726014229600346787823483397491351240262212011301809032869387459
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_20 : Nat.Prime 634331882499209086046606337254911786671062897874117250348010574188936602162540429039523979700798217628479768340509999 :=
  ThreeCheck.repeatCoordinate c4_19
    594747110364246224700198971100087199108633358237696294890279512882235473225248958512688804090926599306825663040840273
    572830267415919247889446147403485823353755206650290424617687762496902933574814938686671887488847833793634836702949258
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_21 : Nat.Prime 327409761495707972385438489836450969314023497776807204273446324424042812042681669352845572851096806745411484179504040176721618634203 :=
  ThreeCheck.repeatCoordinate c4_20
    123366139672305688546361110367026283664632063863486820986153804376272911786118362456826146664126094428348256375244464121974852300120
    181547207271137917071280835391736938931444305254033374976910242421238862141393288720549038942504780967883405246384264157099002511225
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_22 : Nat.Prime 8145748292717574342927276537653630624849933389213463925800337897633823526229522208697888411573593161004873913464997611529714769146673161323001 :=
  ThreeCheck.repeatCoordinate c4_21
    4195021366363835811821548898262004329939956700012429008007933854783974411056752650522528307338900176836695291872354463246852188440278469573250
    7272057591599008827302078518548948362217468031443039743261099912215786848520915632791084976692883558355971200171687572784731102812173969664790
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_23 : Nat.Prime 36172987358436786736124015466289230588383596200148013524580076508780472809331618647737575181061844095392386218222464386530891418548685064545216726597 :=
  ThreeCheck.repeatCoordinate c4_22
    28728440308400994097500694756155948169390890890538884086130848220661315781003247940035103370002510048986187962576061964425710922803958529467043413455
    22389788144165557704158458995698581729573177903380015982928394564823391730858737064075337207218185447230987300046533550170682898086673845184821662211
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_24 : Nat.Prime 518213622795691541463280027649994768729753163224093495315575885808742541442438860194236362625193705829242741870394484458966205221062103741643897940740952733239367 :=
  ThreeCheck.repeatCoordinate c4_23
    411674247800060541540392729686085073417537525168169485335173810690837470710689815190862318708689745861018448512911387094174082898846736674425052601420031244163966
    75433495301364391429639988460555216250644303474142399600805204505110881910769852270371219981405161147050018272453444122300136683815547947691298323624728894516612
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_25 : Nat.Prime 50430476915985518049040559170786890913704658832315882590130582903363589163012380118232031220794245137340776947021063707529145581671082750346742835938758781719449450283 :=
  ThreeCheck.repeatCoordinate c4_24
    11555635101372223125232257356463638719591345954295113365487310389593447855593077710230091738972778151995314295396241180209239014594115623389006454716537905276793185846
    7072075946589200344222115543016684415876668334261689372827655340926023962596883690457349073412434537618899582061842021462519468598860924891423725550715810208517377827
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_26 : Nat.Prime 963945095751706126725542661916447290374328913680860989326936234493129246652179017659113844135256316301023388946143131735668869422456342444197397628655122190328136339626867620469126847 :=
  ThreeCheck.repeatCoordinate c4_25
    219174330577195314534808015973351963528153888626952930647570300409986915522309532574246663568712367443757828032053952671666162118209250975592198073751013416713451826984762125552985777
    891342063131828993273204297342113423480600207956757015534879484455181093458305802375710312747914452966276309037831932083509220146826619247576862680287943972393743298714375000269235596
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_27 : Nat.Prime 26320045614568130199120466691096268455156896443901464649104255703271288967119148552926397570988006610975791641710786479190664224234750454747237454282719042148853027270753517218184266589324401 :=
  ThreeCheck.repeatCoordinate c4_26
    13953423164230125228859349721756271007902470895004956365588228953780825474260687221816384091568932717714502483484158356722820126560577473282206604198030198491276021652309377140473501362456832
    16080459705644179325349649382231841728941392812275431065663502973923559989131556508126983481370679403353065018405287874740537462572373404298491955842982275460421303342699391868231770587436024
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_28 : Nat.Prime 22827860898036480925391561833172058108862680912948232435183644860631141154140582986191133633613734781813219345950247790278283188514713334513304922082122188771599618475925310115444529800543475446949005684443 :=
  ThreeCheck.repeatCoordinate c4_27
    20994909857556470988872459133380245344569100026433695522943930507727361640304249371298224153667352885457826109188911978985508511713885758182103196301033043093532436434847275812170965494072749193523165320109
    5525292964817128617856599060768218122491478417498634968101838177849289818219485538528649575981259100726159675345402819100301924880127102345958850538898548718907180886228801973492541407758772376477513980931
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_29 : Nat.Prime 19215138669824176122200355645264732367149771373323156360945374415685954022941062495593458233374439253787040756624016279339931470643113056380836322657921657791124385756834195920212519747985415261829902234527091469046711 :=
  ThreeCheck.repeatCoordinate c4_28
    4957489063147408033233429356265860330454028300706654625597690431971687027513203292406692090846310600681322291922399974117743911682049434236124570144146629666145812768378241341945480104237166657191132299330019486727419
    11728429426496295495268248904412245064511983072340904834771309566791448834231150933801630545204325782119616040617850022883142079412383376134761222070521212649192459293024157520210426383211319459725384471614401931807451
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_30 : Nat.Prime 14107293648056834328692568306217880150384550547780901644453431207010650980746777498764822791945912313588354434531469292638827372831685044286940864573638387361943938331487636770432030572169783892529064469661758187551451237619 :=
  ThreeCheck.repeatCoordinate c4_29
    1422277968732432040057610319886708356098754514585175750792744115790608666369379376116267211343449554303169251654807276354228533842956243614935659069541879749675603615645505512130525040978411184484167638976239678840458631991
    13790562271856696141425295985904782809962249468023593308977524253587991016787196344521052189148714710331338537769751447153118093610484754916659754645209226940313419021305589164167937215609392998811896756065748492900961885486
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_31 : Nat.Prime 75944349948670788049832602709135072097529158521313319154605373993144892956473184424082561850137597097819940825991649789317157098362528696794358616175041558516311943735884114495881864494381371899776529903420403094841279908074648389899 :=
  ThreeCheck.repeatCoordinate c4_30
    35612668070160770801799905177865488844726944703751361097355476200971036074901421848293141254728946005631149403098785233278104780368241129501164836287082373896300136058158693792988090421799079679341701467887678360071754192881080770540
    18247934294850471745395255716043601227230993467039432610323738123119532843292250889490669004928749620750316579705925298200666189205858682242602416494537547388189193087622660394457418900839964665119026736647672829861153473999000870576
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_32 : Nat.Prime 258818344625070045673829510032732325708379372240635791678895114568637795195660612517273370785268930909370358334979542465164171412902187394683787580084090779312991127260659286076819172007943577750120219753875613744590433443275045755531853 :=
  ThreeCheck.repeatCoordinate c4_31
    173485067349790843227821000607975178313956571603841395578621777428878949393374440734596567899658715494779128077242209513816842844447829896188766130566313102006830093833913419569034292208489117999091524582019144153796076133419474719992794
    241133766356763162409585540551059160890770484111962123257328130540065095112371663619612659136947486326410817476170272328447487478406459884624818682597487967049129601832051380644275255317965172902152849941366757097296880718664520741532256
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_33 : Nat.Prime 10611552129627871872627009911342025354043554261866067458834699697314149603022085113208208202196026167284184691734161241138576169195899019432891373520100581289465084194953350519295307414362981175127916274385543130080527970425234486246957373 :=
  ThreeCheck.repeatCoordinate c4_32
    651168270648187142874635873813353669198762690121599015019518634102652053441853276870287166513261364054655334916600440810377328523051495425832698941104898156565723835175742813413463442934600596296478220777535984432827949240953824443985397
    1303735691012541482004904026357120454090802459764815704910244425867106217346493470789996683679120236659321827626022437232015691897734481293208999867271644725696189107881456051481677956617305289829024005168595717018968127509932342612570995
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_34 : Nat.Prime 1452806378963092682337618672942014007171394926883559563654141066159885593850547628679109368546253550510543157775940547201728928276391062520865876215924647528694855278082085270061612170118323433536289618873433762315468364275311324404966089690329 :=
  ThreeCheck.repeatCoordinate c4_33
    429657928261126148859631299472369801914268042270346356349054283010111996564433611890182820690486176050984332915134216860276079519278616416790395398417883644317495493485318672411236845253811979518494169033155227981397839281561751535757246002864
    450880315332382698153894651300238385717539357271246149327620328545391139884099588371628287271535487287030991932518380026431856914468579750059527261496903947993943865045783157019535156104264311618886622692354609201175893284125902506595146058157
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_35 : Nat.Prime 37478607563431458605319066671967441484699974635883328725799330868917265665543137406565586521538973792420185407757677476243116708938385446410825786607533067062762371118861033013560883882715433576985308780684509058577445905839738632530631816586567008175730209 :=
  ThreeCheck.repeatCoordinate c4_34
    0
    7399135587544594028373565925075303379527753636594241164655970640825836444515715840392616702460043945548764330246498113006555588010223192464416395593575417316610759330926302796619187302194388166346287906344379198908013212819009491922873432372321267743355348
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_36 : Nat.Prime 74957215126862917210638133343934882969399949271766657451598661737834531331086274813131173043077947584840370815515354952486233418423933702822051528110147668685993470262536644172810364507100949152652465196067856707567962933878704317114611738220316834026664773 :=
  ThreeCheck.repeatCoordinate c4_35
    73317036626104660069134745967616253263180873323036136856008569168578618045442652715600510921266998607140311048044125049851020383132495548296777182652909226335065236898844234103087346360714823451227848063376906487508288156921627659097543454463521688225909332
    55117380725083674278470058480278942752419919561597326089378664131745431337096893031821559566262957725268880097415693423076936284037994735180526319874508424633022051483323851263882916464241606435189792751141645178571254747423140862896880848197679122640319009
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_37 : Nat.Prime 23817580149345565080763056231901965128643864481154583638588023168535184495921332735597617103264974767135442986259188520797548182470598756195212221145142868854296920100334577535187368685161759906255919682366802669913500124939789021697252604022255755494959450873837 :=
  ThreeCheck.repeatCoordinate c4_36
    23400020525788596799401759257187626970715185376587264493179104318039987833791972341942808677076881000797142322642231197225514348825810834696344951889255972361232058497315425842137932051614985696073772089579566964227446373354648273610199318596528676022610408511394
    16229338007183000357550298744367097425713628554919135014821079851090585295579353327715160148876648058281023957724183020557375403821210935085122972551916216708342260843489047034470445449719266344185545029527465946374974752377428977232125651428615950164843489397939
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_38 : Nat.Prime 1093752701936758240556182125510619435284968192993416876445012094047210382560536635984068942437416916129501347973218424691204067451528519776139672476765766083028964453738013648857635235526757718989783324414198703896462812628954268915116156473011968984224334061703812729791 :=
  ThreeCheck.repeatCoordinate c4_37
    0
    142016283201395456369944291923610623603083302321752102627108370149316445705452498170757966890253327292953050156065314434641050974277683561569902987299626370218771114663758487821839233013283365332812381110781109025341150627871953384768714227353092041781480291149981240728
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_39 : Nat.Prime 220938045791225164592348789353145125927563574984670209041892442997536497277228400468781926372358217058159272290590121787623221625208760972398950046698853833346745198299767074383892869674223227001275332505300250511497106705700162124146225111159975220799240321978864530754313 :=
  ThreeCheck.repeatCoordinate c4_38
    177060713832570076534989575005790995769925338871664725037744959038170198820433373701428957656703939149338654714042540425937568418854872484590989127896619727498758904498959392959051761457143458586380310303029466220129674101779002762474992892463147974523044106485611178886063
    154386297664549549583030964523667952702749135803345232676926989111372653479100991054107836219578595369374625153691710767767715810552927772506021702293110098115597140931877538897256023363144674445648988335712533508204034714890775639671283669820501137119190973235670874435053
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_40 : Nat.Prime 28097482904288174140973729927751717983194458291089680557216459076619976532014879996973877222414986622777834041866962972138410148080881255850203560726682622007750663714776749542041679141221645222349024653459594211448747852656009538427846632563338828941998715149732173844050082284507 :=
  ThreeCheck.repeatCoordinate c4_39
    0
    2128005318623595273271395625158137627747888724496748511937333972435444816588595960912401709250138280485034881267446714215320656384258071806994285594342796713134100212695142626327986443386323580862843224247588429172155474751307693733943818625739961837828929887574083330549611277594
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_41 : Nat.Prime 39465415415051222228496150345490857810297120976623363324180109037970576217126248280069541233954643645500895139031875654072917371482776922273381621844973582172225097983995022633730964729824077196946146103560284321600458155921449827956770073039392471631584459764151982277877025438944067613 :=
  ThreeCheck.repeatCoordinate c4_40
    34312946326138389238506877576087815867477045045482376117148363319318554747521876030848842177412409504759030378145945467014375417099188850187573657928957490232629422237617548072427319128854087352225362427753665551182986787836710193256196510789202894209009813278874800229264726963801616689
    23449485716720629568187545341563529811529955200573265813227302444170344359905578328314769677395379175899829694738061119645728249869180802714995648398515302651920563070961611112920449466914637848009433278486250613572763197916873493206237482285222331099091367048897711432989810432289542711
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_42 : Nat.Prime 61307535786084691930349847029455408427503448072564061229149453116626041453162806613031183486342841058623018985821502201377834267590865692205208304375559945065167896193577673472810552424128863618198283992851788886201902310342991622936074822649518955319841745112022842687865700712320702659122447236747799 :=
  ThreeCheck.repeatCoordinate c4_41
    49290825398608583048182786215241588456967114145915712582341371216312014937608162161451768046123650514043544873253182917634867505878681617978977932170860499125397399321874326481590269550029626108175548429418756638773422487923645324537597426182985271025322727481040605991181513560006314462629994527557785
    11479179584834165310414158323615265632893578685077583372078978198440050494371006170241842524428385106284179136199646019463138276501034912055959285804322864381238136546626420177879860788858161763824545796977965348179804728119517332113098619226752512512848684152898955032376695377827378562932142860281211
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_43 : Nat.Prime 180846648029967661971519183328398312445264866733878383053125878290346548999310883263741289520005069539771412854374212901283622455908787862314770188081650355697465525042582951404789075350764193985938325238111111159731717384019414585664994713705704051885493090684991709504774181213755049764201483514755339724632691 :=
  ThreeCheck.repeatCoordinate c4_42
    96301109663121547479012516014265369365555565525386792351990704901167829707856348028860804867353824490549831284564410167821527784165501683356735170755057356782762439123474297964330512388503899521820456106145316175743597769001028611761913538576131762071226403960680925395704484318915807166798434657705582669141955
    95203570297050887125790964272437030225563109348145391101485516169652429721782918601046302006040270648465207542978311277618873277480038563846300760873444905611980870983144531450607213224211312230378238301889541982048565891325586992306318080436806978783977513244948202596639480623655636809027507964709156042895539
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_44 : Nat.Prime 838766753562990016223905972277111373121138451911727940600397823510627294258803876577232100793783512525459812818587599436153440950504958105415904132322694349750014229330906150932998332693167708387055826260011645497989490210036191787511319286825676115882181653666651741005560176253733058905086083949432749486514075757 :=
  ThreeCheck.repeatCoordinate c4_43
    639730903004678327237954154761715412432188620480619608327887243230398775177239247774522421934746046335102560096719280591051653304142861124694513582657762719981739071937004030782673440441968009443842111118595732556316243461450047153448268361385997053076616104019350425947996138553669841914734054944406297717544086203
    358568923422947866383787030103799441683120274150093566613299445726203022649735718706707537509906834596915355391075225496857043828891108945063596506653625765166835006499373421568441769047432778317779264141131167646065088129609279232541482970909659815399042474367188195025959701977380710787248031052811854483670393121
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_45 : Nat.Prime 1644734371994652870853392325414298583107747905799899671811557690530695018802911486364788117518126914577124045116717149383955537746081370329077624749455042059647406558985578380679450420431103343539181013971029289039648135951294685615685532543106874495256425840724291774940730981499351999192353498260727778398836797320965737 :=
  ThreeCheck.repeatCoordinate c4_44
    0
    1601267734848866592585892443802169342805669712738940207974132010386199622590403449399253945632775419568552166746641303730479954483471939013022072318171432368356533976573264916049033044405419223690227193912800073651282644502616660134096329197891832916821544138445500908628799083100694571021123102736428110224404124725673244
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_46 : Nat.Prime 245295684239282529159074931412288490684689522670997037053975713965747855104266219076444499846653448040032280088707195659123128899450575570878636955133724972775814194118025220535438231735139600199772080707806290647728654515723017619854606738547700898369879452605521581239946346578289616741620771029715005808649111010531517366097 :=
  ThreeCheck.repeatCoordinate c4_45
    168275464751670428855355501363662011961851314297240638648428199250489363650399178632381972393169656191600188248128951433116615194533853246968537182772482625506326709574063363484767555108088314782938121651971486120110651181912286031371367016738668734118928449580751662505133511752669483066284347772575369075814250557633889060464
    26766867767839189668084431145157289151564908526953263296972137718286721333705890027933778304540184891555668985856773232154938078009887607527544640142678477610424086947231913732889221260813826088935104166858290581975716698080842251140035882483222967283012108556136303152261942887254331613288991298816569716691086067831403692865
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_47 : Nat.Prime 735887052717847587477224794236865472054068568012991111161927141897243565312798657229333499539960344120096840266121586977369386698351726712635910865401174918327442607599090392545704814772531190744311686685648640496951137090266510281642569592132461861466754796393448979525525300728266701705944627711640517357049469966847931488361 :=
  ThreeCheck.repeatCoordinate c4_46
    0
    124059144461939212711206060427367213247749098799215902903624895404888825999579856278423735121510441834452508668928041712575964427973745534584698927742953931662715461122798398165606435608255816481197825494683570860876763011486833219041850296622212646701806587727844269722064729394878250875910852843805640683778699534453722599627
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_48 : Nat.Prime 828828870722122390592048082932031994467527647490246643848336268201829219696572512971506179161028783661089898217410324210185424280570905601860008300324160409767828158011511599543620650164594558784895330968108632817646702936811900882550881101776585245046983365140351521872741561786910615767788949128771938389084811699985455552182514972351 :=
  ThreeCheck.repeatCoordinate c4_47
    82180126607561426292151814468633139487900887673587122509970426431938303969379512144628984118731781154585628736105554632620532240875277296062551656092814060468334879259557643992445152955404022623982934402364472835655926662986986672794919038624547247795063422558679210336252200998331654397552019212019745598037636837300602651847600949843
    643007240770050266879185777458523039158306918668529697289129398117715483164800668916177807292330266874083515073627712553178915881746110056384343528074321900904561653350435179414758808467353587126048066126029486031993758197583158033001284514918747078634079041393328553313035904386124578437699331835406275763249298699288928588380759545666
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_49 : Nat.Prime 8482304284595341203599829812765381722068213216737573333861956629024049188029177609841483844053018098405421549908427520434271287663002215885505881186214684863038373866655077523924948683015533476159110591520295217758701043563321079614206669543127991748962284832185531497226308828898414144345245596869048700300016872540724373047178966710597265717 :=
  ThreeCheck.repeatCoordinate c4_48
    0
    554002507318701190107747007682161806727092751957483151032210356373105375653880276627298692610527015774318139130968866015861518536010792974393732521032559451132497124188025631363622187740405685005590759825207181377114517197798116294795018921168000935214804300942147157995732366455171571301141278696673115300465548251431972713341756527661762564
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_50 : Nat.Prime 45761688429842815350511325394354839715978917146460672150705741292681491685411314732597888762071186099838005876805478727673844346759869397295651717317181311776157153341035872243894863869317981413840427209217121854528332808720835158630950242577958985307687657270602932625316859417925023662748725647052741128542390408671485103379347417572402374198214335027 :=
  ThreeCheck.repeatCoordinate c4_49
    31037226739277847963238696837362425314855107849921139121233870065188461600614730051131118624315115215728614683227003448795920659788383443417629715843582602949682126589209195727657078373977792420612922994860903544615181233013034357848976339093845966066642026708183445553012737922722755518785544785752000698293313263367068318674713109222838623481272743585
    6432212606247878036561002337965312327715050648232745095293092532548018205008115516642199887975934489282481085504758887383612468966191533809500810596444638969880499777103090195479496981359509433386627428974885025116115345940230673369984251959291339274422050957319465664314818161484576235281711105149623780959824732887909872759067755944758989440367748041
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_51 : Nat.Prime 5125309104142395319257268444167742048189638720403595280879043024780327068766067250050963541351972843181856658202213617499470566837105372497112992339524306918929601174196017691319343364571878794710471049242457227415821297918803783869702181860102915261012703272584284075095892831844337920343801680565161697749267897963014790106394058963949019191697711856317 :=
  ThreeCheck.repeatCoordinate c4_50
    0
    3594957275018935035073868926882625378825961570022362934245553586053312540448587843688190743711014560504651893803342788355641081012995152935126453282961469742607992176010221959399578089978488386649720740165519572520406814919042249441365543075776477581870538451472518707177258272050062686723827598492731690922537123637487114668752308710251315899067831070273
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_52 : Nat.Prime 313195514364266326357923349829816932939995741541836100345529986164330677129524846146426331197110612212520389475804255264817805284400307671584910189188335852107191053727254435029708558669692900145653938764158434151350574584108885163568764185240062736279830143329231651752530220257605909383489099812437355204019527318951474136521226944532683393859629081633653765625437 :=
  ThreeCheck.repeatCoordinate c4_51
    161128148584350163009883764478088620424852547378376926769086787444193319431248943013848556504627809185502141776371963485056435748359546087243940101206818484910405596528661776228491457282609019612777597935163736616086213875463632342148689774600037968375771571725707138284945350790049633215268385100558921646087304321936731915356240729893497288516038991388202286736095
    102299608397064991695513234079129844904051767857199477145401502182858704562282642104772262159121146836288991241121080770456665458695579091492406950253607138985914431635010802100228115532663820024926848585695063825017203900971829532252394312400234674035068688727380855281913497528076718271741133832201236846956428107932722835612570975094849413622673366454180774085461
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_53 : Nat.Prime 65405567933902746296027671294787304621349185953282763056704973621025267062579698951517188269249805196385024658491924838041099410673522699589014025501163227464840740431564283520937743294217439989419679541023555457863990753178712982648091373267665474487224686369909802918387972129653655492995826104810899843707138732755821705637222887423734421913461282629270639157613872383089 :=
  ThreeCheck.repeatCoordinate c4_52
    30213035147983513789020656135289213209682359097262070120861438937246729347452612209221979038906711149665874477608093294922200645813977170824594273682318222615500793319675092388870569411861567805902202814940411500716088381897583341008645050199851813509564351312211943000130747945426087796573633455677262258652434050322053770997914412061900532295362734226050466721183165150690
    33109197538624137091114873600501203909965389217936932445304386030744165399330465274903105628906441140132392859657522095840694310802116947144062485706520021593574202444017291492344343571728754016707710578048590373386528231355028239806430102249685602757173925605958778474349662631713019964804296625867066088733716297976798898448970162534024315485073549229233705917878915771664
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_54 : Nat.Prime 11668165997861687241745944735739466873608259229997074727482772890946457027599351064692869242006962115593005952364337470233795985155444280637668479213238484448244128789110472180027289437991596717959192187706676025310912683737621591374479334794278946612575630832647874079565401897650443766272759783323307421982420555269213316002596811277152800208933524449856602841030244302614177927929 :=
  ThreeCheck.repeatCoordinate c4_53
    47981716908286958874448751759402226054630597488498083785819259327392763318712047933389420813156996232500084838110258581685661827682991621251388400980768004066174468748147634596306752186690824888330831872171506561988226173554554513559102824350751158009228275566801720136981886427532979325289205884130618046946739946586178128904619170369297431454278719929161926398963542889827931522
    8057653561825991366030326568152152438545791289406249030533831132213347285344557596441753679806158336908643513896208472385391613557952715101020893469800553976409539431501320011604958054362157432380624447096387950762748459989629841296077219476595509543567381606515662371237738369190137974094623775352243943166375686743226188666581749761490484856767452244238581228770381527075548512052
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_55 : Nat.Prime 31997308243620160519171618854255210781357215471680998101233093546747304498902982841579573307755400028575694805013961171847912651396160809241381691166004351701824220031029130987012155116278967898244110218754606407631415652057226534059363203472220117541989446025755549812861002183346061030854683173108151004098311648641209044448557037010606005908167291780370904507945284526268439508966016893 :=
  ThreeCheck.repeatCoordinate c4_54
    28639624727965112768038828941490704562705608215546290593268962799117592249345359631518350454224459429885738574885075680385431506237575241266959657367016406196093944409132307543828225219469934001078554839361221058313002230741881339013871389473295140475499383199872661106010500536332004488212238712832872077076076256092276106591357453102569003183361276364634894063076792643707299180879139825
    5235639446222650857069945555117456837199200174299008674905757106954676740218360461614556099608225413990013645261090647024823671952723378054599142226147668506077935706486428348686427046036739529074189046583096842801178641941545034316995204051479008983570171759974792388520916365791765568543903826788464460942805198499480505996359908635763981320194243866870429013908949766764724571126942066
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_56 : Nat.Prime 57142857142857142857142842857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857 :=
  ThreeCheck.repeatCoordinate c4_55
    32874538499491642000458274737819097916049403480051159034987738066700785878589071622964414120682336302455671256820728284097199692998492803693733943962671916430654366708512251798360012826108423558687524462499553818066551461555406524027770264533913850810411484116921559118242522702573782157484156182661282430678247203968150857424308920864824437460609729316791658731061557490852833273097388771856047036900
    11557644202834363260488890229571515785736332554152967397692994554476846003010490417360178766460371466083528718424733295876844255941962457601607855630573268292068367451718521441200968327452349746124829120449708614297946327529647050783644315801737033388374208849591665217094495092400625097274895098767964589624668246502284969530145231720284868547437837247705767174971830108477138970115831938459617585483
    (by decide +kernel)

-- Case 5, k = 474, c = 3, j = 190, smaller prime 293.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_0 : Nat.Prime 3008286813781 :=
  terminalPrime _ [(1877621, 2, [(2, 2), (5, 1), (269, 1), (349, 1)]), (3008286813781, 2, [(2, 2), (3, 4), (5, 1), (23, 1), (43, 1), (1877621, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_1 : Nat.Prime 340629919335181143541 :=
  ThreeCheck.repeatCoordinate c5_0
    0
    322346972761710455774
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_2 : Nat.Prime 28609540987953491357107186681 :=
  ThreeCheck.repeatCoordinate c5_1
    0
    6769233322110410725754537557
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_3 : Nat.Prime 3147077000841639177370665409015908937597 :=
  ThreeCheck.repeatCoordinate c5_2
    0
    871544041209609558069805229478028404871
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_4 : Nat.Prime 1692912254648645579520239289081354809610772123115783273 :=
  ThreeCheck.repeatCoordinate c5_3
    1029655792780738549498653948076858205743230565649904096
    1115357986036061333565041112995026074583627164890891952
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_5 : Nat.Prime 6771649018594582318080957151761248027100535780403746321 :=
  ThreeCheck.repeatCoordinate c5_4
    5773019869708349033103522299170307172073110777180157721
    3025534412988674763112721670985573372119799525820939906
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_6 : Nat.Prime 27086596074378329272323828599459499043203114580889259679 :=
  ThreeCheck.repeatCoordinate c5_5
    10923207745367418090050695387446457854316608296558502172
    532145966687743274072837264801395579580844503491373239
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_7 : Nat.Prime 9010654136698769394060517145720271672050694860621586109632187 :=
  ThreeCheck.repeatCoordinate c5_6
    0
    3273162751447738309838199768376567654136465272743705608679197
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_8 : Nat.Prime 144170466187180310304968274331519727572640955256748129579333617 :=
  ThreeCheck.repeatCoordinate c5_7
    0
    13740564657170779645006430433352390148667809552076526921787743
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_9 : Nat.Prime 58100697873433665052902214555602548433861693365087712918584479141 :=
  ThreeCheck.repeatCoordinate c5_8
    0
    50781515416875859519784388058749940424042976050958343397101136528
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_10 : Nat.Prime 1626819540456142621481262007556873710351523533046008078308604368637 :=
  ThreeCheck.repeatCoordinate c5_9
    0
    1184924731284299575077180281090725088112143963441963795767114726582
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_11 : Nat.Prime 3249371933257668780866378664867925740001322962041399186615813810627842311 :=
  ThreeCheck.repeatCoordinate c5_10
    0
    2457737924601809562882222221147837512446393369748166574885910750142568923
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_12 : Nat.Prime 794101220490284304429281572707026116311080321036758608927111525367415408019935027 :=
  ThreeCheck.repeatCoordinate c5_11
    764603342957607470895016316802684405190963433116348011969668328336836612228102131
    571362882539157509463052662475661224947316653845419495455216166955824766965334714
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_13 : Nat.Prime 3100171164794069924491915259848229958078455412979236651035686555438184769128762879929 :=
  ThreeCheck.repeatCoordinate c5_12
    1200764432558278440269303433972363242520602070393718178175033272937695387517402362776
    1707518435192982918277911610980653183376646937149531229995981321394836394130452407856
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_14 : Nat.Prime 1367358583665497122772970535990145592559782541362579117621852306877753902925992253569374576697515089 :=
  ThreeCheck.repeatCoordinate c5_13
    0
    786939270573063894800681479173817720687310930690962543598651788281737810471250131014934334920419699
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_15 : Nat.Prime 65582889078269670647270682574255771097829901128796675430502669138736926244602223568828804522134862827066603482723733699237 :=
  ThreeCheck.repeatCoordinate c5_14
    0
    8431019761530626429106023814872870647398551877607938144147299913146859704033174656724832515555285002617294589221581303521
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_16 : Nat.Prime 73715167323975109807532247213463486713960808868767463183885000471849640282351027682457599051018471820271137835173233785228733 :=
  ThreeCheck.repeatCoordinate c5_15
    18561278420738650009491565536664735186983683168606376845145632463212752454059233272446723898318989731223947320355671744764016
    26527081243035877644806696318865166488919988549508071018357373508110705545060009419927493796472557646603305381957750211486618
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_17 : Nat.Prime 1312662201874836054866884383224531269882577194904093345757340658104233753731866649397656690000946333983412070255124509263864968920933 :=
  ThreeCheck.repeatCoordinate c5_16
    408801860228098595340742299384060060660910124156051886948351709095728468898605350733649539372072575164959780504851948085365720842555
    258462387204192248214340302161925588116668639165069883874809783944062326033223466890817782382853796907597366106745902072625328808190
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_18 : Nat.Prime 981366805285086775802741431639257041278588373243400434349048978380024528660166028637029942002678521051619810779569141231682836409050111028821 :=
  ThreeCheck.repeatCoordinate c5_17
    239153320587844155684577797471396597360702925250292414374372422593239838787366886997572487172117957568201210482526565355796458202864829530151
    98390027364389028804858805008914035152295485248662699978883031867368607930915764587023451658261120087578975325960523574358636400662726636062
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_19 : Nat.Prime 619707622000594886663260342802968200884355314405503045880131354573547609260833722248185316129339730217396354117956746885124831854763208593241562153 :=
  ThreeCheck.repeatCoordinate c5_18
    353034228206279709097947897257990803718089837923090052033587003805358686052102636434128766339557252474193616268477288975401834989094597267764032579
    39593457243293804406752249370498081139867719238193720405132683618127342881701763231064970094375769058913870682412409317322418882414252063112267532
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_20 : Nat.Prime 7376764043398721304782519081796268335411029607663634166999649194928772792549397534145884242572606008679934066004510143237540507450815574994157632989927889 :=
  ThreeCheck.repeatCoordinate c5_19
    5629812412558854502484051264615050639990919909549920113719008453536358744956309268572348722821220278535133956383232119308237281082887569072498600375415687
    6193247899298257806946078547336422165992658726995519555456816637749999774625174459865800387269123909857865504766635090428544909865537059525836322372515575
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_21 : Nat.Prime 44260584260392327828695114490777610012466177645981805001997895169572636755296220236357187655908439631051967505682164658850141564953286423769554361871312527 :=
  ThreeCheck.repeatCoordinate c5_20
    23019977649368272693916986150618320440675579048958632043387700792212551560359107016304358098024597580669478284122640847557172680813577307797266571386822877
    43820811384903685847294128759182819151551259843411078265732777330246431010344148510918524353672463818235405800748465198687126425755188543412246847825362204
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_22 : Nat.Prime 4420298910667298826623723118834642184006595033138644280423827266025404096823493975583351477159758703496078120418743627326959507557745758612548300721156347151009727477 :=
  ThreeCheck.repeatCoordinate c5_21
    4027988545608596101860686926240209175929338321737887175187024724903980373075223357582079486591445454805629270248199613796235761733798481995050119302257821271033683811
    3855256177180809702500875892916224592974194352194467459692435698473672059801210350626856428465658946228952048591875813337770899166747294008589097330060752142204503411
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_23 : Nat.Prime 1582980675274105984058739512911549200303995692246055561688981092508370414771286314199768983840976177968215228901797161972981695642156533061289386614625824029651156141526579211 :=
  ThreeCheck.repeatCoordinate c5_22
    285340386301206765745074216138654438679458595420271362265651437593629617043261510419187742126591906542972212757964075656394338678766295372633590123930393826274724887753094391
    553357587201257750815402964497341796840151628456072582373449291873594382286462715526472536411946852495930490057086332886396571359199695365900467626118812996550137651085905989
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_24 : Nat.Prime 238238591628752950600840296693188154645751351683031362034191654422509747423078590287065232015517374817168933727716785237625009538473206142000479455922734142470882435733581284393911 :=
  ThreeCheck.repeatCoordinate c5_23
    115584664337710233095225936062284254951852166469752318331631026222910273796143313241515414161835819361667839368739770931438553710044014565182280527000650524768022818902731909348288
    237380459015955415522698250329414322486783811584793718079149052738411753270392165547159492415552715533124029613124740097198657602340129174973160272679958583926032789409639689395564
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_25 : Nat.Prime 946249863931268960616399708970942708410173775502856185086435343279605316323155748421995817775815809661820020532023522799390223946988486018780457941904636752404986628949778793875742057752589 :=
  ThreeCheck.repeatCoordinate c5_24
    540373753731719697239464658377840166218391761749943140844768590341225589728369656077620533423507954716451401542463272292873120003420271836084058877284969154725641110376077718516324787450039
    240887394672496406241978334644582486776185222649836153653363555357334871264621112363510421815979280498887080265380425523554569834157291375476886884300116723213771290088251180197667160875386
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_26 : Nat.Prime 27132090137212767456869883296441479055031392744171862703283740059058271363238364227580689507902396952092523408476804702593622239813859487260532024805183200037121250297970477090256791520736836242333 :=
  ThreeCheck.repeatCoordinate c5_25
    0
    8501189260041293966228648651912207041661662085375335834441488433871293690135462532892033352223534124325166076916823981135662971313902608094342046174848030871571571224337438939052386643081204218786
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_27 : Nat.Prime 108528360548851069827479533185765916220125570976687450813134960236233085452953456910322758031609587665595858041190082307459141576586011224555690209734712006998369404687640766869999406689004833343743 :=
  ThreeCheck.repeatCoordinate c5_26
    0
    21672485324070762425476698737553331833310585529575771557749277099182163021025567304380601347899740494580014934389182754690020536968994472491058881682944650259164487811758404669277206454837200206426
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_28 : Nat.Prime 434113442195404279309918132743063664880502283906749803252539840944932341811813827641291032126438349629973738721105866884113609480772794266740810159316139355706813763354244642138400322716278934287177 :=
  ThreeCheck.repeatCoordinate c5_27
    219217331352338823069985291492945290303933466326149641264571567520642051917612776344276820922264440700395957525119215367810619013420014594511323176715615968518839835722121242449038443053787040656803
    47858896986865989574368826685309130749226746625488956486875995775377019839035644172651256418505665700987287839328921116097630007488982673093213318456476240549122917656441589461441202058620454104999
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_29 : Nat.Prime 584316693195014159951149806672163692929156074138485235177918625911878932078701412005177729242186018560853332397854591248092115489453612874053659208927827338973947062021950727904302096999902749649316699 :=
  ThreeCheck.repeatCoordinate c5_28
    54599858985665571456374783002674101452463747971953565530404606759610270620784037393312940359494197964001621821096418147747747427358044326913274891638327458830438987977695916388037856775679092909205331
    72918287805284190407922370117554461881986573822370563435991911387553203661633199497430530908458293961152199911045895383143176060028069949964066581108863391558202786385005236543311111367171363845264479
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_30 : Nat.Prime 49082602228381189435896583760461750206049110227632759754945164576597830294610918608434929256343625559176922420172038189719280721775662076198588937678955320753479793817869998172509430907857757714648642451 :=
  ThreeCheck.repeatCoordinate c5_29
    0
    40349551142351258623631921557952115989477976975902823860333092490759469778105888081494789439646436658839944139493700938678268884714483993639935686730205856719230404357178085738818958851421569950977668983
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_31 : Nat.Prime 785321635654099030974345340167388003296785763642124156079122633225565284713774697734958868101498008945182088656410632197266490958536451837055256500620894014334849571596095715069360601464375518484681429709 :=
  ThreeCheck.repeatCoordinate c5_30
    0
    525819829879001609051771677605510487087060317361161424201511864006841117293957791157602969914903640663101378914850383696963099890258314044246702944972464110763829994812952291190742955713061459878703762090
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_32 : Nat.Prime 280818451763735347891930304118415271770877840506205324227396987679330536769090411514857531891206064030654068056688739454859631034181985234280395364108272828803166618881512262714834932673849094281529153133970937 :=
  ThreeCheck.repeatCoordinate c5_31
    8240114218851683948881446197491111102603090317866301816913984030922275620048699873771346152075364986252265471167744906680980374715286360520291719166339591436589933364497035502451466970529277793775521428049855
    36450594033431488623912338115835596384694191164999749469452197074167370794614451993526886627971294803258171035839944589504510302562075804108637633948506612212339010537024478772448490172029035857397499670864396
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_33 : Nat.Prime 78023425367558221495158109539075823723380792670606537551814504513556924285024328137459516401226580540929432497013583565976241008053503992334159368058032834146981894605591932948500130156315611951492987767217321538931169 :=
  ThreeCheck.repeatCoordinate c5_32
    46216006772473654611922741920553360097480579489888961124485228684377785396451418691641623375970139436182342932565141669929783662872261899013461365233506759678248017720440112520730013219271815431370790865445357887673557
    63492756862487098688848280400829755964021912063514340173327958228737596686033881500553093564415948217826814466844712995899465834710834872116560038170598940894018709328616975976430347372915867818865521326024509718503354
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_34 : Nat.Prime 54813640976619942230550436378267860288739261513295869613201140226900118904109571197753159138320907174258072353251064865126733401613409396951899320782994915918711198140326953503958244405025331138294839359854899954096464337457 :=
  ThreeCheck.repeatCoordinate c5_33
    14342746910204146067981345320223918118950296752294488071628972178170162281098281700135662524342510335453923161217980352169096879782487082989111374109717122596804644267330577884218001829823889408086760207584611467532516789925
    14789763349518368160409951978961387249200211715035810480834396912770212521671191623232680606138661676065671254910160711274720133736925869878451380619839119009625699449225827009430092090909669751525481286847471868816340926231
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_35 : Nat.Prime 474740944498505319658797329472177937960770743966655526719935075505181929828492996143740111296997377036249164651507804062081736657780257205794731180844523718658366192063107725039388037790543394389577379024168558225951902889001857 :=
  ThreeCheck.repeatCoordinate c5_34
    256621317967021014484321564185759146358080858339545042667582523996848804473196801543068437171092609148440616050006942587135677820582007202545922454580490609847414149699581845136208852720850777341783045533907304427149639773540122
    22582790786772510042112401002187061901215404394463498886827715080971018049127038806147537899429208285081807493473448763381184895053175746514103531514146508998252801878151556641061127565833989220078892583858946466682139041972000
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_36 : Nat.Prime 1478060280479634085133941048752101132764495535898601506977538501331201870189188788983304782481226709561527442695636793265255085288738266263979237980749544732492245970585711482120993058458367915128074830107794455952607748199675531171486049102076608889 :=
  ThreeCheck.repeatCoordinate c5_35
    783954609006266558584409213727435189520850243551190829968412979686330951005498769656488344468314511670078961746199299151686499466998683488309316619662211028107706870132905840282800983300884612228056152774647164661249409161797963540859494654177628451
    1190536568222277421964983357909777256700044822499222260797330794516567106344830683745205365382129177811381701721354774131441607711438498864610553025109789747725726127883712438487042933380163821428403130555025811247489589089833340019914870494191747990
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_37 : Nat.Prime 549838424338423879669826070135781621388392339354279760595644322495207095710378229501789379083016335956888208682776887094674892093464135203746759964535358212791653220324628866728693667080315832636481400731116167184629122839904862752381828311143949420169 :=
  ThreeCheck.repeatCoordinate c5_36
    0
    419209723092354598896201407113011400133556524602010885564559024184322207498314789089753385774929780074415547017154998062742818103749324359625672480033487119020197892386872922019454408441553844732005364665646995114659558730947868877545946775967876113436
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_38 : Nat.Prime 12159293516862480217454073672281925917214188875359366972579539027888725762289304411806109371223685407300420783938158962608430250251163560588746129924747929178638500172927210793595917765658045597554214594213144997862218475593798489872736106458379503986574125059 :=
  ThreeCheck.repeatCoordinate c5_37
    10392479674677367443229510449551934915749310116576548926744715328301171721847137332175414560616253384894186454076735597455754880608588536630306332305171064154464564214288026210456738956905217595100794052426229897238453321958249923703066155760645836990620269018
    101337607259287791145515903787922774169883390999031351363863869035026956602063884082640568104546089224505238116239942014540688090495885216800496088159151924173602994009492261481161422836613808871810941289465767868188177843571794801980116032106265432690992730
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_39 : Nat.Prime 2439951783746774597997279383840809206512815930466005221414100513107382482849451839917114615797155673902408454217565452777905028835557686120354387106586670861253578007488224633121371064282951377397283629698342963916612356598047363816917484547987978227639814139568589842036587 :=
  ThreeCheck.repeatCoordinate c5_38
    736984143154892948065800995261706986837881040543896499661600036979943037393257848738203828475191276657371073496141991173320798587498257929254131781267426646466217323660111296568217552319699806125712028211226001695298552222581851260374703517811126508814577542828036447859220
    242843356918608730137935520311419237716971183799234544205814891662632399311020926523635919359808360531747931982695999148694818354828822214749844286466610984885878019007253054939925190889948989851938768649437339822156988750176846596816818460881383837222958999374455484108523
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_40 : Nat.Prime 329393490805814570729632716818509242879230150612910704890903569269496635184675998388810473132616015976825141319371336125017178892800287625120980066751526622525294241747720513084421527475714449938253498524435798436053191397243129947869459297942875350153517517739476382073989333 :=
  ThreeCheck.repeatCoordinate c5_39
    36572788273902541436857293085499538058515295493758916025888618868168629095264035905256913414386584372006671177233780958343075770639394863205246982323636270486683729796594081088774865542287980898602792934339187473328511530041945938011414505266677621540457329104420512773861005
    29704940662098730910626077526780010831673377549622058520795635607230516076836853076699185699060397847104484677897972730152087529712079203906003147760325852531256083613592941326517904022594413084252644470398548354348802482291754505800409121257114695724630937352126419253460906
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_41 : Nat.Prime 187436754434177500069707282647537225531025607984168255868300203442837287298947291419175156389491287267388671115809787623235275408443504469047476198694797699192645377398940972457229911013064914618060611222334587161613570752181562107528716608852281750493296036626444604814930478815217 :=
  ThreeCheck.repeatCoordinate c5_40
    102350430232233715011690283054683067485740774432139391515350905686944313244871502053246504567375168514563207532815471333065604025913992535244800180020885031981163449975556504751028051708384486305681860703286733775526979039046248999974905750230846042987464755279801099597590059501669
    30293813969079421507555275332241981414146985089139713633952542770106470741910196388611953930053928491664419537201375574256016010457149462609056053925344537476081621980471184216250260563670120822397924729720681300876540973479322841440739376936462210780402068261430546235682234653788
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_42 : Nat.Prime 45346078779192601414768983781882732255447870707037258648997648401436747153348025893728542584634870735166355113826404521122667256125410712899903591983162997813811233533593157260034945278248941668470471291272743721041775059797271469793448954841187057733541271588481304803245337726438475281551017267 :=
  ThreeCheck.repeatCoordinate c5_41
    33254500426923092356400186933071585128790910463672376712259504788280632650695372333696462498708083069495840650906856330797001897423754518657842480958561820200230095581868728471290863627394653841377870248903286122240016618960846531908375993965743112662083617274850156787097253617295429626594358729
    36427770662357987407247722040431717157289590669221177897610657531573643755615611239266527344178027962938394811790255536579623247249121770945822725482977030300840989854277224007742673943035509939989133916207796919493732681692760489128152356081162362206088010680190365647455676333915084106919465453
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_43 : Nat.Prime 415732850247637769770602043312300889317946078642117587294010440544372097901894701393703278415932494900005143683560476649652613404157765415866316131301620941125630730317959424292595290954554164533007918260055451674178545916661420030383398529395145487462432545582397482168243890012235800419164441538477 :=
  ThreeCheck.repeatCoordinate c5_42
    163637558888789367140799201150345429578583904479206007587386176326658272369159324007312026089039036140056032507018733958585593335331048512921759945633036156620369734364594268740319938837833449859554188796905419862937571550932916678994335816230618597133034697098194343183268921981170126338015469366995
    332800272060012027375369903862983900514685405414807488142321462409618228592253458055106870684605154100653594242204482431083507212987733389490243310499444232994780453846578148775408311484054048612726402401833660655314625949402387904778863553649161972904022424031977283331012489738387376133505866847154
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_44 : Nat.Prime 84893479486268127862696478448458466200503225150877695560611519980041871135762701813996996859090247323570850350470416452812362962355824013450733486644053110708855469656724495806623724323722979888568120696705031842820093860483190697291107854444826515675176889889896911756425726523438619538186101343185706631 :=
  ThreeCheck.repeatCoordinate c5_43
    68507142270983643099548830957399371668975627366625336371526346231667190604597537989930245851773031908115086973793710386295352182952620177575847667728371172341672039475583971067676857484713578598517721386916554976571693284678266209803464071017698111089018449878668163556192677632401144840184875907584232530
    27668529261280129144429779740341773946706728995794270228674618729727566518402469597913392107130607093025290234058479903774648640220578061729913233965121286825397855571417367129521871985030234669077227394018421758938997380035818821559389095976799947445295809046374043586532907056500382818757581666620274855
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_45 : Nat.Prime 99495157957906245855080272741593322386989779876828659197036701416609072971113886526004480318853769863225036610751328082696089391881025743764259646346830229357215067999952028345498875314216659904455511377010566155306765701058462774595683283550165950237122322383143280566025444145934552783794907048894596517927 :=
  ThreeCheck.repeatCoordinate c5_44
    69626637629113434686542874531531257105145580022630602861287335079435538952401312444669487540152135417701490912775159496384764425309111429631384658543199231158891276930035969409390674541830712632580827863847749206915141635528801793862617141398260501901877435852235988296645331465485072756291860589024817877369
    59766746855161891253783403850375487289966399520927851255377508314913499462611683599869720440497343753895166336121869338122422512163853838678306442047019373288647505090267945300716369642785823262735721262657166243430320956511020032750672643276352765482505691775901016622806182459325437611519618463130428157649
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_46 : Nat.Prime 69348125096660653360990950100890545703731876574149575460334580887376523860866378908625122782241077594667850517693675673639174306141074943403688973503740670207053835359782523383242527579108336345938051366445060504440402852278369937398889996022343326470903778248063035017529192465720823417425833709280253406711421 :=
  ThreeCheck.repeatCoordinate c5_45
    10934322672027043553265573369644946694908544408414587645422082713440197885168954390588398729527836452604298608471953490193584445966168213763664786958160490287809151334510302501597128504387266337982532709626373987874010094865914275467414728189514269863745837547584876239087915155570888290675124269948081815630286
    54426300093574833946181446571286248330198130517479576411387339767040208507157405100269995530927192303938895285939054332365704331758144979410131054155783239898263672712684701046912295362081222559108339336807741085878827086401064367174801692156027875906003236308907512928108841373031939093135624337667096251898296
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_47 : Nat.Prime 1095284287776658359183491065893465278844741258612118394820524370535224817858523588482825189222715579530184031076453913589457118991192137656117863647518080145290128442631346754940167330128317426278929513165648255277104389144130452560404945409479796565470824237183726012150780644673558688861457995536924563829396993839 :=
  ThreeCheck.repeatCoordinate c5_46
    1049721656742012421804437036359390837592366052580743198128836339986736490698633400299215454329728639608422503830599453329156729460773991775743934778738648531150365044610359458276738564226938728439394723408213978812837847643037923969079143548908732127307715693586332301380853879020343326055912331464766621530279316555
    201900715187433938877819846535074708104088356104214404058735596651723215190922978727433946407888756128202419579095006213626519014022722143965067322311253787695758686427062406697495244220435316391696619347909101196257988203235236771243012836674340900131329250759442790776854650058335825075946787903887859933338005398
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_48 : Nat.Prime 340567696441274150204514712028914093803983846952852093685493847774222804864929324602849664336911182299115422622912579891505796579121283282793288522559271840376475652481104004813748282288639965356186018382650913223470170904955247457271615800360802659168913040359174134351058761030907526720186280768681526326281256671663511 :=
  ThreeCheck.repeatCoordinate c5_47
    157907684077667910600954315054000599917498528905344448664648807542650405385101291030463517444575278775100852772711715949798684903407067186366912296855617097869431449517595267714295872228439004462723781080128010382168320550949480811353208203136312889441005519206085600835621491462037918446103328539382505610604469443212422
    328869630921360352375588262423785225786430306879851718436380747311519831735836905963502269432151184392075931345375413797179631600279150104079693761985128487600674445903972665895769689977132029933956586321735707702696230177966198210246644934362522222180443139248766910727575810506766440465649175961401207634466800287386071
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_49 : Nat.Prime 196073337033652560126494232582846566655298600286930771637080945509814424330861435406975623000368190429158226689576345058037174735514600817986166034650436780300746433382040059951196604628412804717348082836718830372607655026645393505125421275605552395245612385212663889926459026911201683415391506267462667522028986807490272704023 :=
  ThreeCheck.repeatCoordinate c5_48
    100839115325779673557629337412541498606201604798453072339359708407666990354954378353184012644805920518821125032480928251941411476093784708395524196289128558684350239831041142132387673805103949640161010103166828559633197156253928428830295910160833689635742278148887584361441215230435443455235386661145046806810900064160988112753
    180690936408649996724116096142377581812982612040593097584864053259706952323360313655480998162962777876624434656871384123713129989282979964917668802550395849670145726302261495397489291565944646585160055168288688592637029467270526900753860810721242527132743694647634170962758656056191395422758146702141905163352366290461658195344
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_50 : Nat.Prime 3126842464455563830980962112584234076559414025634898724457965301349430997990219835065610509760099635908400897840807367677056109115386870926140882899010362011925811981464368651055893996498288566421798383554199141544142958432471288395385342643477975051783486201811697487777889996075949394527186125606877081325425969617620717707282210014515671 :=
  ThreeCheck.repeatCoordinate c5_49
    1930636899792694841047571800701095512370610666522899462050030053133368877826412984639458469497070178787172342750006210697221824541572230181601386877905844298053917797564952818322636644402554204945242303963515176164526813829933287420177433138233210784823377982650858003731166322894668806771331698614130333256153286213402088635130245654353645
    1770922787631636245764420608941138486469918804010447792651865599958903221047061014962702788617774481220445122983817227848266064079716985338097307408875459530243479512749634546711625110550114113601045959082548703683037821724170037576636163782178402983583970424011396393258659914339425715513824550325736965480937590908529022779911562180598257
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_51 : Nat.Prime 1941187577728516404166615012961868694005156058910504016725647270591945655586300336686421923006206495366837994992142985157063911324359784887141226076066218882071711039460820615113907759310666639628259747042475981179405944213496120282313433675167333171622003631050752899574026021535147452226704930391319134357108442801948401275435040495253255279619 :=
  ThreeCheck.repeatCoordinate c5_50
    425884272113369501889740940705357649173499846860614093900830475102199091055751098480026846209585247997880249373384950496864944986085135164697691015639800386406204835814472486332737129511232483055295567894092882961805186117123821229110736556737857894314437966563968314558955699234396406144743507911285559074565597945117042763506828771092254125967
    498258626110277578299240521956353258287752692142840935936460557947174910825072709621213268687432557550170686812430780772495983940739259528302703960465465158969697930989918278525358498883420007912007109289381010903534448955808925851905086152850574322065990784770328713892343762044456921126133276848439341226711528859470425581893623796755673424201
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_52 : Nat.Prime 23294250932742196849999380155542424328061872706926048200707767247103347867035604040237063076074477944402055939905715821884766935892317418645694712912794626584860532473529847151057056588166881885562350487538162620574563295654867626890159776828903872853833973798391655825195208422776422915595552979402431523328195430214687622427218578915303362255249 :=
  ThreeCheck.repeatCoordinate c5_51
    0
    20090450582819301662667139102825478203665913801512578182994835048497030400684273177699688864721002248183353752922276588308969900338593607207072719143380236689290345871190176491126707470531923543140183340208204341443949110123350446970288512290934287704967862445144879129275038801574954389522335740091169688639114680530690160067475145255745971328499
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_53 : Nat.Prime 5912141638136402152179227481860112949104750878381850696473338773171810134184873534267503546968204904527720798109961949701217323801638968016105146109078552795623736458050566172774889584050280740562092787093737321581016110662609847782036974311140285291284361574746303781695272565248172678957336374380550685723910171642543152427287902575826541600142206860717 :=
  ThreeCheck.repeatCoordinate c5_52
    5326875319382098703066257451244827946911156468251624844487846432786250883934713560117185842038589002809155353062427918778544296042401466096639178336957236829088202489142729347138980635728304393067963034058153840684349414268556452042637481956327988394217493133924197977194181115393594324732087093656836570981709219560260870267098914927977449262424091906371
    2986569279871598801746496529295022751954257375875259728125142732594845310933289924276572700725597019230427637867860734593891551451501323797177913950920376865157152011186089466800242482214112966147895448489870653530087413180161608085505144475364310064394820659706525272127385925363887943355523771054351426552059432958308945929556775343601215201333484822812
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_54 : Nat.Prime 431586339583957357109083606175788245284646814121875100842553730441542139795495768001527758928678958030523618262027222328188864637519644665175675665962734354080532761437691330612539375326912054359496601558032469336011431146961749251650126106244537512507597221683129181906589304795112702151188505288682474236514365386360352332522146609022784278389753762385077 :=
  ThreeCheck.repeatCoordinate c5_53
    167573383385750128290996689429023828745877172846692753371345363588372237380977440583337292905022971430394540590267740261052628896925998482607993941574663039541105441626011152467035881979338647812245285595236950818296387457541000502164163027403307106951351356101498567981641718039773268752232496943003334167521572988239030321957753344636542074481268011268529
    329574271575652598326332769202940899182078191114786757812755906079614682156319578524138530096700703113523005107765726804014470153272652960433556774438601878966446652685064776522985013982348941420380214012264879799146365707347018652699260982886009812668204236259601360748284019566648329539881732964497866395815230444248944007534998297560853105440629662167695
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_55 : Nat.Prime 8463234146787917479698478845505558029790249783799198199669329020549900375753120446165877936751770216490586050047832406682463142610424847715330467494668271105301117589036991459936527241356592881208828909396478563025898966856385028368624336163431763637341399936127471601053583582617349628505437735397789487222444022090569972914840850367156382028159044790194108901537913 :=
  ThreeCheck.repeatCoordinate c5_54
    3777525419322924419765952025542249354763506561385392889719985936479895266742669872491509250584668678006118727454450843148887008846650814001087228494908448222624401387771118245114906827538566203178339940096206334828184029136768522786335279821032918952863852921090966877713139128186837022109752706237337675831847533121650077771309756071306405246034717015501080636367146
    3970014784701119184694821934155785895246194077574393935756032506926381704070519414561191840219404428115844917222016761617151204771148475503197062668766902288445586657352288204391750300589982732623360057039227472167877162647626004881077749604727532854990875246193834150233434672585961572585536165216991995757509414052795428610322236893754618094272736786776680370925875
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_56 : Nat.Prime 407598770367765197545801429330331022839028357997569899955413134616416656243655839901295842447975373102240911844941142110961355612250701664178625421790149475821290756048342616693031834381461929407402931046313301134637682098023668800688323477870743756428593847752069547037412672211587823014676032652164651885220324696743301568057534385187045088629663784023586404312020313990488137 :=
  ThreeCheck.repeatCoordinate c5_55
    256703394544128797561095769533685207756202624386639914067768422261354627427621900685141879585178774275098354806685109006988479669573022882958591983224567019997336088821512761121623023265472337529841778318547988464511865340926146203213087787255438641868470586859722254505455075469296621994348993645481264641934498287826074172374661435556282898582884878504359192215350511268818332
    120249765272526327746986930134101128723886908926868450134252142897350955094374450625385316783668924492824231328602424292872045037985751745719737797461815109511100770974628331091919658894034510153523738866697484176445995439942503944945573214857097973974090998885068424737212482501551517520100239088243115691212051365190665203825714299559146729224211570645883437054362090774303477
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_57 : Nat.Prime 4998383721019904617504162927877849333075004754124199683153231269801117455515951564709590915939522000352780301954513225706719103873030354507822483547412603021996488541420825508506649385019867525353432195225187993579154738126507279722389235437700772718143886350496029371783087311853257039818564150769466191133331104442368687971539848404746121280914132690871142510893858661787194643269 :=
  ThreeCheck.repeatCoordinate c5_56
    1534215956917264294308941310569586172818446610441836157954394739103903731926475250144704160339132197470376777894447513248414607763225317911017682182468731613032364057185392645850285897350674418987453385587002364003787615546151588018202931114514931035099361251920124057695063085873464875130018313432971579319778982906339718044538435634969732850895409098703612832933102234126692108678
    4174441961745005490612642610015339784707606489576424266379389316673462769691000308416332870780643182853854926057153420917705586800441132984361758222281595177076214322160000295111413317976388467109343017349817310475117301505102829697498098470031079246415493473160625667615854657625351101357624741691012742255007643723519970956111637647881161136113602123972259695628331994111342714294
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_58 : Nat.Prime 34249185172381879474178634598291273278395252475506230687349464628703286463302986950871481854745233601561268973568026257230176049131405386666034064036015621362077083303219650267214003931924153316689119081087417862244893122198287607234934132057688625366572394736041017566094406692335819890919290252180964704080781038739117665148901259983873308768163300104629332793531606444736518645484279537 :=
  ThreeCheck.repeatCoordinate c5_57
    11071354111418240415805349829832154438445295721990750609844506896037209661129976856162381209026729078395776099557827413740899680711292276631337540941227048579462178255242783546114236099229667420055054087078193770817787918116664302538211571286393733405768328261680981257749964389824774203182749619915393160054584331772076421900533244964723601417534863642952226555920666048973128938698995853
    23885830795741011771912718513290426906503255751049732315513125243151228994409896349533291861975197793897044901602944195761096977835691207974280899379918177789969329772219939891548439835235709860757068916829553799265845871478046424334774101143004433121213669075796109112607673405539314702291456390870050124550768352363027595491498315722666458586801338704695819883460362970564267991037694075
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_59 : Nat.Prime 144257567946072476345240408928002843048600803426832243655115945016098242583432181037070681572186923929776064916668526595453501518941479488637335477719697797177068674873161166925505384561264533769870744505718043868927254325554276076243057938020303091784860683088740644037251897420983019127835176750258059239301271958644313050839571459035872171521439734438820178831370694451934780366697474155571 :=
  ThreeCheck.repeatCoordinate c5_58
    35668218277758421710042094160680316359311775139998063512048498925182988746593555769966284661133167411703348339725999458820731506596378335866883846224922788561340860401865224941665181671229437201328304259303918337964278964630844337330199483060595284293442524038188054538533215775055838795753322743138835704457182503742211317947359191209512482633259007196221832615690033148210257686893446111310
    36221749978697193503273473939170840695587071369764342179213660826812273989303568150464200923197395489528499647086647676158003768847362568078005143226193819491078149141729765241298887771741738621414407783502170987512590732444680773973449996785815337997218130676863318193578120441912301253432407900755482549497492114038002459125949460220549185800457885527351016633290165420708031199331972241422
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_60 : Nat.Prime 2308121087137159621523846542848045488777612854829315898481855120257571881334914896593130905154990782876417038666696425527256024303063671818197367643515164754833098797970578670808086152980232540318025952214970709207129341530303212366528300141295761498952297129102458185501826945941177307719499818300825665086556239659270051828674841268674505508503186819984994544514200463699032278493549458640061 :=
  ThreeCheck.repeatCoordinate c5_59
    2052948164866186616120574997527875893060295020318172868715543352454638203242613397081924990355962586842119558392750510150847469350983863083388337367904709700939533406375566972811660942438613258001725128288547418577661479974637497333372056152266858022100351210856788658500270929361964000254978505408484066991248025185167888773190141187736474653256942317540875794306377814751775814088401948870472
    1798219430360215766621823332386347725318967946010103155582886821643909224459570444337398224354808342178355794247868639186661259432814257693328818203888013558780874362186059905133249656853847329067007258718872117221719442829956002209434713803263046484091011742379618927691498768448435635697305432325352534812322136554385296705802637656289274647623905300585164143598664614510309726023269473110485
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_61 : Nat.Prime 6924363261411478864571539628544136466332838564487947695445565360772715644004744689779392715464972348629251116000089276581768072909191015454592102930545494264499296393911736012424258458940697620953971386524225081748717764531930863125063011190286070058531297133461254705119180280540091020099878551976614797178689850935835944882158901147073875409229515205008553718242578807583703850788221088528549 :=
  ThreeCheck.repeatCoordinate c5_60
    4644771378351141048679589986960801888088843624833934522324077321243199308742355092801556927283252109332968967775629256523306704529860778629675171229777572713241684975026667949575839254512036816329173915022820041031190923175257208975562251512674922419917157409741018521944967789565564526086569720251406090917956707877690756982601780877359660526522795435057075730452946656452766557390890333737596
    2690469287206393526593265967477483516757263423570955492398888328622794090268597117577358075331686152060831052645577542415606901829612359148513322135753405380452389467611355921533788425428409548975650482006293972176362081175452284782381158120082629932172530302932647592741915330346522731354906072746879588726533787575750213519932522250756241265363865061313117407369148765616640952180838433526500
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_62 : Nat.Prime 14042608694142479137351082366687508753722996608781557926363606551647067326041622230872608426962963923020121263248181052907825651859839379341912784743146262368404573086853000633196396154731734775294658554203732738188136237620377270682796814903829832411714556933499477595738526438080686238038848366466599899836837245589566809029731174212650222307184610709343875648788829198526870584617598891001058469 :=
  ThreeCheck.repeatCoordinate c5_61
    9096850263388055319357937700448462702536721611201364446215817120697224322956954666630504597638256954486770203090307876149173667535236531010088588691282517322820297206203961045776550682708221280887937662838363188684771622134189363459959334519743661991628963674042909424765752027849505112687461713868702400442462816384247025923012546893517918053205900244811123925536990684700294756374129244043631888
    6094285770029963794178349325891837412783967074367696396363641803964958103480525856034093211698393157076044633648177512584928276552765902118553469606173589416521843675244741872287910845686594560496320895520374289187301807530373907650612464022675006584671791640431577501235752616922783354072750087972969775602775065633567034851537442527206607523355750423657466074931251588156386636419482304085281971
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_63 : Nat.Prime 10907807218046247125306233835585876089361565348924968252706498285165912499654534706317055810184425743509484085470074480703230347364972635414326936998809447705013786079801568170290319092574630857044099499535396704003521973459242534008747532043399917346144725518899725047487623210758987621116600438122183683180899284548277311252897595575224962107891734108757951539322854713645368654358084736030563887217326948229 :=
  ThreeCheck.repeatCoordinate c5_62
    6622075200919757702255337602951474356990693156705945161829705639755893768673493235172561372072700588714838311647946479551479166008953369174403702479189173552977593198762996648028455025505666729147116634698588239944150252582944393154820668547358212219495875163136579366246707656725446141776988787128970516360669589455227372721490937277497995751052573825345438451142568356323379535152541029633133758913746847965
    5678118664387328849392842962931044117536390374660266365813757377978131205917512639885433906486389411586902714329435272793178930343239973449327234083907758681217789417505982336111712058156829194851745485924460018357800041148156810973871884629068127855107864750173180112361844508617044165731036268120441439564416156281552805917415375034774327558936435925365760843296802266239381203236427598905003678580060669517
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_64 : Nat.Prime 267415801757621794524007628713223338206788136094244521683352511959127510841530572860068940242481381527878511839384345968920395195999669129817639187462812419936117979532415245262837462873559650091293143330610110995768931060063994840554258356597537266964155838881690313701381117789030490778992578475341704772291534890948184524265116184261719368197639148388185060019087874872157235979467599082359026609868691072414779 :=
  ThreeCheck.repeatCoordinate c5_63
    5846163156772678266195440987326520354309488826849639748191666611408193070467818984625621246575044733234850564963813685299816835532315618890768479112121528003793819332374340101988234230030829966557845679123097686394548512020992999402337166279098202025114793980105234515552130613500917390169476592389184020522773403058704519991593643145138617679296870019583731945197705868702971510088858993043191863966306269092595
    54838510223525654757718418048876277609698269163893320261827548100724417523769828899849912918516303880417636657439971789934933281034767745640876646830299908215470030168363202004060243588757661772543264060043209927057205612111815980388301577819881624848453160884343622459344955470290832553091419424778738725361427881632675695816804611241147603623044586250849949006127171407949171661085384487310771396154850905525447
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_65 : Nat.Prime 19788769330064012794776564524778527027302322070974094604568085884975435802273262391645101577943622233063009876114441601700109244503975515606505299872248119075272730485398728149449972252643414106755692606465153209947071853111732855978330225251439127932698299490325129229472752590942359126696599819927028446235999699431938200194835061655619779523791695026092421415612060690236197486636824976342241122942633029719872279 :=
  ThreeCheck.repeatCoordinate c5_64
    8471678960599806075375003663611073519094892123593583069802250183328075272294951713028230541203020622507654557530620080677182449214915811247720515827364222722767031057861905837605137710506600152962991715632551948714104101423520503439713800613964362174536527824126794946647861840828674797826338800301205030498345924732834156936238363074598189441415065258811896692638888455541552371845414279394084078427820497322211222
    6301466367444941135391591376380647927686787562224040230136181851856309524257097233975744474020169247113093163878697874904353145188318999165112949473192755306692765060385674327881580611638577648789335598153563025289765039370730525316435667307274027350702216782072199100868763520457895213458835655129238153176604459898636712981101777319211270524609659184889509888240363490252214504220573500961862888418033636015623787
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_66 : Nat.Prime 4209313355342727024776017464030709946049061380884309110078870273414243954736535195641089915676211247973277772797709608557378459821420014408589107434637981062096087264446526130432309035057560722112051886802111776368492325199078529382441462178526141800919783818476319009065282884014639093336455623942370681077531543789887674514553433533541344339132661945290849021836720969606174268074637657818111538491921114773097312742775712403 :=
  ThreeCheck.repeatCoordinate c5_65
    1402037145168377522771661957221028508792511169248260972051178556625891522304386141181260287008803312291362197477192949690118199689799375266279455570488170665335966412083398008353025141662608910720007229354756964792834547345569460335498757992988604486978315545582725148092845624066969687229688426307690392846594085798927577793120020618187518757109807795137395392690332980675356543227945416396526532821429857973339065926466309490
    2126735829846783382228568881289617290051130521350422510128075383165574965027588166540024796612635418293614654668979446753204397753599413679892059795241897719356292650888584678031072461248732719046011135158870822680276726550895170728785458751883161092141641365785146462028591238171022746525788775328819813398475354326079920757617622453318318035193646515937512170241374127200177721443429480828062159954965779850554573365553072138
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_67 : Nat.Prime 89842031019807044150547174401827245756501074009945147335461788012622733113877309434276231598014168354791138643096151530203128173776714683551609139704269686374366973116146072959805074522234639812853176124758043775563631694666615931625184916175271782645403256759598823295816537904484671679529144943516352415410834412568273997054595690522778765768417067611650518699760185425718934077934604782126019208818364700798544813203771930060064083 :=
  ThreeCheck.repeatCoordinate c5_66
    56477688226327070538032164061932941810006330129755327837580608688843354390324875164496686994642032500492213546797520916368139326940613451272318106891658620166706140444551421176734974566156710622012312436699415596495144973901617460268234270099204316912277732384553494775731160710261978643236523318145637038613125782142318242216877143999856589946528243210155768880515415599558581975190054506948206343289403718293037971079603462267203485
    3607379559432984598914430095785268543714963485977539840305459679817623774745966839029859614885140013918491342396092794365609513097901273956846437010526042350027184147463622870395440169207299695780428676749971453952067377636784764962712597771656778223113490268026321531941660476582901087674316453458126504340002668293798608192137123083888364626566988725124892071694279792511013579122022082020852362959392933278707412658011169494851186
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_68 : Nat.Prime 15452829335406811593894113997114286270118184729710565341699427538171110095586897222695511834858436957024075846612538063194938045889594925570876772029134386056391119375977124549086472817824358047810746293458383529396944438118761904095245221568721609329646749395698005024802166494026270280978221431944880394674266222077356162636442745342758832608933707001273654014044071071106697532198988811993069479974539682608764929502387706809201800809 :=
  ThreeCheck.repeatCoordinate c5_67
    13475262418916721946928385856613876030427882959058868091164295910152899081528265527716626562807626855778405016207503884109297797669144807403274653473206820293753469211548437353456333059756828989610499487385422047530351431877721637843639804344361525016012806476272466307494346004896540397844588538373167868343150453964712675753562546662451441162034491224249713712847892882694494778898319332849410687210195426273533343435234146796876756854
    7523997996773056710073057589079092602786413229899600580890040657313299564142081177653377464745260780497016546866258335324774685150707685448318330341203506841733051080616971535811679875982090187144631953888208960960786780600981524645704673853664491863296005288806429328473490685034209961014069263746571889490783730330390724654013911653856508098740149149616286005144072618421364616570870567720573736978384954291226144412936798951957098180
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_69 : Nat.Prime 16874489634264238260532372484848800606969057724843937353135774871682852224380891767183498923665413157070290824500891565008872346111437658723397435055814749573579102358567020007602428317064198988209334952456554814101463334531904386130791996367170795371958839838437478775078211781520338328253665196603631401901561924179035170135907697636735067599909789637697736078579129629591690030382426417586037676192431525003885596762564615198136115239087 :=
  ThreeCheck.repeatCoordinate c5_68
    0
    2734595847129100513859140183629095151805498957733505265854266183822894251613835163136690246799473812228378752583955323859223020026325011706045946099716653160729995322923190793037024964359497630008593470139645095228118806925156231371387720953769098686942027879160620235989510990715863484868833713601550899112218026994499023760643080164070343706879622983417045386073614613329210615484542225490352895764441566125308098737680282184295116067823
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_70 : Nat.Prime 3240411248126916572204441863027817483642776195394056312143511706777185272195558585850981856974277700995749905540672968387352328203056981440557262218511546295639819122995844676989455662958078569133258492181853758218660914190672110925421969407939133005470034308386003732042626105498693805860096210976200740905065856679246830310286803489324554509177360473209815392061079613312018918206608581118886282748053793435787814150036459838030731187758802928827 :=
  ThreeCheck.repeatCoordinate c5_69
    2083272459921428297690971391180219752173245138661984798188219785109004283855930169731439379622059354833354337398316729293579569898751500247160112617338226912017052478191995831348919793954167296428462116632255744221029064818575015745651590454474896152554499104943633697861135245961524403364755193343746178651961286126517344471502138790549076831780073031183857442177297392887603947827697637776749930411158405735245731170482529499234748989403886346291
    941576879554810175875633271124738869985610695869269146735066865878931534307802070635787237704333564221114147813811474072879823254397054307166856197103870504040001113773677734125374423033498364291230118829229207040467375757310607505473520417084598179976883435358520031929925940821009963998981416120021479415874170819943101238581334271987583153672433485208224336727453096330098324154230181367173703947054307685005333106220238329728231584358004963227
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_71 : Nat.Prime 883894962028445237253528808225709300000427071028430345880980938705047757625907171617667041781024894756930808524124573976084458331816025446161513336856070564901103399870771687373769853326936047620621719339200926089344532157740861721750344910280177196747491641092943838509481145469595652250399158197625502309650898423424180493479132029598331124032808041138936534274425022331812669941559506319934225040552254387825433259430570556872071826423904671655037003598741 :=
  ThreeCheck.repeatCoordinate c5_70
    121510904635281426426267267500232160727255149655864262011809639027404833151034254284036030930531669929937622231907650990339323506792476194207251074459220744141481899383606604644266227193004162640236441609726135733607196799974388481301267793789518426899802532128221889442599955304746742564154864931972679318513035779761664167489466841529793899062629455985100372965971542688682521428191589123877952229971623504931369962900496913589890929086495673413977002996341
    322381680011282712645851751612832153670376494494525756132249257026118389180727842399119979281278467403415065845250929506703201503400041749038523755464068615604104552730482874980850571652483725445433997677507038977842731356690296324050050743739547975558483651145766022952889276282753214824408351841998376332710604968293318267532168221223636733834448736331303388663310539488848319076741222824746908226425515887742720620273063233689087331291865864268256885006174
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_72 : Nat.Prime 10238907849829351535836177474402730375426621160409556313993174061433447098976109215017064846416382252559726962457337883959044368600682593856655290102389078498293515358361774744027303754266211604095563139931740614334470989761092150170648464163822525597269624573378839590443686006825938532423208191126279863481228668941979522184300341296928327645051194539249146757679180887372013651877133105802047781569965870307167235494880546075085324232081911262798634812286689419795221843 :=
  ThreeCheck.repeatCoordinate c5_71
    503459347253680486825215702902526363313193716693148074341477814562118610243782868322597972434161359733837900503741293082848882142939027319965354508634733032093071141742803397617824179030311403390516279411057043127968339695999059213035045825553802546208630140042288981388107041776135263624024429699348172414634363505988170760489209040886199078218687841037327584182703000264017636832612163095569198710207833624989067960363414562108115752578340407923271423804846190049467651
    3793121416678387060717083294302564900047528641930017104004951446819418757500971725512321220746988690787326897698167852261972858667680174992602951673460663748396786998692985108317956672850260676294574019400882840479509941522747134067025331248333223655204963143926175057526360188236853058016266184676630093265027401976914262223144472582787769684026678638183696450456641467720007881429202505370357083760865752127247825194541385650507115155084590056219669259693989404105116296
    (by decide +kernel)

-- Case 6, k = 490, c = 7, j = 237, smaller prime 7.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_0 : Nat.Prime 123031430074573 :=
  terminalPrime _ [(10252619172881, 6, [(2, 4), (5, 1), (7, 1), (59, 1), (15493, 1), (20029, 1)]), (123031430074573, 2, [(2, 2), (3, 1), (10252619172881, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_1 : Nat.Prime 107913672926486457097183 :=
  ThreeCheck.repeatCoordinate c6_0
    0
    84412980216930543191458
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_2 : Nat.Prime 1675523369311858855158057828607 :=
  ThreeCheck.repeatCoordinate c6_1
    0
    1073821820731507351322414221856
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_3 : Nat.Prime 113118823411891319613729884732214407467 :=
  ThreeCheck.repeatCoordinate c6_2
    0
    87429622360025080490592613733311504361
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_4 : Nat.Prime 339356470235673958836803862674447612929 :=
  ThreeCheck.repeatCoordinate c6_3
    0
    60493421006900604432286638409861932790
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_5 : Nat.Prime 1670651902970222899354652842133572992707383 :=
  ThreeCheck.repeatCoordinate c6_4
    0
    952192952516948281869716049791391793926281
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_6 : Nat.Prime 5019548821809668361141524930719898961965107752053 :=
  ThreeCheck.repeatCoordinate c6_5
    4002420311764340408800700261865210205101361933838
    3418237901874393669285047581001724151039749329916
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_7 : Nat.Prime 100390976436193367222830485723354785796801008152697 :=
  ThreeCheck.repeatCoordinate c6_6
    60065693253958898639749400381315588697009316483429
    46067946494949828681629416315089702656974639473514
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_8 : Nat.Prime 510087956745968605566342817543960556490222466942538767957 :=
  ThreeCheck.repeatCoordinate c6_7
    42417149443625788546639803212180021605926575294133111746
    141260806666495895475287790048858927372137259037655849960
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_9 : Nat.Prime 67858257742641625665134700486574990437182619961597844657471615513 :=
  ThreeCheck.repeatCoordinate c6_8
    33127276548063293384130051933392188004054489421800944779318779974
    7862846226987793548985138842216935370366829338587356933290504815
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_10 : Nat.Prime 912693566638529865196061721544433580359363115018880073287591655297411 :=
  ThreeCheck.repeatCoordinate c6_9
    136199762334932630896697214582173982499354498891575301165264078755201
    595408426524093695736870948873360635089850538024877977029887109845
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_11 : Nat.Prime 210711738342704112918084377529520291803923543603685170190007738088990488189 :=
  ThreeCheck.repeatCoordinate c6_10
    3174067469478164052897788260455703138355625326851586416547790404500655190
    76082347797742775880102883033348514435576742671694314092725275545235852305
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_12 : Nat.Prime 4098554022503937700369659227326699195877762047027363290834175242631093358144599 :=
  ThreeCheck.repeatCoordinate c6_11
    621778176843383970965540345581547320983880579976321416642516255096639951070055
    309154200629723034351500811260953853426801301151022743642906460339688538074363
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_13 : Nat.Prime 340065224355196718875071365409750885680370592943527319916952904534362879358149210627 :=
  ThreeCheck.repeatCoordinate c6_12
    0
    121017299714065855140307392665607400720897565235348388734952028713623410675899057899
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_14 : Nat.Prime 132429559929298127051205791403326828905192638139796315734236066568958553480655240197166057 :=
  ThreeCheck.repeatCoordinate c6_13
    0
    118251108555170729400480836068023381034889509560451986930764302331618097986250330722984981
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_15 : Nat.Prime 51797345976548504299615031355669857161200882783868856698542568394874044696860066421180587297613185628388816497 :=
  ThreeCheck.repeatCoordinate c6_14
    31111305472554753079591090456439527877414253959751777248180876391979906042632277029209873836369694492575381763
    984661818824914494428156459688623099849546312713810991001805971003884505847721719195855488730814725836565168
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_16 : Nat.Prime 9636896218936849224943376583722376924841424241938800788759863288388013748941330871069686197081692411892079644802781 :=
  ThreeCheck.repeatCoordinate c6_15
    4349999644346029273769111416512741273468293987338023219154938477375335213813708327960037816859537708476039573537326
    406088307145954377267074836033425500687868731819487596307221836920185217609784111070931770551557066559429196498309
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_17 : Nat.Prime 154190339502989587599094025339558030797462787871020812620177397964903776581315614227757540349990025475244022012636669 :=
  ThreeCheck.repeatCoordinate c6_16
    98124471978492796041815643800304878870903734398483127757630518185966112142021425457200373123919400983478465834695718
    71856022091930660574648164417770297005576585835769033459173115605256349933946763797238502720348338132742995590988587
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_18 : Nat.Prime 51139230570580035591878321726193835168378900613666375776045909547103513656132108492266949184579037749609187443514102760533 :=
  ThreeCheck.repeatCoordinate c6_17
    0
    50135743699832628003843414760673967996213589117718522372150393475826663554280064929613287462729812535673902531707230486131
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_19 : Nat.Prime 886191726557581436771659437193212969632837968734224625823099567251493457704306493994585204151200912351618554961423234888186679 :=
  ThreeCheck.repeatCoordinate c6_18
    0
    471306748840320164477270013120385935212760974780909921281779555394344189327482677512101030825363737880412570543967190337708725
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_20 : Nat.Prime 365019713593888121061936207201572842552857060807720920702657242453268193524863618736295350210013971730906603256341591461715806589109 :=
  ThreeCheck.repeatCoordinate c6_19
    0
    2013806870161263435944076965821168932283188594883049271335087411421595636382684627141114464857724155289830876917374206173388448454
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_21 : Nat.Prime 969838397993853855479269281851804560875128461998952484819083755021727417618833093520136075509215266630806842153008763288875068382638586623 :=
  ThreeCheck.repeatCoordinate c6_20
    0
    448225133761533223512142540141663384899364509756155543356151696359062176270334281043982673642286825590631904983240223741576424662233947732
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_22 : Nat.Prime 19396767959877077109585385637036091217502569239979049696381675100434556778087246686339827158824122329956679824498685576681612328555070661543 :=
  ThreeCheck.repeatCoordinate c6_21
    17922425510708146865625259402461451214546061244586025765399668746565702666279478199688258683534631728879525632906699620959053704302160549423
    2070981068201001726506873678043907494904543327450632519782492847134554513492870892048827499740319582041699811876236461755864036366632776305
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_23 : Nat.Prime 773724332064793842490351255807554686342470842898051993236849366389005659159684854015710010557472331333694417179622972224973886923729544291760399203287943101044883 :=
  ThreeCheck.repeatCoordinate c6_22
    0
    237260858425480518238877265115436878911916845504933541072900759512351540033162884845521643944163042117114490132249907746244433043496070639757222960984448205894169
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_24 : Nat.Prime 17727571896268556519138927973062692973478691952480167269042692682704897662666699375457124840005145567495073168457893233288027555680493949231167981318327530682816656873 :=
  ThreeCheck.repeatCoordinate c6_23
    5064777109133252733011897810171784290704773008320724114186095597086370433591482756406549046259056048889182697906068752294617929741991336618385156338605791760411860006
    12517378929522288014056668301951920319160645306476140217170421324182018206095688948312369413593820514079104916471098549631349326181902158117362543825188395154107232314
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_25 : Nat.Prime 5546599222285902347453188363125532590237211949297985547703071688329724150998163556138617898038214918700354042766918329330014244991714218843520394310091674500500188877932877922403 :=
  ThreeCheck.repeatCoordinate c6_24
    2773143834994054199857906275142130684971028761355045574693012041899611326303737649692227330635491258142557812137820764615825459147354456119841542492176655570002838271062227546156
    2250903642546022063397444428949324005099477738739506830912725461774289705464169834110306546866955812738469939198975168010564574740218112808803521117942121658058811720788066594802
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_26 : Nat.Prime 31699657638445719372851784379893613834159382346454280698926305565700999641025456444192734357222566524115318605679947732570734647555778432707312034133894957087006364334400946109688386629 :=
  ThreeCheck.repeatCoordinate c6_25
    20190046615576611257400920930962128460959963847483469367135486060680102988936125861234930778397567519249704126851679535836697875433938613796342638723468029731033873204789450782529827647
    20638518203072211966512299916215590024771803669380956765401091490775885130085651338093422156991495970930839988468292460453197655741870594775866304909162145422104181791424024895496935099
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_27 : Nat.Prime 37759358852391578342684908773223925064679422531810452766605568754418188217716380171993148498908624462512025290985536827749020798794987728922962753974372261481153013412661709717802037010423079925983 :=
  ThreeCheck.repeatCoordinate c6_26
    31627555094854747759974208343251575859401311618138707589852539963097234244185925180866317696027669515965383256855796053885205998705198124040415993991271022110828384758784654341387936230195420603665
    27660094679571355911261843354653716369140331687051591886622199624679952215066008178387690914026951365634085131785759183906641926966182479822217596431962824108008030749748510910777621659293181197475
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_28 : Nat.Prime 2954594311481936222158408741687225688461035454269104308081352543895714391659871315698119883742602046882806597450311930421761523653144723855203247271119079109216470899866290203175226439409167504064677557 :=
  ThreeCheck.repeatCoordinate c6_27
    639429710837283347040402787937860630807715393249005544015715458536944981369274898559535636244993823382539157652275736857351188745426484330689971456115486510941717541609595435456136009520406815581090429
    1472423664581857973018489059186509119073924141280744227294504709549624444913139893828474062544332176978813233373091894898480477658304498812811178180993533569648811609025084931660720057795311943465461903
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_29 : Nat.Prime 3981349812556491101625010601124066018296662576535342149839165488453729943477180686423347071721819298098123473798817621030080344867628142585006207595369645631762153518011192311985225983874696824215494443622515071 :=
  ThreeCheck.repeatCoordinate c6_28
    680126035832947277510876478178101141526877922545251904761484566863172219548405568545292952206137498211918190233903517290947078505451041847918899676175467083578677109120813108930147413304757627120031567598937204
    2006807155698934260606394244354769295690848225875346488164250204815963413879039617027173512745166763000945745063381483824096996091610938383623339401254556703317369458191415260753488831766951333076793178823953855
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_30 : Nat.Prime 156467444761169853366180830414108224841271966295040968159452623703471563572853872994779468588267861451565779914406169946494223315190694598027403040474689171270708573647364106280627581208531282937005553052370651747255112447 :=
  ThreeCheck.repeatCoordinate c6_29
    112641269663465919008223406561707963898067007567176788138536691144095536661807081449609551489368604084130896202165362209874892017169079791239890043162436466781411845869094557108173212756033406845810451528465873797462661681
    66972100692608393131908680924947287135550010955753277743972805665451398623729279474342349978556723314829234231845062074742389427532013202529552664094924690077223220175980605108129982634858802404092104012468228008254897208
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_31 : Nat.Prime 83939458893665653273551767870455276411035736651229871769709446020346888260150296688641744621746027769336951418038283268229676675668734479551010521263587578864433583209468872222437441800342828876728113043821869114588539771406385340059106187481 :=
  ThreeCheck.repeatCoordinate c6_30
    61545239289542861759312119941133136933638989235732551187336147508629495204925024646215396778502854738307173899872512328029991257975559924808965464784080525101771294515931775382142374212099909438123479245180419223666559194871830997053587138036
    75316574089831629167828112949216606891944581764841574135573737295262250888265159975040037559639643817274855366912023888395315870577631700950265504598739644503678143215007616462029015745422452553864916261554781421048339419035058245538923411863
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_32 : Nat.Prime 3174002759146179347232812998485525366930494309992955141228023282367376885781063168687610289382082548041938143970281605221565308950378517685805549070002852757831874657236832914528804078367892343986591132030129883577930185002099484718275874915201937 :=
  ThreeCheck.repeatCoordinate c6_31
    193051154994163718002313292385860303481887272353074867494183408157488191603029079888837905160509601861310817621521636679594056512680866233597352376910751328592707859414848077350539123627224501888812604281365371313203630007967615600068314441208737
    1072942789049450658454050935805912905490343590788664713271760340094518864522732900067818150115486603242033440015245573125228339739023339634588522909379834972724944194430041184911117284402545486406700429941481914615749573911374727701721084665919431
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_33 : Nat.Prime 49984195451034032360222339100150053478421424393769057564058910650721451197280182780492486837189035966564441891243994719029210295374677636738074339274399923165188281612826776135301356970779763773193666061680654667125711411748709992079280499049130435881 :=
  ThreeCheck.repeatCoordinate c6_32
    34995721248760454348008561617341287370562179087394696707326999630207289590621724825501358966789228858850949844778870922644545994269843114745301701385285022768220106255601449069927466176492292133635618672370313790209971877154616760329015257561775851358
    21644028964079500206400680463398693637814929173951133322829753488576548156174660237472403337170156051073285494100409523894389687797036926063671569247612789128928788534327174916648925590936985545974968551448867190963614357858027105400444179909447979449
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_34 : Nat.Prime 1399557472628952906086225494804201497395799883025533611793649498220200633523845117853789631441293007063804372954831852132817890170949111487618474337466317956894289053089893086535358446121156685402769108029672997813160190808303681321017850211803916927307 :=
  ThreeCheck.repeatCoordinate c6_33
    152894796853165678996532620413317251880237745730537187603114241297167834809691197877550135179504607868753386817380683100932159331315020654556475497904497972341155081940363401487020966595828517242193427961787453166970189778014246098645725028635978401197
    1364539705082070627952545863547500789021835858691936512861568275997537125198656058202216511798329899654200966291008163910263306445388197532488147097311217402630467780443212517150951507263582229544950194234590054299579745235518609471157274774131912084684
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_35 : Nat.Prime 72625836369661624202626413376379624102862847529960990183196059761642651274819370855668851554751576722554936521372134470876185957261788816464171905788649639633906978930138388443858974314738997871877446778473975220185470216749507989000906397653536015375115471 :=
  ThreeCheck.repeatCoordinate c6_34
    49196361267297087814873803567527249265844548076214555595553385043443879594389871867104342850574650888205973200039327545345905603281526603790370248147006264903938312988481233671558563260893795304291562040088063989670640608106509275161454480703399589367566227
    660079151946483645807217566780232196510231692710753922364863973546044421027130787767704046742910887972861443875990878313322800185447239733209202405983546624241638237568435319724838120236595791581520217374784332218595515318677136623433677952704904539893493
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_36 : Nat.Prime 2541904272938156847091924468173286843600199663548634656411862091657492794618677979948409804416305185289422778248024706480666508507149632916768528693804118779421975295038997070717063981520968600212386806231685173686841009715496731664838214621446057809555236621 :=
  ThreeCheck.repeatCoordinate c6_35
    2300333404558891421920455758271542441435288560324910327967523910338223087765817437085974454896578142287329699178082629102663891983982466288076100426088944334366752054262040412217856272187516294019239714089230430556211381316586680033217772241136329991224449606
    2432198590141761023830355163785513503932534625876611360905507203424770148933981559450954476037527863327952686268920306605412862192841559229098696412277268616957309866236802006436592510017556037768087214304526025833919224350047847263014977837784412670388666252
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_37 : Nat.Prime 1118257936147403447659084281571219756035142550227016977425257268199966304059794460344421786064709846866974198901235914934496790880342175546877788236480084251405500924297653568975371101259356274824262376297689409071698127095049485807677625353705707254501003529365263423 :=
  ThreeCheck.repeatCoordinate c6_36
    590503747604246630803684929381432055020690347036806382337804778592089948171117115864470226410902913086105808880754956421547736165362172468164825564654927532836577058139652092807717268368398430130062421156899322385096470663800845249421506439829117077515724750498052475
    701470495634551741151934849566791728756684684192206545486038576497534139126486529317931337175866744910131099080409048487665762879290051548619513378307656052665164223271305857821840031953186622485928066258583249513943280390109370975362748886004154340466922336920558709
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_38 : Nat.Prime 28232658113913494843048900856828585180619243965581497629055470250244549278597630740315616832775729503850497599659503144351240479355998915944719510067230028226746824623676859928541100863273348798296446969630416317888679705874917542890890167354163529277357478122354231284521 :=
  ThreeCheck.repeatCoordinate c6_37
    20691194298202556726965811764158842869150164655072574077074413534938425491057722306773098350382792456445926152968541375488745309103766797834734308357946910952392353123181871588441004513175138010116737151781917439531643045937504419494692804714903137616666142699442738927312
    21437074020181580370907760271176079273522006117345694805677499276203265969687188487097025760990062131292265316269512236429169343999163776745423372561658851048090436922530338455494585882055802906074543934136059505636435594085033505091291205838115863343175182757539826377696
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_39 : Nat.Prime 98700525786498160566453665928447028933889458326353948266249052330747436941498959139221186978878967073576224093481633207557606178614191530193060399705318824785668064122726529470557735542322872130189505327992463909470153732392162934422189819773036479802291692500722112241379889129 :=
  ThreeCheck.repeatCoordinate c6_38
    70803970914396787233120644466169394550377329574697445855437916180934911849293689922223237603266337579748240528639246472501819779678439012149413253221138562676007123384680915337951902669818933127995887765208200881716143662740043725593831019077396585546976728648747511701409748363
    69060828085075447547059136359712012693631268401200154330838507416144419905868593876927887821944193220685913032593198386190498533153948183144056577599715666323719221292130152916937881441700956800726240477149697264000910525431594190200685229204285455796508812103982114738964136419
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_40 : Nat.Prime 18529247106950872679461479612079217635816935790523079415919467092155877831901482597124271873918906246656611701517493965321204523123599404346200083645196347437041831606246547884576838481998410348281712972327832528923092917285926925627043834152474038374936654949732766717369344352488359 :=
  ThreeCheck.repeatCoordinate c6_39
    0
    6405364694676946425482631115945751544772118209807981497041124870001339634453353163984850920241838584903028380402488074380789111987942166671019723390682410916707745512560483525686264920048757006585898150610388395893778362945383434410952172828834677593361955789384784399101727943395515
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_41 : Nat.Prime 12180774992414471632897066928868248168650973066909852469516555196508523125013228531180150968748684507333370056955271700416818750615514900028509363215301306314194222398870645669215277270953203071461205188027287253311921009608014610389592707268525887407323070951881203194029358682314104418859 :=
  ThreeCheck.repeatCoordinate c6_40
    0
    4167677672013989257719541823651757393447155743968897182990373823540728246088130765038530265484711989174521846294752041356397522330487896000507386681629690454388075075119925552123432387701811228901006606262628460124051918153887615757270965695832769536684208893806615924653017219659462062360
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_42 : Nat.Prime 83941285199989311244248113404298100919478700588960543333993369267588276409569008429774689808654996724386687995617377028876413185483001975126430256878393370284968229568099505265765051611493244800268497744272239196980405307629632652249896477104807056518791936257420681169178643141571046758310364268468834965518523 :=
  ThreeCheck.repeatCoordinate c6_41
    50144541665892916673465665006703525400117505748556991075240998783453154729116098470109536355698160461247350064659177398558753795569306453119077117277128877882042839259622771696357396299734954169843941618802996521886475932740258960932963196286933350920664212081154843467048026751462801784212118093311820334992688
    44821926949572270429051376760624432375770895075430074778544558933798043898089395349160143900650757648974427650213591992136269567266072264190211718443673584400983095952893990158417302495149413132678497293803566364069077314704270093451504228168187613228934659356203679919031429226492939601450580125949773702774620
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_43 : Nat.Prime 10664992426064123873075019989346899624582243124317128240251594978051809221951420885427722554096694844965354478262015291070372224694642930627934815330456174645777995343136803408886163749008781052928583765140946014369041812036469884736614884589587848165099743335284443909621252794856904246925581937036691506747117848542520277 :=
  ThreeCheck.repeatCoordinate c6_42
    0
    2381107070222265698386345322175679045890946599054551652641199119668314145377652598328356884010189487163886282680289878027799495266035521586136027972552042959546799028893009503080431471699186364338050081437713658231439948258883524866863239816371180624054523661998455812429127654020237692104754035487502703614567189282095108
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_44 : Nat.Prime 221217699011923775525563001102304230837938783635051626183640954569937253097217001730577745232493987805889076194768808121133653673004370864931192630695836713111135447700271694803985109785285580184984911134840197563173572209106940962583899936516072931663242981600045211076796065132368881091907814406179218994763685845087807787645784283 :=
  ThreeCheck.repeatCoordinate c6_43
    156560875722097019795643098259409423586889724380842141561902472010738010584215498816730113229763834522565190129470954147683987990848646871492337938704345122998742696798253235520566890893097387570218601824964554333160565896887628406970880005425811212316052716416407528629802632827027989010009250553025385071584586359686722979226602022
    157865689741444863433248796030090796072775677227570107177601837878077852897013238454667832522820244567469637962609612799945125223475367700331283778001321217138321883378397242329849669659418947224173038196293899135609935539786229679221844011826089525828108171740659496718776775149870403190943046494563359019929313279855594105332412974
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_45 : Nat.Prime 6541849795180609889841949068597340714339525709655746689502630308542184448590901175176645082015312207395751761231703193758164406418085255217745228474937283280122497459396900966340972686927765239007122618040003252730162454575332974335440167704455397310267160810985409087080957459942715499303572347991044244108996647367258567530822446192317 :=
  ThreeCheck.repeatCoordinate c6_44
    1423879929583674843825864874810022082977446376662353429532853312610801107054335921855637122754885912914156158853524370385897196108046107293866357417007108123547217574194295295734785828751340227736398917189231836877166805989765242446651021783587934302885445149693502512403786980927339483368267994741119161195928521159472102997587133215363
    1625712007636512442801002093956789012364722987469288156387988838791017829107163664435265834862627479622156189658875812519316786925500399786983326719046189203520153500338128887756589688045841992913519350289562368123851743792026152706623019314625836429172582119558624869330157810293848241378396924033743715799205810916704791614679415563148
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_46 : Nat.Prime 259547890623790697379479329296599492841420682530591749906016857491411167997844004125133393628957511828426451126867824212355172824637532500764041939743136714138860086701572721182520344000524695048677522396477212673276915609755231662242787749074851731069060055424602572461589254064537643517833667824098799766402517260611071099647611627683395411 :=
  ThreeCheck.repeatCoordinate c6_45
    49372811352286848539315400734270113427488672674652408451336884012811863540928141264798772008671464125079045353681493284392874104232236100008866325046935041430046573079037802922233795909121112982097348310128877451647297551668858903916654814127471755379556705597695543680201875219411857427765973849716175123067926109600077980998745439516223871
    223500310756984932594504237150388007800131767470564786781573877413444450654197244909196568451094078365252823814905197506294273679602615216953103935354904344930909798123775760310397493534495798051899442054618014370927137097214864280309026861863073465614194220165239517257107651043689450072499476419424742739986029880501302110067886771223249470
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_47 : Nat.Prime 2829400076333067072877812351205165373730436995326168741947464951964250874892848919785168159165183881224799448317083644844475800726999446099409022892212025508920246464196733449604949727985656212316229048748706553796498121058570185884371366536829121903721877249847338687086489973964758801173795272367362279322232073517015489294818926582748304737980489 :=
  ThreeCheck.repeatCoordinate c6_46
    1469294950431759170141802402186193969002288502580134822767353963237023374532441400052577592678742177832988759080175598315698371096405928812787689738096359653447335228372970684606712770680744088167045843689476064228559173883720647344215952670173327269078123988032766256711976671410203750311393529181469447525682368486600139420363868553437886174183402
    2631751664911158721257452251622550882428564594980510938058055220005861241425232907075830158629716308386940886460596975320651896141055106192589092341369270719322633425537439244480720948110145549184895811311867212547565479881628848176016637191808430504309852674836313941922645317008455606696809115679834163356963020985543608652480241053875855340439980
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_48 : Nat.Prime 19805800534331469510144686458436157616113058967283181193632254663749756124249942438496177114156287168573596138219585513911330605088996122695863160245484178562441725249377134146384463625086331351551374018501064885087253157445905391864411148979634463169515617179974909628472384325774950679050144393059822654321589153707382884363130229617744786679659763 :=
  ThreeCheck.repeatCoordinate c6_47
    16545920753944756022710752917831484682722592631317502114557423875483915304144098476919126857636969596776064854330995044123774348499426726168247608283846605900204929153597537911455045709474892894794248907539211969855164535422888917130423136542367395712555568876042241163932822810547809476226037335765525623615566588909912669579966124562577496071915859
    10745534816184432138176290082377652069146726791180446265719923052650718089552545863662530197088368025350308436202427737316825433043488913544733050503914401171600311035195810853952301702080152807486450097698499109532968072280811834415803192501215263437631152842914172258544346818211665908262174864824179100514585712931938673865705464857830528833885214
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_49 : Nat.Prime 339332780554701067117308913092386688436865039286462743390501419154024571676774263798755002496839668059171422636116158609842827256989770570148223524485880431310314078697578439328907100802451955751106364691821697545169796860847671817066884419791119634400590250919699588387860462100927737780139434612519567975058846216151984445665087052117799193361434134831 :=
  ThreeCheck.repeatCoordinate c6_48
    160077776137757692414066142677274030727437994429484098787849622473818767262789985267661936331797043618105048283582895569901872502566792786112001029917772254184679547534832870141739623166056269407073419004474026300778515259829372738042245223535702198305334729044547958425515949513238072108490956530097635622034624331761917006763857840261660588868066382854
    23881776035970548791675249488469664134990392764821826632445699560588533519855062798726927273406125924347713305670457344453762832129374826466730897320109944406630013426393564096401173284216124437531520744835618122561922009177524899490940381261435546729466030546969182147358287491046951053132923379535248500335178814880733597108063978096715449892608169641
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_50 : Nat.Prime 270108893321542049425377894821539803995744571272024343738839129646603559054712313983808981987484375775100452418348462253434890496563857373837985925490760823323010006643272437705791140444027510131318136592240780819628546334124851586589755162727609383849516736870837182942370873025487248141703635102147844895758134666884200148964093775729899542909314118128467 :=
  ThreeCheck.repeatCoordinate c6_49
    55214517013136067137848396726437613690950689508332291395988741334251094269186014935771245262217965478177589054731810009122272534486856205340800573660971215936384622197020610519715692268031931099264756079490747259139228878817569946426948957006490644632720664896282921196356042135436058479531179281670162031447489628702775393878654526718711777087520099943961
    256538123785276706202781608621156109433428430126710029383124612720736123851496620776017408051482182233357519004074258960086851194679624293986177820575772651308796268342186396109569438853775769025036809762851539466792356469578449043651011127589807826236804255336255876133767642581616106592027583226023510825387168139791489710662578921059312227100828860547303
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_51 : Nat.Prime 2430980039893878444828401053393858235961701141448219093649552166819432031492410825854280837887359381975904071765136160280914014469074716364541873329416847409907090059789451939352142755814621583207425331301484015648194012415379876405543280855318746624590094441891952336601519811762106227830714879074315054708026159833555515659993497089690524040819380372216781 :=
  ThreeCheck.repeatCoordinate c6_50
    0
    1558143067861093151468020661715733683146359190112191498305442345881810219978000989429516863109368986205078567326169519018714916981933171834210600975157036750599982046747429231624800192295054799535037791485496791191150109233673974195519693944899438869563813938211316595449417712203335908595565475795257641452107829964509385789602504851784234632934298633631706
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_52 : Nat.Prime 17109237520773116494702286613785974264698452633512565981105548150075162637643587392362428537051235330346412857083028296057072833833347853773645704492435772070926099840798162749160388957930408009629040978141722974095368531162728142987042813077803872126362838743019693268381471519898853644005573612867923308905278755843576301888737104786614170260539865250927270689 :=
  ThreeCheck.repeatCoordinate c6_51
    11840859880340112966801058612685589992581334529420407882978261508533048875159754186636207691908143823769811017346190017405791996305629755018705623809063015300289300924266284500364556535839490155433552864251408776262935247250114237147588799656793319648350759210208124253329108531672028733072456018128293134342587132671915101953952813081075501851981523760829089221
    14536632978081540918320820378589259307945977218411912255881280284809235400406906178803492712387333557706493594856954087837315364492713323770381129765411056837123418581636583112639498685344744758561102123574228290155124917897349275062539289031303319806302666010183527734859110386936740206310259056901218100928844516819449616696535388206743651312946373174679598004
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_53 : Nat.Prime 804134163476336475251007470847940790440827273775090601111960763053532643969248607441034141241408060526281404282902329914682423190167349127361348111144481287333526692517513649210538336882213119721772472233296194146848426087416781044717299046060299080726033152362403328337408971649107483038375020464135065475661333306540751952211532645131444512812388848445692366993 :=
  ThreeCheck.repeatCoordinate c6_52
    694159714321533749985944712062222142570693869689719708517162684776191867880846731346363909861996941472169264657668258838414558488032473609326612070050987056762996592134186781127417600776186948217022062610690758930949387159876536427246565917567246689074748573196573386862005720070611900854921477468206005200689682776962669928528702362453133312962622419371750728833
    92536865140670670040120454708463418106410477833727087250525288186011266983803852267357965500392021082641677667737158868205679206496164012224011052358382234384050319508861420130938851436884093854576328631720773725102575643199696793383674753284754283870753073942133078722910539294595268880051805906480266708968108889877126415376109961408732501128357387289567876566
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_54 : Nat.Prime 6406975120668920686082404715301036871605808493977117863035147800071986540937444592465796647820728325743341802866714575673641088841783140660284686298427086380176103333998026207918960285965567543997196598001884511862793638281631541558720031251456042864071673825926539855784436160319014147437377726257775218118553926789840803178283642267889580270895646461875629072202595057189 :=
  ThreeCheck.repeatCoordinate c6_53
    392864556544149761460733112815425011396357547996062962688355782090235955959060455481052667849650241163593854511510021280605649950183751999384626135111742376528806808389683518622961209235261848203527038016963790978979268944221241602693463461577276054846746409430630727333961222211097003182672950908825725705873913660356020175992699907448357077903246965363866176285807205745
    3459000206738597789021301640204961773665419450116287835589632341061050953056172232924308768676356238873924361822955414697054853662876084351215137578057407372312102801191426512000659711981208697590869107682420039318193925449933342439802679115996052065229296670662140064354664543442382843627592317219989851080463785592124750833335168076231948412952318062845617885526826296594
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_55 : Nat.Prime 22569242684000897530695306798688434531787391545247003336198865112461134570039559927673457435871110108613248279319754157688179069623120635106407792556227886166376743169305953452718933388217286041906084643972010710575747375343420295661144269324137743390229709672800928278500882349223119694434248540497701819403923676697226799156662933942855424357674497894967542948096858079297357972228303 :=
  ThreeCheck.repeatCoordinate c6_54
    8096521806770823447546385156164405316338885156563606059285487442028526792997552150359789467824808187925593098987912718215635149259853405533209835240807506604632242877145750018114262159453380541220409181329025791864331490774229868589212241619514467083847041009398055263515056290038605625784110662560264315981207753991385477611564187118387101938052309460979556398604990654631776815726205
    16530534091088249000064684654716706029530940278329832558354771323847178415202698884990955887958995351678339200326188059915251388697746803791612340165758348910669549352300464727326793368489118260120769328230463041023717849590644150382263510611648106099641421409557498725803221700576086823823533948262158680253996530094114855725299956964379104190943312233574677174754393432134039206051965
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_56 : Nat.Prime 1325169965984640331186127898774476852482926471548053645643411841829259637208531150744172953093334261617588115429972296544771384830865606184507793132967752394717662924989689697829574807651352336480427142558553816063771979738011287365026552055417243791384188215680331645336173116605971956885746778790493641964088415041256008106387912552860138327933729592467072165427008703894900170968887956102423 :=
  ThreeCheck.repeatCoordinate c6_55
    1308481181788321525867883030698575992138544278647466434852689998800117137339248959976262030186983590589274301531512439479347624802859112435101059825469816132965122752606146813210163068832643186252393590141358093074584059884940686412288310220700444926034751620768532942069009867441140920372669384151402084135330295605930340658270446021899264766037573206504107163860573799909997108925755615155508
    430437245122617609899878099521155898861238338711861007138983938378148323554709834004280296826627624778596260076861622363246243840196931440322430837635046749670529156732775272448555245612183876979782683508759255314514607681901768672796915682189244473841690213818287739157530140351682761566722380267553702862927572440201636480863337676299057046604350018504992973454914763541512281018232755199839
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_57 : Nat.Prime 9276189761892482318302895291421337967380485300836375519503882892804817460459718055209210671653339831323116808009806075813399693816059243291554551930774266763023640474927827884807023653559466355362802754953595892370810865085466619207083981461614783120492433942143214815573644193111974904499864284992733598513594724583884680892112040506948930087294593375996305759443610693838957472733769028316423 :=
  ThreeCheck.repeatCoordinate c6_56
    3256305227734365313641542775947321478123501660065295191454705601940658580068611782624091269444551471572180957208188150337446961657529760222616177903023330934918557914570015123342265618670040620397799912759347438871542579714270654315968019144421554665445513826161502847200206062589153584566751718716237800229163520128848847058548876177222538250965888237085034274959838240561780870930811350692815
    277364368877805367719064704415785277082834051645292780615288559420562287646760787365417048485218540609942581905299962123546111694570848284038228684811966776547433181097617259708056457963751945273436257810319157168529329643046091601503023763079313802065279442585911015844204988490132644974480288286912537553759761306254103720583450721778191190210066062570054904314764723421554943219021676566710
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_58 : Nat.Prime 56330383700263293714389908709734594787212863799671702771275650049407876535653347714962563653129403166796388788358342470691102289350761887618944429355424291901566529270017854896661735627682143593816788506926969653952010431221273866534265791975399542092647673716413073705932488212930454413241774514347310851590201022026948927585294632147541875548646445516958110518523879498879514603100371547527630006174394747 :=
  ThreeCheck.repeatCoordinate c6_57
    1382695598587873391102798428945965483988292602277654035959155181500869493057306433547859257657908480621141911046990841529624923026701445347871641267230364005312585020803363723643246722530919180904344054070293922955905296828581883318048440592649510631246638205840199752322510834736219117661845400717513380832915531946595550358174352643596662435996504170004711748373930586871005092374480368550417468257377076
    41851178405865875282228665251785324757674899818522188926250256998515116297670819500907294266585277079737488044819946864523330677562334871295137109332107731203163322075384028457184074442463788470591210201257308192966061060564990677167829503043076792635245798849756052092780082951978730848733269568266282606618916859783505521374043568439778790642710456585555800732757381235363673845007424188793038521404532829
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_59 : Nat.Prime 36156498170178990434014541112434402580950910062200172359707325596056942758094260075937290432689441532347843274856003693935294091843672114143435177386442540561753200608537280238198152871970548002063601077914263151498679086294691558067008073652556360913034769320956253733871919590594702072924573536350202796924308757424819483713995791536640730862185167444707815390228444143470120414220634631566664017421758037353505303121511667 :=
  ThreeCheck.repeatCoordinate c6_58
    0
    19224809044136735202376033857397829067655641483874106932513921031559358334788081114955116398872875007595414703310334782969781858409058758224631235870659588429123238913847213891454128129984531139579141387927564419427790687047849129924516905779821940589185680567998061773194236441196897234701152486947414159276394634439894314118737570739017217542637921424327402136839463572305435507665488977561128962778533832551518248384840
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_60 : Nat.Prime 58114884772205882445362586708801155255561073744830461092413679816663830317642367417708655535705079370372996647984650634805169116949568586785549485124076337235286586698136208460939891612663181569129730044964809204668936740025294626003063903362193400312396279576790566200410512824990516741999682850876883992607189225686522936387789683769583387274933120798007383191181103949996931813058065524230337933300395014091506135676036379453852432669 :=
  ThreeCheck.repeatCoordinate c6_59
    0
    48865920195444448663622901888550474064926939159257800357879751974710467791664332587028253217297374478089890001968948804001428908064408410950599617165182379510396564893235082296314992237620700938679153728961930998058422353193342252399496283869469126456365754874881147208171277594795644191381713127483062115499137400923266791611736784309192026939320523519860178139681478890940515781027044377315469764777770667157324906358468561938988386458
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_61 : Nat.Prime 251841879178644844871833342379058150184369950003979768125765268049029871881427457180637218410291444324687664909297303694935157853561715215468578392661344672976848312441061414960243398197262318898294288135238944542139345792997307689381689781244241671348424745146622897204348353429027529063071494286322086368473389564195534299234828468170388599861303632734377536621113826026606430265971031024764491128216079741397454647677833116378355733315525403567 :=
  ThreeCheck.repeatCoordinate c6_60
    151718830640538691680209954764189712834256601505929735408259716225836194305402843409109013214169384740174617528299862430038471147145301009043924157638244741874286592661341242224504618122728162939195397723109329249834762056530264242078542281279236690977635037519171304646095546252329009468164957928668199621022378336580445866826796949514768038168614348601999888058459563166361171678585645848114237596624435338260327132946291166554804885938350924473
    231943967396130569601806046935394448194908879118543364540355289718979962102607970240537273314900867915989322226333988436303046332566821186754149769887886964134383620578888963754850018350037524864252564877146270910458642441937621091208464176972600519023072535458351036505478121912667236553041710234447531102123464495654104160961367314342189762251769294757898659947049393371359268601795981153744619250990897581176874138821009434941351686154069786799
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_62 : Nat.Prime 57419948452731024630778002062425258242036348600907387132674481115178810788965460237185285797546449306028787599319785242445215990612071069126835873526786585438721415236562002610935494788975808708811097694834479355607770840803852209729600223815291838504563160250180314338233572400252252637142041750785673593203513858877404727657715053346812154159351007089530523076150056536436458467771678179064138840064987834386700409101892021459321895850457787909173 :=
  ThreeCheck.repeatCoordinate c6_61
    0
    53905179883610019266277181699631090060000698347560844369346106645656525127720038475265170409832625955792358659617275760754060367506763795714399757829883457553759761644545837507622385003240954975199135372503753079409202932689216651086973855698138229368121462211563132206737140887812576146452824808313027072224059113905428640781755722745680824655550063529042160729947110442928465375034007370120847740856133815506100294771529115506884623223777016450894
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_63 : Nat.Prime 13867667154225632760660481856704217528259576978028243078768239219546937186307427768291020759207445725514327848229059960873482936197103351301804895697644793997254669468088305550201164229331253905028435673737015280505535877298353634638643425467988898096337606986082284323682802060436443632150734033634696403620819536118415685443331316483997495869481700148876853575573788995798750355849929431627590690194362177351559023939949364055348993446182514547331324431818350407589 :=
  ThreeCheck.repeatCoordinate c6_62
    4798790161617220874464747798718791490628042884707679271524498927623953957019000762113000785855647841528188188103548978081813759833717099888673282707742572538326996394985027133516951135812011295939794058792039949064332024840547640314051984351156707704697467211050913166897497801617953870598810072729678509578776975941101922877551938895433615613573179822409682017323324965219552405564711128250811299721179974470964313291554084950946992670153998399750930350161575373960
    740309000961659613501216520996089298815503783520566786339257649925656211153730152226933971881322039880441536744496448820667143881129570151264830488488206900119938834697013469869429132462412572988803019567599138119540436465941444519428692021947459424864772761784492325922973646369869037810699509112815396778634281622392842667214089655416534181715761768448682446458143086095236355725253055111251539968074650831734318246267859003163790363943690202554457842890154721905
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_64 : Nat.Prime 41603001462676898281981445570112652584778730934084729236304717658640811558922283304873062277622337176542983544687179882620448808591310053905414687092934381991764008404264916650603492687993761715085307021211045841516607631895060903915701216038711833935114831026778711600273263709437841754851747133185304211080354795551906012803487303159535026649792694564826010660548182122084203173292762454822236857279716406326169203227568025161230341008899191915821248480313626237157 :=
  ThreeCheck.repeatCoordinate c6_63
    0
    15653872833284047039693943298069261585715001906547798110756495579709805668932853545061979577778341426307128574942846588264251706721758322467646121479012651206417028856866788662642901413938709229551248699540676936189154160672117059463703277199451148246262811061120817956582251558403417052165265395566314105067988533909192519369232744549034715344594216495750517930443116069430918544522345834707488012322407554319734113639986442305327510123449723682352840550998871490970
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_65 : Nat.Prime 300581685567840590087315944244063914925026330998762168732301585083679863513213496877707874955821386100523056110364874651932742642072215139466621114246450909890494960720814022800610234670754928391491343228249806204957490140441815030790931595587502164095603212233136674971593390448050285430443996837385601577418104914020133354100991117871758298386143558159853702111806937071452270312278588667752086899222129276302522300380541421048108610016409098719947846728834735329012077 :=
  ThreeCheck.repeatCoordinate c6_64
    187969174882587545936369893475294422280530286500387488361703909831970674398068996844830885773367838595572805803966990086482420507193034419651697971676179289836647309090884885427297520650514452972860759854028721310537975875234705634493469857563218797305406463814683803313946778249109512613547728367668595846646653654033083218620179705379089596628389809860774996855161004373397223697840364980025282533842652837783063669377298239185456077684798694468824139308209997386196431
    5780621989622301112728486084342878965440046295040261513384916435790341540395256960351083877606816900806731623110214760915263375635185360208269871437391344953729312208658029267389221595963181155872775221528223090344213597857013926114625621393389618314163246197739521558002478149690051192417629078722922163525913848502852269830806368044659431682421601901445951688997316963555238373708207462884474044328550184545290404525171588409256664548788175739518603140957867823835422
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_66 : Nat.Prime 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857 :=
  ThreeCheck.repeatCoordinate c6_65
    4621885409341210038362687984782434399539708285542630607785391793120280781226634032716941676083099301173336521551305566142271560530163421168914516335363392716896922949769273788517808477954875472184756060916936076039092284778957952422693069005686792814689822294236084780053510219753435994952620388736833212918020832419690092479164194808930954644317049444661239747338654012473980451412842916000257639583834932669210692990328405740035761449486544041141333022910447419997840025238996420707521207
    7013917190239635816509812566353499824373285824777427439652954262829344163489935108549088826248032261826259385513708219685507867534819975427597421889826796285270655815945811498478980245847326089972194364708500140110252877041668564608936550327340987424539707778837005259243508506987235127912531414512949389615046738001863831976037431617713122075102302032276297926239981395730656044327525918453400097316319173735663729707345645535016193328653672145210390742341224973279138632851653577656874796
    (by decide +kernel)

-- Case 7, k = 520, c = 3, j = 244, smaller prime 7.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_0 : Nat.Prime 569467656160486771 :=
  terminalPrime _ [(8627603, 2, [(2, 1), (17, 1), (47, 1), (5399, 1)]), (16357935289, 7, [(2, 3), (3, 1), (79, 1), (8627603, 1)]), (569467656160486771, 2, [(2, 1), (3, 1), (5, 1), (37, 1), (79, 1), (397, 1), (16357935289, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_1 : Nat.Prime 143215990316210837842573 :=
  ThreeCheck.repeatCoordinate c7_0
    0
    142739230369138860979056
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_2 : Nat.Prime 4232750921464049172780201364938739819 :=
  ThreeCheck.repeatCoordinate c7_1
    0
    262260537248725088889627519227977115
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_3 : Nat.Prime 846939597377584527080931691377345446878169 :=
  ThreeCheck.repeatCoordinate c7_2
    669447281811101146422840973592745018628827
    603347434126040634730683807004880252085411
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_4 : Nat.Prime 17564905024812910453041520045820644835982876088428169933 :=
  ThreeCheck.repeatCoordinate c7_3
    2895281488843245025903330100230888485378869769117741274
    16014824278243703520237834415422338732877668075191100404
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_5 : Nat.Prime 1592448060435077914994539391905788737875457431683916811672985697 :=
  ThreeCheck.repeatCoordinate c7_4
    0
    455129178774787397276831313681042972793687757390646833238661815
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_6 : Nat.Prime 52971679571418924898220346661408080147713868497040141591006260298075587 :=
  ThreeCheck.repeatCoordinate c7_5
    32615820089564266917778646325425674004896049244222867268930708473525918
    4249610453883107288455454236685612840184433261489976350641265800277876
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_7 : Nat.Prime 105943359142837849796440693322816160607686573416575667078241170230698983 :=
  ThreeCheck.repeatCoordinate c7_6
    17495301731693044009455491821826951162836428032148137583443482770226969
    99750560716651007193783010816364974305357062494971727964618256381077878
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_8 : Nat.Prime 1676765545153694648728266853220211373922552516645840441595505245555385080011 :=
  ThreeCheck.repeatCoordinate c7_7
    900297026096671583988096944808095359292988882830905049037162131860542540941
    1512984226347709360164391509837624238599779449882953847758838893548520058810
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_9 : Nat.Prime 1336382139487494635036428682016508465017239482107986418032932705881725004237199 :=
  ThreeCheck.repeatCoordinate c7_8
    428206922446665037804877215142481275454812391320023970443304427439223059889198
    631719243227279623542621241732848275938608917818517351482423981241059031200789
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_10 : Nat.Prime 5345528557949978540145714728066033860064917632657364856891914529803430761650421 :=
  ThreeCheck.repeatCoordinate c7_9
    0
    3771796157328316559378855340690337913540876530634175370735572768115593418219652
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_11 : Nat.Prime 479563403519366424772092505398988095688002575929899175130980313551243182069353685079 :=
  ThreeCheck.repeatCoordinate c7_10
    0
    215504990516943069426163349103838410463527541789052279850820017344825223374472117839
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_12 : Nat.Prime 106942638984818712724176628703974345338424553791184548297030332683817728677871952432871 :=
  ThreeCheck.repeatCoordinate c7_11
    37464842040852025050556453078148657188041503483657477099811256169140469890709896589607
    2553470674591528312891905032176647883486616122235739137546872665270094334419107458463
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_13 : Nat.Prime 11012097421544752486633915810905646288188253146694169456324932612054212054041275541013774019 :=
  ThreeCheck.repeatCoordinate c7_12
    0
    1032105298534971951793191780922542190328761655928937791938781258566096819252335981858138817
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_14 : Nat.Prime 20097870665333524510285933996841189682476311546945146986041566515407593175533144804511165465153037 :=
  ThreeCheck.repeatCoordinate c7_13
    4052117530055548670421832411740071566264216445577482242319073171237526267549926345344535539585259
    12340468722302081817208999911356381828438531515294883355674552985509379390590122454197636270027976
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_15 : Nat.Prime 24820870271686902770203128486098869257858244760477361418119361904306124975975030618151361772552306643 :=
  ThreeCheck.repeatCoordinate c7_14
    22385024739661850535745188258642351634264473084288197487138433699458219797534546038351725436617390674
    9867379646634295637646504519819323405798122210012967599013985752792406654115790013807297230195314756
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_16 : Nat.Prime 156751111195977095002999315587569938797012314965034548074342867858610358045678176158722455799893962630766515679 :=
  ThreeCheck.repeatCoordinate c7_15
    0
    19240699021738532021599987262993297184776796910907333052068551812311333324245378833355981728125350056187757287
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_17 : Nat.Prime 307639887584335842629981459771480349452955166362691769085227687760469944472219176167772943009632379668427488521582209 :=
  ThreeCheck.repeatCoordinate c7_16
    263557064942206583938834229755986891468843697457511092342411190496183943890060846114621759519826630389220974448988532
    120847070648415724603681850918586661883810598966163226267542065776112505803901039143465071115630022641628591133214153
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_18 : Nat.Prime 1797878267031617097913874649050508310238015287740206967710979104298613543442728668646999141524142794290450575122762272570657 :=
  ThreeCheck.repeatCoordinate c7_17
    1313449699994884261870053027887411079551453743662533024969045147906278983638313366189304381362914814317397337944471649497199
    1649993103003804446654742608668755523059005784199610003140142001320120220442314205962928314490587454638323788164590724794500
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_19 : Nat.Prime 74013254618890581069820477677462275607568375350401100239757876772414353446855950923573088509391944532771224781245634928291255491 :=
  ThreeCheck.repeatCoordinate c7_18
    19126929340110886286368211317582838488660285995914909800111252629644594720387467556584749159703528786091539454857456409509379038
    29886022244902102417160961099465420416926205125736578431217008903631296612460201431844509928248248579924710989439126572510407505
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_20 : Nat.Prime 6384605383189358194825923865890928280735670762851650109982233724018013590891479118557828892392158969991349822151698584053444455175453 :=
  ThreeCheck.repeatCoordinate c7_19
    604658447177319829854421287479451923548417499033525959009529113166693136538872104400215651487129896584585236631571712294770141880554
    3959930647297188617461339683540817864700547815560983015198666302512860849739438628381643417944762554663760976771356341625706756354109
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_21 : Nat.Prime 993470136045796892547693057228092004195593313382768163713675496392099701276180615681700054871889789317900642621178873739034816023990547179 :=
  ThreeCheck.repeatCoordinate c7_20
    0
    850818248331345537851537985834428241387183031390650707918848223271875695592553688540279483127767688356733977748417351929346764546826260343
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_22 : Nat.Prime 854570095914825891609922447817860776812994825458783198440375384215031067272982341489248136276887118701192530023197172053661375793058612756131857 :=
  ThreeCheck.repeatCoordinate c7_21
    0
    638647052217033104945033432351202541881324954716839705017236411704064628563386712467083234170429478544337665451791979777281128776491523753443205
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_23 : Nat.Prime 3418280383659303566439689791271443107251979301835132793761501536860124271047691812468186073586781323682677185032233758743159067334112056509777443 :=
  ThreeCheck.repeatCoordinate c7_22
    2615296490552082777230598326219158274605072161909859465859836355533406817973385354589918227488850327854055652648601738321968878421151200433575754
    2345909257682294846369339473896575113196132310097660748231372005665983923975648015747676822576900030463997514070650497858773293150338222648509760
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_24 : Nat.Prime 21036176101488178311851879088349660125220147419017349420862536972372552546886738536175349859288582722995512678909799003579635292354506472781458228046383 :=
  ThreeCheck.repeatCoordinate c7_23
    0
    16850411403482308213026076564043191180390556450428646160913499806446809098252017604195789998471033126402020064963542622013801325913103028060874480644873
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_25 : Nat.Prime 399687345928275387925185702678643542379182800961329638996388202475078498390833906415648552521721426141209667230628238219621200114193687262571212699296011 :=
  ThreeCheck.repeatCoordinate c7_24
    149217570526991333592839292747857601367387840856933631876035276089165367369810692412740406131315454342275418927617993713504037458824080819706264700011146
    367064544755119304672784756539304264694147996615388716524594133709728217545465833443638924712872170331951868439747815890303868578651693840535361907029268
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_26 : Nat.Prime 2015390690263141242942636152265025466359236096471245530404679229942107912778386333625311804607456721368060547771478759211287824019280771820192768141429122925935497 :=
  ThreeCheck.repeatCoordinate c7_25
    0
    1257653470694430350905594404908902873606571861988688722769281592126078476028131677937664368416622759542171391221326629484702111528019852592452896307938887257261007
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_27 : Nat.Prime 35135718692231215750230278830378926737892480694286849674661586695720956661112466602900871766429990627619995627217835512077969926934935829881295213185186634859667592517479 :=
  ThreeCheck.repeatCoordinate c7_26
    30978505170957254481971661363977619766353431977835342817073296506877460912162876777217459528404159173249482188841926076142920180424244071592820102130352317559315095266032
    12549592228259728697801241905156960721391410715831273352006373478733793498732774720739917000574904308056155959561572824124875325549769063576780784974072899678425812419589
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_28 : Nat.Prime 291215342101101293271417869799550828102747509845977001871647954348557309373341795832356693065996948621875383000094007812431028323408629458632537942632619157132334595714456397071 :=
  ThreeCheck.repeatCoordinate c7_27
    129617428174756836897733675826887404721866342897840813908580354042838778889949455636548797915932840630803246025340671722251144367229414256176844474396451374973239161936251449947
    283738259757040101200733387115977345926335595216964975622561705486178604701283044441856501996770225329428547156024438200343222054488496279292264712471334348844536809872971922964
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_29 : Nat.Prime 264132315285698872997176007908192601089191991430301140697584694594141479601621008819947520717058397503757933620285113018954085787399776601025355385760561652725548906227721148079251 :=
  ThreeCheck.repeatCoordinate c7_28
    85936805385632533346466885201173965035192279804257598714872696192054880309391433317974946008146169776085990963816934664996474452655520431051313636000455647965220764831222705283472
    11811169679885023717753472635420944202603956085028346721474920104306930165353923569828905785802929897714184969680594627242702987760566312690238630255076347705921194711607028640893
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_30 : Nat.Prime 59188882267741689052191177260131063592874854975633322016640359042211975880968048624444400022071099963289369318759265389432026308443673026210195759462784712252453883378276133254855712441 :=
  ThreeCheck.repeatCoordinate c7_29
    28173159487415868846370616819826027878354474952744977326107739605885829988673313351186346849121563602685336409370594499961487248362025317774004658121032921630967501914071972605612209602
    51351146876731896549940176377811545696278432281663694642706487732280890998092877027342393982057268212591119637388546327480003639972241759656003577977569202613833734654141472260691039899
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_31 : Nat.Prime 236755529070966756208764709040524254371499419902533288066561436168847903523872194497777600088942014436894360635076728730885487969337920332961218851167802366045667745897253471683422849703 :=
  ThreeCheck.repeatCoordinate c7_30
    129295810664389048622003367913577545991494676737349021328338613288615833124610463040907698236296377903482934474944254762982200237596710239947947374185442060531317789102942199154319644522
    155991369127274405331252647811811866785713567607775896434674569239922349434795557159052800797224992256808529152373888198583429177191726841865237990383059891548849932833023795777026926053
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_32 : Nat.Prime 473511058141933512417529418081048508742998839805066576133122872337695807047744388995555200178405570291589460366749762374724201681297727905984073353905265901818825921133643206913309329163 :=
  ThreeCheck.repeatCoordinate c7_31
    433242714034446525311005258943037488500126467514070864827068745075263645187067036565601662177986156080617955149014546020242194168531255561500951917256609624740261591273931432583322636493
    198902456870673313083992642251443757454478214121758008576929192633867890996749089996770002069127607962199499972588855828196597419534576800630405125549659668285582921671359911322633851553
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_33 : Nat.Prime 26218780800377000516071021408565736977608588758846341387067146564210554532040654563072886989078781466481082039194978299678665328078901007863204932087623865517047818173225415031901507269234879 :=
  ThreeCheck.repeatCoordinate c7_32
    0
    3855279100588523264156631055838632065125957792016217178462614117213113527167425469477205560326078760320513514385867168747653538860067818121112332720200285783525491327471880836893589826404979
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_34 : Nat.Prime 77459887584782963050773877642561424851841730314034720696113350325083980992363997485158449886888332261906635202872901695564399791162619825906508957060985963198624487276324775164260385011468452363535688191 :=
  ThreeCheck.repeatCoordinate c7_33
    1494100096331529300921263025387897086373528607657485545187122585375520919813231659425702217253497532268844002148668764479027203522325886168075987452342868807337627107818107226247614234896104505213955916
    23642348629046116869361905700050321924761157633414521698118524620498568834212250548824564653838682404545968262079198146884931149715121737209032456578267606330761214289797820197529279945859650115811093555
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_35 : Nat.Prime 22481167782529356157436127282481888635437468752942325319248010067822527559551863788383600607172766597548430370626035435826126083543375556844653634094521909031596143784096567690193730986576653823781804292886864276243 :=
  ThreeCheck.repeatCoordinate c7_34
    18352844023941426484426732473578922160103976985606920066754574802412824367205393682607404875577300076962766909653074971813167057292993815195233189583552616932622088333014465644871330962140397368678999313743907138498
    12222864715500151363277680662051999281868443507099925042689966644818693187171102441319327838529624528696252537634231494514536788416284148425346075047664241091373295739969574542290655660916383617386568534284314883098
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_36 : Nat.Prime 202330510042764205416925145542336997718937218776480927873232090610402748035966774095452405464554899377935872568482542979530627769205147538581495688703102817264293075392996585749924398303407103278284811710153704905447 :=
  ThreeCheck.repeatCoordinate c7_35
    186016067931963244169823534764879820559649219898977140299076864293057775731293754753160600702409549169876988017158327533580566717026072670558549927734459910211837520264746491704001090514798187589372521120549947707624
    146946194382765785591299497105183769461822846033716814552661072138052475474236662525596873074604307258183374346381571370190223992562861700865027728364123353828506238796515626242407252061782148363681468135876529254033
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_37 : Nat.Prime 5462923771154633546256978929643098938411304906964985052577266446480874196971102900577214947542982283204268561410882072057234621584424852595978054946445571881617123768251982621769023057922896921616446233558675960623693 :=
  ThreeCheck.repeatCoordinate c7_36
    0
    4482227540768353017946932437599389749800522942223810988690493662809809706589723540805791388180441645629740899301666087082668975124547631378830007603924497152328548334997245476362757541065111605812345533348370117290026
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_38 : Nat.Prime 681213035286182797417783462704791063448324585039754548963484629100844846832539649424579471311110089033545376613315753648695917170982556784937390040294395106614271475879039695135617760851419965306571772416662367243492089982489 :=
  ThreeCheck.repeatCoordinate c7_37
    210065619612735465849688503189510903443272221699602125261414192251971158814551208399764156922523964451126937245447188365465852987721183997896494796301286214823935955427423891608268864172363032847833282461740176835799898678083
    280851278261359607289738933193380846802339710428416486909129397624385109273779614922400868434576115931486992481084117990214597292640415575492476356400081031198452896437742667123255335121308164850995216211097087214054867043730
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_39 : Nat.Prime 1950795900066359252610483262198874511516538149099610459657671603717751295477965286914013053208867761956165196915941930405557728484012570231386060095304656018758586341163937410140104250114241704131494350372338190943725797166057856911 :=
  ThreeCheck.repeatCoordinate c7_38
    210543286743292701954843095679494909163727458686179482247161145797031274195377094666496147948659426509762812634376392237301100832779126208888711924253253993931620209075238671430023710338684140770003107911782153665386982947381757125
    992045835058587891281111919200288580480997461820655849772317766492392059086990334036305713565261700270477150331520541565718858643890084890827919595203076125079282992650204835414057822800935864233639903349121034926414789588955803591
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_40 : Nat.Prime 1187509964159792147555207464041555081080483119814983644375358761095232361713645216347257148910805341667510831669465157530404948686144167989934864224702229019029987908555350303220337427476026291332342974612016490751842282060118331664481023291631 :=
  ThreeCheck.repeatCoordinate c7_39
    837784286327598031334496793845232913710630376658148275116106928363248439255084245042277725752227745568984211825706613766582117509278213779099118256252484773660931587248227970505255052039157406124253750901375138500976402441491074692904036481890
    1039636839700695932697203332853716923892994827819703298114665456140932203308346641732566579586137940430439010926169967572288615262240627845137739560752805396234259421181413726583260771815463477636716358078122783188387021960094147892093360944631
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_41 : Nat.Prime 626902522464311005331711654684982063631100328184717451105212647319707771861798656501814275325410053165506012754364887728484912217352349104340281589076094017482839378423027236748086441083752937944817680527783404321630287696012505494100160698394343046201 :=
  ThreeCheck.repeatCoordinate c7_40
    0
    42710504924229147174287484092983782256394420479385303451948483073674055884947922147593948909561344894221253297810953434230330605451077033005774333509673009173797323597288520532019534007358184606356124913661730059390549307548565004903460777607294396756
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_42 : Nat.Prime 97683951050388940850787310033013905154998053137742673231214234705356865011505466656112700381205394484249146907385136805852519021156422106210958806365438387044051559447917030277708007288098134401661328182690650754185635199778870848524031559471021602788007151 :=
  ThreeCheck.repeatCoordinate c7_41
    79152227963256981857332821408494785189537867185783018540877531768308730266752197936362532454740626436025202930131677489600277490827161986603641123145121320826838629877821712785263436057347755971707585278304906632063583105993039711881565946719211535283185885
    87449756236199768048695384192253093443705249917318771162376162399285552959065683158550572063736828585384351343764682251244638175170578645188677687987898234814833725438928613941831310713462725346384986458202130651932043229062952812831501335787746665843513037
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_43 : Nat.Prime 195367902100777881701574620066027810309996106275485346462428469410713730023010933312225400762410788968498293814770273611705038042485333494766109345524916386127794837888596018044586984052476294677905115777338922967263905449727713929317551493697831146468739111 :=
  ThreeCheck.repeatCoordinate c7_42
    7070454721236691371092676239359610817168902735379228087847086281401614844193675000474618777004909838093045629649463588337213882569144515623658756751804167064586154124612275687144118237624175890868581339418785837956711090030046143567757817701642283799118540
    105513723082146278699199098049746728087439467003652556341887250695467395220569590734519124730512553049140237398612906314658834561695754374176433847244327651042135097883979561605771015955488531034290744408422894092247972443225446413679255971891692314189191074
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_44 : Nat.Prime 20902434796606524852133121493342807681683499577206761930656297616036705998757374208284386481249284875947066529579337463854214555214850158072432742121725467653343122421715982943199324262633525375084501079611679145103143244218401849620111075512091029581698969477216285439 :=
  ThreeCheck.repeatCoordinate c7_43
    18751055577779729683475071523256308179061044022330875504962120255937882792521403735904668167250256214208921358553750382578540641658784237392075867818267245851762982654830558533405797818249888702025081495663232672669278161106742100444190672100892209581599242768274713092
    15654883216270799992301816376567787804479435177929791282226894059648708028780403179762532438917397232021094913935388702769558310716955959983899129801828804167434878778452078979802703060355258347554447464039210562271760242768393693326680284311181271432206621799727599501
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_45 : Nat.Prime 2222514087053578574477610542144154055178043143045240582562822812917950875435874084818462245778273962289699689957111793856690925226884587585224962122399810036318116346575850373992318102158410579887428640091652056525785559621975599520757604197181435946277188093029421126747843 :=
  ThreeCheck.repeatCoordinate c7_44
    373437595603720982936065859027144033395794378039086356287635542579688239583422331642801783179574614526841129848974237382274372780294176834367184395182548145728416221097990637107733151799485420328806488321502663588529343506992036160585420078836863913596920743863708534760298
    853066762076525793310103834094406427330063550542716922745322071262985732870136044449746267868450608690062772784231218787339457113574749325874083567898876502177526628464869372042372283878860221337169458227922360458644364458727588857000546762625895025282447023260144597606579
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_46 : Nat.Prime 62731746942743659286625180088522649672598215799431738637132977769017842952734423415096206776732088206250939485159965549333744388574523850768881912664895762533182553212118015708846311015055056196185640069615986507394027265548743340648662018068385805877937798169807822548793141880567 :=
  ThreeCheck.repeatCoordinate c7_45
    2115501636970250985266034407726108451831803674915742527715916366867432631571362325383139396875985404008587176077143767772043561356259516825307312240922026211494214232367608306384811039584681076355074236853938750927827391974293572977701116031486289975374194687572123200279853656493
    23701889335753551682849537415923233668842572737234405184162265440545818834174951890241050507536470896233586885454828513499928217333400216148850501636868237525043336935799575632179169202656350591589624827393717298182052649220635291312193609314495686616346462227711257982557127859057
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_47 : Nat.Prime 752022651814540351828219988290961870811187630989024570221216338236750775652237899845960440241984941052711268866483593878514235724333412019183813943469091665674705493845690584564426791654398341159406473147235892957743539531684901734509680604964043126107892469307883769501379464887469421008566481 :=
  ThreeCheck.repeatCoordinate c7_46
    668670820065710583945483128654708951179385289149966865240079613824637915520117267516801105561146672845951971493514684744516533273575284368856167839665192936052112618803606988194026670417369438244142050004647881156744383073335457300439413033430569571143041282072854294485438820784181566838032480
    58480935191434913952689523545027379699227360090763784002512779380642522892222606435153003033932082033189449935860890141922372715772158169164973650923108339552297589002450022140935088245634552133135713889475619781589706895670912184375548517655364040562968277249165170695132334665761096526286657
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_48 : Nat.Prime 65588407600656951325050034498784530524668540424338766916413604155656455649285580672965285756144958618853266025459233123708497582933462862665135516894073709579639328292324411552827594613458917793751273650634302221602957513608103101499739688600952752064220994214226296482413208001101505733933845909337 :=
  ThreeCheck.repeatCoordinate c7_47
    37289563961374066935456790050969320971431420296613752757735004613554838484847627047075158268860392143777675543548173072315618213551244201732721582804489646305658673663153730647921340957376716785672973067082453817454864885601264043198910146354881385756966107714895529880520691634358298374176600184555
    22417644187386906021600600429667729449025441381997219733831356067969436001759570844574523540675468357059573606486725954048022737932153336601720492065622936661075200353638686434143515989125593755346265890053674943129594198564982901689596958736401310163514149822520588200371877112418386387628590855364
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_49 : Nat.Prime 264350331474020214401065698390181031687845471507965008615659036666921639888202136098587835230464436811571117718710321281058803257967346235508519070943007335475565402486568077570666289859995625734242283116964712378239741774199160563653818167924062188061749707456804964722472891733508822747040287669831739694469 :=
  ThreeCheck.repeatCoordinate c7_48
    166616055773140112143057618110816428389688095527352526629893155012552063810731010504128459901052591344207353454839426313702672512456622163034574615307465539886707697560270650080377931277145680973251426767518138240959305912936689507753642872870015642634202488185410782774231898686570358428917779109542603320903
    260095257558830519677185786222944091649260277808358746785922602297427645903452179843457728512643929883677486664112073037052916651117412703308469387644368629768983356364687498945780706944942711982176491940423341928944340105659039646316547434746933737407244806189647970482856237396059481253924613481066201235398
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_50 : Nat.Prime 13220493158433408187667440919272925022809078715407430116779964154098951532075247960981861860547916870137054176721028742270564885023052024094037779471889185036473581185160945043570590594027348502411017474990573618416438192080421692843522814796516970514424536415104690887314021413698029106071725586289531869765911249693 :=
  ThreeCheck.repeatCoordinate c7_49
    8902957999184533842890857113193363940682977216536417720090677340370911118839600686762192751503642118304255461630339077045345562597215333071134217354269708968234205790372544032213595253460404604734042771839436085671295125098782764502181927945358493836708747349053109796159856045983055750836570071031759138840566106346
    12958959119011238097316160640941177574449310231416097216941723735078439080316046247722341016326353051288887828280688944257781815922961649519273536310458397616858416405957894693014837324613903142426641937230754496362265372236882231614882614273813881518311822761218103989196301716210180693915707133450205918311656776167
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_51 : Nat.Prime 264409863168668163753348818385458500456181574308148602335599283081979030641504959219637237210958337402741083534420574845411297700461040481880755589437783700728462170893682221272685420760589416282548387451350341772502127785124337203725482604108265528165580419044623743126248290724234890435800567769920849042740785970047 :=
  ThreeCheck.repeatCoordinate c7_50
    249818616027490855396410987844441631726731065934653211705946438272954309232676880437582742616462587020274172991566963827255191717303384821940040636913598816564013181054530199184710828026208739509648749708745572347852379102244819426977858118281308574744609403507969019857043060966274672001026449090214131535281367341632
    164551977267532152935345425729094810468646492621228610795952384210689044751941132015815710640762019069726138122531862174290168881049888253259093488399516598654838388236057656087888301165297747060165751796274823459624209024646020101691167133148130043111471545082642915965168434150327205570776614886632730975633111143007
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_52 : Nat.Prime 85404385803479816892331668338503095647346648501531998554398568435479226897206101827942827619139542981085369981617845675067849157248916075647484055388404135335274798909051763866289523628461966409279150963973683318018630541857853686093154573637769781813924351239030507249877134648667070471320283345471508003886013430999551 :=
  ThreeCheck.repeatCoordinate c7_51
    69454799142190052315259239442362489978911730593266525973727041753372010896448221667557102444949297301304319464565993499237304449611687863018102344231811058354014283855389956213757446746623600022786855884776540416318081547487579098302789385852249831517162894122650811724072910363734596227408149752403257543644191408983691
    75870509054940775634832240105203196109414105519624461904821220211109761241695280247542250061971185114898953585576198761553717641012236090053828916900697040555330207397566624790780781005380052152738416538022947105094904866650676914956986300472830946773540641025131027356772477521463282687561880245192611748509583511928828
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_53 : Nat.Prime 470175398693724580260283256397267676417807146449108087129553568430748820169558397095744401806407019741081589993881019909420228879815941688604883610384895071795122960822568232390272282125945611670700311837358196881555379198198889664114351042474358977743273346575378759349421614427230575050513846620733208483858974491240755453117 :=
  ThreeCheck.repeatCoordinate c7_52
    407644678057783338799105080431780766932184932654433114206145688664385712830873087336951626135731504956683150479578242043233252463360840132168882312818077959961284666814163638120029692597045870417384718018345768420467418947789777463848287234488809533604862134057262470919641755719798068213733878923244942787737699897975940690623
    335801327849871943033688727195260572707137730138585598078336307486724168909221307989027128301587747886655624657701740047620013818211147462473760069069867925347656273831273002936146416221193819334649260508061391972040699084963593399736753167468368253271534346671705646029610012699667820165945025088918532602322175315043464961836
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_54 : Nat.Prime 237908751739024637611703327737017444267410416103248692087554105625958903005796548930446667314041951988987284536903796074166635813186866494434071106854756906328332219082910735597276600496294145220615524819511583951406406780270980155165262302721698095684471465249932479968971328559336018935444515210431261665879250000624956423446463 :=
  ThreeCheck.repeatCoordinate c7_53
    110842487550640478653241199548129907013143017893676836179479433646757734911732769290651150850170154024426210480166999124969049523323977217109237303309557575595655200786343356652224938486802215128816620834681555287989234167042597665739114692973421489560681311627324479169001442450706854084695534079344336229086307166388955653865222
    169726843474930605421264021181867410097819467794431336628922022249070934080792912467869994236968071669287163705454307630959295757970760973761479651122028739149128406341772209000136790611308192931222024133492293016996402093430331824525981393712245693137984696046040229717501794043497247780553019895695082897695835282071345296295625
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_55 : Nat.Prime 67543198105267056269228812426107326424230481046321884870748158740257231606142955308432364995468341987043118593940516172976147491914915000851395646964314157254826613785984024519137171376729948795412222932417927210555562295024003038070533962146816862013866518652056727630632906451005333996592221165333300668495618872110708303523319375300069699 :=
  ThreeCheck.repeatCoordinate c7_54
    14370400163490469625437702821917534826161208434680061819853612416074575726182692696787317521186962088557008212108390266927254330162075354775645396341162507986645729279574987346510097124516259864226775347919909319964925675485977123248021200118100450842857331145367141309484499946320532974344309921653695241140334426373807129767044459289938797
    46690705854770025399613316111746102300175170316249939405316520622174130593780019619294888485215744375661041673829362949839618090197375740136534750270741471681276420071148123557032277913628561244067651172982554419478199199635337693769342716866995630591063183942546135556091476339466727607816913726737983935921199707599303874402234818342019207
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_56 : Nat.Prime 1290014616358650051600362435106493729337125833283802716237995738346472102975612956859574344343823683595882127318797985060270853190231115536826179341500084727545389841628401856392948000216566238056012520111559932539448999766642691511036045136370393240775772810557736556621714911491302817018933424064670765331863396928732610509226992794094544226239259780165869 :=
  ThreeCheck.repeatCoordinate c7_55
    810707476179508595615571773270912052657915582145637374650980186117073800262685759493271006332991778517568520446609061806996720563856005761439701644497116146923957556543338475826163304377842639037432467163875959154814808352807935774480292642264289476813941475162659201488003291194761038891903585861779089889743539503135503604667987723783486022536264462536712
    412176405269607832403798917327852496960142456076582667469779944192086922340644520118197978595570357897996405958346852448724939209881958612963773107317448235165337728779772375581467509244727044924148216485754780481685561536456273392999407920244176616513475181579581637032059410735678490306143880343992683456175981710701033474995808943583706310099838263499081
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_57 : Nat.Prime 16770190012662450670804711656384418481382635832689435311093944598504137338682968439174466476469707886746467655144373805783521091473004501978740331439501101458090067941169224133108340289919808678003657361000238550718145209280917198597736968140848834586029895005691203926379020382500777983640793547611097218139869526907160414726743623932877787252697875083604399 :=
  ThreeCheck.repeatCoordinate c7_56
    0
    10079660549463458718966594572430800565809062321971751728419797498680649577644734476952573031662410923397186652565856780981394477335165481178463679856219027939608724302311861540585193095191341026590168521602912017963982572014091521619661881487366564911409988407287560136691335279836921167281454701212076733060457787274994325513635182568408209322428090940474128
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_58 : Nat.Prime 218012470164611858720461251532997440257974265824962659044221279780553785402878589709268064194106202527704079516876859475185774189149058525723624308713514318955170883235199913730409054619926596284492885010104083087685652542891152335849488311312870978794074338097305697126841447692370969914350246398560238686054947740392104518024938845110839484778310978530793977 :=
  ThreeCheck.repeatCoordinate c7_57
    0
    87598270661958362162800120986543083973461541685367572361896833972333322442661874996594007999727156694049579514890583974694190383574943653839523540359997005757204777260502363542288349954543825807125834082917350732823254704976626987705351594269401518962520496899317920046972457006608087304053567341890166089440466524800973200670502438366805357345514696326374366
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_59 : Nat.Prime 43602494032922371744092250306599488051594853164992531808844255956110757080575717941853612838821240505540815903375371895037154837829811705144724861742702863791034176647039982746081799580062937251206965763048794524868161652982144852675098504128306513235552020324494771917297342464996189273007609335763017994547199412732250238588247562314069260599183872492902452901 :=
  ThreeCheck.repeatCoordinate c7_58
    25302140965980963373870266455991716658038211084290925675578568997116978642793385536556753620208620658283899719869910434681105952115713143660468838396450717134243045427804996989462600121473875568677589533443579762781544619916614333896307261898757755654512456153621479089895204962192712204482477535181861843662155766339109347018061944523241384035911989502843508672
    3660565688973337549055732561373515402912220635902048662519595443400439220400536813605055498027885566219806686989113271147062131634090206460444291086789542526513752063831943107819089868548519485568575743219692661635740597654945135036800242594006077865779404035105210219991565216428524233956790822466026998446507089239189254990822520075453541499255028265171991953
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_60 : Nat.Prime 9230735191757731942967817574407724819498733604735248968995946674420559495472040639726293545204134257504001808376372980923155753478246797602548542680653681670289517264531658427311009129390547334290627170006742018109269786995016918806412642481492774748999506512278727801490995192487351871660509857736460200747547964142789806952731968218810786220723819351093153947300467 :=
  ThreeCheck.repeatCoordinate c7_59
    2109404847340662773290673627693338557651525015926604462109163405170369145631192993944271012764942143165561900187025897444753558167568808702990553783663820431453164887823016738590999932268651430124919692945822363486062471886630232429273115836428707246440241621251991535828117292984038927492140396533933258225926709955903016724137965479933348569377662092398762344913945
    3536457858066725942857068192109143166535693505931382291594964663864586118855368512719727007889075837525056265941829004424883598745252263699965508632511942211171294999414633331408598717735253459030064617081966761817444109297388022232427324200532786365408368017092353385119942994932491681251396635012387609240752066649363957093347451410660192336186735447243588970688033
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_61 : Nat.Prime 6180682014436633005681727230809048094075270154675905139942565015036943289618248480487759189931518401866026671262058480310638183588087309050890394316125478509469085094405161367332279516918090684052341091572144235949825980990167768182260855438122347634701492967970024975565399599058607925823405654891971387363677499639871028541653892073451995578863400546686933551258903477893259 :=
  ThreeCheck.repeatCoordinate c7_60
    3679625266588122026210919579210875723755005004107994173506771985818397652972754680428390203538133945384338626939855647698258293658105330883408052618132884708836638948670653159268214890624214473809706265512897328279171765708972744777272429526234843160518705298728194467170100294630420632879084731665493027176218535538939224923540015831037144710117872899040609831812723696390020
    94574611498895450460910323656090321345568552695545643136964543262485770952308898623029800139387462161782795635643844494488468669076801003495140536123476070016644146652188308242175166754415502229091208591012444147309294634670943105555733415905348877092604462310348711789482840753299938625476299639255995196087362111116784278315807372486738070425642325883141192028249179395403
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_62 : Nat.Prime 274309976361858367609983007796685690308705131100102533480273732044290155777208856389295591266345007595542695554149061291557259003187366372385634666210952933853194129757658833546322831868494648937275367265889308347393702873591016662811791619196656903897472031862286729742930890865569647990486170179274677013516156925361330622855471887689065951398046539115855519229197469011365965896229740791 :=
  ThreeCheck.repeatCoordinate c7_61
    261832338610408714140255308660516453738311590690002108606606057844682027131032153849903201726536043505474179147999689106770771081584398188925466205173745954310254358448233099913406623392659725403479064278598774423662399958501233150593922347109799604310144223819786480603068409779521894575269294759176283001999690179455193230818672099409551255754904159778663938107723624666252940945644011159
    271516692099467742041878705690876066694908499700839797279573418623745950372381879186817907352592565907113639126091288193964256451121513215780334363045584790306034683443798919241509765534911829757008954463727111584586825993966153527405693523050540428856049925174497987586943208343800339751213794086524362395744570817520567813362788777206409023816944973951840982915663195147433842799701444553
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_63 : Nat.Prime 200077307798717703600839846158777795540124583342317186279975975773392530981403704508649975540211787020067313454067458921081199800780814034156123755379609694705578147139160230647351132399570101020466520755911564719339272472061001402080134107137576651595341601498260378573120686349099120514408132301902985770858169984036735795211735225798250804283077026052455514287765082455587668833077133619568163 :=
  ThreeCheck.repeatCoordinate c7_62
    182128264245569082010005609386244129567934419914748269651353528506905971423717351441875636507319850198003551035629454709056751099115765176994780268326971183283520658161591045528802643421506410974666306564219279632999867107200448257572142879068057252151229871442406556845561200794948621399064308881079804533889269376753214810636680915966593273468291026515320605652951124305077466214113885320201527
    111799215584372790454478928132682135160301689340536475207658883533571682691683219556684250046198878895002708577947470108244523595262719440968117982634632548269101926725523188111129083407880535851436075599072418612040070094046419694311038091877017117732822705992870013462791424587610143107749370798586816616642775152692957991354171264253067914659804921104941894181539535247311536372175008679106357
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_64 : Nat.Prime 800309231194870814403359384635111182160498333369268745119903903093570123925614818034599902160847148080269253816269835684324799203123256136624495021518438778822312588556640922589404529598280404081866823348121030010233103571661287928815734187919352807586558112198852050101016053808549552915202785380467410169467069183726761818650551935578017048365333719278094465293598165621294869271119354424058903 :=
  ThreeCheck.repeatCoordinate c7_63
    418717126801443277576440395953242943282991676515133763486403350870087839080113156406528918469938846495839668789226571595444447330357067351065434398472579887806918480143819427850938054012008955459048083831010524383949336008867494768517344517841906349681365066030713079255201907143118550469787255561763479980373768610277234973559842214908298924253917523630400156920590395288358463121905321989382220
    602030633700372562214764418633878411259523323633153491385024809508269270208164774715076320249303531527922464271639160354591902794078756933853709297714038936072004631719482183658400511444949489249717763376242785986297821476229267407298081356734189238058485546385615099549521902885345422871425967372075264661759629141126329368717642398404039013843360431618174907673113627453885846281130974211889128
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_65 : Nat.Prime 138477980857022595574606215515528376470162047798396258944462828455294973029932619854113915588633363414687800587496682716471280810722344461411025391898883222333820588829320592923711761273276510098565036981256117462912165671483324896171323163502414660353384019497653544181081003312838816257436014531726559281640255148231229330384659444034691544188455760607611542903618996577503077701820188042273450588606159 :=
  ThreeCheck.repeatCoordinate c7_64
    22146315198012913617683875438497902976443043081002343418531839137931609945814244422302724492622221070407275566527686455304959542856950068790304502284534137877594542516095012331391534860877891486339970771445735573920733598738263123473018339307033497288047805099517662706854196686808246162925973872616971744301543682439115565028826160943300456235995790798948555470368075399789269980887886234155486155176222
    129433179820918830745055418555045878488853179891853587037306295122597907103411254541412517592330646537329133539283594930085134142881357149026127914097908717916265385829327446324450201020238905158106792084778716402389456610075392132934351476344518102525917045303055941702755048234278354514126297250929546569865166212460441642503671818012781340996852423278420102054299798567849743635878908753444869734739851
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_66 : Nat.Prime 35912857241353263291230835361846093123043577200617098394149903676025829976410951863882305300112395716423275745920513536270603407157678265078733909568977823358671090580224478330769592167296933700304496369076068531621960595848688937266751974375503972262894261037070910921734451885629889062226362600438540738383707555217547277823901338591852560042790257460321941539586440431718469564288106947415187445904006190156706758681 :=
  ThreeCheck.repeatCoordinate c7_65
    20412881422127038912441102579683877320616948732700893001669053056282003257867869651447850563055737991489141045178679855187061396266280504087276165182293699284586679271666536748716039408357266627688103554405193050313152271570909009219298688078013360535216856182143617404466516302329730199264030222146434866974498710191844929426478423742130685161500402631936325906320067121964724738901079942305980955851844981489177837228
    10990234188697877299559341069088690978422356319681414622524558957577479506371097505562571515136641377526738852427053984165474511435728774075773465544648007578321583172296413015855215843156591687966015987892892936506425181092944016562252543501511258822774912815814203611563542194777512462340121253974587799364622172360091478429367852257488693664408002155980657569611988878090136027321390930359679194230423063078025569661
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_67 : Nat.Prime 55925274663096094212048215774791396479131903996438982165183989675160475499448339725424944311972297274132681547975204213992956376629693496402700775378881344124947390408964762741004839384758695154111589196827693848025968042973576232518260991697266001781956389022467482446001560305655278020832413361756150468774493704367184042493373397567201330780878375370850513934590976373643180971001587341046131743890208591099370957346300468272288189654529 :=
  ThreeCheck.repeatCoordinate c7_66
    8443330209083704888751469469803075175426233932110366598696510897428697489581608554882247317479989843918848253780009024696856402816841410096354108823151398479132450783986776964266874902449484783927577682204728905548960744851757679101132695750729699183300834333135869941572945225736680023113634126969580926389455443351604572452547127767932907123277705936407519234426484089356720829806721800568953870239928315878281233123299496593889415429503
    45103413568942099258050926982985099308223366406801501429868016109265785638220766072866271138933201134452438732050722197368809166696513928838917511671669652667198249904911434474043187554474609169878712369674016362907769200576052589024804685353200212568616933361512511618953945801298201053994624224231268255334791185487653226635056922287506234020695738743450653529285411885323574606979969928206954835551139368496301938218401181230781394062898
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_68 : Nat.Prime 1398131866577402355301205394369784911978297599910974554129599741879011887486208493135623607799307431853317038699380105349823909415742337410067519384472033603123684760224119068525120984618967378852789729920692346200649201007986404412087433932752496810405314043679550215252416789701804487979856449197849575044347325696331298177126661021035244638079413658839155512704456955904478021654796993587262368797682876771633711883107463090455946257207269 :=
  ThreeCheck.repeatCoordinate c7_67
    917247993915655915564369263558100235690592323887937877709017653151804404088625254993077660682423733870715119055489243250882210125352113903419051166707107137887171121926288624507073926979691726932752802529926105536495090724642523867267450380706200851731371181789257477655754683081161220641014721532942987683858578090048252973327988650277757014152057025457131961695032705420214883382459205316000853428818755349590161063113780302146583892872609
    395870119521765668338792937753385938030986759044046771942856432480850999853303143277089398734084416533134275735181346607360938590558923459987762160463942001832345871764569517500953952126644882745994699742964087730496544938952860959735744286299574187207965837173748380432513862044771073951264571143218217602599153564889272182669149287818317691198031031336192300823980173194766071349632324318077166468395457075452793692298502114893526343925932
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_69 : Nat.Prime 42087718906502892056220008275769620492923096448040082582416368349829066021917024182375378731451186742279828485485666919827312925957943828146215774214869344948951735692193617098974725103812466686314230001599865576517557784333249881879052313797578599620984105210305850329623173613803506408272210934099415474747742957619192752021949338121852620646876966607913662609500558032922989793902988898652518527277642370326852925160247015587909034482930090239141 :=
  ThreeCheck.repeatCoordinate c7_68
    36119906537213044972230921569808391809527604061194562275243508215990959465485890187929057461285322618342165722547046274113014113292905407213897056808191965775867786463101986512857538039482490622452717369047740279930467825315542138225744183775156439741870755604873715558180313076111329871843456029139462327030388971260314846234568194391513765386885960226710996894097763958755435870623417984267175620561827436478485488669619799783928310985678641989662
    21841570683644126183670147418330841730442890293728782645600818561746129112463069718232741372081929632516591797689619849594862579277724801625493434394005116847517317094195912320447330120970071292846291846492676446587777660946768311843694938628657998021312785759195290624520834911512034402878184115248598041183535622898333504126219453417110406783798974895292114628728713992322337774399506692315855604351259485443634415774470034344697655349681637407939
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_70 : Nat.Prime 24839396852643868100928033263221010919682526619788873956387256595552289537024919816258573636615319792573967287271627933271355668154828262099081151306757843025720166482504273040277169334550603948448284763469268719314634269450556807579915735052131186887834340230295731339237716384113452316947141835378481334603488683794327708232393350140622700897484456201548622199794537155642546372970142278474027169450583467764984746966866480855760615990798482372180853708246701 :=
  ThreeCheck.repeatCoordinate c7_69
    22693948635924714878128165710051008901146784212667655014327073333764831201955824773808296769550132294306502617806506604743468992141024735308549563698596303239290133605856152762183049507469826050542308410704241751693449496887589010944641902943581544997317667509453731510559876168343587406136008576408064109787059778273840780738398326484482815242347626432133714786334279797490644671752610579456574674986694521930543846215200301066929578063831809890888834328000436
    15104809641690449987542668706234744784371118451943122086868383361540104778612988815678664109255537768692321080605906986319884482037162417707135276929076433892579516010452998781656934741036887101396182072501642049172731880720648948235181542584332018736204123669775568465805882135276793391480272684556679078440248165260185381389870738295764954516265300325577379983122873604456232930011731468248282412264204780681687022001481335294197146337127268326101484532674597
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_71 : Nat.Prime 56937436771757885269913559190720255313347440215992312026931866475226655779427872775983676437043278180893277017131632796087066703724864903433542093891830383213945357175025392261203253923551589034523972645373817551593548909022763677141461043448178495359905159255792695628403646684416928193714117884150166776018798768630758604856581855733057721811494192886241316366545304726469967239622185278992314087078148675904102376310101737100269799324699778053149839548197621664841 :=
  ThreeCheck.repeatCoordinate c7_70
    36151909139377254845305442914186542676876745220611826179959410348671318148760106945048974411799851762890029100204092836540217463259821343713816029246848363664594390764577177240194097687197048130436779080738053264103850380648350989161876504971796092084414134204132139110002530518129957191492533276876581088698351642453151008766624261187333341501200938805305023605189032996462305012261657599053375583801604777158162323049464897576544711539579357445532451464483524753639
    42883148590149003811924152461833996015548475444484868405389577875053002427464625837381182943259389941249848926222719732278306860494861386467476040676139862566273161072775172847282215363210583185512431050069412541939859180076462085505700119347602022172494343997233264030363942701715356480743871643242318874457087721372980320078601957272862930264617454006200882296352132168163940959071224904219508410553861517134441135535884924122472717462123188808740084904397395404869
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_72 : Nat.Prime 20421088367792728173674431585631088260890865512534286002712953218148795039612263459309755318250523567283479724100085748924377464650781296382151054142447316790983038741286745094083079061785558629440598903454580761716197832875291310202052807502302276698108473875239703483035059845413979423012780488502006113373025631442367829939960630613912317387771458766002480509837257409045781052143765417438652230577567630187799668493047795820643485893892752226095078778328377014951383972086624406914849 :=
  ThreeCheck.repeatCoordinate c7_71
    10389716866019119222772971757596969190066743778284693842107106847698149523643120055855280645635271403895979092265117488210594304024162384474586897983973548658152293175462167084004071013575630003763669447229254239801035223432983054852613300212022907426923941831917041548441006174748399217896252749891228127725131516949363191548766744843499176664861104947762755337939400747835546343514687305678681670227710443525907705678537162837737406249534521005591963458193783812551139736436397104626869
    20051332993368870912275240694808404991548817533855911339322284881147310960913849501300952299266543583152347758612689650614632753115264314008987010906168182953951108374312323530972407161728039452102855447578195879574398097104512818850271157754684439656105147377376346944444923603152072865402608590452902435684279534630900396696341347810811531901650256319780385363593044011502418064914686011716205239514645467757235232469505586453826702757582621986325742120082090658330018805200085449903808
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_73 : Nat.Prime 406502185049282047025163235143572442921293568892507497170004046760469914058521716421019989365094922130344947387936306918088657811338452485783098883759556288041308369184053947842817771803903330077644561772166884642722634061215548820882063186140829525185669037702636463789266955902712933749916347622956768574725704972349660972028193224779934560626208994014761355159902306415203241108413933220862185911368053804596632502322290689568751611773713063237226601279343578708431569465840290944673084743 :=
  ThreeCheck.repeatCoordinate c7_72
    206897745088633825331295243022879665006215863845930341403137823380669009105813000269770376573227809351200961857122387777279605820606734708035534701752590917410260500761277458723717913483140334387009147385421125962412723512275498311770482300666493410402781459953777929849512168889602688522610540801559965067528932655150126306124690903413067321237703998875527611320212603176118547838485479736364730455820989267187589722120179045594741637515075127000505230936315791644495841201189535255981354786
    243399180274748200930252557716838309036114244031118863615135811786268541215514912102229839625715019125093844584950362674010251331041430436184612738175992597459068384973959113326027751129532629603930325952598583548585261492390001818220652435208445095464780375127409839741641329787457194897933430083008698164789040041580666202761137509977777511663771593429304450139905023015965409527917861371184777386838471268527886299789059006014571622875747987027785594882722163514517480062833034964229255583
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_74 : Nat.Prime 17073091772069845975056855876030042602694329893485314881140169963939736390457912089682839553333986729474487790293324890559723628076215004402890153117901364097734951505730265809398346415763939863261071594431009154994350630571053050477046653817914831856965834232169172130543773268110958208414647714476518074619161616176525544282996564658029064651493049018375887207215839798122591967501433914770991832284408628187282567946033901090387067825707067561084087124846935852157986852659715027861893232647 :=
  ThreeCheck.repeatCoordinate c7_73
    9181688749647800226309501272188945460031001597883483696092451178281750623745146376999806142063531369974223073553982992321040011654224325556645560400463803074111943525947561380731278874562598636119414754583319097434241174458438802564573240261276237926042000717918202214444592879238120601952179560599246164722137002274930016311357261985039267257672097119314365498409096983087238704152986410499007102789723612391293254834288246980072614079249696527937959038299272649159203558397037553843838945780
    2304414727400236592323771650497403895886214507262239406649365409974824184152330470080057140239843165243890956306551062932064431212510944840124144888475467860868048492593250882999296659864440810744423279693887752139399136170314311043161046382833440533982012069480500330026144302440890362130561831335920253237630937075044389215329219261294044776384725977000300096571484407767916457345683599773540170875519889007749958138657226900492580235416120086953604255527852767450747351269239308726160787198
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_75 : Nat.Prime 460973477845885841326535108652811150272746907124103501790784589026372882542363626421436667940017641695811170337919772045112537958057805118878034134183336830638843690654717176853755353225626376308048933049637247184847467025418432362880259653083700500227451488433415013748443707212227802509116118559847683329107108863470697140076315432211449100038077311145230694429534932275519785596026718014532469803588821307478583047062626707510072713815657142995158924913594077562034762792976223225594608062511 :=
  ThreeCheck.repeatCoordinate c7_74
    309823374323031399619460158437397488016217543488853084899203859295100595996754352445732224768066391172642616104945181637773163536478414992983236102539420349216008402663964996625441923470741101526339108484696564759173647369831340130247416021023492045846382123564430717331343184140973815490855100718955827085998063376124335720691641589614447454349144723732918571447806558808833701336836341509416255396190205564382157774040270876362782339688681466626094294346498728302277328259828239064654379745563
    319887942167637502537905851831974023678689199434021548774945844486718145340530132256387969379749947290188048388305813923352176286902637501764845082100479250614582885190551396440628987804571471397613331896537550188476338407568154500132723399145073801944966172831119027425952182430519002840470803535587304984922045558030775677185104515098514472225841292831813031348234773562481921429046105180094662787719892469703886306300474507685564391096815481261119084428825696826361040250733816606701026991521
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_76 : Nat.Prime 3673497644953864269531158280854252056523520102871980805770762389951165500980095738952428806814000586673919216422882663427501814987762648992339054015307011203360945370827441182347576409855016592798841947472559222816049464725559487499792789175424009289163058159798649858273008531242139669398667236921085862755085291315968876000531295845098370680354939039588231268470877355978749418617007183809445925585721079426699350316527078052767709308454694017943143848634322458146568487514160169591876972137124139 :=
  ThreeCheck.repeatCoordinate c7_75
    3319252862099212580587710913736461641302981720559065336162031245863260909399249146670215815318659821062927911882615783274023572733823480758763569282026446242767426428017641728673125521140961822442852245173651581750292013461379431917298527492055016199060510846197909793969281171148683366787411712904829843341963255168655728410993342543489853851851587929112629312561586412756065418955967365479981518584476069960329701046328736475613156182350936660894300383838989277927503589143208457303946458247720144
    1357275096107924512222996016150391445203094677437152918155718754709208420213664527464302640650621624144410146218352257223175252306290483862319519354216826388415672251782619974542390731488487074771558377375139296402082112361292207919810958441478629127618888624417572201440535252922660487761535767945569880800766263131805008600376196699973232004992885942850198449292243626941576375769716852518863897948372096787084051536804497593015786142424778861198993545806511387804096904421154886462594041786667885
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_77 : Nat.Prime 14693990579815457078124633123417008226094080411487923223083049559804662003920382955809715227256002346695676865691530653710007259951050595969356216061228044813443781483309764729390305639420066371195367789890236891264197858902237949999171156701696037151947632310858824629560243084528927185064961573094440455753860298215287338958740854504407692345995898518596264497709526990906587322638169327941089557247627311198459841983127664260598007621837167817238897133413001550773005660660060977058657440950441487 :=
  ThreeCheck.repeatCoordinate c7_76
    8120474392387224660356264643487709422866377802364809568773233785790314551441624599751416812992485198608628360756972717615785428299539184957689694559245135226748165531375283244396362409462381177058705345020686701147092742470531177331798167668396585812788146897655204741087560470162966888909339813614804696624200122455981468934015777725115467484858824440945862186396598244786444946306177886485842513218303065240392833377021282133031080565574141364155901547843576206182331565581038585363948066453941149
    2640764943093656127843177016257441789310251159177218536794879145787063505257016189272716854316081708377174751948633275828207144788746627710170744496109019611046779975805175270857853100482072685666021244941887906649351124517668407970311065156257309818062972048775347323996227917007245107490799529022734980044786465609307071421452258055843843018409294296503225893601932930006416175715643024118377225052386668411831552730061577123178953955746697805863794939143777525121606745517047615290695214061853619
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_78 : Nat.Prime 22672930322589308979745855781864307611920748733488745948679707052125512104683178343495081263662602412967856273500091639389117172155290726934888426875987301743457448935217350145802347333764638351219050867375164754878896145671165472514371088988813897197716932997186037869030087203202979288234198014469219017913356278309126465577264147169648914408710140810967374434721516507224929258801916574919506797379150209330595693203315624970502684058716701877211944745198532406889192627181331727438735385009839689585991 :=
  ThreeCheck.repeatCoordinate c7_77
    12124834395240360035493238930489265436803585506279329994368081591885033703747394133397428315868880850262251903601131135782137782494668757313516534335690185488965909550248654028552502121321940370467531614472957254352270744532018939475893596945776254022980956600447746654077172110086932922943285457183458203999575844157897350441071583843589729806144762743981837742655000791792376506772892869182716050960790844793103519862130604341181454565284432987890105831509229149898654205651520309348887128749573871339832
    6636163597450513798690171694182108076132099116586105040859761270511560093734308916408243182575073103545780058966182977753946448119297933084707484686249006059324865648195615504196276496154212205635424771360629121429344923102717337765548520460249052213150000859647550444764369221534430672376438640469926008407602371762919567382913462977625849918893593406243929103904026204364529980633361693900923643473534062324803444173339999398653024473306960175117945927599939003616034898742544879452863503545418380295799
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_79 : Nat.Prime 239327562305500484510672302075547542372386475210147948150672847104182766098823200847870541530942676485648978009083789313501013456495338872351708892930369113622930107767924892501238839238347372341322076726310392595166929857846129162277266214226951391582875161973687837033487032179414621488587456447724935138159936364309943360889093110826758990532244503646654583270770428118407891227344855140812462086141442975897199269309977142558452583577886908832441004263739654629571386260842004002206758431742767083139806349309 :=
  ThreeCheck.repeatCoordinate c7_78
    71034903615540383921347989516314594549862725768992558334260589484194351409100683134898961587673608716140093928399098650492376639505123215502598516886983310499373343838763884538021336804620517635325509081598063164183690051078798409194564632133661567465385346759263585462918068210517248527815844377052507379526629411953005767071748398519848217701221955682968039721289754433831065336220773701060709233870165238502957446268522586383138505517891909821675683663145651552272948711472766673628610541588270254641044928368
    85016102112427412196852011087666464045094808409045582904244473702886701593902719272001618744231393194485177711525569899958387126386421688830093245710730524592092969730402652519266322927289473717361185156966371185278154446618734720465047684952125491640294034139409154717635005295281059938010648532200968347136098114199937169525620730772603927808426218890398028933329960719002128924854799699215354950517772805495457877101703465396397107163348797756671446744630116555940957930335557268671608822309768833973719218592
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_80 : Nat.Prime 1071428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428571428568418991639291986744837775225221893866330634036907851351671330893322633343074152363687093750928920986047805350316282340023086167711271643021448988594463211701480669604018462664016857481893498239543803778246320520680688293051251710301023041783128686820633538673 :=
  ThreeCheck.repeatCoordinate c7_79
    603553327213292591599340106158719804683463048792152888917591543001432976793487892618407144281036116945134495334906786426162298664908062880627927011195449727531629751916076035016661477512744878213604438031340498841799662438096682027546756946631448228417598951823237387475464488588408966424012505133218104892655735857405590213381721913775060001646857825685829538095301092834202281975976161427681000663546651996706072577374773452128785530235862083854283080451523626672333341556161169291218589380925535742594088886244882442
    46383468424216854880427073228360970296184175327805287149633893223167183385089800021272473231541581622118719539069925994046932287213774031336174244296398010580295389496271711387497403007454861663011479642396589447523564663600023217667602027594053626520745630171291224011589705935180472326282164648670007765711889890859832375622806823926096790938441873036957330599046940749751557681606209376236377666126048897947015290559192335877847335653273895181264317266803256950370725502309647082927766916138695362372222360320561530
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_81 : Nat.Prime 4285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285714285712857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857142857 :=
  ThreeCheck.repeatCoordinate c7_80
    2848102807885033205520875061540183393148148123706155953036952093753190336556961146720778195553185772471704495155172272561214861359860707198410748667398429800949493811023337803103162254072745672152970508397250163897966169634486517315637246951223405041606826894648003128417220939182713457788676397685464036088570084324266923615375051732882512870012654146869699665922005657694303125415276237097703141138673704637126313547630459222506853431866201554058599951639785950232185170298231111187738001825762335923410139212001645493
    3225201158274240679671514491430170157353731952953320600992650547666443260781430134973544192525117782554853396267263718516043995361283914117306175369727239623357870420965569584138646452137950199796372594341505973153016775392122454885941859020634817353053658146127517047892794884033655369859082734622068598272969412852048104811505600866388751826550714759802015696259441746470255710596042332999131883642822309112191584076000901579755791902002608266889008863557560409932504853015323435655746037526601233272628408240870566390
    (by decide +kernel)

-- Case 8, k = 546, c = 4, j = 308, smaller prime 19.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_0 : Nat.Prime 4599180516691 :=
  terminalPrime _ [(4599180516691, 12, [(2, 1), (3, 2), (5, 1), (29, 1), (311, 1), (937, 1), (6047, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_1 : Nat.Prime 583685093259648723392737 :=
  ThreeCheck.repeatCoordinate c8_0
    0
    279351457522125864810660
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_2 : Nat.Prime 31631062573926918470344378609 :=
  ThreeCheck.repeatCoordinate c8_1
    0
    2484807543993598754195327555
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_3 : Nat.Prime 664252314052465437607257919993 :=
  ThreeCheck.repeatCoordinate c8_2
    0
    200472520893793422222666388052
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_4 : Nat.Prime 1525596041316025048996927210597804946912171239 :=
  ThreeCheck.repeatCoordinate c8_3
    921082803639472535760122126944997656383561358
    63332917464312913371780899073033639393788118
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_5 : Nat.Prime 530169078136264959091942577231560889570591366055525901 :=
  ThreeCheck.repeatCoordinate c8_4
    0
    178224459355559353251043221817330979056176898203041515
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_6 : Nat.Prime 65740965688896854927400879565600509086486050004389350013 :=
  ThreeCheck.repeatCoordinate c8_5
    0
    61095036295881401213866147654961262837154454682271848134
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_7 : Nat.Prime 1181825951317315805015049017069375152759707500731528155852567379189 :=
  ThreeCheck.repeatCoordinate c8_6
    0
    917818137045176335016386837155643875090459684257855181970722889637
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_8 : Nat.Prime 313251241178313775329873847317357370131314768032745478769119296328038197 :=
  ThreeCheck.repeatCoordinate c8_7
    0
    177927440482127552436534703986851959439952969085910442404028297563799384
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_9 : Nat.Prime 7255803415274270006823030979541049220321000941553350164547206772404078621593997 :=
  ThreeCheck.repeatCoordinate c8_8
    1881709859172391924739793012305518674687587883685968863683623033869745237104279
    582143863452303565489455687741549313054859455648383849348134825441691271938143
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_10 : Nat.Prime 4208365980859076603957357968133808547786204986140659372788891547162609028845048673 :=
  ThreeCheck.repeatCoordinate c8_9
    1675339401361299572523246646539062307440030845216042719338341141262790907348721341
    3337507077725198394546971839070222515245528928744681802750276625797829080881141434
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_11 : Nat.Prime 42083659808590766039573579681338085477861995760380000955924190894979007487333759437 :=
  ThreeCheck.repeatCoordinate c8_10
    12586180517566917198327080337914680031490254148457550773003756821649746700556941782
    9467869155392192044403660000122274351681661637784250752907092506846592854695432659
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_12 : Nat.Prime 505003917703089192474882956176057025734344627736631517800361236862429256221877772677 :=
  ThreeCheck.repeatCoordinate c8_11
    473124097194760645911835774318223984302596571712608641548299267524174923656977184200
    231459372822396114788002416601337913993860393927212929384478232755273201306239214730
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_13 : Nat.Prime 1039243378474699340603031377778947673801962620997573751254263086633648470263529033492054683337480599 :=
  ThreeCheck.repeatCoordinate c8_12
    0
    52558832405090288513514719990960009902716237987325315545236463943067287285842882147376106510543171
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_14 : Nat.Prime 1217914257075583550036866944372215473672691242649960640596241662992888262022796279432290480871782147210331 :=
  ThreeCheck.repeatCoordinate c8_13
    0
    503701511010947202295000595311541279010410424267368508381099906754780557005429744698250041586399505293278
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_15 : Nat.Prime 14322671663208862548433555265817253970390849013563537129016375312959947301492679381766638628646784725238277891 :=
  ThreeCheck.repeatCoordinate c8_14
    3443142486775502106728232502093668987629286462400407075606114549943142526613766349747611833763242691966132612
    7605892501826301134198742826450713963016681856420412446545243499481632958210821713957871412357288584952763124
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_16 : Nat.Prime 52167538658139473441730267255095190739037105783509428493145986121944514198390104986807204069421411353091308345737409349933 :=
  ThreeCheck.repeatCoordinate c8_15
    9742677782085978084862417032810345110609474214221282682177567151057055207957271439520088208874899548586819165892385090549
    45607791938576010900565941339895500342226607722714777683840672300523888435762898707751401512624953853376650842377155427304
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_17 : Nat.Prime 139484573680898819438502995711595674189413371738937623225832367904261126912265773438969813607251107708367676804461730177216113757 :=
  ThreeCheck.repeatCoordinate c8_16
    85581160063598386261876039450277791581793148495130007623181127797158705222657551670512926148839343434201662012550343877130309930
    82108708845687843202613901650611775866658074473883593326704085681360872974048966834663110683454056560606830538689466538407978369
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_18 : Nat.Prime 13902560979717230173045786484261232708907221460590694356509660589435700277312042249689706445806801698987053868326390757089780768998474663270680118419741 :=
  ThreeCheck.repeatCoordinate c8_17
    13713491145524088439972191928317569806214078952780833252747812857317573416597437711115944579522795889333543518314985184198742295061525314098268936639307
    4556157015521043550971651517099818296224363283407147826137831481529266448294239352724088488720290076911262752093342204281718898921857203094905548564445
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_19 : Nat.Prime 2999530381542188021713040300511673319978869473770721047473162308368706554089228158997021225168480953149758262049158135030628618017347047124530782042722572397397789599 :=
  ThreeCheck.repeatCoordinate c8_18
    1111300373395307143539859039930793056942389784785720544111184515200244631830880513785901394655032871872399277317665999811943476064633479593800357161029238559629534842
    2966050622982499106280260523151656380914625951542213536165794339509725598506451781807983465409677343241018800875956340924755672478187229757918662778230961547646441213
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_20 : Nat.Prime 2194096566949161069600444691368088226149698917206993044966414449650821792602176803371281884935877391230530886899472142070291576658820294634168328599082318704847921702569484251511391 :=
  ThreeCheck.repeatCoordinate c8_19
    0
    974861302102289118998328602847585528098148153594515871783886744403110149508964515401969445556373664952340195863230479674219217288093928956764083633389870672274284407312248716826549
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_21 : Nat.Prime 10538245811056820617290935852640927750197003899345187594973688601672897069868255186592266893542072735909514751178033661504134689184492185009439039100268747991278554971684276039501010651 :=
  ThreeCheck.repeatCoordinate c8_20
    160751910480001204858746046979129973570441167873678894292714458492198504592891780208950035715621687678299239199142046191490707176026098943617943444477654936887499908060354238711799366
    9760762997708674717040551617620487964228078920395165814178837863244638509062097328429642687140709721545243080277116915234571923783200396944121033767690945630239422910243289199687648424
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_22 : Nat.Prime 119122353779065595695508357275670796874843268804494205561916097155269614514494663028973394073530129187209807696730874507975381151843078891825288651344510432039977403690583561632485815612435978688173 :=
  ThreeCheck.repeatCoordinate c8_21
    108945957835173562714076989166194761053306489716099614959172616206240714748035237663677541977912607265739880485998684383325636207506640057317255467132393711322389752597112374831006744447866075144389
    47028731557228223981594365383005110364691645941388857938356248984801100423667346936599266791324287905056195214351794485635025034629609955780511170446865510705006178959511768573003269188460028206389
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_23 : Nat.Prime 389172729796207301137225803219616493390112959184282569570779889406265830618854064115656078438222932074777100275449931581145648029122446906391922168795964600995445242276012072050180797769484920405898587 :=
  ThreeCheck.repeatCoordinate c8_22
    302758748258544585635024127860195982683756313050494118918800933539228526888317682537783530941965955387963173436130038409384547168104179950757349141127355297791165780877686072077191018988320441474774688
    50477559035213829828754272563168912423008887636761718977667763213577817484350730112254585753146818503636107763191048189054422600185032259659859670782458059622134549611003089527485916233235844485310697
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_24 : Nat.Prime 54582253699377666399098193353157652430950122751513998947441021049007595275955520200348996313117642669339985507339835062272648218905846300640265874358636150453847451148884353968643033079359523099154868593689 :=
  ThreeCheck.repeatCoordinate c8_23
    38574004080543783906044133450099298921712077291555621617798488127090412664208149927955239013421267045207481852498559027818248457166804868339227973418928718230166867510447084117454136386969044904056185385876
    13596442102103786805372863305740266627929958569494932667634382133564629477373832688892373269979279153989849008923309846842779233920168280907627151280886308678091192359139456268144333182882726686338986381408
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_25 : Nat.Prime 467626854116720532176639480671782455126221031708743252788328307473825642607720528698545783684081516334807334756822600816641485704770824174492707035007334931845459538714433050423734240908018853465171192204445962313 :=
  ThreeCheck.repeatCoordinate c8_24
    103872947709706192339839752648723051913859675118373115350120793200272856830687519631825124602130550544623518022048027878831158990099254422259768472412091631348927211029471679660898676733819141922913497058968182490
    388438534492901287786824014945752027028486825686928997742243746574087887016116665036865360126226758419494428282974864318948729909439234396318023797921836891588775381354905963483472494778211927801155956498411407169
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_26 : Nat.Prime 9058106553985448186265968713890755680266979330176606789587465403102067373739316125068996735147039357504697232263370150298224228815212217891249223384181475808334391784012764583580747054730787680405810648674229854414362800511 :=
  ThreeCheck.repeatCoordinate c8_25
    0
    6748597850975667322127183860088730953156997471385831938008296238325198871185908719956045467585262986062914381567725200322349178884568103700155625666971011515209436234326832634686371953995863365559624700040881403013838997693
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_27 : Nat.Prime 36875551781274759566288758634249266374366872853148966240410571656028516278492755945155885708783597224401622432544160088116264029573380666555665530888254719121148889286014232806610644992560917879730706850489845225159517248003739 :=
  ThreeCheck.repeatCoordinate c8_26
    16991258920285926454347600857559837003679929546736094220154222191988589513212282266979153659998771622176277209552297162414738726389445726169143226014058870208178510720884018993095416360153352643940072319980891189352512915880572
    16566341080750980737198120509507336013682608775570864067844584246110180575143375325950064420003668710980854664364883671772645572839101797339055293960082017972388982628203494921492991163156387141282041528953941861753853681892327
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_28 : Nat.Prime 6422412038209827862482898503154706353458419227032263130777987007186378523385551592810102256527440818789296370152837364688245261702242702202094218972530864829308039612359813777375010194701241080841684502893703512306955532273918953968141 :=
  ThreeCheck.repeatCoordinate c8_27
    262591258660224706830308589435566719880956071756857592113779801710097161362619430394790190208397995903836701596218349314613121482945653829811393541171360025269794243395667530655032325646703272063703093473024566154782147326774531034727
    442481206436591693946993842588731559578322923015458894205184011540726098943498139180375434066731443215297808918239785015998510609712759441151873118627348672926017805966342332885192427773876396915568964501288826063770822139529220158464
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_29 : Nat.Prime 104132988787534148962297716330150408814974809347101114402434281334519941378173333525822997987335925435849651345658105031206460169584331951546755539382668693533816638306320969223835287605182874976740839423258788103070824014533347700367089117 :=
  ThreeCheck.repeatCoordinate c8_28
    77227821563789876648180513034740644431658070323444132390461547259726467604309127238636587545111546253917418211397780532676537026279153463226523424701573071638986539642855782506317476241276885934818123372568638769206506565842320807126253619
    96106421141802822514533231605780075836442261453527817185537059847648117259895961916136250674461802444056900939091841595443159846156043083584557641470554029222121775928810606745584502622909567420331058063716119517866588318941023049153872826
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_30 : Nat.Prime 3852920585138763511605015504215565126154067945842741232890068409377237830992413340455450925531429241126437099789349886155623752795281597559348212086358540971408272602485169193285632419183874224239120584856427529406205562591517281641677613787 :=
  ThreeCheck.repeatCoordinate c8_29
    1829389200634509999614995925943419698730927944507998194259600762688428020275302394156021879350880413805389501686077365895945795136476435968803854032997212349948182532339110950394017580767673028443228959247356257235438855999247926256737719769
    646082214038338890538114701829536812326812954968533764626782721276183155346480541129873502074609925119504418442164994830520238807644647371303672380441423084846416719373801972380027585200597385000026483220886272999174887681357798589186508254
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_31 : Nat.Prime 24947070444281438776297227269320228282958960623041087458151489534435930175295411721877020158625194410705354828443610788668106909492156287705337547331241611422717567770075736097561946097152394941037856611110328963090582604832842441372277821761105093831 :=
  ThreeCheck.repeatCoordinate c8_30
    17095466429831620251493395661687901964859628800196588793472795748943734694072486226121994515028579446568664738752386373256804050437890096532443004120942696327831222583327578814195401052381414802006255993153677788527726627529118352574724681909903936377
    22075950272151474398418194114293138039440867451256064410808417032638188446122202521807529109715201393871055716962900459523638189610649172336015332631484147348181170254389893209269711503280619693651834067367997458237005125698064540607878964435985848372
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_32 : Nat.Prime 93963745832040395008237456933115086701857247311371174946452706905178011972400891055549510822519278465396343432549133842289473562098983918664563704398541155277758048498027956993820027881305911781492749523586964950566903892897537257205348059592120957381266729323283 :=
  ThreeCheck.repeatCoordinate c8_31
    0
    11896504133986962680962267724699786118894262827399203341288383598957228848360708730798421594499568611611541957753672553743030058579713478801099182362957826119106757723188822277250037887603341724799050551167862846088092290543017293561871442913744800629131764711101
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_33 : Nat.Prime 72095751192041297958760370055985078803907413859090384143514661332549743602087976481973584267816011826701583218178839021441128958938811999932853281896628461969460945052715665334459685921866297352983129260277658474740865804884790983289053700848123417610133119937139814233 :=
  ThreeCheck.repeatCoordinate c8_32
    16677980651761649871147767133314610270187681503767877305345827229270692745774691620273628423353268607771357630197209985575908973946379589665739244720522147107359464184783120798695296945153052565162286443134956068249263328020600861570971775520062766381551090624014541552
    12144701226486728386857610278213893367687712082380874331382234046566761630009827923938131780019472530190533226676934879181100561275960918953137116168305383009731126175474708104324497031412675181374222306093073816101422654255059210322406462456190031995502304478484866715
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_34 : Nat.Prime 1378428831592924595626827879216540554568141561577105818262493804734207043011079238479234716491545571982447010635962901439010507742110712102222429864262503731533308443921814463290023253349664303344563199245067095174850030320911489080805894679813390982158554060748985906262003943638727 :=
  ThreeCheck.repeatCoordinate c8_33
    823254131173342905503615755155673140252498497229631428949067426538045758832165211814315441936979263982837182940264468367286804334205480119645963780999553461527058943548434751739931985266126045787896904869103954104383133296498733481678942922103299429126681267713514317389571125185063
    362254042113462181065188354789872402723766190695390214314455249943434149925479013042302018030492633783139348018446539499297414296153407195267052714754915304415935070325188353036736373026409173611900500044167854689080648215788886893087140119329718788705402965988325259614550302147548
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_35 : Nat.Prime 47408785829871335915251517016039430715753602831782983572191467514515156376909439062369829782285375675116997409936798091403921946519505188541138755047702817180497798014260170875123449388703266516991419359125556279161180010364865675813218059093824717380578678947651233268418151644779658239546461 :=
  ThreeCheck.repeatCoordinate c8_34
    33438889160322312562984367432394846580106877158936518727660862351680880517037245543793092426455543127388050239706596399689944828427803947414988487776590037108088387869380852469181451491082249567591927682164359401508547421759084902251686456015606090423563717138103277117648995149851636172164357
    35737621771756067778835731460387310462178907101325314664362409437433881191126095019162023005440238014975583656647349407750546209392930861216201783181871324804351107695704583920783778648696329458147758144310234167326870353522936903344686127555873991409537074645346064372159250494890919612614230
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_36 : Nat.Prime 26945834087592651060213206162220725488991830714693879951473371740407964257938164100089938840713372530054259745303758887985153228257519833086273311127755426122853676243519218052858429427597685221296534491347138760372381355128274498777751294709109362038061741281130947843669516786385689229203615421148374283 :=
  ThreeCheck.repeatCoordinate c8_35
    8898990057344956920112487527080986426555193580097379756528385931309646471969572013849062290450353330329593028554328124916972693610775990350982517680408864733669519134077607639776566322518871203194521032550379412072109150928549646316283186728590858087204409595983245649265655173768078552105729556086982375
    12284267043622966405704599863845699278953239387670065687351384947910432500262047970102663545989856485252089708666564784792393680290340630337583719045046818228225690359053951176615056427744682670588861112575593743181532927746878398185231513120725697456750711273589748707055607973700142548224844474997746179
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_37 : Nat.Prime 494846266106714466062339994338294455066140929056794070734502122968777027024341934140680353758064653125261650957756603936897105586029241646061908176549653189538748090828562211843275549496507600246424051351652097738569931335094684104725515485145863324682208381640428265331272604281231145109531737933147788040147713413 :=
  ThreeCheck.repeatCoordinate c8_36
    82560610690504098663181376279597876071046567043035648735735086456052587093957577603065240109827453933484148368690018409046419973541196757161986410928424092217096162152317984558450883813583336364272214012445061322079954743626518328022802069957265153671491300282516793926453677075503144385652257802524612479346305299
    264547589704533375340862033092651650488997382143661130595867771136378591215388790144713696801214410200934785534072139511826003415350435904157766675691787199027745906859831854036037887093342117991727945674888422489807937235924603853133719727213405521243518969808660864114811395603710424681890582938319124964541505993
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_38 : Nat.Prime 644557055454639860624840336225402059501851205733636548894518395251750828780286342895601787984029533281778310838516286891965955910026528413661477876282985265501754514114422731183402107834887343672505289806982306866269985934715444001503281510364067808817689179887364034428016344924537623014004317214376259776420158458509941 :=
  ThreeCheck.repeatCoordinate c8_37
    432953514371446949227449902218930045777945461907451681063560185512114044627739351335282811267595138506711085444657093164965662421749080632873652829346940521178365107901650206983608936757448057990464165458309288030947805504724973364797946264139095332478051398819126050101732395224399902461125214209066218174655823603859688
    109116983472744341380594385987755129179174315217533617506019694818095808806108139277185850893051084095490679623219748428809726460109495158665742061559811234756905863903253733431942622615597670363252951359324239390357927122252610634724501504045323633939441738593886747382342077809973801161008498751796748316301555629761672
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_39 : Nat.Prime 267922226189067888020741462133232928545962172875144742966934892100819597562316477573772518604688364046349721525135827665541160827641795442572677845648681007862517688178356718100911400361111245899636282398886120458081939344047262204704840228400400726430563851570707124656352805948113758222105465634882315353110788700374271657041609 :=
  ThreeCheck.repeatCoordinate c8_38
    17403364702442662970030913304416364771389922506017140439502425928805370877423117523381663063420469979601280604253157920697008591722254505165621614388705654349681516187767671627242221827794817533976921448019986557720970003326258395896722090366442869292720072900239165947773463634455635049414811729271862053131222851257759674063337
    202521410337393194854220328319823388079202819755235022993643958743823450223177251735327585082195705240021509409338429716417139440188302045112376254558709715919407443957762736369021258261076379378493691105214451376205845610536283113847559831879727097593480953106939974720290525554895271648009786203983484137641777663208810898815917
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_40 : Nat.Prime 3471466141353943112541642958928601989306603506245867433464631661471182719058154101391549933380798295441640971003412717975795496514468122415050646264647194629426578785588836037107491994181225347735889909460095841455407453889537251509853307669980300365718170224967585763545670732451787944812909136964443054102975922067884600320481016416913 :=
  ThreeCheck.repeatCoordinate c8_39
    3343942675039206627668835327026801653837135104784113975173742162162427114563069500507467071629026395808526147430143807805862828128019730096681336884857079875534906330656708254431016124753401608504639959921304939464981451349880524428125288000164770535528938780348112422756103241040028716431369125950227984600408597548994528717813087470525
    2761862907706315539060991386821642173949104768706911872766801982553234987964169325387379069241731009435619066050362771883145591076043993764897716717397120408321732112270396623859965685023370572858125290018368514771534774298094336759536053611652446818021680286427021294334460051130112338389031670119880556941455288934999427423519688345751
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_41 : Nat.Prime 29764978192596530632157469744218280524267143928662700835071776743771333751446335560540382940939349584694804323518471634643263457565205083300829034099914558661099277469529074211952935479740906985859723643849242340874571899940490300446545821423056334053339722914269853578166440949790619572241619215670572345689674250978649076940603877276528581554008070514233 :=
  ThreeCheck.repeatCoordinate c8_40
    26938266335468102682880066986068584375861075610349766260805090100102864535186867013700341651603710556425620555693044277102074602906877962879703297383569232220838829747989758665939422220704635591724548016453203705345483851813014143964804501428631986502728127439762224119956769092025478672162323734458353827046312437097942627752370901256766342583420688990925
    18745382476956110527272184615354264871006323574951396901011207047710914187536893401610952651019237898237051382003040161048343064006806063958437810909287267630437988368521888642035428703616590704818797261777425614593063035981914960088132747535370351048803108345112425001516379425727305352638861015406524133371710910905864777162246494912844444295948195334988
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_42 : Nat.Prime 8877359061700905961722662135699499708330742054734600206829709318944557095325145181049068156818131005811423613193474690529497383429483314375623846642271451480610960572960809271466932126877601895592692890411988621735748834328329933666289720031210569711561924322433617899385532893826916523967532405017127176922124547761911132977751983174105208385680941620899132928745001 :=
  ThreeCheck.repeatCoordinate c8_41
    620091909875200679110439012078394910473348982773058045079060255511953271206545430528754402472994259330827947113665297761397865326311340259912121976708840545280678141501184359029128248607292162027994750048691894079590349641449514887269064705715258742804500633437656949238264266304977155824549786771038748001809382851755476473849840446511271821949821400252873784583750
    4026499387720864389392327488769337198193850726672807332192168171579183413877451072357298573257488287110203744400619601671967539178594434015633056438169003933229951617699250166001036839849482889958573568810863846203391670121313499142143978354391976880869388740959811517874217644390313562713462478909252240131325321167094807432715858830989937623341982800473557703272764
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_43 : Nat.Prime 309075369520538117272750171611722636083080927118871204724744229732392110770102461938582191474750292533644799649140560972734743260829427241317154373391840641908772799309793410725888516019635954805084312044507453013784694475318516079541537731413549230360150541022806176161850059921886542391643528439345789608051304002521586761660026274976925169274928198748649376240849241312613648331721 :=
  ThreeCheck.repeatCoordinate c8_42
    184214447385203050582873202267786981298123899147350149374643039095322155721938928692120201007672322417888004376105064896783571309728290603838021394183327337043218894829110376819702560256157888059355397954720894985562967233733248822847382232238716225458458685407627332882088340728436834120470324482210567399878032111229248535377146746647570528017731128254810825752584485548908472170641
    173689448649555822701648419204223151906955532122095840273858270443526983639769535553946655349940375687444214758382088324234990559565229652395175310011596580235343489790219306942717071073706312866390250289278376053325562711151297569185792062442364856532204167151466429697142658063787283558353005906227271941043458635742867790166150409620517328585243619718282378501502455237428945955728
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_44 : Nat.Prime 122076794161739652996929329693824385007332024042535456892326166167064343095949156528582007083442456608086815546638034370937989397805519237094328846475221785376276576676605404094223424590112319963740530740545372510164901162527980467339570225746027986610803403028357518393062739066884576719932360636363382646837188249327694531523266786468277728466699754141736151555513252435971149007043343417364963 :=
  ThreeCheck.repeatCoordinate c8_43
    0
    2993140457217112022762360192974648062592675632093689817781742360610502494666504990180929034939334214689479578484717127878509168460986023532741938618659912289795385143996280865064038600417701123149851443289057311003684359189026275464492809270583253194518753825243514356334010626381737463078283904393936830095840436976041070230118992658384444439296344651431227997089393328648516503419553269511597
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_45 : Nat.Prime 138851735379606056667262889419465748353010817112601887476844544341966913782299838476342030102131153546366766311360020962405613066222897232719354248912333983525167635161789845207145908692696399810416615943465620323205743510559016531096708402319283830047336290286948991773651771161375136581475905720501895599481592799421634224888973658236022509141692246300646174558264090202622395667503810111108415898541540918511503 :=
  ThreeCheck.repeatCoordinate c8_44
    16231380892769034259328261182416856637909552674592042515854314367824007046028374240878785614199757965581369609712833633535356594318562225746883472178155787330829258021182323294033511527798725332864731998806942246489392114100717805762008164197782901808092533984852962949345546509306782159067015913445559208703186363881392355619174049104064402299165109929736915327802021218810703462293133028988371756234117719186056
    10533328166487889168937353391052905124935013062144940180053084369533470430281888341584450258808127520859550435863166854357907146014997749132663575126321869871752541535189185315269245010835985940573023211847036193876059878475051891940204181762855959028984579477853218563885109875468923026428852624455596602291644516953783101530256070225420851622088753330234459308935518816120369082078724425662919947763007018932722
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_46 : Nat.Prime 211937179407073982230416714842738061793108178764722566561606531323627250653096052257395515698568499002418191959942236156093581937307716528544582673952834449757540770935008900970998400608549306029028264245004409569898389719496947293396610729051208360632132342904230720579654473939700940288250742116195369311757904315393464441346556921450161818011138887583094399673543467893232892684314479956711586039449619236448426921179 :=
  ThreeCheck.repeatCoordinate c8_45
    111018995482416724335807435040181238591170590488279582081970977837317239626461859980838024065962935029296969988665482034174472889401764583503461619064557864794996255493112369002644701687381597628592410386103803779643885572682010636541474206384598126516357335736071630469909704970844541277386300389613005001047912443197866576741586545539371356448337058286748304711617163853029850652103749898641104311821486265652443543340
    170504581482971594880195341623416321145582808844585897476637604205761807940227873335947273839451262337480408379512737279277189346047095130156404759989834027467562986853129665916352207525311245901941789922290217414083607251856974153091059547028742002117848840618375019453057712671668410828379099278405358606822067966732726373639046699849752509660032475013859487111444782708523130203750558292202049613321624297977552126499
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_47 : Nat.Prime 14069025780579792162401752781405480756011900230938578136059126368856347780104475237002686518618072669277526836876845462749960249744298146314375031645011009278254828996978695873157786827597328582124983265376127720319512373290664076432981572673630340541036241066321201872980794121637772496665545472074286553375078634236070873380340639374939458811093149516042340628446196770534094969787302416699680530452752894420882749592000727 :=
  ThreeCheck.repeatCoordinate c8_46
    8323261930899490363588647784869273619239632164613767299834533936950380273752308578194281836954920323603820107934990584754800078937536365887255033379165009683219917226052600254671798074108009097181516841698174852010605891134583307147968753470386229018677706058590626654820409181783267639630065120405701492326464499018649604499085049319590722941323144025126488045432875250473665001591489091412488818374516646600088244713583703
    1652910529147182913682571776451003205056405447949888698332451625132428453640099960446314095925855443831893076199479701155121943994323726867121743505544395303669334425777417464812538091328110732629949231816887764933491720627134679202237889900466312702355622872104259745359332075066503684894574000534455739485834886944333130151000047545531758197149576159441017406201526403083365628398261771957985945395420624165626826576355522
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_48 : Nat.Prime 13282017520401057186304333277238486525401255355051388155189910966592667615119823049093300936256980443111506405889332512399471442586753620973930525800443428344434854805114187825264414649729923203964507331370474139315242351493449211934092153106474474920056536517283994574036233993261357437461929366621720755144867254347733859918123303756869858367088306984818634922396818470711027046654254416811164809766908136114132699024285721770525397 :=
  ThreeCheck.repeatCoordinate c8_47
    8632997535397883927287020965148471577399681047734883663350644092760057047209774251848107049842056283030890341485862069435919762121963191534310027848836899174180899908211176256768502618812526077190946701056948769289843573079458809003505853249422529716657789643229202610181464357861710863160827837830399448827794015294862817963679620210898486289587725649543854762656832987293315148068431703601201551220246134319719824155020079116498284
    6360091203215365584314906950710005390891057935621184659670371594000923959100335647503795192031373263743841942283771084878235123087914979585798937975813972763456017938777869679254602749751204500414847477528982576978543155837390886681298071168839431664148050765031777378089984570940349632037822854493533267700078933090153427547650186671873815327823002563876402725513572748134506259065238405650752809374281042110203989592545763330038473
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_49 : Nat.Prime 75500937929808748720573294689131760252344115200511153295992979014225756239432647891772316320504119965884316365944804421444150642869386447238017429525279045365666021527221734754948651326827962496929635770794228980282250769958456736573007884160162850801002397669271974877446605228450710469543609006098632989052897184088591051772328928333089278195405678855200706871629800235828833930304147602877856160704182977721441308606157783515926325163617 :=
  ThreeCheck.repeatCoordinate c8_48
    48209787722037229788933528242034505001245351282288954627436409138609204778334026172305702758526341289078182395778661322090403929171189077257498780289096900689839812102874137236799173726110676839003837918733387517698730962891665865419642451623084745619999452216806754997674527457207321418680752627191840921950691588699648905580654216668161250656384061570495782630181460668139928907674250758346543434712302486999972932613362185607619336295207
    24320297065089622227252372112277433619050948771885016475501351138778947502968578833423238689341277934508221851916312954286795295137126236533081773520466315405963055359930351004182692471858391011938267135273908666142910575730596079648815014884331266990605903108993152703978760656481076054242822833874636538421787558066539140413754161579727357709837648727919980007040423965549928307990882875943181109319486518566601643966295706244267734076185
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_50 : Nat.Prime 4001549710279863682190384618523983293374238105627091124687627887753965080689930338263932764986718358191868767395074634336539984072077481703614923764839789404380299140942751942012278520321882012337270695852094135954959290819221221004204992631814478004368436944149315570688122535521389073186200875594045741848591155640227202636994676791359655084953485112974315789535489632197926603554361783941500978594003881807095323483810550922271139888399569 :=
  ThreeCheck.repeatCoordinate c8_49
    3067310292288050068175589520514964562317125051607351140933068852229648882905438550409522639509010930781195991888768896001248124772868799109307440555931110379946266310611685135453498108612944129324872431848331892468712252445727689481002731105081632541989113248198305184201407982346511305988872147345260310548938094580488542065217329251069091452775029421460565176013273177722292831231859178413991017133036303956363754179253532091626422826165723
    931469200079560135603493181853006662335379245397462229807631321706457461011886566037364163531405426697619168105993328981476483487300519056361474583118162508817823352721268769148987701479777362571313164672634034295894686294456763010793421612989375083521858693035679043459744348309866973096836481244183614433239432655969858366843492129306455389320858489454597098868312302218817828968406103518794510639488827719510730206150811634381611062274272
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_51 : Nat.Prime 37414489791116725428480096183199243793049126287613302015829320750499573504450848662767771352625816649093972975143947831046648851073924453928799537201252030930955796967814730657814804165009596815353481006217080171178869369171878245801806350548470048133102817008443680516402863675594824593597076586000062743158281634846325549720046043418359376008603025765820154015788590385438438219147455448125486567601416592478269256068700595921375755204762305021 :=
  ThreeCheck.repeatCoordinate c8_50
    10542652241868227325709271368683682080714844335289591324066885974608676431471656653509502291713309658522510094765274675619208890146616447322009963140994725954409460431091491586293731134641687164424716241283629129425785972240911139229437254267969970276030006915600227849580251447456080497366850042672430625014573305486373738969717736934428419518923602229096284771660173160568398952190301540328091767085877520783367187121057012182222004632274070174
    6842765380585938988399694806525590459789761563642025633143173791621998908963824826031243178313539600284604235226307402215129453209249830813720058693319128567366915097358357851247283426334516434429491511695798564546738334312335650996009252190868992226234720965782888451449442879444272176111522057046733891361555847977361337072836154716865597136121225869325033907534063392117528424256968172212490674565365615015023787288955818335596866555335049784
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_52 : Nat.Prime 85566938152283951054933979970976670554703351819771621710201656556392524604679090891749893083455242676477916194154208689603685922406065226135164541579263394739095907665392289014422457125376947916713411061218462351486074247295677157737424769724324884204751680758101559502362199407154844005355691398351745754216899254144619993960038779835036709059337486184690474929233059521039654665166015419943386298117226243204291864171674932619549493232519923894449 :=
  ThreeCheck.repeatCoordinate c8_51
    68489789809342154547171406419273420168846686715289667132950433459100541233195605353217764555466318945133279877975132783717649183398430150761245290545512697651203778429696626353656836976884458031432392524402017069474087751414216241190292849488426293182584394555326756162018507893391870539171744876772993078217079945909383675930822516007776483519286553896084080402166907702285865493860162042359664471684856684225505973751902557816124285766432313882605
    6625828061858861594870609389500536440934767711474917047233713927236766589469378317195047986261588312687735560424513111955340526924068661771554522613753279321742503778148108645064809091260052757234085217633422150536872751446876000213176647129354152254955297519633980397922843760197319727228930254914395949450377251653261778407983390008221892263272099694804800839320968920173733583508482797111511208929619208251202750185798025240436488900837656224444
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_53 : Nat.Prime 12134665151600508397065286832440439988491459828622045980009264410547675666102137318001694969392928308990837184201952000965312656247391373722596449379482790392580912193154595284897928040962933948951910300750779953378977792537401021009689989714598315671364680299441429870361977429602236088829166427927177687536348115231385838173998863804097729956252541468490561220436734150521914159226827130127516656932713197279873469848153121561336307151940811789404632060907 :=
  ThreeCheck.repeatCoordinate c8_52
    0
    831782470847299134698146445466955240822066643716420453492766318715554546607343231078359291254762461626527055026927563851421496909309622028023314972279605849726296905116667865019483530210811462404116854710240543193397170499800322044128192296351119508258502754865786286993087230576626926496716943621356688939951117496773952336212843461437616842352050137901290849226036820855087365979524657463755192889858213222451158812910930085791291763423379161419503640518
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_54 : Nat.Prime 36403995454801525191195860497321319965474379485866137940027793231643026998306411954005084908178784926972511552605856002895937968742174121167789348138448371177742736579463785854693784122888801846855730902252339860136933377612203054701340091077685722917754595415967501426132466686461296393736717494898982390247082212668525263755279989286547328615796315394400279373745219454873096377446683882834664443396619333861802914523100424699941324570909400613426561805349 :=
  ThreeCheck.repeatCoordinate c8_53
    889694351856482236177732849829087724332703200859651983388219184803814256570847329020540097726965610726734013838355177317381454389910869313431781891230906767390500687721939911052016846199056196918766683615306853765994972312662324028524159446728784239098065083642031481764298910296813964720985413235903103239407511318070907270934900936500736530037500536362255553366715471257378841514649668314748536685746413010223975356709408704066348391168758993610837576917
    21962566986941859021637642566546756837645466275893369362768772860351225422614107690669175982680523203079265382853001342384563913305233583607531063519358690729479487664492764198055284562411502861026945328202826691042893992960962154201100745319526784772102271342629502806958687962466206584438065462475242020240516374332738835915245633800028611043064924109403230390393776528615647169582005005109681136432865710241748984512477780685513786609620503131776244025078
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_55 : Nat.Prime 1993446387109476717944694124972818159989411546266543847457981929571540515400260812189364444486962083816087760109144068862578667230352712701026976914713294357322014512354857449617176924785267900331972968476435878401238334824666627073503584803357325385207278681322439959970035796906979266382889267104919232767233888791768441802048478733022156851388543036214841957910449467529390021164490799413349014920390116954119184746805218958776536282261867336026388413860745299 :=
  ThreeCheck.repeatCoordinate c8_54
    1746045501480483527484071742369778152058257410582830125426045464003759672485187922617289682175603199744217614370313557189116221430050813850799897921765495202402822735769179632712222585368349366044657137763749281210613008997089632911092642669072233078052795784437913035871938685808394571398703459270716248183029606331119202080496144997054265526216012363214581977973935627001934458495526612917288646776887354229944990941938235570295207572159574262326696544919156356
    1326749093533338030044900322135583773385790362560280328708293139558053759177347453987500423995636870825638648124695316240546076770032782010035312185928560068453130648969644945624527144363596568918959497346168276705260277749752587575847152013185004848969711858872245842341401887281521583674694299590968666546012633734979538100414616679482474679973393269384599183917133326381237766892550068060614010294753723923094147539042120652988682753294185704582204025777520234
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_56 : Nat.Prime 11525220666926928554088885831392389499883116711322855027903788257599821145638813023181538251985713090731456412510701733265400571777096369881812233871131583421293578503939673286320138684808649759159189586243917592107110791008303388256745974733392360195843680944499196665243263614072928359753853232637605423620812384625016524017487326172849129869008718714490600085889852098509005586330009670347332012993444731653632991906539101990159267882535276637700619148085721557857941236299 :=
  ThreeCheck.repeatCoordinate c8_55
    6270103476739479751582276442464913952363881819957796897111238166997835676188761991653107837739391775443699149175505288204175316151019810753173839326041554497002579176516484874306177080629238310969127444241227637839333049005730645232430261680836311630022685539977596413990747334765633400657158701132125913766802274051079932573342299722830501109429066347119305936706338186211628173730662929748687553364826665396193970877634140607560337456629538972302635009337825380719439569710
    8156406820527724799810462377739582857936160728490207631209716868649051441469380690437188252570662388298249520142414214298387954541254010412089362524618919620274169737943084712294376719758646998445553462658131537989686375145867487768488331465345763194136984552078803093117968504420239107032629330293025519823622763055273414058689754727926000703844365071284500758883221455231451291192506900054691784670205572343256016445779968921301313187175716281191339086141149341032662757992
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_57 : Nat.Prime 15386357774334902733268924605102117130581993133143803809209618617396891931429078514816617082928410010881611183373793591247381748515206039370180304366224307445859135519049973420285838952025115203067724045029741209529339512374794379556612186629468124076092190848419550230124423627079637093951267019337781084836462550436804734219636563768822458074456836100309776416726295211713356971470545792225765939721047628789799279091291706953813398392195411867745978929574422643289153419217030994107041 :=
  ThreeCheck.repeatCoordinate c8_56
    3513621670228260728430871998698825698159431713302579044077950898541758472389080821713697120108625310577574549618625326401471293888358822617248712297280701748052875890645964190438539571053705501625822315824239856309461941348755690057342699413201966384818756416416350920984369111865485986228056894140216954520984255900857589019556118239419727512727000801059911988717942891570709334188404935971204883678276081847079231795980585239710291968506525870771344835483821926854186020319453798746700
    5948118142932877504585724824077033304412788992342661126712644649701785942331203423454616511125147895531969160815562520691774262263132975258959735387661178726646432137852853973183632615405395055590904116589453250309867833942940882606671666618235349683750725017407458868901603632078259593764670775984294441798201035737143418013882209200708602918379618247959518386416066287209655739368981653092595708290536933123238094604399049794756585542413035673438186054805174102639535078665982216244831
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_58 : Nat.Prime 3927386177268845089504366639299322413841434564722510614436245594282899630406835819324263396776067694784216733420318642053571706599346569224635356523256546564105947506859837419720620874702029625012408353331018806109269406732735069842454181856753743141836910594191482684295531061458132510183639916146635508476154362852875340683127069877182183388431148909292232265792505350573208810522571498468707013143022354262513464071630282344912493787091128301933133205532192370345390761064486975973268526076447668218711 :=
  ThreeCheck.repeatCoordinate c8_57
    347787232208545163891753533336222590420274126517115152516693566566366484657443035602383937134837150394051205600400522551162372356487970357952473973135116180330997385670317412079063704852563274625152944959602480719200389630921175226931192102531119036935875395549339310646959282715823321475553056902521229194690373402396014128509746879104406044779021388243100176692693795283107103411018444829264870669253381677610765078191183491545705020971337785654386228795241344561321390338274415236363711393183763505455
    1838371672175398654322528920055163130163383140479537341578563463644854249542272987150128235800153063839240472604824687258982186710811073834560032825912191569135412921428437881015309683612837738749939247686522105994164247212833197602533986148178508712302890250242286806501637351026668828648934122793062343647744356895678808377874881756348784690894418384322521261162917135034376617597463883410793222915421586647180270128329506309840910885735925833566079409685028002085144467782335667907272838659117462759968
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_59 : Nat.Prime 4021293751890295659023080344325047313173896375652366694693449276221810036651763130863438226369129733647637961783373086033023767648474962839410997639955813714209322797685286746067039425431206898014618430452516022598152169420830487328054999069702500732366582838433554780054707196779067391585887424390895691566538632019575187822665988588405441781033032798711513759924230835415733147737005573995598308128262557180806674106118244385089615655918661824985344104848762822798223635366487581923495080879680380147766490914649951438373 :=
  ThreeCheck.repeatCoordinate c8_58
    3326703500130238545156253324703957189302712881806245234224931856332819198885902341130494249427207063337799683056150621792930202245712576853217601817920145255977634907301031545355202353550293718594720813309597426130195203445942812654046082235498369431864504788219855115554802216711369917680533478775056323654196250807166490959776024836092390163623549060977732205259997531823626744131452262244008110732552249399339809092980635615080332117601648125282601135817093402751363834826204331725519707846215381084826112958351682172047
    1346955206035536706379451831338767074982804039709123133150503625899691171968372611921085126168478274627058591606111234116803518940338802405695379279745995901662489040416594639007480533167072884398790855668020896440414145624182536151412642158975641968968122240303641760474374257856975468237006463649549625743788635866784243863437148097210308369846108021519842699335406535221058437328170996659879662157020886939448620185037945874739230073742027674572801749890064740885927839513288929657704948132581540323279837340105773437099
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_60 : Nat.Prime 4401234261010233256965463761222971316205654395931653972568127937471770483449880363889823515435515861977856932704494371419948027409056064119152467346010671971996601261274025633633373101712453352198314404739756074442687549971613799510188399475844688400360492774863417377482230724186246770476677585531733695691425195185993451599637844803798962631409773634148832705983710478615366430478538882027449010825754075026245908908929799694541681604040584352185079727223965624015620170916092681254130436336224613405374809386036958763475407617789826933 :=
  ThreeCheck.repeatCoordinate c8_59
    1609237073039577965326784423816493075294032454879811051857389636329070507378875698098673069209919424622550657170308270759208402013528949540653344459970189122769015046627208819931618161053119840800317037866259955074278500989849614187407449756216110647592697209203034481520327632248973414724933496605753840673315059095016000862006507156089983476201424174568309311667295614108364046684142338495269206185163923502707647251087038407356082242982084771099295438504725220360567217694171089702624669768468693946801405290930608614109489450603565773
    778661314972716185242925224012448017273620750300617403208255296872903236407408689605026622102922983778518407399346428449800954950997564765046118354386883478795045765357094277898196470454397173071095523232119690452061353766495167751998597771779362675588527493287374283073005502511378940922151367001192392431777424740189234394597824864129147725848598236610452554579587700288443125027287839892717039695433033587597141600912651467617572088538384013023035121987557684724174093519972637176460984634624901806502299655441647073085063541792771084
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_61 : Nat.Prime 17604937044040933027861855044891885264822617583726615890272511749887081933799521455559294061742063447911427730817977485679792109636224256476609869384042687887986405045096102534533492406849813408793257618959024297770750199886455198040753597903378753601441971099453669509699671992270326594252791598096175412537034145589266678745727545534483633219869775075735360096819676183440201127732606712782248506265414938029140870695703612337076516473448523509277970203318795248138519142413635099318007552025791209126969168747677179792002462368874738093 :=
  ThreeCheck.repeatCoordinate c8_60
    13130603601393708897436040281644789936112773108849101832980554285319612632435351528167175241497626880653618537695991815968726636803335482563189858061433685483248094199580299382323560311166225519560526737362879306291865810053274189773447523582144668992123233390351887782883902875850909062163365439724721636512011599498607809211177637689374002182390892224489407307946832193015576339862204646037332539134885811192794211864888095141388496628906457073810156334068054587584427725198112534754343990785379925893952172206506248920518380858896137769
    12490687618122404501491655901057708047368166224890002470310642601611312784677213873882393107157809982656296207178781767707175621333600949208910373900306312308282000457686416047656963396429136853673862136089113142712138713309515743674766751702784651858266065397564142236460111499944564888270168358806334873671743690805007537441387890769503332609111362686728664675007968478162218234690709617612439697938527368056498680223128301730572928097348660042190355192529031332687223521286717872394527964044004256666658060097893701346020476802950367426
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_62 : Nat.Prime 210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210526315789473684210521052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421 :=
  ThreeCheck.repeatCoordinate c8_61
    188056842315560587086634256537835933269916539200157662528598320876543963170566264201494351188636290103944637126616251988127824287622813554724091249250884036264742201138815912796383337997624444484337196748756556834984529203807586667615301868322590278372016738168916697840883421327390042758280668148204226808133559773563059760668144389074349187680085632016062609668196580169334690939036923042776410898445283488423052869881419201525767457138403794513154627236636820176333413843064412900043625228145416438148472690859157821124187473782987322001750546
    9242563233950704095462277528982168919612323476355489462327728228256720148930030007960492099816888724481255692759292682441368911337061067357953490384589861306147951971650537228829166540312404199740076573124987904265328344594744850040062201040900898259737136215057984841270649526348613470257964323590041248615611604529388167000113792731493087888800634603509490552207245450482370809227176775196872130764166626585998753394925540137277745340192443766763459718579482982359258618159448859932554059744839643334195436934161418127371530227037079495614706
    (by decide +kernel)

-- Case 9, k = 592, c = 3, j = 458, smaller prime 17.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_0 : Nat.Prime 1815102031452730453 :=
  terminalPrime _ [(12138523, 11, [(2, 1), (3, 1), (11, 1), (183917, 1)]), (1815102031452730453, 6, [(2, 2), (3, 2), (17, 1), (59, 1), (631, 1), (6563, 1), (12138523, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_1 : Nat.Prime 863283240103327471252323857 :=
  ThreeCheck.repeatCoordinate c9_0
    730011687397083044588872666
    530297367059032668114211814
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_2 : Nat.Prime 110500254733225701887387787377 :=
  ThreeCheck.repeatCoordinate c9_1
    15599474670940490495909008445
    67842137758020782862763415243
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_3 : Nat.Prime 128180295490541820221487083664389 :=
  ThreeCheck.repeatCoordinate c9_2
    54509979613791068483772898707910
    99636457399349988066617007379240
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_4 : Nat.Prime 351214009644084586850391668107300297 :=
  ThreeCheck.repeatCoordinate c9_3
    286550440877335302449808451820803279
    263331455899192086553576574043523865
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_5 : Nat.Prime 139484010340074795739048064817663208133869033 :=
  ThreeCheck.repeatCoordinate c9_4
    0
    114194268570437074205705891214830087346297409
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_6 : Nat.Prime 924351749031024246650539961341723864503080561618083 :=
  ThreeCheck.repeatCoordinate c9_5
    0
    551124558533891377374152508963606670917310442846833
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_7 : Nat.Prime 925277025131804301921437151847153329794427219878163581761 :=
  ThreeCheck.repeatCoordinate c9_6
    0
    435362575199935321322933499176668203435791125172511171654
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_8 : Nat.Prime 584775079883300318814348279965982325517549963023277479304179 :=
  ThreeCheck.repeatCoordinate c9_7
    530732725750189744743609164840811743569199067618477254192810
    36999164595321758450476381856145550918947195105135989347732
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_9 : Nat.Prime 540346966867365302432622857257005941105619460789550444624122321098907 :=
  ThreeCheck.repeatCoordinate c9_8
    0
    107741262681284444873057077523577909038299127335043204569892114411440
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_10 : Nat.Prime 12315645885966444781131700453247405909220980774996936507040641483569207962067 :=
  ThreeCheck.repeatCoordinate c9_9
    0
    10225302837902265741626940870284481688833324336256280262991729318891789847654
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_11 : Nat.Prime 3614334176384002382142625790516782449208516388201407316328355429790632607664944191 :=
  ThreeCheck.repeatCoordinate c9_10
    0
    2506642259504572953487041896745885411065972724037409988971041143206291950553018406
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_12 : Nat.Prime 1807167088192001191071312895258391224604258770374581140970838937801002704622120747341 :=
  ThreeCheck.repeatCoordinate c9_11
    751834200913920507215316847680407459092385998384982371192206001547630742291363086474
    629484670065969024897136102142074699932703732735310891588485943800562416755436855594
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_13 : Nat.Prime 4718078544190415083040679809846140605140684971843159141823835639409319812639127619706608639013 :=
  ThreeCheck.repeatCoordinate c9_12
    1919951029934066812286945045737606322793838752306412948054718799942296130832534578191436820244
    708694325304302282725979918038798028253594226944967944616413624951505110132838154773599351128
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_14 : Nat.Prime 422834199130344999742105724558411121032708187176595578876434649913941481381770518091886714876006721 :=
  ThreeCheck.repeatCoordinate c9_13
    405137884285618261391020376078926226073871211716133751178614710805411258411332873652282590132850740
    43304260345911251045351760804400804722572052183950460497684791117953420415692995452817241779083465
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_15 : Nat.Prime 24996266515789475004754322012995031830969577193131633406490266731600019408324622235062631620666394849917 :=
  ThreeCheck.repeatCoordinate c9_14
    18010689567172996145392118228800125976979516899166820588832568327792844587099861452584680373873088635106
    2130592025574254546640525341020042052950287828826141268590535059266470511167172715574974495182890522994
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_16 : Nat.Prime 6724654083992586419245406700126900938526738824862275731566554476451951752867912118957382985261413381484021549804943497027 :=
  ThreeCheck.repeatCoordinate c9_15
    1063453841448785574320970024194783850299175580607549985298592039079620213734691876127191963054346764517054862619180561772
    5122744208964431049405291778283649535968767621329627752720973835218130238333711206369738659943029234364329917648633825032
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_17 : Nat.Prime 237487883630282181982070783021681633545010308338836129736004437496968164721467095675986796844309569023818325199894214923952203 :=
  ThreeCheck.repeatCoordinate c9_16
    0
    54805177917006548964078236492996681499782472167954937312117575671825992092682479404268309393150509263472006182997265182090325
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_18 : Nat.Prime 29152825867498940140055644916038877990862641035164754122251613932944029668451731174048165630045128449954079001304126557891548616217733 :=
  ThreeCheck.repeatCoordinate c9_17
    0
    820375648871749008888319031935060500834528316248413720115918942714883231994572564833295113781745849034060932630072910443829560017924
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_19 : Nat.Prime 4460382357727337841428513672153948332601984078380207380704496931740518993288523380172970132843743031179637465665629486262394439994254119 :=
  ThreeCheck.repeatCoordinate c9_18
    473629764602512316504526518373164571379862762227296743286116261612346392382769366750094214567960706568656227039495659712634678277224534
    3414519109991063217702360608277362846748630272335816195276984475415610251661893658760413863351496427615743475729086137605730688638054225
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_20 : Nat.Prime 2589885332955516898922735035626812867738681239238840373947020507439678530645364716502332732203852841828486981151954219217363411572615115345353 :=
  ThreeCheck.repeatCoordinate c9_19
    802268057895503353480647231498491423306481124591788061041373642645126021669198576625964215658988114027030443748652533435624316324067773908238
    751845029070434926324941776569445104091415178033662712246752008959756963053303532156762674565841430539162094482105966497269176227170874009880
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_21 : Nat.Prime 517977066591103379784547007125362573547736247847768074789404101487935705171404654412506348046440695556463220988677260772762135358452639761527241 :=
  ThreeCheck.repeatCoordinate c9_20
    290897685376351268388202485355918518053219565784544321325747223283619474528042479848967337881995059010923601518661732509814899562508065320540563
    175860963182004995047754888150396379803471093751485567573731933856775601579140368449996273993049322931572231778208645484027104379677733730355282
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_22 : Nat.Prime 3107862399546620278707282042752175441286417487086608448736424608927614231424041032810960011334421162338714553027905238908510514998790245905073323 :=
  ThreeCheck.repeatCoordinate c9_21
    2157543864391733652210431569917504377312259763676661382532808426136404345874231176438215922919659931800590958426746028020427140988261342200553612
    1509718352554217153906713070629811368663153059215859384353442887783307162648906276009800865618023762648780337674737969998392464566796699855906924
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_23 : Nat.Prime 110766845407629105539426459546049136317036581086728529402296046181367594248091698579600507267991471217222241857382022827855356780991338464688283574571991543 :=
  ThreeCheck.repeatCoordinate c9_22
    95285230140474497286940494717529439367118253646097393619494915397211633558276279224215453986360718594920739189707833003914690958028515747034505374946544835
    647421037491618500101936722756171557362879888491362878773438966483833912552069993063701373452458418776849028891296752983974768639709636023073794569435525
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_24 : Nat.Prime 447301665829913859975161493453263365602137681732116489102645755682845516017688595320776150925670413633690196240889543203405546829364496143995201520045601257518023 :=
  ThreeCheck.repeatCoordinate c9_23
    81991139390258906700110837490695686880129573188553707996955184361090502142012252179378593224509601290637535605038891716725698208298739441073363492825856736200014
    29241848970037135277628437989491185704882278115455606673129775371510432269498516726178642266275441282798136904568213287257448413712013952234743308985514457592703
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_25 : Nat.Prime 23734273690601059324142044004123607442215027530387833028275486442287465925414574556037096362826426916285546998822734245091284255582248262551709405865264736486577232459 :=
  ThreeCheck.repeatCoordinate c9_24
    279014886668672147182931470498685396869065927638748123655966853773784355264233294583390924959232079705670446217339499921299695665133952457133015098853500736571673964
    97770221282300154047532199793988105645636783574999908836219053868983144987875795305881016888194025146978015822150063649934057150735583677557066764297274350954225165
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_26 : Nat.Prime 123275817548981902129593776557418017054864852992834404748862876581241098016603300244039006378719499498437844217181158864101080303685660704933008667746401883962762617870363 :=
  ThreeCheck.repeatCoordinate c9_25
    95961568041875540592504969095491303063308870340434844005504302919264553800628185248816502717835470250310200149805910865434264824742623376304597438893129303895423443874781
    77045621806185231305793182568926263630835806683791342769708931773622612941468727970488689214309873343387242009436297000466075017360763572926433011449356670147889206890903
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_27 : Nat.Prime 238462101108061030485313855290025784891501049383348286415083447079505574253945292781570230459177865909193509357558472152873385504072655872068880336836789059709784861484366829495486611 :=
  ThreeCheck.repeatCoordinate c9_26
    228464531613859411505018430577910615075463722217398752369899632842901607306308768682260437537237554616623593444631020693905179307990413745961377182558145862335763256437078892427098942
    204483794446161263956055136431195850557398956377822073937136924246013219363129756106360012953035567996452253158737769078657746340589068801972414512130119482096259028694103041667306107
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_28 : Nat.Prime 120271937625367201640725322623353854996801926772232458477743562786254828958591117593776669285560222010439957166709404948413202785710489649504081121561441899004695610825036556923442264882851 :=
  ThreeCheck.repeatCoordinate c9_27
    63162043423090778179551280187087849912292370284632132369552589009331761005525136473800135465726310326424926606985253703002524315468921659329769396610824125067782290708374789773361786218585
    2858636569413245775608629780427988620853873126446541118741914005090026005308240945941959442119493210465401681437683813925213490786883789907702914709332550580767647453993177961485460573118
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_29 : Nat.Prime 46304695985766372631679249209991234173768741807309496513931271672708109149057580273604017674940640211383571672288098122943342845179159388785764558588371350213605892571938161415291495242903479 :=
  ThreeCheck.repeatCoordinate c9_28
    43782331645652622544920677539838051568543545122623059703129507909542959355879531882008680865136401554099996806250303916593600968707458679466095948075826803509475704283471259225129509594513234
    39717366582400130199005405663203804530912987583528972755929927190940841733084527684354169220586973425479561509486022060268776199535792943815268904028868967706500699530453100506628592525941937
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_30 : Nat.Prime 5787438732476995849743062641759964394442659963528384731290213921285095730104110728076671753120130777127537267181824642875266032914315431877763579546358803900814161684835993721420656096873321909877 :=
  ThreeCheck.repeatCoordinate c9_29
    2354127335697517538461416475494867522187864814763905864665291858324988441137420445868833612466880109300641753694127788237857175466553237174567903955500708656345412828185560651808592696504332989803
    2818344611137156207714081328398160846388211974319741328726648663086853755663312994642791839229296906950063809104602060868996520356078928780039796289460562827862643021251272429275630619024386391832
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_31 : Nat.Prime 671342892967331518570195266444155869755348555769292628829664814869071104692076844456893923361935168774466146478897618090621941955958859371978589250295639887767694442247203197455899182910001436582473 :=
  ThreeCheck.repeatCoordinate c9_30
    496907432952885889311409198429610920820688206466291732945499379351039792312918113562205018819943893167054356665782535167917957719315947100650725066646612299756958078599089576492360939890748450284502
    188215137568374794856631742317097622707800304035698422089731825489638805746272827659574406893652333375483036836553028289528042774424718370825503840611998695142329687903619782443616496250100298996464
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_32 : Nat.Prime 163807665884028890531127645012374032220305047607707401434438214828053349544866750047482117300312181187825711526080394541637085287258537461650828688168577557213148722669448736776199979001945190813445097 :=
  ThreeCheck.repeatCoordinate c9_31
    60430515490275683314688754889972133867099629395260919938891148273830028469124626846915244949286046764317401689622595734055129108185462602840072724170653056630445575262240052288637452790448866800370291
    87896403877456107620970238065670072664074590229479582460974884086487765615511145815324739040465317136207084004797439476171473651608718297691371934202421372455598565087567163373449176370343985571244337
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_33 : Nat.Prime 166428588538173352779625687332572016735829928369430719857389226265302203137584618048241831177117176086948211696147638298381886624234710414752990903013170856129136966632674755261016147686460626479593693499 :=
  ThreeCheck.repeatCoordinate c9_32
    49616407994223994380311146893860613828243322958320222974008318601869890643830021093148288196633671912511399431736524242867441251596379676079753417264751066920857947323876890579421903436300610402672517268
    120866308362859360980483419501803158370447176331095025568757712777197280936658190851658695997578078638389978835321160628117814500616784811942964503058469523052826758244078750798653814704027294012214900615
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_34 : Nat.Prime 68789710698884372356237543057407118974406294463761970860429656643962119973435950286779433325366459353489419789719405433149701718097186226688091975815888012008690821361439728717642394377956080577577498980875658516401 :=
  ThreeCheck.repeatCoordinate c9_33
    0
    13762404301167921145751777621508623582989513795968306782516897682040070270573178445085392744865865084755849295563261737455041905337460363725823640013728360518707766017631846124179477804306485073400313194539968003756
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_35 : Nat.Prime 481527974892190606493662801401849832820844061246333796023007596507734839814051652007456033277565215474425939582969716965368468962398168686145878880088261360549015322129423649169701882202284036451465050275440945675507 :=
  ThreeCheck.repeatCoordinate c9_34
    0
    413470011633770252804745728657382238869453159544132322094099694264231185327525794920703285182317796751158139634062098470074399926010796287866745598214677834325663337991318595558476547520459122547174475146926240958708
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_36 : Nat.Prime 11370533869550148923764142915785702523724363272972873297696712591709992206798079097785550624261922671953290356493476538823257518035367604108036565836620133593693151021681187994593211833222226462935812026927062799323135940999 :=
  ThreeCheck.repeatCoordinate c9_35
    8529565193670469176756397292202306942220575999188339593709574075527101219248413437812714447716962031014322568111760463486229970309041567713366082458144204746889103702568740061900238405041398722137950654283030118450554875471
    2615773153753934034570978542416065872443542403566759041704262978399788131500676079622929690507033061231223142385203087644939730752534111454763090571003782813717272973124401507414399261653728060665280047531769330586934440760
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_37 : Nat.Prime 1351184166806137885431916684193570873178587084916709880507509890945604615397186180031169962310091966516391351485455363823449871423842878134828370733351391979470113292774984541918327378950197449044304655054173650944857207874078062103667791 :=
  ThreeCheck.repeatCoordinate c9_36
    422927676889812052649569026242852649127698517651793153895589650073487759733740744079157999146157422076165280274582723502322637063082548835214911689577907096280654234348429053707372629341934843966720156055088184236003454024340394308716582
    590647669627239343312593519852520750407345405614241153614591423298252545703049878072988763875106708361587460019414963949393280805244866192172505680814700311467260736493275940471242345252141080889223974753582259979454228031444175850157715
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_38 : Nat.Prime 73178133168805151088968203546600942696998646209712123057134754405719604305844711429725501626348282785544118818289303336080009138897717728936348328145081811032291610999894523121006997885998810689428632320463964153060941314991376936445583932328010542251 :=
  ThreeCheck.repeatCoordinate c9_37
    30695914161057346913641761996714215112807625685397805843249713478979576818272559401824064611102958894345195006131822960569497671879739588636496919446676597922320188242203305349134750573681828855259311475553346773081260579000871130818265921450722911137
    23812098212793760986365971855442127135217186700278239924369235956162118412358774815619813603058458058894813866523938068405009231619143201028861792485922218488472653483877596205480461037749035766882436283615837582715267242836101020462176934518156181096
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_39 : Nat.Prime 1294082106957150291857313711518091070653724059572549184142370996910745482544557876923265770760343032779562197182628040195238881606161687112951672121316693506037038821080886604372913421277850919474011232372792296388687255340247170557778098710239278377128883 :=
  ThreeCheck.repeatCoordinate c9_38
    1269089356363170036532475077044745664853208048565127066793312334705228834526615548942327656676927896325411213683443175228437029466397426981336055425263886911489819241245364420173452631195919146702206026410098147911458704780943401065640788626427533177045529
    694252386064869195268559344426074963166537108535915120852849265248427487300845270984043527664929361703529793157404517245017966974322242486975720335284470951415339324886552987139017906129320656062883663324600707735148098672311782083227718712980320215054982
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_40 : Nat.Prime 179769931583568457493526104853390812248903428575092478950751439805074203196895324093308203373831410505428606090536097232631748782706181584036631986726668595080410185120751127086469260870037771723322231638978838434023864342364642572746129254849540669475144099889181 :=
  ThreeCheck.repeatCoordinate c9_39
    12127306433194916645011826565861542910574444599615573654111710667352808774540536950638665559218755510066254717216324122026762281755214922476762702759215532369864061441510147186143450745731380347760361473426387674191028878014700654270406384329279425047431996891711
    65144031623379565448806826644924419828560536777709006030105072715545011195546498982809413438337276827934208431952084662380217966027116277929958584021434424742375581872621429157452035915177435917256698124369157049842252194190058963336880272081849449673939240576738
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_41 : Nat.Prime 184983259599491942760838361894139145804121628003770160840323231559421355089605288492014141271672521410086035667161644052378069497404664849942863047149012128085376764791468952252735702442367469063481160399270310448792654282659537311146757999984982654094476202422143763 :=
  ThreeCheck.repeatCoordinate c9_40
    0
    48869627281464982608803338913294654189697538720232402963958648337456743852466616482196785286420157842648748581483172681029330539158529153351502885295947566323117386983726389126283744160654179192177865057511537650255554866005004099577921001404167731407829339498598940
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_42 : Nat.Prime 686287893114115107642710322627256230933291239893987296717599189085453227382435620305372464117905054431419192325169699434322637835371305414150315152084121901964367723774699496104643925529910617431166704344178487204616345949710565667760915971224094045479094024263390253471 :=
  ThreeCheck.repeatCoordinate c9_41
    317052008596684696435986294019603440459999950872274805804588413766851045973296158918399630054045396292644757955821003513535345300155928369846713114229247064063539748898783372581420843922921896371019208169008862994737270921163328905741707139007894449855423867968676516220
    310860141806845794673514996436329865220512667699254056212719114318670570602762605306001793929313701947828745806465252033957747509530958872929162528087868522363618344837051610790004018629939941214792777590804991029596335834583778450102891837630941230552327470560249798447
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_43 : Nat.Prime 22687555090065983380376036036030160367108758650737829956045278007001100285535954958136248857086887138621168836912559038028206410151330044035573292151611789030436152538532715645515336170663086335686350393505809182190614699816902168052640920715145958786765046480181756019215670303263849 :=
  ThreeCheck.repeatCoordinate c9_42
    439999243078447500021742226458395102290183659294501580711436858073688443833804106615581723603822109253340137460888817882278864273774434987394070690472770381470060977878357757737300796479718321592129893306642632478165502379775233467002651989310753215479479524280789497682228853606551
    20371159957710653488540167417398193410386631305830721256868035583613045201091602010770480678518749794481110994219655157230737757838639802060714470055583213993313837574573349945918176620550400258052710271357865005167101000527871922962252847342685179597965192752133823487380784762758752
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_44 : Nat.Prime 350036586249499469822531311123405313600989605099236503880779390681778004437172373455227838522687992364253215141710241982432674205197499086841270078515987853871313211011900859557866630429491169685431834906212689723776024304774930703839335665097576833007467391506610687787505560920641559790689049861445769 :=
  ThreeCheck.repeatCoordinate c9_43
    152858182135788514703569330663122812767409154740855434257173074597080588968119765083045376354623442761609329297970121110841747607721083829506923810917418721616298611939678531303153708416842723308297216200615312649730732806341160939942974822262173503185475196940130218568539095862136652984702950028425654
    116673247950079729638905113805695475741618627321023324939839070361753894111328197196874074574970471851393082688193305903496094013955854243235395136001225176050637526992783485282880304906563468181784265838160973407035481503925359846586877968649047947113948142345291479258039985413546738170401442283563636
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_45 : Nat.Prime 557367987530793559293034498998332951198385474650644315812821646073336268151345640991417373471799989134306402417958462605477006233371450502020331698142817355696539584385456367825264252261964969315560399979278658877516720854624394862781115680463506018470795987547577611510360467465952689775732073380183501863459193141 :=
  ThreeCheck.repeatCoordinate c9_44
    544395326152096041390683950302545329036181033017864948198252090549531689489793332014785370973429425602198376971320214712162289346529980891759067629360452862974027820757912265292693224348978469800500503592500908889104313331503781014072186537597793860276671118744565374047916677193335043839621549725865059333053538833
    198720300903935238072781789417707891298488568574729715460149195209379780117887379755861482306745154567183390637452778363109885383419635674091586244374436552497467939473115582229718484228240131827615848672707400746092775508309554585922568631092586753246016490378836011408146625680651900572355930939908584110980134884
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_46 : Nat.Prime 392058142926618734749119061764987662721339834375996896556298207840963334951286029058090232500697693509623893190385524703372440855484893555954670604521087190018584070636194228132191137602906688974018019507402000791944958384354547873734255836667860325034574347466139488208474316387600759289811926853315795716837890239686100988471 :=
  ThreeCheck.repeatCoordinate c9_45
    173910010490409169463236248303426455926257931689553433765229013740805775346672921351279681640879508294578126262743276162011382225116912422487384710594115797430348275027377650024840684356350331597008897796530796878034792177021463494243487413292558583495442243943305751470390222312200543856884345250562019346154588577392973854118
    355343195466719497314705710911429237175545528311473410872894975157647061527085908859085005142231182605881080859394558737699020071542409225782027442992537836396960294145271658626861389880323825480495532032720574344305648947018147313524133848089005643376369836639530403264114199637961095418789121069292473979805049145517277826518
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_47 : Nat.Prime 78165416071565830384401365582209120292078965459211253260222286293668542015907798185369565834129100550400734833153542831160770278239734198037794587764578195248385143315770826696224112240250147371783994429477542849876935818517685372858718728375395460100621332812668340069569254552310221118066810568440569987733674881341569543099863059 :=
  ThreeCheck.repeatCoordinate c9_46
    0
    43221648119640624947322767705998377935408998403627209332693624054906542231622643693076130034315935341475399902436936869029057263133665503295248662997540606201352781901054432361390056310250691158645320496467351293350186673365834090780031966515325826785130976620195541121481982035154557894769366977154482925725589157481948340056940568
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_48 : Nat.Prime 158281344421555057309042787531876002034316126610695822491939011921264513457953769967111882563995885062492775862274937900083249849411524782866986592368538781649473762066273480368543027071573493628494320229742305203423287595224564695849544989028365217980742107185548667722856588707945817917682449494221025070269673489317731018848315675238000699 :=
  ThreeCheck.repeatCoordinate c9_47
    32029848145195548013042092162444758102122067282227750802767850416736615403517902603778520916644590872982313420362095666357466608083772883142472592587155245518728110624965931272242107861413133961495625902418944846203127928734905001364986364330620372558183140920481468940718930499127107783565777470063680286493934949445575644143874652554734943
    145204330394493150823070724011773559547403862129465416513405943922286642875368070174227107102404160604941919649894568452986448339782680384138531323287550659544052986242339345174237294998698366227068788595135214159065194486147149121114106264328659505726063351731864438062307896629160841232041383833912808995499542254592898539497654534392249546
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_49 : Nat.Prime 3165626888431101146180855750637520040686322532213916449838780238425290269159075399342237651279917701249855517245498758001664996988230495657339731847370775632989475241325468376597689558838346469109408336178869038936209907286832439501185546300138493851811622316387315127480363946328977823554329053290822527641903652237823483875898269400551480013 :=
  ThreeCheck.repeatCoordinate c9_48
    1804913704148471041413315330168363486468324783273969655278794596724611737379674204862025299258333684761301546224709855006364148724525264209126389124854582700088220252304746470927857142562937364196995731086955042245299732409289638414044476586275245503926235322610389499387253607800208249638599066878413427476823462594053049589712792072257915925
    1784953022822998247523234612300088329621582732051285708031139034347849675244876021449278887429975435468888786795592123007902290536848618544069256546876235429179608011296051067760443094413867899337182704874043874150817519903859980065820656209250043353072136899452713534951575179214655282834035156930654996997579869939836427528338109996819661175
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_50 : Nat.Prime 120394406227903144681118425457563173016382852724031610864431633840268000297580241647933702768469792697545254204476270077252272046626261244143370518020180610628274322217265720751721515924124802548525162475313272859359904181503165394633621986923441783372826159413071398048094526866826374173262525287695875574860009071372153899679440361403317579390192332864041 :=
  ThreeCheck.repeatCoordinate c9_49
    111354580671521783142503920865927158277892255902287841915510862682291174677054763116208348788442050081118331264474041529927534754195223791752561303795438683576471493511586599352025312482576013788674169950646688754019751601726376923200353317974355383242865531930084587641607066116820523593382542000175582298727894227364294915155496752998030167421058961936302
    42762958256232211679299506078519547782466932777985344212214242312194312462450667682732271415751160744914666011096862749004495884722604487514255025980877544944002562408744129840410909520201325257866346258871422352187631951843670685553013848305582242907492378863663918352172194298583816851442808523397725027841871273138807843886402491679652781457247710058502
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_51 : Nat.Prime 422330423356631801983291300911558244877003142447328526838781178033504926563538975571650184315096063615787581442554645376113680142582470292282714893268847287251372130227094301030718348117981993003991161984378148974215260495995914054833395546838934983167762072267514773774204108764683714579601650665608569065583136752560868538111063155160706989075329118656802973697143 :=
  ThreeCheck.repeatCoordinate c9_50
    251845994948140243025091200962877480975123502333573605349564564252455858953294565942988063549289619849051261774943772962762754894490805838270437122960180553528218798999700086342653635463060054848928898525350044144734547013770157404415102084871818232981715139347550863640224977310508659040194975253693093059288144268293126988641112981645423128986068479307238186517845
    67698318931698530640345984729546218848748394728553975688563671674141656050632491877199387181686326419083971841909309147433745853342807440126790467416646974259629558961205555514548425702417526318188346642244147763815492382758790145947395266474594881473100969230238618171016716202678006784940378143129176949352798150180082267793710766886466928747612024551365807147228
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_52 : Nat.Prime 1434234117719121599535257257895651799602302671751127677144500880601782730609778361041324025934066232039214626578915575697282057764210069112592099777541005387505659754251212246300319510133339539688642198770485656884576363377273201721765300952179010916531863608143854608079932879456440117243478766251851413657388147632306580556406536819387833807297512522749413871639903211 :=
  ThreeCheck.repeatCoordinate c9_51
    0
    962330165975000956280908718345782160065645390427671168523392902928384381033451856419554473967933987919648359894364139466161393587990854749297399702145287831612877426340886155907857863665750743597538116071972203662982370310530371935254069181318658630866535166717393171871024484152193987023946165085307958562927167300580907329284629152416461982335329073572336863557381450
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_53 : Nat.Prime 80317110592270809573974406442156500777728949618063149920092049313699832914147588218314145452307708994196019088419272239047795234795763870305157587542296301700316946238067885792817892566950235695123501743484942534637076113704132239761557851530593215847436479629995179014884557530922053032012482085845712618812385334678528596111685309907789782772345006497264553785276664033 :=
  ThreeCheck.repeatCoordinate c9_52
    32245951411780712233299517647264461124672908000302597680763122137406869622582990794155839936009838109520079763925483691472322141215374576581685178852027154864521206755500823832109406574465895639498819394793121780451170986105889551424080441705397626752611713022425471763049608018677902938804671680913310516130408808067803663583598182981049853430266826506539056385256562680
    51163031382649009447100480818745501227275855894007955186761510322214455369042766986585566865003636483598710886349756970818778401858722684764749335493279198230351048108574442438077550305745485087558432259924511894548998816068054739117150928540282569367606070651075811543887802781459007223491372279267219870369794767351419870065831734561110244518378775524262811714257331097
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_54 : Nat.Prime 231875498279885827240064111398505817745303477547348313819305746368651417623144087186272937920812355866243907108266438954130984842855370293570989955234609423008815023789301986283865255840793149803419122646113045806563425751523267129187286274937986379467987952727935837095602069925893722324647849788851042451343828720681557357686914005477554140297744206134186719011593262155327 :=
  ThreeCheck.repeatCoordinate c9_53
    203491363283333366946707344681175113574593781003174181456748016109497081876306479363437506597519157848514912014398155572686619828876756551935187318503715742772512635229342110322460486813137845907628439420184851985655947004329577736652917177304715442237253651649115301170932797188700163856734686426264346024470200257832642107354175901568264457858436469627070909748828167100555
    194089717620252544627964806743202162329398568235403761806845756835596299109469795603655478101169366960118279478186196512454932940111092448408556323304333822906673730988259007175493913983118545676228940300527430321925016583126306343497604362704302324964900090765473523558592438235651049983891093184601770500694152734121051988400458406787700915472763533408329014383625038486671
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_55 : Nat.Prime 103369035036960126196064226664634261262296846455586415251136333267765095969693919378698026576543192418928795049164669262766887643088221756407387802160509516813486632071415774562960339246659682927959938922009499687297853443372690511951758959413413649011848808700225674776969224016130971005889311982213452611653217960841533506099940538418883428404421922214176167323019384548089133586873367 :=
  ThreeCheck.repeatCoordinate c9_54
    85512598431440341831773228640803511117590343413009779597154493307621238614385390004364977669276563738338474018113954398690755176377692096545670621164916076222107847417179183268649596147043235064486885567339568511762421444809073495006236730798726354249467777316422129375919493046421885128080139594102061335976395218286594791055569208026355747473759095255655600967539030586809237114796579
    83354010421730542212735641298231717024383248193612723370518646776032668267462562230279545022792680612060459113830771152494240270750916647393273215596358908578996311963790438243368417479842339388106723856400872638705523995722815417236041821600925920953489019416098145969717644759881292350208431898686509944597635199672609911243291251104483162102806207999407619257756605840212964540006375
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_56 : Nat.Prime 2840115095205717651618953091210345328238146906415692907541274315607813752194557524338062599619599870960738756942963477011797519302569292162397132299158661945132817451585127542678420297288884145009805854365167914531090251729019681269584253108247925748036497715794465881848640821497067126915824493549151226893919723262800826350588935759125999692158644057961472961850967278583246704180321791555339 :=
  ThreeCheck.repeatCoordinate c9_55
    2222569557379644771270817254252678814008936398219410598966667167269651432858261720463953280885508211541077920076392646773082179907527232528242475605490700436186772941942420447566822844502138313084499695947906868664969541290369629077866310556862862156761929796721832714700660563490365615164872446223428743819950551170697208240931710485050983566284952338343386447074106610574132874995305079233272
    2645818755906684660832942959525912751293196033051355431181907140731163819188403234533597114191627496909872794490130972616744361611571284519246051517620783853095480816415651737540354501537531802412847402354805488628573928149764706941125597222168660997128965414434823664564053783863336661810569435404061451797251442057192290343791433894559286673424577586729236009636298874253560482317409594342174
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_57 : Nat.Prime 15710340899028614881648278253995869272847538093472357067654607426375764042246883677823086343179383971808229057563099567949780992608822060555425703466173866194429461155743969323294352218599029492158212082422014954315218778301244448412232215882355499761210597770135133358175669033987002092396185350487861162025768930112585502545104160850153341351273356620934863820821434083984475412805998939359606644587 :=
  ThreeCheck.repeatCoordinate c9_56
    4348584360463005686657148285227869276668398802701033866608800865884536465638554432134345327273831398226071956361471880308503272510488384800708235452131085828507930406530459000917660851379624979819443484597895404844415229031347874645467540136011082592308604833141534575677424244098753298583150782495703090277757242288996619278599386178403046959865925719639547319478779968273552139337151312392747390750
    14968144051629187886581415305134601241774114709602874089892671139038914375751157675094100005386267318491865745870436015995656499478343161445586979025118896778450406910568419327714060231255898298454386001603536028626943652476466200756610434975265764507752193007006570133553054072680744956919440942187384878781102240446736102701488268046351817779630153809516208477909213137555717290609410863748022663460
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_58 : Nat.Prime 94262045394171689289889669523975215637085228560834142405927644558254584253481302066938518059076303830849374345378597407698685955652932363332554220797043197166576766934463815939766113311594176952949272528079815459194891976435852373236122104393556080571705814651052922800443622210614122307941664100184436003182748303033209585597287927408439720489745947461161962119531311760717484312593343545664402707163 :=
  ThreeCheck.repeatCoordinate c9_57
    51184055960824733196246080783002883345330473326555114450501987250535119959514466937380828208418267676176643867485595063117409490209389359116542375133962653581021760974721305337088297083605111264338964314781728155792065166803275175827337841091452277892512801529844052243479453771702130828710206814726496070501583281265428632716199941217658052469416765805690898869932186773108066906510907895510952391155
    1418311156148737025984259298981772736480745131737576848186739076675421200852685846730419972085582141339169774682822064495629692401522512467341327012998684138589223614797253514933064479758776697411510216657809328420830333405064586958990187918268826749535168229399709241489543964843536593745824650310015365215943342934364099872506243433802294338948588028099146461537329789872521088669123707205551213809
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_59 : Nat.Prime 5143785555114554912859989376253803542100103837336158316949065635899394408128221172490767991965734823745619508652964681940709593914024866134694151274673850226182927594846755972017097037300382642145488852666739850927326735140066246678737707958642943648264043472905153217712817485877784027307812915233319910551826188154619589704247483192841652239788806477030926442111126122685288567305043738046775337401750767 :=
  ThreeCheck.repeatCoordinate c9_58
    4594422366233398797802589604164567980833995021752897388861891020394203511583432445262624770163005001520672901400746167918752017060938141969050372785374145147217787947302528652392026165902066064810535030316758001039768599439521562483697804875936244401676552708498102146190056735926097728095191762496194277890922779184762260541899664740041266378826146332005158914987046664672455098484880717176059541045058967
    1517460839896490393895861389540875607110870813174426595859129074726407818159491499119733816831985662698016692009807353702525277156485215455829954393370068652461962885478859022985031969685539350326424892827013475666721148604689147571264513372467455086642285009269829185575135561769765381279051205596270195309175480004308822889202693645843231823919512913531347602395032097062201493230180078635080531628471756
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_60 : Nat.Prime 10287571110229109825719978752507607084200207674672316633898131271798788816256442344981535983931469647491239017305929363881419187828049732269388302549347700452365855189693511944034194074600765284290977705450097765633154186282310937989948534825423719428596631997580902533509168270785686014911136441367113586916254575437001036267509069324468488510517890649962574440730491601734881241374491441207817493402914009 :=
  ThreeCheck.repeatCoordinate c9_59
    4229704322415179422771364648400430916312296497029980328008288975158061577851731144984106265848127044146636553303571209704826650544808462925518692151725995776937654559758186902562721816739195195035579586778762315876777104221346660218551239148863825290783728384424068904888672228652413500389476448659617864992890478003028684166099206944084165214336116510355901880954491830148758024976931258857133770440880865
    8697374670847665151191294288196254289297990758071039148530334272662368629672542492621543321056215706615141032110300309662970143927825303533117277196002464641237297175862305065186485107315139118590417663619178449459729121347982481992661774004018252738073622027872037375655701015465328385149837051947174503862409651606041499390264450255322094435827898808185964037965167029128683484107182916353917524197136400
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_61 : Nat.Prime 65532177356952951839076283254032368093631087010860247931518404913596396761986977175138454573457642835981221978130495565553775555825448972516287138856331207854760331525921970275218102489815357507281700870869530146029086385496116384198102231968436006658418829896232499613133397390945294780871372760283344549277408768412841576145541264965996973902654876298185906697758384645529072929327233383248054478995150552919753512289743 :=
  ThreeCheck.repeatCoordinate c9_60
    47145516343032356424993836494570214656586092878230564930804856532658798325539401076632688782853463715772870618298071899404096640271354596517591689729561278222374416354681554890352900282773429196631104467204547738507484050410945504007291153905923214479208267391649638860406150580209676102316830423126641978560174140678737996945838528612734283997132836153088389892488180433428650223238690829459791294374802203506787221123436
    3201532036228705928357240838361939966662611517859374796271336464784142776355351702280299166477428665110718749399446075798993098026592581199612471664498472723908434894283376822917337832771098785521991190642207279510279879528359216603835069509974871658693112751067969731763492799577347541933054099028733643945612959522677847073770336658505327121416289774695516057906679515116334522088520750355618482036068534805772381361484
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_62 : Nat.Prime 137360555250007229384947337650545658048962061599549926763801235134481308132072139143309861585423949080357847801475812884054826759503495431413994113439701005497790326184191471610538609830647194933148012998010463009432015634973594099611780640966717214389040996322945185689182289276368510175342473638004490133595764189011924053638500035488669180452187553836235463788593539635330503516733905795482946214054948748169034291581630358723 :=
  ThreeCheck.repeatCoordinate c9_61
    16385512017403788259652113526134712457616821235813227518763231391932939974995160188736231554330709195884052202909125703281993294217190207360491369031263152940685952095506226223250524189923671494946120683072451905035315729171868690412645052884541901470529601234780748430717852958858600110135374965644514677146114548103612492802179260610196892019173892129144403095343419379247947585686338293958940143999885304255014240542997181765
    71380102604407575629351298125865853813423943377949415375291628564041058317246776611867363332344662282126776490470564680137276521595070990239089654305475022792796081227281127373254889347943819834283385867567996539407079345372414588792013595709095856233325298016942781639543334015188786940387534559506713793847596856652391829221843664302509252769147455078943299347876812179892590240235345227151816121371991375266298775532449304849
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_63 : Nat.Prime 22431116032881430565791285185671756505053553621268102590455505498695932099275512394241643706761316308771516903828801719779037264653680307445336652718816613898794658056204651505472565523954517579778003670588106619903253832467957764717610379867070403505840203753048530409610343064084005403700923713936817773892314860741874983707818468532723760734687331763304520021326711280472316028707556367424331575890484381208582826324706619152071219 :=
  ThreeCheck.repeatCoordinate c9_62
    16585938631418480071472302753071581944575232414313192454430756172437270176775408087368422637755112659531940695280235153635903823919769993883231754189856521938605061117147562583704238772974350517494508233292745228006989267919413986438210826280924173152673158392630426203636920118178068782827401259676726288098739109976001003480712659980100475050297423811700178580448044642110410249707464454216234509732434744404346964168395808413432719
    12335706279386003903425854252199726660827746521922003218535636128459714918611133503743243362911808665588754368618388233827347820558400931285406296012298278213362034483542639844863970770350811940911229934028540064809905637397499263400998893423356191303674977995479030472828427161283846726002272997874629878152139370164309607762631181068133449208369205042729928530286575980204601497744678293057568094489746291071752851759885386432347662
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_64 : Nat.Prime 70950872438142383789142974832143312449237845339136817102807828465534945371598853967312902560484135145270217450663996621712992761733202754045027958480947134498058734231403715180271232171064126947984096026007750088249742685268431264134913482665998394066110740216645119207041294440384368970899781053693011435646498333689023881167328727452124909392828223969598591278497640382767997798175698707714263593420725171019424797098891709635979254077548712388323 :=
  ThreeCheck.repeatCoordinate c9_63
    3479225640402919553889923846729305064329434331615830885903420085154802324425313305412617123169026453822375232274030521625692245439350557403912769422676753496908298321267390162079597746489888406841716483337416184755779720379685675583177717644522390945365217616531193742188992844923251026921093697429098012941095326101438105996551645207250323664883166231856659411818247921962949834871346239739632663787514570207572484677627608582827953095050380340244
    13554871698042037025798096701070792368431258123767737459764030472125653047288274546325529910342974228148960946763501135706531393376602321320630801970544748014812267658534567269648036407865816393454882227531835011055089518277001235313532118876847312147396304702611971561332592726654221046298521308535646244277316437055115679325124471872128964605939867329102795253819979889158473649391002909391904362124533672969853632074136861022355620446480672612071
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_65 : Nat.Prime 9711254719026133522255490413050386172695721998546489236514041045516942042354963757933342775325699082142867192722338521755915020636121241761848131194569043726166126741107069517857499085489826497096191140274285295387252000325412928966175019186165251919614384245420514446736648862598020559978485695024659499762540196656533224809829602141707276134867521389249965341665570282626781341756306315032074371961732809931494551411058734316065500989351108242981378644781 :=
  ThreeCheck.repeatCoordinate c9_64
    8350925226167488114075189378324346702499847607117730784948467161051909423831401821238091419249336613341852285660817708893699791071741537275999548721826462667005624960742638911039251177310931489963660364994422874870369139248751373848425169333484554813356829225772711834458767062304378829858910504421443434249819893827448404884474406397982712628323370478860281409810700354338689604352982616231848130399857123915726540499901331499838779861715354282525932576931
    8284717586327279532844161125633607451039850051571064880590539117828153468325213730523851242864489189952212639699786908845780177139580461126000327543536053716664745022106852036352896525630319099660811595459265485582478270021046929645536943827865467159309560121519821355354906612047167039096083587542203764132390977054575729021050484755829342566906897841671436729562329761979231871379720282959806775949593091085154112857499302351225023790967985384887170947130
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_66 : Nat.Prime 38845018876104534089021961652201544690782887994185956946056164182067768169419855031733371101302796328571468770889354087023660082544484967047392524778276174904664506964428278071429996341959305988384764561097141181549008001301651728321280924103689586803997036996047497910094704849648146820580329053732326974517486075975286747384134785642209549374717559487170779034843069324352547279605102946894546055802299807195184972955202720653820863331956261568868835188089 :=
  ThreeCheck.repeatCoordinate c9_65
    21288681897281700545791233705813505179737828301894792880070320847478793586134666651053160959932307551869491620498615454375925161107096567821462239561420987746826996743069334630124728665377685579186683111511534198358344895949278715117575876397247552626505617453792664717073053391764892211382891963197205894980222435549441606005146212017811953293977969121150231041544223781319893836107204158204032069798312786278168058417827303436032690444680341146521122347694
    20678731287258854715048532858959413625288261780084410144850998636980706345111999679699604109336310072514229531709367405679943579822482912071761215436249282702201569700183770161534602990611348284284791358959954004961363579975448424158907897495135011710181839242020416049085441688982779725789611385808363924054043438399305428301337622362181956818283515843601001862093767052456757833697362344530396533818674974172389595418671364792538764154910865431516131825376
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_67 : Nat.Prime 25995473702263999759605231581120695874667747513290219806390868951420563225428268039823618692501769441666684228979722437816357038672164992735135037016440326358802525917077096084724802476737687097750460278516595875372859734748765138873914492184060198809620636240828736905337797361611989453290589783099613803230754034518190929185713592843351978601088056250336793992489349369269548623183052578060222571146425190527974856839413606804964972871331724978221812336274961125688149 :=
  ThreeCheck.repeatCoordinate c9_66
    6863075081880367145648413468835313739083457947334453236011219716644546490952299293384786156538344014229102954860792421227948141127700308618741201612044835199827923888785354631652310997437587579263580429821655712996849879599275800705293725805510691867963836553110672486354968352266721058291203750418865275490100905546508982931592025395372474037339614997249720108001700340104418269121518913710803981878821978234266601438755713630013189708095834504494310402791060091100018
    22892960988709291660904744480251921901572332845028621034867580940458468165430300251007467724384751735747390316023403227420489816687335004833541502111498735275567947436996859297394033781112305123454024654008316885199954460104586230355347087704830971862704217436890458200059647501088097653282170757241715286854219376817508764143880916522102077067364152019872552126075953569399723541239373092172725701423624409725399092784444775970298449120723802011483074342811195090762547
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_68 : Nat.Prime 288758272820106368472498721593919861804669686803156029748309431475131037798229545695839169386610474299901709842237297247530356793349287765256047338183112638528815986758172234667646825583635491849227733506217514788180093202921173017647649320046011868081685620932318451634420417767909909433124943327340235910715777866895375239492294450795523097322945949864975250102434025747113594251188858017101511003666764916700795762172425148381215509629908325048637187897790100717948535990188333599 :=
  ThreeCheck.repeatCoordinate c9_67
    51378538253389353528355892379819931104740205376297283585820753914568134541307589585043779285881534057139431663064177436832204535118028997435514684419023649182622839879846660505088937014269646473337612317865124778990998034928556050529579341009990180557530598143865180339666212760033681976055014727489030699209740860814118778130662166814591154693192227694872089817963189292084144323711966437278409572026857863456237777333772759184200963318581848854847376538165208281286183556382841598
    57250098846943646951299722605663481760511314076433538821820446961057175190318287394345393531201187072009561981190050905664777759295498624827330907370039345951286687840162692239790275608990831096542217847121005805774291919555548935239552958956343769825454173399486064048231558942552894708912007482899717505015179140792011359136153660796857301991329676653660876658784163483067686632672060848362270760172154249510113686617119030020113429223775994141863290346943999249334818303088479818
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_69 : Nat.Prime 409554134441614159473171727122516143334722200430809662246995882957793859639903299717417882387463425342354504552150947049348716507563349021399291943317868321416752588414112156403541302150938270666591585147938322924267170219354388614669519829898419192034538795766407338574369838898174885106271535938937622183836363761295412687649688437140755023704393387811856889871120678285299554142610848494629470052050618091592329389122855917110347842405689533357496303775976599427405308532048588405441688231 :=
  ThreeCheck.repeatCoordinate c9_68
    25996502536317149991135737275780979762198511038982077158143217507245710593698272708257423075061334524568097164976798527135552152890099235310171820087569411455626672505769040657230554412700650678539819924601642351525509323538379191449785565653440925272738526707068514937589321534640087403412729134744122398411188240328343795459552035195990236097922436983414963928107579960764918583582356000146419536259789383293606358758020866128947054024033538044003094158884091904879388716290180327137143322
    104154506552886977934578178744054121821334627219345925706104976161447083623742529568819250870876547430946954689207699246219289713671487507523345064126780078975125312701533319620999204546909470236177695007282294116285010986785240522215361210768485225043513135932317297971050617069303152078265671146714489280447626851083703582185387382580960953534912917558831045581067410266661448696037126924494897557246904035585995773990332726109674632990160788216258625555701574157352735928900948928492504683
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_70 : Nat.Prime 174879615406569246095044327481314393203926379583955725779467242022977978066238708979337435779446882621185373443768454390071901948729550032137497659796729773244953355252825890784312136018450641574634606858169663888662081683664323938463884967366624972896159014450907162374593779539113257746865089526581343886268289159874678773459018765700204006902520957557437598166783165933794167739114351688306789327133619056300605735159089297496459954663493429483122774667765046989532333218285754939611527009129 :=
  ThreeCheck.repeatCoordinate c9_69
    0
    8041576152699557120548330040767109927150066584828120842149923354090402382447742762926845877764689715290293539582615450419195782807794522000479031200119498976656665616213224880253351478977066091692142522438565051454199873669760736203028854517409034901607060086550366714568095615507177930654553368983468952021000028369517459875281355425008042237408429414131251092298694305121701540475550370266644298592902571603833492697576062832332325769087950506856934473884286720458972883276684529581313428209
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_71 : Nat.Prime 2735341030866463417561494938546933192132709602458935014519865383309164988767898193984331047508346936205094357938546650282343838512624536326671599396225393467660824016448920549006845726862671651048500783558552000388452444997065116732216394662372243856089555913612278135526533921745525124741750796545929847554335084141306522992740583646488685886527884122648707202372421418922412475440086193530310575606075924371102764547380401579521280469771168219818263258240800104935674070505014534210123683120325498009 :=
  ThreeCheck.repeatCoordinate c9_70
    2311831689749291113311061249804407087567121354628822077316383557168792113450043670428365633054182556278805483822655443606944562725004334575711617584128692953687108476009947977395964469742527009680499592938876448088092841432887492233755758636876560272096343780066319830339959731318923619374799572593982345783853677905559765933881871624586415725011298320180931159390258749362748829831862359282386804123457539079385046378189495565392545612969778650808100323136259352117015540508142949131403624092170663435
    649894469384450370321527012408276050682166171222858556643457320178263651267839182867362072844829896001245193463729159474636548102759774377054934052089478251685094713748046926038685264403160271788092920906660873158614097807176122970082985320678884059156285165469470100590298730943918328589060765027951119781625620337401864103419873359216419860265227604099132618452710543882932355230034844283790927425955046898286923940704388514796181668057238672046434917722542995771248963703667959969366934559259849743
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_72 : Nat.Prime 103750715493738640679307898687564620714185413312803985082657357663201803325663589548236943621704899016180972796903919800025512834757376054947395349910611094515891451158204607204119551423308224762586880140800360491444531916567084353617165901883829378040888444429367681190327384614151817985942552108717212976769783127152676856493491133642464836635203015602352720546206386009587686102218949924858899269848922737161847708497182187924978776154649572513901292716242835456927985039334144370236619517688585113231856064359 :=
  ThreeCheck.repeatCoordinate c9_71
    24365083023477796437822639290222285573846857997976081960641996849483723747306662977111875103297433744555520656586070028682937791341482070470339884143992624032192094232824253708842473150452648774721165489295400216323094755321516091991001527123712262614330717841814416049102157957281709999905478878708104930088066163944997375001818542438807008115388277592356668294770311516192316962403744510451247200957201318851679622563809785193527777266870150952135727935233368961923295958402135422810082968685120679797748258398
    44877159896109504229731460491284837180942807506621194993961357772946864818785086035805682970625508616696445488274852439680236336053298195446585983934689115290325254755994653565682016121775161830660783909697368821765604279079101725840210226981551612751404853559913023230027393859009368485252582401904541691629975902693106430610217806054039699231167544239170933999776994198819284051556533694300153177251356491962421594813810104135277442790226608990361415446692461035367168743662762325549345097385574910002237838020
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_73 : Nat.Prime 5159004327926153907778585262239150765012869676979178158235137109802709670368621990286082021589276103579598872326047412056268625708310524332259233774305136674802702408841724093224844694524001476319632615001297925437079349551298269483613574471173415823083177895626410555983319964037325689156875088278927408546385488585896616812737355403547667568494068445573024843423213032012914653581964053562828414230941456269747163183646852895817477427600462843533365245615754899119551120341877276701870069706855496562975336201368821 :=
  ThreeCheck.repeatCoordinate c9_72
    308912839267264487822302327605619110198386623533803241545598925904044941191442901287052438550311499445437780139229117161056485034338789292750165345595146214128868305298521525561250365406593261004975345540062419466774004349838675902108824929026690224961038066237428901420542647560861779980611731812368927562561667840313890530158343950913898730500991019497332519452124918917430384879345833221607067592835692667493707215707182790377761574521326821187966400193328802345400599745706607937292714654734379963720010248019601
    946381239106083244153201627483701068085427105669923523913092152700851858722858745022260608985566866438095727066369568616178488124030345046935460230517806111105589499216084327146811739313272214612857476466965056084896403893773069866243106139148651243711341111442659428120379963070044680508917237269640553438990595112484261121230497793745601911535839059072985041954721195046198072184482534544750295034079575789871840806324327901401256480525670330910950595734475222243215805470778507525489073465044065676914916851394432
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_74 : Nat.Prime 84017816218155487280522933754763959243493316247941107460334434199315145783883804245432385966125718215402648069079778926865351988295932915249522574405019063665050752525089356604688590372045222502846969690985112578863252865210343931889853663290082407000431902343595007671838397693537318237499872476754922587891700338658588950941398030471891947445138899785485504740483075793081705800706014654489233785869280090743190463045097090770566030744498972045174366661238385538396070623089437533259945000818445463597202147222529181236623 :=
  ThreeCheck.repeatCoordinate c9_73
    61770005271758828852796377550274600384495698652957506418539860054590302868187618570007945996178458918133826267404197955077931444343117985394756265696154821296847425058183103130771143735307233068269339324239031331479740740510674004565392107196048312084795910553626252648254974846502645162690275313287687834410505567494183824565320587941007819497398874225672319646467087920504995334591385710610738997552471580513724590486864321842653850545792417942648813917023915732802069734057084051531390001441230395199371828783913132261309
    16610109932345723334158629063432665882367841097191404744653706843310932254287251731689341335085957308010167005291678435964509031860013842208108383127871884789610152207535596694383587568197057822685993298279491782621249497252782430790633941768076279180536408205764869672436515358439954254957815622407805946676793088310264464412440120318913452312711263187818394686204889064017556860146973221295583221627846035964970990823402183176322152466211320952556585481115656610880601318356915827640975386405215264105626994625377358476065
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_75 : Nat.Prime 18221111838863816837501569689263169369054882481323483857137649413673874296442448394315412409245616760810803092037469815427142616405715563195994459756365294375166886801621178945572023971166191494637428010823323335203231375383897709196816343665046751770997667525060137299062436229456839945769730744101806195402931377289969366209355285268144725025597949414123315342500844362652321820838901060717724102491976236636958685579348820509640478249956914523736736329659152952008614683131141740798397972065098309673377156982106000612256209889 :=
  ThreeCheck.repeatCoordinate c9_74
    3999681562498126675875829157418482033591821667682349111298543898739428522768518566004508887974076465209642588568084718644221843631572867385395668791959129180194893159522519127737599069774552594051938415271479903198178962379346195154272663613844179602636417809862434212999871071975266148000736885819606933193082103776615493627844178615894837386210433401087735617730963756442663856686648381289290036154301187471946375430160549522271824369942643434398181071425087722395603031178987681975917365854004572864175861813745650019141673179
    11207936168282805687708176504860275273454661147694750727652278595718001923070802293491103456857955460570302556366028168352623377845484579851347557711542737772928112932932086262868516737830912233154629011491619382283184084519965275754218631846190863139940079504861407233553404014808273589780905822008867865425564939643806256296479857246948084381785261173395272540433750550825411436217646583823477690895386612148291245392173724692073955095312032976463744053686340628964810065912293856725986701676671379074320601510364714908472541956
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_76 : Nat.Prime 270097327010869459220505417152412203212512682612919240374591114462285047316992493627079663367350807646574630268658110124841242784682617126665612144185265150860519363556335911125315351394240644176116866487523526808982532474658157152445350366357816899087803816659275003181670986380051201447899655693920774590389187393955077800912102733207759997273803056359270786117802478157875542210237125349237270008025261365615205680999159118586519421558112070810378510678785456402242125407884108446978535686025446524065133213022550130573254298228296036239 :=
  ThreeCheck.repeatCoordinate c9_75
    153650619692674905699271152390947510841453795473913211678256643461680455652224808690471456814068356181267099766628864576395776145086006981744182783996971567597308147068383158261442363723931662498884766123428064326559568837948185466160821961942291503518819899721849587068181502823717511752453051879634820808383746866816352902867566105424097354268912036646806673858388995569766379233449200169388833077654050188270802453018829852626759057481536038506066160872944474789936634465544838061825596155794239798957126025960301784860458597549532987525
    132791740838456921715694484180292437854816001961896907523742575060762681578873220008475761810641213168181594935650334435073969343394233502378800951118330485176927274294239896607577561146468929779526499765185083918842274010482201191120919301210907026893240917728774837901991138273526757868062429686192896889953913810127891110526618507849849026776996663217759576756127298567371089841847209566208781404534678267574560639484951117195384031013656718075062304104591546450837338322200788075643229195206805773556226084094952120069671734980155146234
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_77 : Nat.Prime 636283621409734656215287016299020998715204416915173120824610742000817192772380689120213901530248042077353821973099613901510178298895712572975864430229258831194716484948008867595360002256615138895376247665029732960094939809241965666330664672169691093363265368433575404527275433508436844118660050151893782620990826179722199121593525590300186361602302236598461572301882927646745290703526790187885624507653349175070726318497492277193078256236625124155774519095938189589859422325977739339653102032409560538552401678567906516785988468078901547324074134711441154133 :=
  ThreeCheck.repeatCoordinate c9_76
    151713769194358786393164753775419517995287691779139258078088589145292869190643709113600601074712702302259334210084791306685149590526301942650514215022755044830631626425387493429064142383542053600292562561838543008742381621597483374943183795229130812326567674977190752244150939876045923832348392224552405474112781056936957784810495501867577316590832647821971124027358141938722455213901001375040923447492148936669422074805500460851771779242608132064379576812107480665229072356693450425781278454339062003280109315862294630755736343777766703006816081739279153842
    112790685793866893154733453453893556347347549743833255082745066408444587315193230151227349275695202338335441025174980343184277619897662909292066698608907840638553616598730248482075488065718802033605835220668771003300084798540529292889864760612286399897939383585978886458092278605381990960297209620626140853337079357550973028446510359013696737269723677747356858027246357396602995807141004844221253244028783340578478063933943091944563060248557246328889221194765290424517384509425742252921029505461715228400342236255807069122242840020961648652264557366527279023
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_78 : Nat.Prime 17263493235452539536646363226767093374059237160273583642318099096166607876539581941082876484554519557616581178149221234269209992142490140767538493561788135127337898548220019177451349504105935847645735670595651777477919563928919175903192341864457393679887522066120606950386141461296005264985815470420175041695621364675691429432151945579962353677548288039412540416940990371389998940823208442121237490082669336965488983597784238731690454304771087686175132260235027787881065236711488112810538316568112807711863385129324958639940869195592816997444051423808225067372807659 :=
  ThreeCheck.repeatCoordinate c9_77
    8168545684638010114486985199030272527373453475262527928236600490179893499971265021673190529931598844213595223207414476451720252954094306839790530001358851563337135994022946424976090056213186699004594667373351069238734527329701050194448210973423354452394971627874212536522496681018963121175352118125943050673856555460403958729896975237469048366143597726698010142747038055308605215641098107657859324158163298087143964262020301450334150599843595905430635590542340953407300239245210714878168661565191841242038940466384962320306439754223685404760987285511521134468977305
    15994171859098220490150862460036885094057708444575161213100340374342525991931545654261623546398993817569393747819551577653650686090753133737677682418341127834968684903336314907106187170551901367028815609388173350221343837123974816329809114637179297086276570277878186747426098491529691856112258990113373090634201933884715989596360918840387406407927576166765381166992528308972219887978730488326513979413228699849792345033569862478366882234865660808622049262476115613089070915328003228247627549725090024332433766956627140240473308001245734832741689119748435772343884822
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_79 : Nat.Prime 1357172366212164408844640591419052987168133588790850431615081956452775701163802308564442519641618751174377172146043459311911545657626447278804961103194791045450405663219458713644658822216324209435863405495196277426517824648797864289519391727061642838927643015728558629932008929226710236406637939143536288054332583921185413556247375540518714025093181063518933945478743509414300030758582512078694734277573226255981753543911107085570485203678295128533264147672217128315227724330753228435509670091846431774595926841802614424448137650836523397250680071388023425160014612333187770397 :=
  ThreeCheck.repeatCoordinate c9_78
    553070838173433734762636404513064544887970754065803374803901626668286677652380607129442461230205612763591023815330188311276584433261576172793545869169005482269107956476601350403229137813017666775101046808274640630446731185761977653253138400113045556604047601644867191411325858052299348451047201009249335667310399569873816391602245676415963554948046983030122892796414620154224906686012451552087543685688396143818466336000238860068822383911580547266473885354829979878095721171442189497631713047775097838326634677969730993182981585063084454146057947611935188356134066920931266146
    361369737896625861555176443087957620471228421840918172091697070404564541479522801599913768688674508563181293369150578867988965633940637534471033247069410778668364607717171549844654999255642349046948202443348932583920027466422158667317441368566861906492801529599822732652973960424129617846226101824088707413179912628596500769155813740542681298044243521438052028120889870065592620006062681792581023921476519364082703163505155271814539657117251334544494229047119358759332165809876735907517829873394117597756385020292437951774581490059354829542953459133647408988014972518735217696
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_80 : Nat.Prime 3175850662186035403536288540006402514934967047373529157696652907470108893567505034781916452261459739529432090150120343567759102834891324507573768659181257230353340910207268717616909414576392335274977853734715689379786006947914355353129186829789648590006995340391908440648855931557454102606230133383470463289371060366629238704264846423515784219692516343992191022290582927235587542081830805634586846318045184138650132736602335207725714944454320690816635944452922801809002301182856218450915882266618850257258313440410136374642455866072835676497799163274968820823989014002709125585756895109 :=
  ThreeCheck.repeatCoordinate c9_79
    1202623975631690615221169923428335167933818593544189967998252057384579505394843833989172850001782252329049457640783042809893268637019685124190475510794132126234407304280046548774310453851602201662738041289239344587235650086404681835721790976910604221670347573794783244329341394505838070143725587384193326865992164210608571835021253495813487347679446787993963046264598305868837592580623597487299160791414122229244682656070946694319617890451182718616174212588601706367242498758335226388840838119874471545979935849841611443748385113899681125349295576752240302036683721106531700859355514425
    634886248524756246337173127279276154201280837070099934695746789008070450683171399714080891034710144534333639474358202713959529244383465056633885057413139199927516306850426653014889453170568316086707073382405014519864536029986655379857827619398408062658742747316083207414247717659184753295549358830131195190696958553352180668527337112064786910782792705120216198155805267099702039596685996937094259369148455519492329618452171527934276841072628252497812078621400788482533923876265968963129453442568727607530002265635134184397572315601694617314819012619037079734775140606248857176320345948
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_81 : Nat.Prime 12703402648744141614145154160025610059739868189494116630786611629880435574270020139127665809045838958117728360600481374271036411339565298030295074636725028921413363640829074870467637658305569341099911414938862757519144027791657421412516747319158594360027981361567633762595423726229816410424920350049847202125139254857520110418509330529492191971008845647846880652575684631460188291499857910621735945854079396272634262739508356132524662197379724319200791794521285966050612368542607920783941797150788433620637626588584510760253702968862089543389455101353606417498013099911468019117252719667 :=
  ThreeCheck.repeatCoordinate c9_80
    4308279357727387567492977042347302404597935579417291425655485769772219494994430340427771565912646034101268392415888517305383578647651837506809019732160440827468630698537479066559115905679239269366846833175044789086096071012293954044298318025848804356041692203319223324140152992500154154450215704265936531024263298473275467138315402202539346671331204460880401913610915303403749253950945006208464793053447326505512369336742643312873636191353312280397582396516517063901071117377729498677103140624237957469887984844874882555219458922655155563542597474075868750715788068525187046567661423843
    9804880831972920063836698340640303867637821256864555286261824183521263415817053551864598329420076359617258719844944053459841536108141956679428745981981720015481688838043486234154683252641045631434196097091967579171818409470286637528999155885849511122364617602856461080406296319769288539953081884147665382012708476096719179273002357108088381283084733559922723235002902359022561822885099267829268730409579542518003706983866638023596451599305921036587268989094635311401388242415806166137743420985660429395860832801936096650530035305218888573182626025438792167096770998678855915803071736074
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_82 : Nat.Prime 1764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647052941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647 :=
  ThreeCheck.repeatCoordinate c9_81
    1193683411100758602817514675283800234074397040589649179931413541502449326839777434140167812313079795378762274639566085936540468696511945396743981818076172000043318871226141743238157341508621333388573976949237720682175553460723719326613038656911973809943421902800065668234338326040893374005895570118701818992555284125581675202844578244512090319911202886034577487682951758932680887962340563276078123875241566104507782229091629519587401094451116628769266767119831102497155741350287577415647058813231128138904095103147248650857730394578559749690302484774202042286108794257495222032896672233105549
    296248038445716823237810221050968372601939103312056846599206701079795652900683867541138862233911206467322515543132255934778148485491476575340306933296281810581854850388331558179872696533112685897616376808053264874613495724086696502398759499874640893286229466596776074702856717358236369264920335765746869242413755891947870952862144998890162522316405327568447027912211459897731776585120541997297921759922056758828684855578394027569680395536933686872265860008751588457251360855583767870433104204805105408019200299459441208941113668143122464518774296639496528055602340176727057788182513692324828
    (by decide +kernel)

-- Case 10, k = 594, c = 10, j = 364, smaller prime 17.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_0 : Nat.Prime 4454775088339 :=
  terminalPrime _ [(4454775088339, 2, [(2, 1), (3, 1), (23, 1), (42209, 1), (764789, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_1 : Nat.Prime 4857600525409583436837013 :=
  ThreeCheck.repeatCoordinate c10_0
    0
    2774014525864267658078986
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_2 : Nat.Prime 21695244415012245305300153954756083 :=
  ThreeCheck.repeatCoordinate c10_1
    0
    9430999388355263694269074562863115
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_3 : Nat.Prime 93340911530821465608638675340664556289073929884491 :=
  ThreeCheck.repeatCoordinate c10_2
    0
    7818815749364525205251613637974302697393928285008
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_4 : Nat.Prime 458443233597248912586569593440469953318431582645479151569 :=
  ThreeCheck.repeatCoordinate c10_3
    0
    436652134707951691385192722040452029317451626281766883401
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_5 : Nat.Prime 536188787810071966676475584513655631636606123051980217184649187 :=
  ThreeCheck.repeatCoordinate c10_4
    340943536122886072333637258935393597088464209271925725986563668
    85359273777869613693218868776819424931374946737694105705851492
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_6 : Nat.Prime 1608566363430215900029426753541010207214109624800837060985829841 :=
  ThreeCheck.repeatCoordinate c10_5
    0
    1215744802778784245999933225502564725084069391160752341090868378
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_7 : Nat.Prime 876623628211291619470836756730751449592856919935160339621775834387953 :=
  ThreeCheck.repeatCoordinate c10_6
    432177686328846287595369565211244180135276268835098035804519811886910
    357745549863603425620068421180590211384873419564858350700352495506524
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_8 : Nat.Prime 22517974549734444197027367192842619807551330007710175516288797757971058953898330229 :=
  ThreeCheck.repeatCoordinate c10_7
    0
    4473592084303828098386781834001132162846390248836387325464449013655284879546588956
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_9 : Nat.Prime 82875233876975841875236417210184122002179388285451546269408474229569749955613743832958655217 :=
  ThreeCheck.repeatCoordinate c10_8
    0
    77069371011485013402551268701150180193718876575723024869440002186190855063084931298877004551
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_10 : Nat.Prime 8924163067160311131246490345584433697080347466469021729117148276762549559712734113172779998527986260593 :=
  ThreeCheck.repeatCoordinate c10_9
    0
    7748253872874222809165469279646667299024179044679250295166257261996900793461667757286390415701013756623
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_11 : Nat.Prime 711291438096404292428712453501095213209642705664185124580954094365007489727360787725227608188628235813970105131339 :=
  ThreeCheck.repeatCoordinate c10_10
    0
    317158506739329247811769335422487810947029564154472035812288386813720804345549975831088109705693912151234092358650
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_12 : Nat.Prime 47580418168582772333433862152048762097232629509994335538593394574447554397150216462871285036908970419857236435690166357 :=
  ThreeCheck.repeatCoordinate c10_11
    34104337077606069904806063597442348313285957477516703116096345691996581189959505237105645053803511469370943165487073382
    11487891084081828793848475908763383871252325795113964516249610651539050495838841377816579449227340969261716264831864176
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_13 : Nat.Prime 11417260648177067421979775545115529438307718995268932624065733124232907853161044631032183450846283280605070182913214589006564159068559 :=
  ThreeCheck.repeatCoordinate c10_12
    3473830693427099553427117123714980063236766897714175251627092495241625651162118128980570701945436543458674174870054415973527210938236
    5584032972191647476583565633424009273881619519106059305938490937147404691655444495747742510564384951771488036709165104967742920379437
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_14 : Nat.Prime 159351466251447561561680098002008501094554834739974305961332129074960253513684873072700051099867513155655651195765797279553930647028726566575517 :=
  ThreeCheck.repeatCoordinate c10_13
    0
    115388148623580198133642064966316936940089091265513758000958573867755589557217216465304329379633498562615348492359418360396161972028699187506651
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_15 : Nat.Prime 236219227671190954501246514699455055345936829917409356183025681755642495053247724266101127728617997300107647409462054833189838183412747858345733207842691 :=
  ThreeCheck.repeatCoordinate c10_14
    182786234264874324234204019879995345954914675231246969072818413659531121789404992796599507316314896745279721136334380064774879756532768766129127854120940
    148415979402815081366964085691366013199388820379370884218455641152661899177959481591878888603798929484715939721532843063020158308224641881575637626002193
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_16 : Nat.Prime 228838541579724599016022146441986180234716175097688358482453215907200445223830364484532115862126480866702944110403238716364982910937577191311137242708571443161498194978739841141 :=
  ThreeCheck.repeatCoordinate c10_15
    179794285174608754798282207699172933435437569431875034124714577410534946947637465644446137609333494313238771787873472251042258740998030265692910689773121788548808896150662611892
    199944854470023584067686783187743140744281763096142970692556523445776586141073790681270099968743231665432220961666618614453489120162348753338769749510048871510815368825847109325
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_17 : Nat.Prime 37859048318949637661210703907362193658031444008161562027337060039687241657830495500320993245230140129273890748955446324785945651707851660707036361877059279837315608510885204115647097 :=
  ThreeCheck.repeatCoordinate c10_16
    19592920383268206247430438889802919882809113984724188845483385713093423211204818740864901763326181836843211944342741801531875125167794922570030990171170790221544822965265527772308244
    4387124681107212755596222277617338552071596812571220300242436319909686953478801248802026236554501054504219128149121173909403124433356407455201295054014774060814254104426688095126902
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_18 : Nat.Prime 213949924618159528192700137767475098130721431102134807044813822448661452863289826272810504410313970831339362065161706890543297266953102217927861444257624484053937309085396680691617554790227 :=
  ThreeCheck.repeatCoordinate c10_17
    121645836275158689345537187237811480973447298120852580832510724277255744462153892689394896558783459726505939855596534326732868774687691328609994529704737224980121799768786223717138294609669
    94800955048670870799271047028689420309475099288107339845211597127895943472867322469851350812097254676396371971526582044649644101221376912418365905992943110561547691251960011247914899075756
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_19 : Nat.Prime 459022820807546866134434775189436191275725319248306189617911884391839735511430497980071810607530536882872500106702478803559314556964929500424482995832557868711932309724875593255272924420686096637517741 :=
  ThreeCheck.repeatCoordinate c10_18
    238390785938997357653720576114688681277972071515415025775746656152436652745842517209361840884471617023172425575646790488428404983288194330864081752193580310999571195208995154296761454872592585977919325
    265088623601310416377664638661259275094427323456132484146634372495568377533583188502799554868050026325796861354619916572839966384101255478788636353824133308175038034581846953516739660886706555892677512
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_20 : Nat.Prime 261183985039494166830493387082789192835887706652286221892591862218956809506003953350660860235684875485964071365164624814906077471586388746330993069175734394159330904329526711884907805592030457558460180913 :=
  ThreeCheck.repeatCoordinate c10_19
    114610391885273256186930690570893432859417462804906320974412171591778760449528808761596237891905007680574378602124645759834582492040254493137643583967830513517501192684927963261981355879937858318305852605
    125500359839461193995096750363959136916384423279498841346366740359696291059539970065495191604180519433154549176012646449921990850027887414662989509548462383684561285126045986751744330583223419715282535169
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_21 : Nat.Prime 14757918473584805164068518243268179763285186433888835194348815390287233609868867887801566492566598878299116479951379477506455747178752543612325308583366438533769007502099637563816384979861056118697521946383417083 :=
  ThreeCheck.repeatCoordinate c10_20
    9118302152026442721250163760008009068229947925345600063146166740943339154739557780401350117693875722725810199532214531453424993592829057422107197645183907025001819831298637026323752221717484219238235474582594540
    4765968427967543233979811926958742520186778363960230387680693360341807945688605065972162312225992414456517050146317274154222266293192602612902642634590879246308280807271992329422334863977599626230354840904867803
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_22 : Nat.Prime 267318431135192516306139094657478988513095212723406555487500313565789027748220482150683160673675707992245518628614106373249822840676680102162923244060813863389658841178412697853266837039837284568258537728634734270353522232757 :=
  ThreeCheck.repeatCoordinate c10_21
    238306703958997410435123392938194492217414416384234698286319295295434550736867798699026829060370844981503951228052602640075937170764099221599173247389946269947741884381240774834026762596645232601733048632371204024575115053247
    200225089084947846223006850009118258979829309279442947333593835002314227048851427109437543023994871756407387372252790760368354016561218948163868372022121572588774153543257145945981468792397248543559227696269074159182914261892
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_23 : Nat.Prime 19005964532919100372783461880719403627631684756364577318718476625139789960124821026580808857278546384438598298987960997347344284797280991116591437123130140723238768073059454560522063965494581293685581949478572313992997896794170719471878469791 :=
  ThreeCheck.repeatCoordinate c10_22
    10245606956659951623266697321271564049238044084777877892719521283118290535258241459505187414619695128269000542747823408550736728078826700971923910915904440382155749884896173721104549429770499690633835595194983416729342850077407789454208994163
    7083439435120600483661057119049492960800587932181539747930137870128351698103483389238641608306502368951874716100581192609044525584231967642523589191188324322466919416612795031796265260446671987448754882981626351070645893429418382041943725563
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_24 : Nat.Prime 38648096710684068873244731797510247133487457264894189769449098099876258969794940062563330548627920273457125360239647025197911077352931010851012398140422981297570395026097543084308492616428941333474174438080021136908342947888635126821542019476264167 :=
  ThreeCheck.repeatCoordinate c10_23
    19342348159140257822480014842217454635225665180599905656153152589396540509990578200492669661043390375714178619553315134599135998780842225885593562452133647817625377673374372620517730808361497168985731619140633956483520198765262998092144808019096323
    3247042790526578938824592487013090370298474571398885727948953939345401525782121049237620842867009138297279432542069519334929330436990532366446569667242160890211113686291505490131427535864061509736880949411768217301232388446062124884151100226975682
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_25 : Nat.Prime 38259174984180528017725831690615208577980628369885087916547283414407526971640389165453134038554135965369242831441867905214731159091930341639875487292342817331130866790863478424953460402817495132624298849322716282549453216232632522320008151432859322819414916900455502279 :=
  ThreeCheck.repeatCoordinate c10_24
    36835689951103273647268297497733242846752558018906373163843734011911431593467266811218339916688187107423722415821541389722551429018661874924947796887337614018284246210398892112126483444423656470156456551840254901789027277161378352684791051687591729950558450626236128068
    21833828416208030664337466757345272089401602594799439421987511835563271309708967377050020355344936056863504719558721606533110315775270903619377443157058360894025695659025107711268127466869062033373020968920395533622431818446815294724559612164706642750911681748703373543
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_26 : Nat.Prime 13620266294368267974310396081859014253761103699679091298290832895529079601903978542901315717725272403671450447993304974256444292636727194677022118484313790076918102602376702703939814608672551969817693455841285673846351514462154007228226010582151487824924033584228833360387 :=
  ThreeCheck.repeatCoordinate c10_25
    892735625923111125061142765029065565927577305265100163549033384279800358193420584096032221507273264714725891568639284664320561074592669068043748439101724559699823304145684198978768856921031282648491630968477144427158744460280506109489623784160412234135253612848260688383
    7362389749485035004110663354456891860310199971502146769544517227847237278667974397832587737020013068974314460970040071800395157366294951991832651346124211058094214320869764043515309792777137637232738544671113417121970542315310314993486217442736994946617725677212311718034
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_27 : Nat.Prime 40860798883104803922931188245577042761283311099037273894872498686587238805711935628703947153175817211014351343979914922769332877910181571251780765563297856612787131460440036138872493504150601024383217786072930008675155965882460617513130591049465233659266870137172195752699 :=
  ThreeCheck.repeatCoordinate c10_26
    22884457511306416345703219315040513032272833801203600644667339363438123584468504953713617549094859170495693503617862359160954096893872844052153466679981629471310073604396820192115608204394414598464318785284991213231665220489820048015122549084744744294741860220310175322739
    25920161976641127294855508534658400584172849055475671184420610995222007290600330929538793162929908603664266984447862943731199017635725005539364610475483878419015722559671060829297516950706345811082513128218366853928009115609260878075257816482004150123611999158126577338603
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_28 : Nat.Prime 490329586597257647075174258946924513135399733188447286738469984239046865668543227544447365838109806532172216127758979073231994534922178863726445902075852864293444457203905438518113066401487806376309528533530873793537885833736374783254770190477683986988406011838196376355639 :=
  ThreeCheck.repeatCoordinate c10_27
    18397910547107569998025244229953429111943162797911360422886137868438212620683978127123369260428530770515755887289274460445017775001227333478234385298319051398317100496899762651080588406936219133596442869856145159475004422497229715527079591998705982217978176973890518524087
    43540638587924513695785921032038533326078443451205839606634601939014613266051842541006597862287950821175105076835464079549215393065848433498911679681270436866908403624302835106654655063424641778916786558494704775967969602522607286659615143352670577327382171826999121813257
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_29 : Nat.Prime 391833159900773725446007404158184210785786905585018372673019610745075609386777601081773867883281984815602525696447010874959297936736081417906927335475580069916325660840349775781121852394518464141853209153105649104262898666605548680586397183592278047153708900894382191689457827461 :=
  ThreeCheck.repeatCoordinate c10_28
    255456830417963808541153127393730009557971413435979866175573187652445524116025324332482464910622072943185600946629846395875742016260006046642460515348563876705240350261918033432818405224138607010283830273131261380338691238331111831041694190404077120923788888569223270070154533222
    150795662892392283852111038275325917655819424487786100019102708884942072273007466097964027988787877757379397337893846668493032314370717030720993861615711882751180902084730472966707289406450035393583355125511849678571180537691375611496015131444666376761474164549274563901097471285
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_30 : Nat.Prime 49005320768802481988908959402569537298738379780050918574988542296896313708307827397341080523691258394991137913976957749335224006898338393274906143039532244051400569273401689914334331442645369743048344876065540590083991665560281122826726573209200163500192647496403774219604709848504497862054448281 :=
  ThreeCheck.repeatCoordinate c10_29
    44044325935280635433285600859903160600646457156976200852470066440838817371430177450726627153959828873149294022220174476995366388039761425910052378266799292611375839578900406361402444188799483030921238243877110668245826067846627053376112327538294171312816700190942778789060449866742340116217627905
    45299636914530568032277582478017734107087129872089683531122687487539926943474826890098445385281923898177027932836936281601388313753095933219179710683670148063196508926955922309850609546631224827120434337543431162690452277435356753878129031297813046106528928061698611185194703651822627843771369824
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_31 : Nat.Prime 5281511928968588444640536126640243112023913907907367118575127700091353680639530177583365115507080959419150775277360677318269624547262610808612507000365417231499449018648283674687547687001569379112152791615255137362714639205800321833421737017904839881539440313872198985952954994887402433791071127298567334645639083621 :=
  ThreeCheck.repeatCoordinate c10_30
    4501806110617802198181226652246052662744068364183330168826927649664556526717042618819609105427975047457396887558613295241934510970582570473411115947314224572387759806821298787570426015982182570943723143898886284891480268035903491484882570166048506931287537740690386548590388669371724536247214699033028490885986558300
    2085661764480662038439839675257808958338697193669447768892462211641980962825803883490718370262019131518506202050774500831219365632911787151975893659926098323559360307371278180228481872065625565989582543764849420856264992573005715818815188116763258081511751994898694026098669299259358598196730604371543072759621337473
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_32 : Nat.Prime 79834341394046536834558751669502106515648422136113074779363338190573285062055177932676761413363320451359512318746831854535627809967006739612154636666207578172906295858754652670173052112657039190953114821969409275718160377711025957912029041716175039108721430849338409355093023698726407106955007232710005019823171349167358961 :=
  ThreeCheck.repeatCoordinate c10_31
    35250223699108667862624313139584097468553338621880599195388098523995971403444348173927669919419953005520472666666638337627345800639075465294205800935297421185567864466521939930924343849575799327959522776753912814444922806184097098172981386868938507008206639262300786852847361333923788894061221984695435803849441685103466
    24973862210117027358555770139489381914079454109885394083741355433311027835243511838276429170144413979630146251798352206101503444835820547913229149996143950599163768790099076611778536283046246023017431599454015431753679841849946578016234684080372274012487445125257742006097556592547400037737076712288929540657386501165555820
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_33 : Nat.Prime 21613877303909659702569179028654051354111899044976503138131467377168656669593022776602519764811341544482861726255508841326635165439970412524586454392039284850414789167072939687088722794321503997236661263479183498451505902832331813194267968097758842878286038376345312909252820282235224338350684230030415471023138796841092732070425729757 :=
  ThreeCheck.repeatCoordinate c10_32
    19274349535292936173774869769296379848511253887260052161841690249202695226323245195400767229700049252742743637805803025076243249898370366769155785100652793420977282438364420452402983510175096589527379538811887326162615934389905214706864731128266001001153135475181289406401141142608756491719616598676439659439065286694954703659399816156
    7233187056191648920541677244633423728338950154492526386548737585468439020865684157542663158501251718052047675358636176548793146680730473685022066979945784627951975374758022260182010854470305771613042598982183295525610538129018340935860119798912869877629905986355635403104289170316448885777909406077166719244230029963000731065108927798
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_34 : Nat.Prime 12337720892365283569903695368034655528245932949597023496239901088152420624521974434710404465944578407109596108239713986594841892702323280997573514372858334769260274730585548335227670314279219504304094728576778247505123589184702414327319091140327306548557405858652208425855411725299410716361371023305630346095048202067026037302641437704090305587 :=
  ThreeCheck.repeatCoordinate c10_33
    11489264648419649236498500233272049722172200681376941196843444086928008532861646899178490420072728100491158293234848407265260176124089515846868856095078453976158284047345183543892358558134612532456629864329960593034845603800742008143943793363777237282745684481327174062012852977472417327865881642391996112243343065865635322072903320187273774058
    11154134832803968714081451973032462775552522523967803476130144726053819536251548772870750561483559532660842614558955493995849931064446461517162591079438863228067405095964158541437199865137762025623163334212677735890860158807144144806907439171387229971728875336861675026784865797866986805388732582087760738222498574433504228229116512790171388060
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_35 : Nat.Prime 4145474219834735279487641643659644257490633471064599894736606765619213329839383410062695900557378344788824292368543899495866875947980622415184700829280400482471452309476744307056527321370581685524947764659614766891970271413932414372875804930083740219637173104340123049960075363261707989879585625441807940901235231214300285258466964973566824384029 :=
  ThreeCheck.repeatCoordinate c10_34
    0
    2284408268983029937780615639072716539045185623738031551341050445503625019642011539789655924755238448875322851381129269926606033942921104130219782783596405282931198231608301561046322773448420902294427024397718579223805276377537113751065645712933879561343226736298080304856119220283664891967886801974974337318139508014400942912540697717504862208921
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_36 : Nat.Prime 255166374653487460658302806092182082981320962044439317320722356244159438091603567039589120767008309256786501668160982645669093815226051251521863890144696490897565304005222042337092621791065168163141592817040433405617457997158241440933294616362613571636691879735357669853044851301894366635488768806727986135265235872307321696257255257532652781140106133 :=
  ThreeCheck.repeatCoordinate c10_35
    250036839068852860565052560821776590324309655847861167736917743241638742343552297114692836780997710570738171279852574996204918030756363846538729747077423141571772759756265942413123499018238853855602770575991742612791607783452301904438602637899031885296877524138149426365667046468477888350137787403724251082693987943794416176117254679368200725724010959
    156119690970095346545196688677158110775626547047556765484731692502681905980193596262101006231829480922875727591713438094593796251633517113221367376578009533570954993456482117569205406236706759393889490115132842825719902829180033452250143781900394684685648138601082037428621262077011235560403796170340715084240968285780029049272743898028833560197784975
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_37 : Nat.Prime 38701843929158161243702627025757799044020068687105079598320940882728557082160149808317125843133794415721775418211944021274950261516716936498948128328910967680583622607947354712508900688421439563355761959799980519089151455583698063269818761701014756584852332632285089451959663276536672569362826918541038479639564863072888335387173683654056402572123088992419059 :=
  ThreeCheck.repeatCoordinate c10_36
    18003350169824892998221473152979562776185660177458381772648583509946626343641018077769887489975307852061162189945950695586106718205531766341724350787277160338641173415010199011132167613568679059322665142764494225155369868152119261722519012171070085884690627959607950699087487636109908711171852379176225928907955038099084339611813518764049463246493995664400839
    33853818380166882027252066266207992066386192030890365487004164446521133322526337163601389171886461834766613634603753919753396945768245403284619958740274949548735962870654707225107794858794627380577472421931881816230637459988337814188677411663344323235872589698919745597744610428126052373254426974149778300068829071510660877952000493899254107885156353686596332
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_38 : Nat.Prime 16931901911630978911474924513260934050562603970333723903947018352430212809216736900539509287867662521700613858366052661531705639612517592850543810351385232716384612556486535897303794227409329352133199377604439272726776058775831083818343912558474339102881488862869412354231716090363995352602665008164649302416708341719915128898785312794743060857348995085742598590479 :=
  ThreeCheck.repeatCoordinate c10_37
    10022658564295762462994656145048168582130103104881199174088105561170588915933448291597556268478473469454593802208056693352259176578738653518301368160849003090717102505361041001471864985812459704853811015565087911402730535736460465593437973860114302785537584346547598219705965841930120542553319740631676485971000852161486190390861146897552682052036595425391311786434
    14636696523591867985111242010722021014645785136224663095639757215734831173521999021187123175990512030211165335726381066123333322404319912051303724762040640651852171971928516747849128624939580111542810582413223659399796281092762587653615249390917971190053531726677104103318824586735516491015403193775337574793945710970334113009040039046816573459321148063498695370957
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_39 : Nat.Prime 2826137611874149952072102600357409024247505353896342524255604727240831680411983989542850574256567286822092860327594581841580051719004536457869968473370411963157188451028280679690770902069570495463322620147471867941741263260995192407365445987435806515419053229028191149180028771346558989523803516463909527648049886003242539841801924412974622233784817237622658206701783729 :=
  ThreeCheck.repeatCoordinate c10_38
    438441286526192037627895860078951334558654166601496836349634408682813005053497916363021537602594921558551088069729310286296252285146712410214018508378991213622926349490486207844995335101664639771915329581897773612994585523422549124007505069768246053598176543009397430236300588486976466766384431780839261681846878650006152036828536495758064134354207331714545354894756729
    569553876153173392071259480879039256257731981411937744518077741180601307009992880882783047598197255346915974583595771718760885442628914643396353321734210671969123397124188089259088175338677246146836890201540726022971308057498519399076643627344949809120645209733958804382322946989822530221527352439308960917764043516038254670958777952112975196733714240357220499446642844
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_40 : Nat.Prime 305222862082408194823787080838600174618730578220804992619605310542009821484494270870627862019709266976786028915380214838890645585652489937449956595124004492020976352711054313406603257423503793244437512640427806210648212812432340307177189515875646242491744569989249485747533551770113702415620867384096860387453599041046798389560817194206659128384190929687211428866357613089 :=
  ThreeCheck.repeatCoordinate c10_39
    303371447649231781213110865875514549395861590721072927688920090408031027517685930720395410506007241889937547867654938729404647538328554982843953083607567764218776398971287432381690143404799736553421390821085622879367378447636187502261633901842074135543037547312787173829481497887727077192658107331584292731983095850456096715243010309203745578347050520686076231901747596356
    44803461565227486969261491558897241102850872540729045147762097729066464768183705210970981814509166803833393664257605976137214944762655907974641339181242484724468762419292895509313289907729335663613162431474895813304368874754942562369603666747477359411213011482690249947965496081711452956331694781584922852257301878322915403135201063578187745986012074038762230840634485010
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_41 : Nat.Prime 7797470981987519997662012626547263984024055787189226422579372209231500220521364323174433013911750426707901317955713741639196246088144688739426375794660098046641605123196614149432016393354988847388176765066104170976453918620357758762070421441483601725357643297815281376327634898175449693988286283647896439005597342152403413510070790763666443675280176509715943204907221553422648043565637687 :=
  ThreeCheck.repeatCoordinate c10_40
    2114869416724016585000577303250777717937352240858576270022173108381410137204020427643480927538767136072070958744008853705007676810119738873497179925165803612857304454513427808887679877365505458679647534026872741860515834192363340315351919954214300126487739082938981916050008803597398526740813243861666497431986081575107781637124739344750741572005927679853136880572670449901007010516521381
    3294255279346432315502202006119344716332504108875288493801971117530523938212199442863561165501256207347529780739517782580086066011640794928229100596074398813908548026461453461979413543881558036106537301478321302943108862921456364721139429547772834315664301887125810914061776340458820517529697211532585797471977341021094918266467545301253708539329867089079425607285985781982023254687499688
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_42 : Nat.Prime 2244555044967785146462994436237490459196415821921771712479145830158310112678574265703158129198991960230771008102514299384285785970945848037527310371848312911392503197626983119890222056538708353644846127341345696953587490063467417916644192047542308396451925364392069996513592326605857210686095689607521673430142093516021495163885734629617814459039058196866315884582979407913401507344163791576062221 :=
  ThreeCheck.repeatCoordinate c10_41
    1718583212700910634847078860436001987506743118198279345301020519094307411256155696636620179620366210117347360203975275884892060467506174932165155943567585853522789638959765748250543059843362213866713077497849995081182815847173348227849991397656983279919250603457654836431597981089687039540502319738222302848353496544488724338220236764232895539051138465731413242631712663690108319678626722809545722
    1465776985200799762102092108536581957409010874062812500485184633689652926447729392509813710092500252811370840638559298405352762218247379396026441884972243580966291908078557145470660615224370403344378099503714865794970436249008543972861900622669632510183745829632983844053538883012649542662679001355749049419816231339014172172569973273951298739043367112128814280260932625308406842897805750923344518
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_43 : Nat.Prime 478682787110009731475284045449752165290064423846324722490152556322881847870283462200918315265493821406655148271974609543890323859307795335875224319141858604735210801938720928080268316665671098331714463311534762226075847433839789503624872596893078152850062072567393494980648057884840884877746499772860308235299688672396223405612075929436139737620818894064107433459755662954557843250001496342736399975619 :=
  ThreeCheck.repeatCoordinate c10_42
    191915586510998578227354412666896316168038447932982987132388002530921328326408099047647973673316469965071073794267449637885845002842930827598566868939326766060260687625094397933583984319263188541424154924284634245403845690356080728063539443711750158929932171087359415783056624965897778557613265849348264535226205994150123346532266248687734021223222009241169513893371096951510853068536578934000038576324
    476344220746907985501783356919558264990028093091436135838223121554834959594097049090174319834680654280249426744359415929193422576893425872124193168181235899501946700444940772948286658304331731937485319741743018072819884645161490622036831972121782160616590640236355016253411385270119636597269748381792229744982805083265449932657023538327292399073262426676745536741836301629556976107868765735952347934627
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_44 : Nat.Prime 266820657631842084382712178637964555445673650238484478264345975809712279293983223531565074438877849014998019577688279207421729861121320966988865286835586837431034912265454677637510041319345064236687632136575159286345699386734280303687842654579521665897219280981907999688963331802902428442551429035246711402898965019480166123474821575406202164813996792958143884116523821914764327528784287482709829899124810419 :=
  ThreeCheck.repeatCoordinate c10_43
    198454053096117398500857580151019420590137707052300926946656154039375267532117328771832383179867723609255692687484180087550987039578676179593997731278535320395024298570068806037052627604462200604851290578459131772869873408392777439239564324681635123418028883304556136904040957913952090368081945016732995968308066644039368046204935899916652629432222836781299968198093826096540566161926723784135885224510745018
    223697273161570611607182247181187194160588865218021646155373174519027217247338482638414889925349137681419336671667661220973736833786589806787822106457822523685221821050714773226275840510598031439014673904204357375164794443954056671112928755150193071020440898128466063764988420179166704291513459385345520741220125302704451472747664974798842419609717799126983571769455965005718957940450233757565108856725513675
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_45 : Nat.Prime 12328417534682978215221427819354430280478919311125747654004627148154561938154096741222034602899716103907497754816815928938532967312446745206488349869865016895427826121175510587498545507995545649028700587105130340937940871843942632641459485433147514698548704993812183619243059432399570193439823115931075437794943796142276528355292304329816301539235126571434431325305609866558648627765130488792981402032949209507934747 :=
  ThreeCheck.repeatCoordinate c10_44
    7196007396852821151361835396927315961843273675598828795183592663025515528854739207342807142966167716286536245837042905511165092005846802296038676788816322358007731300153001106746188055164016094738085120183939512726155288154729467481613595208202172909209951849230513707812108591349333824115129681119785175606664437953386729467191101052835978215795505225322311000787733139577854929382255784340873545937508853995638865
    7861699073689058033608420347224779897730848845880296937173875846469689757440917290711228619470761767886845327865332414091809240883406808931569257975204612984873122622713098883625260758627957993906997156942021888752737742881158133630090926822432480244590139448841158260867913997502452189373828176340009086985535627791518157994411002334582226610294532445816929031288086475317190164716511809465478580506385410331941570
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_46 : Nat.Prime 9813420357607650659316256544206126503261219771656095132587683209931031302770661006012739543908174018710368212834185479435072241980707609184364726496412553448760549592455706427648842224364454336626845667335683889527139406562470660130353783031845713859326420792771923495825033550869339158404975364020529206330482473139073612955013466155559212613904866075408834985411370429170070339628454694593489134555077348755795489993 :=
  ThreeCheck.repeatCoordinate c10_45
    4859270585514383215259793957236032896535901299929054383276536891056563102673736329460817431182474197789053243142200060196588359878050904746102644652168917077173932381663063107048511377486039783902703877590034292463547141497442196153652374916344811301522454881177843650206444109494954633164560083634255951371484745325313640688887538846804415713334188582125934264906056805921850122921838472346859893178264904659714958890
    4716024947176032184187879175349875336009246419940007768566262077381567251642019263663793664318173472252513503330495079677757412371785962609319952394010737103982796826035452918314783520074797656029084761475388461505649198196764220393296265261906898105277259534256429801487446358228267956323142406647965570963613644981737204769189934221030315507052043181863830686170973659352259731338969809615211404421937951494060038379
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_47 : Nat.Prime 471044177165167231647180314121894072156538549039492566364208794076689502532991728288611498107592352898097674216040903012883467615073965240849506871827802565540506380437873908527144426769493808158088592032112827205035788885375031111565271287302936902915729483626386067244227549279207503109525204098980452422025724954513656077462500444704176206286041082067239239931610618175199843836215385753635002725950375293227328959893 :=
  ThreeCheck.repeatCoordinate c10_46
    18981104568233849385032501955871459144806053268193443417511493827176155437952221114336953801239982909052596967023250754778588847687144086603492433660153420140193826880997860744985642397553974178709922739617576328162864370341792877254912325616761582632211067956150085766806880064321745159789854794778527703577272593814545695080151839698855711454460265821334344904858167259053990077434237445072236559157576065909815568550
    408879250336442981845633248298099765250228956242501538588414697189320263419197110223235988164294931282692886626020803643818032089093057894335807268150008885256524344257599425224649524333783560701866989359503423444386829895516346449474501137631116550777954657452260724688542510250285286746426148366933621674861317469969906610567450570857309516018133134238144667094899086886785861691657919270533327885426344485866537184335
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_48 : Nat.Prime 437128996409275190968583331505117698961267773508649101585985760903167858350616323851831470243845703489434641672485957995955857946788639743508342377056200780821589921046346987113190028042090253970706213405800703628975653215747632922462946724730783539991608110759850254742239874490446974993420616064575446104574282659053989490217259119542991637032806989207576334208578648623369533905752101436562886041635108217539470734165609 :=
  ThreeCheck.repeatCoordinate c10_47
    236722864779334492471212226012424322772495645102158002166935494375488628626349750628562619909436609623141341903761495691238445357888380413858723879765452435734496723097600850658449889216655840000674160905820902093854265234761202119478781450563027081929707563653160674522045291091233182194602523508185226369192335334110100881968720706315602889013858543384689296304745490055049809494348673693080536246469043978214830672133087
    163067658093258347233516186713105385940377878471681546861548563461883422496647121795936471406420369314378847141293343304545446947970685475387051727066687287318745522287364721774098840553726888327588445458168470231876342885242128047370422297082064973403889630307602180519595249072245083812698807530555760692429284928720343022682918060842038537330044779356069718003614742201265153366375294096124650621875828175550157469814800
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_49 : Nat.Prime 69596181776313521704490089375592799087021364755859040761707964964915161063718326153097792040463162143959868169959834344452124055424112910843450206535871838716166974509630996512265210744637273515184077648764341626177879330824227343546383746201090645561446568715283729825081930856906961414616612778158808392398246422379334258873200149820586441558649299618040120888562051543718389410122838733378621375921468992849004683045693504353 :=
  ThreeCheck.repeatCoordinate c10_48
    3943918394033371607188731339684736732401725024379733963532571885274818604099859643823628506428673682262285017099500416283982707752087177339417492307226048885821401014647734143276609855824872798956659108171430374913975902133718084922855518587264912632502303815313352237002276072582117144777406784579116893525208877657259448469264663948653851160985864959410274672180970396575104768759953145292667512243614306196842741772908853455
    30178188192174443906451941783138842557228120385452022974209051995710675268264805618454983065503709627085367220938467090032804852921755079187881250602055731731737684187184679891041924056282561347027266752584988932925079663476196858232924752810834658961657636983030793782065875062392680167500151272222837070227787089947573783847121735827139406115921875227163349864973758889310160275271651042447827428358135881707565563896241620187
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_50 : Nat.Prime 6394697061841747946642884707366153082634500919127907492350795446251784234877014805979336829536495547988710140197293704212498424712654672300576147365509075565162214449495687619768910788902531288824648663039474959802374051375802803354617786744796138867966489194021659972698132758057013306093244681219062005781443114335234568121950602914046061112155897273896966554840774189953776254409460553021898472586368265144336373643143531849070464601 :=
  ThreeCheck.repeatCoordinate c10_49
    262659490540472394990474134823124356423614243561771575088916188563818397606381131712252700252447866937842276310234348046806215368739425261792689689349555467516395725982750421972677959387826199781219539562281407650664722673929964752309911281136676052532950654316190846647716641811037520804634951317450803428670784491249186934395913143559130847521119900884999799697654586297371716991269516420612404425699801576628108285443214818160724542
    4670703102994743569281447890909962433047061916097893615387640761488924124953548947928128705328239171403682971074075966308127886565088373678929177393229978680417953715801762997255171824265262412073703363710077713624491480494182054790369066534688539708073680215862683849211171080652878433294039267005752214304897792260759972783045378882078083917695517037210697395304298028903703312697010902949751440177225200147554732018346884251134434854
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_51 : Nat.Prime 544892136639535342533440205914669904171285823318888997423211279975114534653870431617499291244804785644117991046211396535946990769765304626732093517015028328907472293241527542080508888322384691120748312577593661324760292908732092047759735275045977146594871669845550435276002436563152410724537943596936201276343880509257897259407170560850755190380829766035651274266741901560824566305344470866385237264032337858229550975482965362172812507678037 :=
  ThreeCheck.repeatCoordinate c10_50
    88326355750127448216085592152028914107083365734748122091751234456498456559587142161537784183020379458930632841316191379444874616204792119259377181942794146956375524115340878635581731409387124887107985135309640638396959289672250832554497604563045093724136693040128139613980050129661518111604120841666710174126400329665122477659096091068545127070509389952415533466265622002320459826210020442731662535316123650364860951488859028327651164089768
    402487742062053166055604777921548136171063445445341931336756802841068717281335161243654717784828695256494481518223321873575490311674399918910971997772305199606539464244953386029566521321540892078371440321013580426450336311865247398462616653679108005157699778945058151379959471059799668068633532322699357221055255582799782414195485006144929207653407638602536059200527235168021004134129907793581761863923280857771647583618590228256094170471259
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_52 : Nat.Prime 2284961583626960296086578828286695069549953397221895499574442645673244791908233345353453877891789284215757266013003794461770830033749223727830895596121160095007172463924886425511247582468854411439568388929132811272476307489283644739592080767651717647815986921166623127797061711108756616871602013345458705846296341366796477071521480508372601988702647582612923845247627327819621590204652149816198843143756588146965605280234473031349811335959354786903 :=
  ThreeCheck.repeatCoordinate c10_51
    2049242119487856318321883585316948602100531467845554720552141355838319866723581697119841729141118642970666985123487935200432427712383601920526406586379495028372720269442668087135017975340688141191541917102068511938147272016251600606295487541666625459741688204498115915897495379782869018624950383413367627585392966395917903305523488691599562065470066338362140878490462625414721536154837370879065597698608489680766709024797740835441450227576825001604
    442170705824583731863930269384602489196201888591590094001310089834384293553503953919410125212469042735450844054717448604546153971257874315771846582931894211837260113307806340162214947077020294585972173352556158093185829736062735634938042124472488545192126262634557645364948901014321725465704152483348816788377038206602858669495597972757821162321727667208937283385782491161845711473724116016123190530626078774378628196098026879207835087592664720369
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_53 : Nat.Prime 216027579993160432664972639478474669299475154024229110595366445938414717010338486816420660668299012655467182352120620340558091938046759608745061928523202063094282107691343322304394982438869396391613402108204789202695982034220840809316445270063869741937422621392382210827391578974527648758126388174883440909457153069654262809883082493426593232800511162856380558740454680270798067502630616798036845673744631513928892709126960456277159801608636558995782281471 :=
  ThreeCheck.repeatCoordinate c10_52
    93546025132045253947580808317891908126374239524591612129658366078408536070529729066216976603070704789912975595022805508891405613216503123654835591977513243697261626298030690801979173452197823606706495151851438904585082371392875799502824193226633281221017062940348198575937659530802262780174384349386070090900703557116102354028084544995565240633628092904190617519863305005902478719718592264307261593229779328772485916218440482243296415618532833921296007317
    22140262441789410671548022077223051638030264593937233862417263144381917984465690356540954202589686714232260670469015408755015739497457680310981346785178679095314215959260903463393188494531882238189490898570796646059109548119951813187822380264400128565165163072551438038357541690928059877258464788502173034202773023181688991102989207715913694621845688411867500387309549554635256386993262203921841354335189444762820803339424071878069690990855584544724858580
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_54 : Nat.Prime 95639271155964501283517273883051413833591378804904410355920617792157344383543407914081269997165418747426538103168342780853654776866693064619445233739193905568716499367632671546041849785998576573027753202864944340640509437228427923797625921165407095235797297007803768424725488831071865906587009092762315623677681797763342989962021591863895794537097512190407825059648544345290445127216364845132612608466073094695654949704587568747786324781927311106885231348787985787 :=
  ThreeCheck.repeatCoordinate c10_53
    12109076322930367151728764981161879893998946357130645345802911898856429841033852669898562008880935812890277923841353777398119501038382895578184019428162964908062560491998756149092151160639460563797826921468862305042848229198661689973695548226132535211929231176089340993284575885938418773352131955679944807887269226651859025542108491038750437364464536789409654613619761696522100494581795802945548900073047363177944527544446209433189687819928126548189886176155516594
    7997130594921118610666850317096622228798474218844794069629865523798009184047226386403639905040792531339000369293401361185079575173684666599223623428682517693464138371505477434488421709161344013346621341237734378459906083479730771132515977649861873318082852512491320637978216172417684534536660561594334937650234733031919053593807999359107218343062785822035856844742280659385648470782658595598888757376477087308826356630757226074303988381420614929538002815009660630
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_55 : Nat.Prime 13090829544274963026860997714910165790669154119491876961877845698637105354600890772434946707099147175815866492936715982549529142722670265403244592556199369958217534554268104053512700187150151718164446174674586723125000094158181898311987719308955949191422646736127193387239916356942908895007415382345370455122772535262433582204739214763743254049224712365083582124763044052177355929338882025726487345239569879514908960402379412966450628063784525702653505657288444957382712108549 :=
  ThreeCheck.repeatCoordinate c10_54
    2019850293519273696889438429903395578729512200496722303197788237807149472133258250019730781995178373890326745861275490192532148370321365425504681552004531845124052913647204173156097253581336539755199227482001449787922915818323617241619514024870818361493182988451563708448688271941660383998005178036356016865988101458971194552844654098516046965331424890278563387308414414085645245561083552681630155900922829426926459541103143062536836310366957924947978157306149126116281600675
    6545986280227214144017849517568127831824382431387341968430278300460208344452621546179591878923476737801824058787553990093553683889099131726055012895709305790391227862131961789631630905479569104978954081569020051132327504538775155083615897647746455546648089235101684507209041794935627927957141948578889736977055418243890132958441814450210298990075517855836959985210470093134349877091597959970245922391403812783454659896661583162220695304833972378321277671441603303989517336094
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_56 : Nat.Prime 1169031883929369411424440455638849681458584648958406285623341817568673264129149428372411301581810536636566891978232648829107165841590578287843276501142354692232183548471075708716888031007682337759732797803305176316722566384639825739665042860214760657149026943171176265755989621373221300894435024383174357825303891396248783042865030868842501462235328256152733850941013839878541248226032293183657098111531325484207498761284525621983591174208367921732889977782340820174936783801857225678065714369645370735753 :=
  ThreeCheck.repeatCoordinate c10_55
    600946507278555629822212566033215471310648605111663963183480552254207244769699328774965684252683916674283410591486672539645851617903835207613487858323419853249397078888446439991434425385833751710779063858303076143109971748289671329107199488193553559874324369412382640170354015623029487680123295651415775522769451848452094213231666220678872276617790408701070623649503553467655756125650168873693295765402767997379845902597407361350988032210541689283397396651171362150649547381643715141197506322997736710725
    370718211191143900718427769222033629999889727113792677187180925982767149626862328728725789738672170949475963746622520149216366731591116065021685702377340965134717506590728606371930651110099034923449764902216136099040661999848030298712582986542727945295527998522296363812490685377544615932575717941513780907979274231045136113572928563269653200421052101441087470027178924336674753173350627600545900789367232770703940432530209617396363058435240532822575877640418105198102365189255668434351903462373526504711
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_57 : Nat.Prime 1442585344768841853697759522258340506919893456814673356459203802879742807935370394611555546151954202209523544701139088655118242648522773607198603202409665690214514498813307424556639830263480004795510272489278587574835646918645544962746662889505014650921954731376002320947965280584704047250082306672667631721657919159699251660814204959619975592414700500659017925802438453984280546375691283248222893239121113506935936843516573621321096725796210392403231393096620797006761884139134584062518545572899204790809181 :=
  ThreeCheck.repeatCoordinate c10_56
    207891769755870861730564677106797593926590140664011987883093001443467411150471527052026081411075875479799234224692480295137558643074473844439642120934446173236809764679563355493891689152166294728569633498502470882078873613440986966114726335432961303820092036204052764592500840522298739936400145029390086747008722183323771636784663272484165100516401928775050678276366103590399849017376070283353077651551304696521422859107878614305331121620921805260971841692661012863230674320269799040137726447576036506131807
    477888807899615666014156975926484718619496393343700489557845059536948876637428243097579578739516820026701446817917902075454223617217052373014427438604809856836501004267600907198087102505727573956674813662554193620281440457247950660289416361591213425603296816964274035640736337941193546884880235551900455883690013491399569346301547724131845067767831810223204070012649191006622398058367272329148377885871435789115894061280179534533271064095721642748483829007128412347963266156821899740172195921368326114261990
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_58 : Nat.Prime 53375657756447148586817102323558598756036057902142914188990540706550483893608704600627555207622305481752371153942146280239374977995342623466348318489157630537937036456092374708595673719748760177433880082103307740268918935989885163621626526911685542084112083749666978929552080983221125495602107822373903045301244498992994078753343337323502329189188600706737387978530343362465918831645578267871775260140152865562500493141457359113815333684966352334957458281300024293455456809533034575306063574887791983252995713 :=
  ThreeCheck.repeatCoordinate c10_57
    19748096643533755230652415646774035616465080569549189404331948395239006101071644111144312094264515092999417628947315585362028071816843708583195991178891127542652270187771126866586983654850312679617837432987291609500395560369281274185567980272479222834768600910905032188011803303567221057781524538169403249092630925217756639589045531785276261650335160227032413807947803375438987273955570539007453821985548843003051991800045965551936162444945673578575324124006958048386567437854886322131160837689442451061966579
    26355882685635927692961577236667460701839158279516838756814493605114852501538278535170216041391485022450513297593973823403278125501783971794890414419402090732874277343986732550516231572989334601373638707480355982869243364938107394335387641606706599863949570236067497401049148928556879900150343345463144089422632787832830404661064577994004307006637444096531961515841262690430519932293704056200734227365391202741237045837329773166996080602791326212896714344458965491209782002744183070559835731720363103007923911
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_59 : Nat.Prime 1759154928336985123124318058379844297801436396338826165840750240606490848165555686227482964532815944067594648491625257104129320524770502184203907880765657187269328847519892485645896214455479637927865819745960816503783030292354635222641567073955332096008166071201428229629382365149428443612967014176603881845251937508774324628426672480506666685345153830035833333948050343823294583206964783304127177665289576132055991679028195514797658041777757475932021704261634848166175697762982929548023010535428584769657996918059 :=
  ThreeCheck.repeatCoordinate c10_58
    424968716819778581193278522678666076121676464816728840442571811812107668215412535898243087289573418567873451921026016566876528342975850913194083387551838094534203695998363307537962368531692567841386113532834801312285376747753070745188369657921438835751229511340510503203081458046928833068508602890948792767494033385457480310866342896193768270485625631580607345980705510522878765006426590511412215863449250686483254534768789172647714155585374393192714007449997895648934923578753499351601763703812692997311291106923
    876282899602130804818468485187843116742072384073551484295749691512643298596611153747493984301591259389968553572117679516545542275742748569446776064597275217507679475296763135763868243154448640783712217770648819330570269208348546431378925716648184027974514931218039546939228941243531179257264956771371798100623209449118956150921560958229332494457327972374029819288852188131916175533785515329195376832985984900400859552544486487687853498843430932480690516766502105939775650961142472893372752416458946876788350108994
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_60 : Nat.Prime 679083058676069693109434251440254534591692889205884387147173133880842449135653130443022793832673873256525426967925114749392833343536107417163866151396205112687204476350409056448914023873819893670018186664893762073322355617697075125725878854424828938357840332174227299533223820786368326459890823356600696000889479765016266325487634628710312848116087803504402860699114108418743203462372816030040991245252718912420452452832951579644523167996517031355720030663890269188951763314363696247179238347113054777175820256088640953 :=
  ThreeCheck.repeatCoordinate c10_59
    299297476566041713549104061012676377952565209732436607298904992505321017458172919772063567034084113523668386830864475635903392320836234166963717547908964936338342378682186909803565729510039925539945574079845332291243498719460369695922061638984097564292689930802806287898369188505487818276762813076480516334639277040690372060339588540229943161478785135545411560930759329825534089690011731076214642771690328298269799623443648051229431410751540560050127257714272968208765848843961873881844056635372386495807386027197589338
    663490462833905506050117398798126860193783388592684238062205009806571366078156923134907917714873343431387360638207193720529551732385098798429191674376736987672066833594705046995015077079912123778936411920882942978323571199935240554443336245834781428574573012566888781462973871608640466965312792969341045939313745496753683000637348570430758849926254012656989287200682423120314373031080562687696361463199935634788440012151100581457376461988786346080446877594663817754773627957697374526321860811608240123135935627374087590
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_61 : Nat.Prime 1358166117352139386218868502880509069183385778411768774294346267761684898271306260886045587665347746513050853935850229498785666687072214834327732302792410225374408952700818112897828047747639787340036373329787524146644711235394150251451757708849657876715680664321365995160529065902417957775392672770416442982191445753428181646250139100386289665652686958776921228445942886608746551731104875527117758312544971935839421855828869866458259692355683735305233166034188351937306307689511958962387918631998537737830467745622278421 :=
  ThreeCheck.repeatCoordinate c10_60
    920984879939457805971062834377862445878302876946479626964428041892173483803864736652894160240785714800226631192121502262266846424084122041009917739407961761014631386430280401052413080185147875795424701774081068100416462812431852905071053666797500479081491084180237517123524530951662379441001808193277692120444304970729949206943729611852476597417585710640815011214877748869325711697006669105929479061144763684069282105869565376396338133836786366582649297086791366211200372285171148839653739469203420839593612073616488079
    296181297082100176924589508635308136129760960655456523115732102133897844581160185641193210128003173985235032823531664470792056384649484679610627717822394882852151231137774869562990890265014771664530870527169903755842511193035979669693126139771233809791697691607384112571128232944024011491238243146758529606287262541328748933535962504112485528286678708147597441548492221557124061725526380530338695253539930320683831790144078249678769416689116885383968188827668217188523987817211728524096618733951640688694485474188368076
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_62 : Nat.Prime 2922773484541803959143005018198855516882646195142126402281433168223145901079851073426770104655828350496085437669949693881386754710579406323473279915609266805005728066212160578956125958752920822355758275405702751963579418578568211341124182589444463750692144789618464002504113352529819059277269422253642008670663917330787610192775227633918168278125753731743110288176378271708180052945007584391340502059955821049560140064964515681526007165091044730547418132997613628857118719966640707188159169329060137354227652962113877286981 :=
  ThreeCheck.repeatCoordinate c10_61
    1774309527904858642254284736926112827208818739770718693723714608443851597152727139881854076764716631387366793502487721187241286069228315712635744017987012697761090756728232060556785776919847702309141731565149914212813981177273862124311004671821878613480292231131739574610355087232365770321958326250730717325860974703429780225623200338755856297601072779935105525980848532261149504491368412714339390477956993229686835365662884093399380248911541133773812991668154338813627774389806073930920126830748235132302810849455174457422
    2808870053584616503995046576633654223227873174078588574065549877569204857389681615191665720706164312778766221514020585831885225696203899077971238650242249755304434242596789684165081703188795809649102839490280283755417843326144210508359862593525294540921068221201360636448783150506838840985650818027573366582347329650721442185489748708121315810015964070581321885875176190501019786349055649972438122010315057492331709917647164228481542646951183081599689759290154278145877460219380088846721136697144890334362230053841854980017
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_63 : Nat.Prime 177666713642500204434936702045394339872699886978197901595020741876909080137026137436223130301276768304799359390035486800559285337421122268408347323481978138335353732121224459053502239426240643110322504248318164543287157097359146062702833238541673122458308424706591661852968398210014915975125106019676499202248147040006454719375359842493722273216857777870126841845251192893089562198444800952076445093667189356826492138969276041339740824593119013955227426454505108673153330430078571052046895566218539408444376639094494166211787378233 :=
  ThreeCheck.repeatCoordinate c10_62
    66532360915998780304772793783039960363977436305388820986317250917641123739574719185209595953245171393822435529239856760851987955069043165263212449614770234413992137017828192688704332380019671298995896938689092811029429760298377116597650692929253702978001864754152538947874128591907441882043603906480443616236657060587234289056191950316717239713738941448474149756411381655495064989474433507995963721332289767332140572104136253758677295699242708144649259547489071389113638411250539310530381525657630788674310006791238673471152325899
    171085626121308018823981152447945198812187939982841537884712734586352696103528351914292918596189014035412523700920176291504861378469090348977307138601023311020323321798638828399287635337827849947382865409041855865995431282623156752685682626090996028659257661773926619899438227113411384072753081868294449241513998648759315040289475378400457592455975580445205823785848554827629117934485568426705408091918965936827517535595083882424550046799394900127107645020074616284527613207123503748177133115553926364966735830506157635115288359947
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_64 : Nat.Prime 3993799193310799465526469454897554810670159882164375054410332840052707025489353015715399286635769884113586786823547673609607466822684744535603258453512437616055103542365072495874961614429729319942409665888640744947537103485300211243451271633829390954132398241561125847753787369780453872490498313783591637726982848082158019566931418719875225427880922410433470582247562221723121270408841541111454618387046832200052444072797529423750236518618687412535074412453054035593926262917088589962963945135511507428036763877557855957322331748789066499 :=
  ThreeCheck.repeatCoordinate c10_63
    3384646571456315148381340386575706592696285825914318330656567998680271313075657881946528334012399452007430408508085606290036143449285034427201168779124401993410842722568696060468142304125985500537302891001730584160359472148844915323314812164543269132911953062570743987007296100724125750573784611760446136820612781998085022469940148082727770860280056406334416643274871525426592384472516397750105370570466901907579981967396233236950709525662507132319521465006912504940358468484499055087103935356853176903867784502314061715029473889938636038
    2042607012839754213397220619427643805155940400874211202870864741625895302012443581175344777096111165960453236179939889842867259262813493695805251919521880822038016601815665894156835160328299094123549158181559383190792128026855500467113584196791456277142616793415081317509457741779299654971651177147457427071844413003398913328650935117668479155237686589314012214489777306792458252859239138261886940742121880277397105300976839387603921102647553378541415197318784600742306116563294902698692920271611248490063659269187828660433472235161898403
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_65 : Nat.Prime 16114008964178806034248938963889773164141988753519863253796069587695530320829659488596304284191556508488708707474252322731945605219686443777355140418386749464063788992974503063810872520862436738681216027493552701166312963714130823078233159247569573512935568593897149932412811013096019047907588586408261672608931407376549571514489345290305089531396063592964671767970781523690393620673712063072003552933155125599304678824629083124612998475238768190957558400613224033685343613189255340922660756966221217845888970812468978813600856150302888086596578841580477003 :=
  ThreeCheck.repeatCoordinate c10_64
    566325819415089088224809125710672008608617548937419009087626080382999594276753934937059526739348805678090733672177766727226910248328634832878638213990506897726961163271360157657541566654847333557222329267575281124765018126661651342523074780273610888516100278625728090442895198998747390691479751610192269901200983585948780038678895848277593573232562181943855445935418156244201084124621116331550284088547925378946758111023490982942635504404022546913599692726985337152552176019784574191079877334995402483308479738123300930500556239566236281551022271525238754
    1807726445979509690398681666208395351863252746008521472633478761579964730680708784678969430974152136364662490285262047006821816829487632861660347015718368785710581128077528384976138235945414855970048256969054055959264591296254754652550487662686187033087504731597903845709362049034017403653564165851881455470343969674048752226497965698251170905409274994578566642466713199047887892851345271505659126921161578596690175343299222497370392504742015732910177120176297893846971773757362566390469220193179115932160347967125842213579762007643131909571277661150536516
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_66 : Nat.Prime 1170729933065837373932253696619878289630740090686288371547891570437833050321054151089504116225460693219161542537099915857276807355942303382332231047246942384966665049113769076930830726875397114279961202997935104862041651778189359271683612086026206399426014933691470873444792824812070749997143192551441144074353484942983854680826709916458332858326073486929631830096083329050974840235502606978083706018420531577656190706754004310607652706822535417084134880160233167877371669845760495781732059909684976091305833852736750306158386800592514777449585396470931126441127313 :=
  ThreeCheck.repeatCoordinate c10_65
    7833702756848356400488289139545350745739025726253866103745356130262029991565188430225597554605959926982664730851910909736443872686171930595626783970992813079098618072330454288897594706486833462283704237326825731807943209790936302477885296776637554181270915598831054209916818477045721242552505458798066612825570431175492618722950484486365825994874768884803640813227405802551111913038733211016818428916721130962825892703241447569349751968405917283615810336951147286591301100529232431695768272040950016071541909007271324010564669231759463077699424309744994820619267
    163380725070163791223272523353684618883162962816562226513178707889914883581523536506405364454894887357543319115032572430569192920147270680369175757617620220163753706729439560024587627109096073140250228917907838335065707721663211573879195026815002479029286967479990767737317568063897557217797218686858722146159429545556331289932076526731800069997095349816988334063470692272296944916864626247062685102914556185546867976319014836350726240592645945201041355613274155848770677625482678903060113426853224951989904489168075229092371520036087725049789544250908892856132782
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_67 : Nat.Prime 8156021200455659439284925789916403531080989484656184804685999989311052982363259701629952450145689170908929432177470719010294893447595922050996308800523115782417388331136573016575248511818864041108149076339850676753157715777755328574422312161855201816718068749234205284590975030849669831535383601034361198555858958274590105843385543959316553164323076158368770729710804063446116655994547312515275326685531609007904869389762699045036505530438405621549562936393951864646857548140549034017827713657821936118777586351004745777249034295199668731886107134806082864886342928495939 :=
  ThreeCheck.repeatCoordinate c10_66
    4797421042701238266980017647720103255280925727356101068492735424952953254834322332440510747576501550300780336399096987046887739102274880981104448624434970309831758389173725566143742142869660691760886839669321145857842301581958550475605471410608404147908251656023052334740889729392851558524756028219023173290246420012511006768750083213219097488040909792287764168678526682678488806782685467908052852259008629273155656657866276815595093423698163599647700981598439921677354636660581485441287413108498446584442200925808661727583969935701321635152013428858196156529478613345087
    1657426697805024034727547371592446471972019621546828208882056781673804289015082699801482979432149354642463698172545453617739034076168849314699593526142927500336228748142343338518692975181136479897818500698871753200301217699720351150099682094110385291006951829208171274520865075428442234827783883852484628715604962880100327125142467256812644299714322661692558733089826781976793814762660208722193509485897295974891994111065891962079294935514392881636813058580598274833617271805341344611200548420988282269477392182464465087670512805670286519999808500247255355938668571053996
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_68 : Nat.Prime 701417823239186711778503617932810703672965095680431893202995999080750556483240334340175910712529268698167931167262481834885360836493249296385682556844987957287895396477745279425471372016422307535300820565227158200771563556886958257400318845919547356237753912434141654474823852653071605459213335607629385296385996230315849986546399258766026853038976307457313996413198288642230780494249986489488611509153427023423843665551657669126590250816392501563103169324820488494272373382761307450436274639234172015460008128134077895243189657322023536936018670271373880268886926632668743 :=
  ThreeCheck.repeatCoordinate c10_67
    678823832995222759539280118874345393909706735783826059847153882052366377419174650588248455745055052789443277007847615080803380064323309004642671508904722980129755274221846786130328805249027745257985923927411398728142294223376249995877942687669513874727206598881790903703481600446294169159140740313741220754940297757143805988820484993222412039005047088339822530626380780828317526239650221450917305485967056963650363535985953573102915550974504049318405921681215625185767182967188071563488775226271617386473718938507879812184460132459928963778293898233500494438185698823953318
    117369322477437000989319320305350357821531875545561596381997736263613960910013335721809588865606652371780585316280615444578501968029911495721759168102452439787517614773174002350765572239581088078293191761577242263897835123937415087426692681038885279712687376193801461388298213654864853232351289509972335249376571759607481241709824609414021983587821580632612369246925545884049560243237637647427684810471741410500433576717183943714147687672746745072215671007568964635910655507976575232511794936966073060864514434895841538071143497478777035335090419603347052037205817424840259
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_69 : Nat.Prime 375425221331734629378524954736375768730003129979387427642019200204354580013131273495435132689727465081511137336421593117501872654979985222853324041230733445976432325677620447623640593373356939139194989980575481778735869016162167429416574631292541845343990487243879279813481499830519877665586244412338371219709440029968374191699493021584879531673350499843095385739547317181028992059364462271104413041904328328813782077890024789418261028559926061377251926033518837674889844011897069770183885026759559678385399558258320469362798065453125308703270278690320348937829455111972327451160723179 :=
  ThreeCheck.repeatCoordinate c10_68
    81327866464355865881157392916979729704550666056999407516018479362589113184775820855600853942403523267511800483491994359249714807207987959462724403292025996286525329525870223192379376099837774143332112646697183923211780231822045570488422109278021788438794886308193910237730038495966001730065369907619573583141941227980534979362889748143417909276791224192086488492731270626819378446307741745366554917715021334541235459785146412831090038042618181353143489915775541201470930505463639984607340179952649797635770820745718897683571797259809934354262578202599860433500270528949526449595745671
    122711841780229684587045079214127017035920741726806482627743719559069052973876870992127491688769590644039994807969295044046962624551248549840246579358319386289487144256840278238170556692189571060986711048571123491280649688294051195491863453990461390317736125992633670835078330729481591248341109915969295053204472921778529922808893948226934844397009185092222274145093494174321033928852306570280519795308219184801117936746925228053327186213905766582428042421429660289920523117659377024269813517490950039370145270401666195318857906407127513656863599432014165600731566509473131309930001250
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_70 : Nat.Prime 588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882352941176470588235294117647 :=
  ThreeCheck.repeatCoordinate c10_69
    194298598540397685655798580237992103254632853167294555336161638165475961367176984048975273016018338129758407742894980296523827028358728378857677613362519276649122900162087328431502436255131918684153522823819110997062912668024029303819604748122196190524087288220224755406535200254835933738914207184611121228581600079062566504481957885002869896004811372491287862476063394605618303714946469497121146851214686568032782605702079332954380362005233688129226584507222088439515702247410146335307578845154390184547340570659371021179508133132495020751366262017507439816133322452175369168959414032548418618
    216881368168194840544959564206332124157703720442607965780997515085629333350883095726595360636618030186552645342578009474444458325008203404240983521586896589198050632337228050891030090243679889035071363118102591491402465290773820856083486589894100456369159917436804035638894827977295092732936641377624234515787460434677933002377707597805459571163290371899412100360852925579661014569172660382141637248183089158831714060462971244931332772311701685218728059825858841486179620817607569322802303423553319048446838179066383396959869197367117210313768734419923097254073086100797990146037608941920414002
    (by decide +kernel)

end DigitCertificates

open OnePosition

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a213653_R1_H1_R1_H2_R1.H1 := by
  intro k c lo hi _ cl cu hx hp
  have hc : c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 7 ∨ c = 9 ∨ c = 10 := by omega
  rcases classify k c lo hi hc hp with
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨45, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 29 (by decide +kernel))
      DigitCertificates.c1_50 (by decide +kernel)⟩
  · exact ⟨42, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 213079 (by decide +kernel))
      DigitCertificates.c2_55 (by decide +kernel)⟩
  · exact ⟨324, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 113 (by decide +kernel))
      DigitCertificates.c3_57 (by decide +kernel)⟩
  · exact ⟨377, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 7 (by decide +kernel))
      DigitCertificates.c4_56 (by decide +kernel)⟩
  · exact ⟨190, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 293 (by decide +kernel))
      DigitCertificates.c5_72 (by decide +kernel)⟩
  · exact ⟨237, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 7 (by decide +kernel))
      DigitCertificates.c6_66 (by decide +kernel)⟩
  · exact ⟨244, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 7 (by decide +kernel))
      DigitCertificates.c7_81 (by decide +kernel)⟩
  · exact ⟨308, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 19 (by decide +kernel))
      DigitCertificates.c8_62 (by decide +kernel)⟩
  · exact ⟨458, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 17 (by decide +kernel))
      DigitCertificates.c9_82 (by decide +kernel)⟩
  · exact ⟨364, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 17 (by decide +kernel))
      DigitCertificates.c10_70 (by decide +kernel)⟩
