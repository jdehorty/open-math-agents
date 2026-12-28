import OMAReductions.R_mo_185683_R1
import Mathlib

-- Credit: @jdehorty
-- Source: https://mathoverflow.net/questions/185683 (Seva)
-- Formal statement: @petepp2
/-!
Number Rosettes, Justin Dehorty, https://doi.org/10.5281/zenodo.24490947
The mark is an odd prime sought in all return lengths. Switching a
failed base to its complementary factor keeps the lesser base small.
Sieve, scale selection and sum of inverse degrees. A second forbidden
residue at each marked prime lets one finite Selberg sieve handle
both exceptional sets. The normalizing sum is bounded from below by
grouping integers by their radical. Adapted OpenAI sieve results are
identified at the start of that section (Apache 2.0).
-/

namespace CommonOrder
open Finset
open scoped Classical
noncomputable section

def missed (I : Finset ℕ) (p : ℕ) : Prop := ¬ ∃ l ∈ I, l ∣ p-1
def middle (X Y p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ p-1 ∧ Y < q ∧ q*Y ≤ X

def sample (X : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (range (X+1)).filter (fun p => p.Prime ∧ P p)

def share (X : ℕ) (P : ℕ → Prop) : ℝ := ((sample X P).card:ℝ) / X.primeCounting

end
end CommonOrder

namespace CommonOrder
open Finset
open scoped Classical
noncomputable section

def marked (l p : ℕ) : Prop := l ∣ p-1

def light (P : ℕ → Prop) (p : ℕ) : ℝ := if P p then 1 else 0

def mean (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ p ∈ Nat.primesLE X, f p) / X.primeCounting

theorem light_share (X : ℕ) (P : ℕ → Prop) : mean X (light P) = share X P := by
  have e : (Nat.primesLE X).filter P = sample X P := by
    ext p
    simp only [sample,mem_filter,Nat.mem_primesLE,mem_range,Nat.lt_succ_iff,and_assoc]
  simp only [mean,light,Finset.sum_boole,share,e]

theorem mean_mono {X : ℕ} {f g : ℕ → ℝ} (h : ∀ p, f p ≤ g p) :
    mean X f ≤ mean X g :=
  div_le_div_of_nonneg_right (sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

theorem mean_const_mul (X : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    mean X (fun p => u * f p) = u * mean X f := by
  simp only [mean,← Finset.mul_sum,mul_div_assoc]

theorem mean_sum {α : Type} (X : ℕ) (s : Finset α) (f : α → ℕ → ℝ) :
    mean X (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, mean X (f i) := by
  unfold mean
  rw [sum_comm,Finset.sum_div]

end
end CommonOrder

namespace CommonOrder
open Finset
open scoped Classical
noncomputable section

theorem share_sweep {α : Type} (X : ℕ) (s : Finset α) (P : ℕ → Prop)
    (Q : α → ℕ → Prop) (h : ∀ p, P p → ∃ i ∈ s, Q i p) :
    share X P ≤ ∑ i ∈ s, share X (Q i) := by
  simp_rw [← light_share]
  rw [← mean_sum X s (fun i => light (Q i))]
  apply mean_mono
  intro p
  have nn (i : α) (_ : i ∈ s) : 0 ≤ light (Q i) p := by
    unfold light
    split <;> simp
  by_cases hp : P p
  · obtain ⟨i, hi, g⟩ := h p hp
    have b := single_le_sum nn hi
    simpa only [light,if_pos g,if_pos hp] using b
  · simp only [light,if_neg hp]
    exact sum_nonneg nn

def midMarks (X Y : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun q => q.Prime ∧ Y < q ∧ q*Y ≤ X

theorem middle_cost (X Y : ℕ) (hy : 1 ≤ Y) :
    share X (middle X Y) ≤ ∑ q ∈ midMarks X Y, share X (marked q) := by
  apply share_sweep
  intro p hp
  obtain ⟨q,hq,hp',hqy,hb⟩ := hp
  have he : q ≤ X := le_trans (Nat.le_mul_of_pos_right _ hy) hb
  exact ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega), hq,hqy,hb⟩,hp'⟩

def harm (Y : ℕ) : ℝ := ∑ j ∈ range Y, (1:ℝ)/(j+1)

def tail (I : Finset ℕ) : ℝ := ∑ l ∈ I, (1:ℝ)/(l:ℝ)^2

end
end CommonOrder

/-! Convert the expected main term of one field to the bound used
for both cofactor lists. The proof of the elementary totient estimate
uses p_i ≥ i+1 and can take any L with n < 2^L. -/

namespace CommonOrder
open Finset
open scoped Classical
noncomputable section

lemma product_shift (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have aa := hs a (mem_insert_self _ _)
    have h : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    have ne : a ∉ s := fun f => (ha a f).false
    have len : s.card+1 ≤ a-1 := by
      have sub : s ⊆ Ico 2 a := fun p hp => mem_Ico.mpr ⟨h p hp,ha p hp⟩
      have u := card_le_card sub
      rw [Nat.card_Ico] at u
      omega
    have bound : a * (s.card+1) ≤ (s.card+1+1)*(a-1) := by
      have e : a = a-1+1 := by omega
      calc
        _ = (a-1+1)*(s.card+1) := congrArg (fun t => t*(s.card+1)) e
        _ ≤ _ := by nlinarith
    rw [prod_insert ne,card_insert_of_notMem ne,prod_insert ne]
    refine (Nat.mul_le_mul_left a (ih h)).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ bound

theorem totient_loss {t L : ℕ} (ht : 0 < t) (hl : t < 2^L) :
    t ≤ L*t.totient := by
  have hp (p : ℕ) (h : p ∈ t.primeFactors) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors h).two_le
  have small : t.primeFactors.card+1 ≤ L := by
    have pp : 2^t.primeFactors.card ≤ t := by
      have prod : (∏ _ ∈ t.primeFactors, (2:ℕ)) ≤ ∏ p ∈ t.primeFactors, p :=
        prod_le_prod' hp
      rw [prod_const] at prod
      exact prod.trans (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd _))
    by_contra! h
    exact hl.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : L ≤ t.primeFactors.card)).trans pp)
  have z : 0 < ∏ p ∈ t.primeFactors, (p-1) := by
    apply prod_pos
    intro p h
    have := hp p h
    omega
  apply Nat.le_of_mul_le_mul_right _ z
  rw [←Nat.totient_mul_prod_primeFactors]
  have h := Nat.mul_le_mul_left t.totient (product_shift _ hp)
  calc
    _ ≤ _ := h
    _ = (t.primeFactors.card+1)*t.totient*(∏ p ∈ t.primeFactors, (p-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)

theorem degree_loss {l t L : ℕ} (pl : l.Prime) (ht : 0 < t) (hl : t < 2^L) :
    (l:ℝ)^2*t ≤ (2*L:ℝ)*(l*(l*t).totient) := by
  have low : (l-1)*t.totient ≤ (l*t).totient := by
    by_cases d : l ∣ t
    · rw [Nat.totient_mul_of_prime_of_dvd pl d]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · exact (Nat.totient_mul_of_prime_of_not_dvd pl d).ge
  have le : l ≤ 2*(l-1) := by have := pl.two_le; omega
  have low' : t*l ≤ (L*t.totient)*(2*(l-1)) := Nat.mul_le_mul (totient_loss ht hl) le
  have eq : l^2*t ≤ 2*L*(l*(l*t).totient) := by
    calc
      _ = l*(t*l) := by ring
      _ ≤ l*((L*t.totient)*(2*(l-1))) := Nat.mul_le_mul_left l low'
      _ = 2*L*(l*((l-1)*t.totient)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)
  exact_mod_cast eq

def fieldDegree (l t : ℕ) := l*(Nat.lcm l t).totient

theorem field_price {l t L : ℕ} (pl : l.Prime) (ht : 0 < t) (hl : t < 2^L) :
    (1:ℝ)/(l*(l*t).totient) ≤ 2*L * (1/(l:ℝ)^2) * (1/t) := by
  have lp := pl.pos
  have tp := Nat.totient_pos.mpr (Nat.mul_pos lp ht)
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < l by exact_mod_cast lp)
  linarith only [degree_loss pl ht hl]

theorem field_price' {l t L : ℕ} (pl : l.Prime) (ht : 0 < t) (hl : t < 2^L) :
    (1:ℝ)/↑(l*(l*t).totient) ≤ 2*L * (1/(l:ℝ)^2) * (1/t) := by
  push_cast
  exact field_price pl ht hl

end
end CommonOrder

/-! Prime counts on a sparse geometric grid. Only Mathlib's elementary
Chebyshev inequalities are used here. -/

namespace CommonOrder
namespace Grid
open Filter Finset Real
noncomputable section

def B (j : ℕ) : ℕ := 256^j

lemma B_pos (j : ℕ) : 0 < B j := by unfold B;positivity

lemma B_succ (j : ℕ) : B (j+1) = B j * 256 := pow_succ _ _

lemma B_add (i j : ℕ) : B (i+j) = B i * B j := pow_add _ _ _

lemma B_mono : StrictMono B := pow_right_strictMono₀ (by norm_num : 1 < (256:ℕ))

lemma B_cast (j : ℕ) : (B j:ℝ) = (256:ℝ)^j := by simp [B]

lemma B_two (j : ℕ) : B j = 2^(8*j) := by
  rw [pow_mul];norm_num [B]

lemma log_B (j : ℕ) : Real.log (B j) = (8*(j:ℝ))*Real.log 2 := by
  rw [B_two,Nat.cast_pow,Real.log_pow];push_cast;rfl

lemma basic (j : ℕ) (hj : 1 ≤ j) : 2*(8*j+1) ≤ B j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [B]
  | succ j hj ih => rw [B_succ];omega

lemma count_low (j : ℕ) (hj : 1 ≤ j) :
    (B j:ℝ)/(16*j) ≤ (B j).primeCounting := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  have eq : (0:ℝ) < B j := by exact_mod_cast B_pos j
  have h : Real.log ((B j:ℝ)+1) ≤ (1+8*(j:ℝ))*Real.log 2 := by
    have u : (1:ℝ) ≤ B j := by exact_mod_cast B_pos j
    have ln := Real.log_le_log (by positivity : 0 < (B j:ℝ)+1)
      (show (B j:ℝ)+1 ≤ 2*B j by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) eq.ne',log_B] at ln
    linarith only [ln]
  have hh : 2*(8*(j:ℝ)+1) ≤ B j := by exact_mod_cast basic j hj
  apply le_trans _ (Chebyshev.pi_ge (B j))
  rw [log_B]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have small : 2*Real.log ((B j:ℝ)+1) ≤ B j*Real.log 2 := by
    linarith only [h,mul_le_mul_of_nonneg_right hh h2.le]
  linarith only [mul_le_mul_of_nonneg_left small jpos.le]

lemma count_high : ∀ᶠ j : ℕ in atTop,
    ((B j).primeCounting:ℝ) ≤ (B j:ℝ)/j := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lim : Tendsto (fun j : ℕ => (B j:ℝ)) atTop atTop := by
    simp_rw [B_cast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
      lim.eventually (Chebyshev.eventually_primeCounting_le h2)] with j hj hh
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  have bp : 0 < (B j:ℝ) := by exact_mod_cast B_pos j
  change ((⌊(B j:ℝ)⌋₊).primeCounting:ℝ) ≤
    (Real.log 4 + Real.log 2)*(B j:ℝ)/Real.log (B j) at hh
  rw [Nat.floor_natCast,log_B,show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hh
  push_cast at hh
  apply hh.trans
  apply (div_le_div_iff₀ (by positivity) jpos).mpr
  linarith only [show (0:ℝ) ≤ j*(B j)*Real.log 2 by positivity]

def band (j : ℕ) : Finset ℕ := (Nat.primesLE (B (j+1))) \ (Nat.primesLE (B j))

lemma mem_band {j p : ℕ} : p ∈ band j ↔ p.Prime ∧ B j < p ∧ p ≤ B (j+1) := by
  simp only [band,Finset.mem_sdiff,Nat.mem_primesLE]
  grind

lemma band_count (j : ℕ) :
    ((band j).card:ℝ) + ((B j).primeCounting:ℝ) = (B (j+1)).primeCounting := by
  have h : Nat.primesLE (B j) ⊆ Nat.primesLE (B (j+1)) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans (B_mono.monotone (by omega)),pr⟩
  rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,
    ←Nat.cast_add,band,card_sdiff_add_card_eq_card h]

end
end Grid
end CommonOrder

/-! Uniform upper and lower bounds for reciprocal-prime sums on bands.
The lower bound grows by a fixed amount when the logarithmic endpoint doubles.
No Mertens theorem is needed. -/
namespace CommonOrder.Grid
open Filter Finset
noncomputable section

def P (a b : ℕ) := Nat.primesLE (B b) \ Nat.primesLE (B a)

def S (j : ℕ) := ∑ p ∈ Nat.primesLE (B j), (1:ℝ)/p

lemma mem_P {p a b : ℕ} : p ∈ P a b ↔ p.Prime ∧ B a < p ∧ p ≤ B b := by
  simp only [P,Finset.mem_sdiff,Nat.mem_primesLE]
  grind

lemma total {a b : ℕ} (hle : a ≤ b) :
    ∑ p ∈ P a b, (1:ℝ)/p = S b-S a := by
  have sub : Nat.primesLE (B a) ⊆ Nat.primesLE (B b) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans (B_mono.monotone hle),pr⟩
  exact eq_sub_of_add_eq (sum_sdiff sub)

lemma sandwich (j : ℕ) :
    (B j:ℝ)*(S (j+1)-S j) ≤ (band j).card ∧
    ((band j).card:ℝ) ≤ B (j+1)*(S (j+1)-S j) := by
  rw [←total (show j ≤ j+1 by omega),mul_sum,mul_sum]
  have h : P j (j+1) = band j := rfl
  rw [h]
  have id : ((band j).card:ℝ) = ∑ _ ∈ band j, (1:ℝ) := by simp
  rw [id]
  constructor
  · apply sum_le_sum
    intro p hp
    obtain ⟨pr,hp,_⟩ := mem_band.mp hp
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    rw [←mul_div_assoc,mul_one,div_le_iff₀ pp,one_mul]
    exact_mod_cast hp.le
  · apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,hp⟩ := mem_band.mp hp
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    rw [←mul_div_assoc,mul_one,le_div_iff₀ pp,one_mul]
    exact_mod_cast hp

lemma step : ∀ᶠ j : ℕ in atTop,
    1 ≤ 32*((j:ℝ)+1)*(S (j+1)-S j) ∧
    ((j:ℝ)+1)*(S (j+1)-S j) ≤ 256 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 count_high
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with j h hk'
  have hj : 1 ≤ (j:ℝ) := by exact_mod_cast hk'
  have pj : 0 < (j:ℝ) := zero_lt_one.trans_le hj
  have bp : 0 < (B j:ℝ) := by exact_mod_cast B_pos j
  have id : (B (j+1):ℝ) = (B j:ℝ)*256 := by rw [B_succ];push_cast;rfl
  obtain ⟨u,v⟩ := sandwich j
  have eq := band_count j
  have lo := (div_le_iff₀ (by positivity : 0 < (16:ℝ)*((j+1:ℕ):ℝ))).mp
    (count_low (j+1) (by omega))
  have hi := (le_div_iff₀ pj).mp (hk j h)
  have hi' := (le_div_iff₀ (by positivity : 0 < ((j+1:ℕ):ℝ))).mp (hk (j+1) (by omega))
  rw [id] at v lo hi'
  push_cast at lo hi'
  have va : ((B j).primeCounting:ℝ)*((j:ℝ)+1) ≤ 2*B j := by
    linarith only [hi, mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (B j).primeCounting)]
  have jp : 0 ≤ (j:ℝ)+1 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ bp
    linarith only [lo,va,congrArg (fun t : ℝ => t*((j:ℝ)+1)) eq,
      mul_le_mul_of_nonneg_right v jp,bp]
  · apply le_of_mul_le_mul_left _ bp
    linarith only [hi',congrArg (fun t : ℝ => t*((j:ℝ)+1)) eq,
      mul_le_mul_of_nonneg_right u jp,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (B j).primeCounting) jp]

lemma line {a b : ℕ} (ha : 0 < a) (le : a ≤ b)
    (steps : ∀ j ≥ a, 1 ≤ 32*((j:ℝ)+1)*(S (j+1)-S j) ∧
         ((j:ℝ)+1)*(S (j+1)-S j) ≤ 256) :
    (b:ℝ)-a ≤ 32*b*(S b-S a) ∧ a*(S b-S a) ≤ 256*((b:ℝ)-a) := by
  have pa : 0 < (a:ℝ) := by exact_mod_cast ha
  induction b,le using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have u : (a:ℝ) ≤ b := by exact_mod_cast le
    have v := steps b le
    have nn : 0 ≤ S b - S a := by
      rw [←total le]
      exact sum_nonneg fun i _ => by positivity
    have nn' : 0 ≤ S (b+1) - S b := by
      rw [←total (show b ≤ b+1 by omega)]
      exact sum_nonneg fun i _ => by positivity
    push_cast
    constructor
    · linarith only [ih.1,v.1,nn]
    · have q : (a:ℝ) ≤ b+1 := by linarith
      linarith only [ih.2,v.2,mul_le_mul_of_nonneg_right q nn']

lemma window : ∀ᶠ k : ℕ in atTop,
    ∀ b ≥ k, (k:ℝ)*(S b-S k) ≤ 256*((b:ℝ)-k) := by
  obtain ⟨k,h⟩ := eventually_atTop.1 step
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with a le pa
  exact fun b hab => (line pa hab fun j hj => h j (le.trans hj)).2

lemma mass : ∀ᶠ k : ℕ in atTop,
    ∀ N : ℕ, (N:ℝ) ≤ 64*(S (2^N*k)-S k) := by
  obtain ⟨k,h⟩ := eventually_atTop.1 step
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with a le pa
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    let j := 2^N*a
    have aj : a ≤ j := Nat.le_mul_of_pos_left _ (by positivity)
    have pj : 0 < j := pa.trans aj
    have w := (line pj (show j ≤ 2*j by omega)
      (fun t ht => h t (le.trans (aj.trans ht)))).1
    have jump : 1 ≤ 64*(S (2*j)-S j) := by
      apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by exact_mod_cast pj)
      push_cast at w
      linarith only [w]
    rw [pow_succ',mul_assoc]
    change ((N+1:ℕ):ℝ) ≤ 64*(S (2*j)-S a)
    change (N:ℝ) ≤ 64*(S j-S a) at ih
    push_cast
    linarith only [jump,ih]

end
end CommonOrder.Grid

/-! Integer endpoints for the three ranges. The parameter d will be
fixed before k goes to infinity. -/
namespace CommonOrder.Grid
open Finset Filter
noncomputable section

def lo (k d : ℕ) := k^2-2*d*k
def hi (k d : ℕ) := k^2+(2*d+4)*k+2
def start (k : ℕ) := B (2*k^2)
def InRange (k X : ℕ) : Prop := start k ≤ X ∧ X < start (k+1)

lemma start_strict : StrictMono start := by
  intro i j h
  unfold start
  apply B_mono
  nlinarith

lemma slabs (n : ℕ) : ∀ᶠ X : ℕ in atTop, ∃ k ≥ n, InRange k X := by
  filter_upwards [eventually_ge_atTop (start n)] with X hx
  have ex : ∃ i, X < start i := ⟨X+1, lt_of_lt_of_le (Nat.lt_succ_self X) (start_strict.id_le (X+1))⟩
  obtain ⟨i,h,le⟩ : ∃ i, X < start i ∧ ∀ j < i, start j ≤ X :=
    ⟨Nat.find ex, Nat.find_spec ex, fun j hj => le_of_not_gt (Nat.find_min ex hj)⟩
  have le' := start_strict.lt_iff_lt.mp (lt_of_le_of_lt hx h)
  cases i with
  | zero => omega
  | succ k => exact ⟨k,by omega,le k (by omega),h⟩

variable {k d X : ℕ}

structure Room (k d : ℕ) : Prop where
  two : 2 ≤ d
  large : 4*d+12 ≤ k

namespace Room
variable (h : Room k d)
include h

lemma positive : 2 ≤ k := by have := h.large; omega

lemma gap : 2*d*k < k^2 := by
  have hk := h.large
  nlinarith [h.two]

lemma split : lo k d + 2*d*k = k^2 := Nat.sub_add_cancel h.gap.le

lemma lower : k ≤ lo k d ∧ k^2 ≤ 2*lo k d := by
  have e := h.split
  have w := Nat.mul_le_mul_right k h.large
  constructor <;> nlinarith

lemma ordered : lo k d ≤ hi k d := by
  unfold hi
  have := h.split
  omega

lemma upper : 2*hi k d ≤ 3*k^2 := by
  unfold hi
  have w := Nat.mul_le_mul_right k h.large
  nlinarith [h.positive]

lemma relation : hi k d + lo k d = 2*(k+1)^2 := by
  unfold hi
  nlinarith [h.split]

lemma upper_length : hi k d-lo k d ≤ (4*d+6)*k := by
  have w : hi k d ≤ lo k d + (4*d+6)*k := by
    unfold hi
    nlinarith [h.split,h.positive]
  omega

lemma mark_high : d*k ≤ lo k d := by
  nlinarith [h.split,Nat.mul_le_mul_right k h.large]

lemma mark_low : k ≤ d*k := Nat.le_mul_of_pos_left _ (by have := h.two;omega)

lemma Y_low : B (lo k d) < 2^(8*k^2) := by
  rw [←B_two]
  apply B_mono
  nlinarith [h.split,h.two,h.positive]

lemma small_index (x : InRange k X) : B (lo k d) ≤ X :=
  le_trans (B_mono.monotone (show lo k d ≤ 2*k^2 by have := h.split;omega)) x.1

lemma mid_subset (x : InRange k X) :
    midMarks X (B (lo k d)) ⊆ P (lo k d) (hi k d) := by
  intro q hq
  obtain ⟨_,pq,hq',w⟩ := mem_filter.mp hq
  refine mem_P.mpr ⟨pq,hq',?_⟩
  have ht := lt_of_le_of_lt w x.2
  unfold start at ht
  rw [←h.relation,B_add] at ht
  exact (Nat.lt_of_mul_lt_mul_right ht).le

lemma mid_sum (x : InRange k X)
    (w : ∀ b ≥ lo k d, (lo k d:ℝ)*(S b-S (lo k d)) ≤ 256*((b:ℝ)-lo k d)) :
    (k:ℝ)^2 * (∑ q ∈ midMarks X (B (lo k d)), (1:ℝ)/q) ≤
        512*(4*(d:ℝ)+6)*k := by
  let sum := ∑ q ∈ midMarks X (B (lo k d)), (1:ℝ)/q
  have nn : 0 ≤ sum := sum_nonneg fun _ _ => by positivity
  have le : sum ≤ S (hi k d) - S (lo k d) := by
    rw [←total h.ordered]
    exact sum_le_sum_of_subset_of_nonneg (h.mid_subset x) (by intros;positivity)
  have g : (k:ℝ)^2 ≤ 2*(lo k d:ℝ) := by exact_mod_cast h.lower.2
  have c : (hi k d:ℝ) ≤ (lo k d:ℝ)+(4*d+6)*k := by
    have hn : hi k d ≤ lo k d+(4*d+6)*k := by have := h.upper_length;omega
    exact_mod_cast hn
  change (k:ℝ)^2*sum ≤ _
  linarith only [mul_le_mul_of_nonneg_right g nn,
    mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (lo k d)), w _ h.ordered, c]

end Room
end
end CommonOrder.Grid

/-! Finite elementary estimates for the radical summation. -/
namespace CommonOrder
open Finset
noncomputable section

lemma tail_price {I : Finset ℕ} {V : ℕ} (hv : 0 < V)
    (hi : ∀ l ∈ I, V < l) : tail I ≤ 1/(V:ℝ) := by
  unfold tail
  induction I using Finset.induction_on_min generalizing V with
  | empty => simp
  | insert a s ha ih =>
    have ne : a ∉ s := fun h => (ha a h).false
    have le := hi a (mem_insert_self _ _)
    have a0 : 0 < a := hv.trans le
    rw [sum_insert ne]
    apply le_trans (add_le_add (le_refl _) (ih a0 ha))
    have u : (0:ℝ) < a := by exact_mod_cast a0
    have v : (0:ℝ) < V := by exact_mod_cast hv
    have w : (V:ℝ)+1 ≤ a := by exact_mod_cast le
    field_simp
    nlinarith

lemma harm_step (j : ℕ) : harm (j+j) ≤ harm j + 1 := by
  rw [harm,Finset.sum_range_add]
  apply add_le_add le_rfl
  by_cases hj : j=0
  · simp [hj]
  have e : 0 < (j:ℝ) := by positivity
  calc
    _ ≤ ∑ _ ∈ range j, (1:ℝ)/j := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le e
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self e.ne']

lemma harm_mono : Monotone harm := by
  intro a b le
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (by intros;positivity)

lemma harm_power (L : ℕ) : harm (2^L) ≤ (L:ℝ)+1 := by
  induction L with
  | zero => norm_num [harm]
  | succ L ih =>
    rw [pow_succ,mul_two]
    apply (harm_step _).trans
    push_cast
    linarith

namespace Grid

lemma polynomial (k : ℕ) : k^8 ≤ B k := by
  have h := Nat.lt_two_pow_self (n:=k)
  rw [B_two,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left h.le _

lemma square_room {k : ℕ} (h : 2 ≤ k) : 8*k^2 < B k := by
  apply lt_of_lt_of_le _ (polynomial k)
  rw [show k^8=k^6*k^2 by ring]
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by decide : 8 < 2^6) (Nat.pow_le_pow_left h 6)) (by positivity)

lemma card_bound (a b : ℕ) :
    (Nat.primesLE (B b) \ Nat.primesLE (B a)).card ≤ B b := by
  apply le_trans (card_le_card (sdiff_subset : Nat.primesLE (B b) \ Nat.primesLE (B a) ⊆ _))
  have h : Nat.primesLE (B b) ⊆ Ioc 0 (B b) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ioc.mpr ⟨pr.pos,le⟩
  simpa using card_le_card h

end Grid
end
end CommonOrder

namespace CommonOrder
open Finset Filter Topology
open scoped Classical
noncomputable section

structure Scale where
  I : Finset ℕ
  Y : ℕ
  w : ℕ → ℝ
  E : ℝ
  W : ℝ
  C : ℝ

namespace Scale
variable (a : Scale)

def mass : ℝ := ∑ l ∈ a.I, a.w l

def middleSum (X : ℕ) : ℝ := ∑ q ∈ midMarks X a.Y, (1:ℝ)/q

end Scale
end
end CommonOrder

namespace CommonOrder.Grid
open Finset Filter
open scoped Classical
noncomputable section

def err (k : ℕ) : ℝ := (B k:ℝ)/B (k^2)
def wt (m : ℕ) : ℝ := 1/(m.totient:ℝ)

def Central (k X : ℕ) (C : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → B (k^2) ≤ q^2 → q^2 ≤ B (3*k^2) →
    share X (marked q) ≤ C * (1/q)

def plan (k d : ℕ) (C : ℝ) : Scale where
  I := P k (d*k)
  Y := B (lo k d)
  w := wt
  E := err k
  W := 2*((8*k^2:ℕ):ℝ)
  C := C

variable {k d X l t Y : ℕ} {C : ℝ}

namespace Room
variable (h : Room k d)
include h

lemma marking (i : ℕ) (hi : i ∈ P k (d*k)) : i.Prime ∧ 2 < i ∧ 8*k^2 < i :=
  let a := mem_P.mp hi
  let w := lt_trans (square_room h.positive) a.2.1
  ⟨a.1,lt_trans (by nlinarith [h.positive] : 2 < 8*k^2) w,w⟩

end Room
end
end CommonOrder.Grid

namespace CommonOrder.Grid
open Finset
noncomputable section
variable {k d N X : ℕ} {R C : ℝ}

namespace Room
variable (r : Room k d)
include r

lemma bound_window (x : InRange k X) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (w : ∀ b ≥ lo k d, (lo k d:ℝ)*(S b-S (lo k d)) ≤ 256*((b:ℝ)-lo k d))
    (large : R*C*(512*(4*(d:ℝ)+6)) ≤ k) :
    R * (C * (plan k d C).middleSum X) ≤ 1 := by
  have pk : (0:ℝ) < k := by exact_mod_cast (by have := r.positive;omega : 0 < k)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^2 by positivity)
  change (k:ℝ)^2*(R*(C*(∑ q ∈ midMarks X (B (lo k d)),(1:ℝ)/q))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (r.mid_sum x w) (mul_nonneg hr hc),
    mul_le_mul_of_nonneg_right large pk.le]

end Room
end
end CommonOrder.Grid

/-!
Adapted from OpenAI, openai/math (Apache 2.0), commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/EgyptianFractions
Changes for MO 185683: extract the cited finite sieve results, combine imports
rename ite_eq_left to if_pos for Lean 4.33 and omit unused sections. No external imports or analytic inputs.
-/

-- Source: SelbergOptimal.lean
namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace Problem337.SelbergOptimal

/-- Complementation turns a sum over multiples among divisors into a divisor sum. -/
theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

/-- Inverse of the upper divisor-sum transform, expressed through ordinary
Möbius inversion after complementing divisors. -/
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

/-- The positive finite normalizing sum of the optimal Selberg weights. -/
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [if_pos hz]
    exact s.selbergTerms_pos (one_dvd _)

/-- The diagonal coordinates attaining the constrained minimum. -/
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

/-- Selberg weights obtained by upper Möbius inversion. -/
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, if_pos hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, if_pos (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

/-- The diagonalized main term at the optimal weights is exactly the
reciprocal of the finite Selberg normalizer. -/
theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

/-- The Selberg upper-bound sieve with its main term optimized. -/
theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

/-- No optimal weight lies above the chosen truncation. -/
theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

/-- Upper Möbius inversion does not increase the crude full-divisor
absolute-mass bound. This estimate is independent of squarefreeness. -/
theorem abs_upperInverse_le (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    |upperInverse P y d| ≤ ∑ e ∈ P.divisors, |y e| := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b))]
  calc
    _ ≤ ∑ e ∈ (P / d).divisors, |(μ ((P / d) / e) : ℝ) * y (P / e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (P / d).divisors, |y (P / e)| := by
      apply Finset.sum_le_sum
      intro e he
      have hmu : |(μ ((P / d) / e) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (P / d) / e)
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hmu (abs_nonneg (y (P / e)))
    _ ≤ ∑ e ∈ P.divisors, |y (P / e)| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd hd), hP⟩
      · intro e he hnot
        exact abs_nonneg _
    _ = _ := Nat.sum_div_divisors P (fun e => |y e|)

/-- The optimal diagonal coordinates have total absolute mass one. -/
theorem sum_abs_optimalDiagonal (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalDiagonal s z d|) = 1 := by
  have hG := normalizer_pos s hz
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hg := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
      have hmu : |(μ d : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs
      · rw [abs_div, abs_mul, hmu, abs_of_pos hg, abs_of_pos hG, one_mul]
      · simp
    _ = 1 := div_self hG.ne'

/-- A coefficient bound adequate for polynomial-error applications of the sieve. -/
theorem abs_optimalWeight_le (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) :
    |optimalWeight s z d| ≤ (s.nu d)⁻¹ := by
  rw [optimalWeight, if_pos hd, abs_div, abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := abs_upperInverse_le s.prodPrimes d s.prodPrimes_ne_zero hd
    (optimalDiagonal s z)
  rw [sum_abs_optimalDiagonal s hz] at h
  simpa only [one_div] using div_le_div_of_nonneg_right h
    (s.nu_pos_of_dvd_prodPrimes hd).le

end Problem337.SelbergOptimal
end
end OAI


-- Source: SelbergErrorBound.lean
namespace OAI
/-!
# Remainder control for the Selberg square sieve

The estimates here retain the actual local remainder.  In particular no
prime distribution hypothesis is manufactured by passing to square weights.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Problem337.SelbergError

/-- A weighted version of the divisor expansion of the square sieve. -/
theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

/-- Absolute square weights are dominated by the square weights of absolute
values.  This inequality does not assume that the original weights are positive. -/
theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

/-- Exact local remainders can be bounded before any uniform estimate is made. -/
theorem errSum_lambdaSquared_le (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _

/-- A factorizable local remainder envelope gives the usual weighted L1-square
bound for the square-sieve error. -/
theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := errSum_lambdaSquared_le s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

end Problem337.SelbergError

end

end OAI


-- Source: PrimePairSieveModel.lean
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.PrimePairSieve

/-- Pushing a finite set through a noninjective map retains the multiplicity
of each image value. In particular, the two ordered Goldbach pairs with
coordinates exchanged must not be identified by the polynomial map. -/
def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)

lemma fiberWeight_nonneg (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ fiberWeight A f y := by
  exact Nat.cast_nonneg _

lemma sum_fiberWeight_indicator (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩

/-- A concrete `BoundingSieve` attached to any polynomial image, with exact
fiber weights rather than an unjustified injectivity assumption. -/
def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := fiberWeight_nonneg A f
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt

lemma imageSieve_multSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => d ∣ y)

lemma imageSieve_siftedSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => P.Coprime y)

end Problem337.PrimePairSieve
end
end OAI


-- Source: ResidueIntervalCount.lean
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

/-- The exact number of natural numbers below `N` in one residue class. -/
theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

/-- Exact quotient/remainder decomposition for any collection of residues. -/
theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

/-- The elementary progression-counting error is at most the number of
residue classes, uniformly in the interval length and modulus. -/
theorem abs_card_range_zmod_mem_sub {d : ℕ} [NeZero d]
    (N : ℕ) (S : Finset (ZMod d)) :
    |(((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
      (N : ℝ) * S.card / d| ≤ (S.card : ℝ) := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N (NeZero.pos d)
  have hq : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
    exact_mod_cast (show N = (N / d) * d + N % d by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod N d).symm)
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (S.filter (fun r => r.val < N % d)).card := Nat.cast_nonneg _
  have hts : ((S.filter (fun r => r.val < N % d)).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le S (fun r => r.val < N % d)
  have hfrac0 : (0 : ℝ) ≤ (N % d : ℕ) / d := by positivity
  have hfrac1 : ((N % d : ℕ) : ℝ) / d ≤ 1 := (div_le_one hd).2 hr.le
  have hmain : (N : ℝ) * S.card / d =
      (N / d : ℕ) * (S.card : ℝ) + ((N % d : ℕ) : ℝ) / d * S.card := by
    rw [hq]
    field_simp
  rw [card_range_zmod_mem, Nat.cast_add, Nat.cast_mul, hmain]
  rw [abs_le]
  constructor <;> nlinarith

end Problem337

end

end OAI


-- Source: GoldbachSieveLocal.lean
namespace OAI
/-!
Finite local arithmetic for a possible binary Goldbach sieve.  These results
count roots of the polynomial `x * (u - x)` and provide its multiplicative local
density.  They do not assert any prime-pair bound or positive density of Goldbach
numbers.
-/

noncomputable section

open scoped BigOperators

namespace Problem337

/-- Residue classes removed by the binary Goldbach sieve. -/
def GoldbachSieveRoot (u d : ℕ) :=
  {x : ZMod d // x * ((u : ZMod d) - x) = 0}

/-- Local number of roots of `x * (u - x)` modulo `d`. -/
def goldbachSieveRootCount (u d : ℕ) : ℕ :=
  Nat.card (GoldbachSieveRoot u d)

/-- The Chinese remainder theorem separates the local root conditions. -/
def goldbachSieveRootEquiv (u a b : ℕ) (hab : a.Coprime b) :
    GoldbachSieveRoot u (a * b) ≃
      GoldbachSieveRoot u a × GoldbachSieveRoot u b := by
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((u : ZMod (a * b)) - x) = 0 ↔
    (e x).1 * ((u : ZMod a) - (e x).1) = 0 ∧
      (e x).2 * ((u : ZMod b) - (e x).2) = 0
  have h := e.injective.eq_iff (a := x * ((u : ZMod (a * b)) - x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm

/-- Root counts are multiplicative at coprime moduli, with no distribution hypothesis. -/
theorem goldbachSieveRootCount_mul (u a b : ℕ) (hab : a.Coprime b) :
    goldbachSieveRootCount u (a * b) =
      goldbachSieveRootCount u a * goldbachSieveRootCount u b := by
  unfold goldbachSieveRootCount
  rw [Nat.card_congr (goldbachSieveRootEquiv u a b hab), Nat.card_prod]

@[simp] theorem goldbachSieveRootCount_one (u : ℕ) :
    goldbachSieveRootCount u 1 = 1 := by
  unfold goldbachSieveRootCount GoldbachSieveRoot
  have e : {x : ZMod 1 // x * ((u : ZMod 1) - x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

/-- At a prime, the only roots are zero and the target residue. -/
theorem goldbachSieveRootCount_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveRootCount u p = if p ∣ u then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hroots : (Finset.univ.filter
      (fun x : ZMod p => x * ((u : ZMod p) - x) = 0)) = {0, (u : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hroots]
  by_cases h : p ∣ u
  · simp [h, (ZMod.natCast_eq_zero_iff u p).mpr h]
  · have hne : (u : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff u p).not.mpr h
    simp [h, Ne.symm hne]

/-- A finite product of distinct primes gives the product of the local counts. -/
theorem goldbachSieveRootCount_prod_primes (u : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    goldbachSieveRootCount u (∏ p ∈ s, p) =
      ∏ p ∈ s, goldbachSieveRootCount u p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hpp (hsp q hq)).mpr
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, goldbachSieveRootCount_mul u p _ hcop,
        ih hsp, Finset.prod_insert hp]

/-- Exact squarefree local factor for the binary Goldbach sieve. -/
theorem goldbachSieveRootCount_squarefree (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d =
      ∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2 := by
  calc
    goldbachSieveRootCount u d =
        goldbachSieveRootCount u (∏ p ∈ d.primeFactors, p) := by
          rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, goldbachSieveRootCount u p :=
      goldbachSieveRootCount_prod_primes u d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact goldbachSieveRootCount_prime u p (Nat.mem_primeFactors.mp hp).1

/-- The exact finite local root density, normalized as an arithmetic function. -/
def goldbachSieveDensity (u : ℕ) : ArithmeticFunction ℝ where
  toFun d := (goldbachSieveRootCount u d : ℝ) / (d : ℝ)
  map_zero' := by simp

@[simp] theorem goldbachSieveDensity_apply (u d : ℕ) :
    goldbachSieveDensity u d = (goldbachSieveRootCount u d : ℝ) / (d : ℝ) := rfl

/-- The finite local density has exactly the multiplicativity required by a sieve. -/
theorem goldbachSieveDensity_isMultiplicative (u : ℕ) :
    (goldbachSieveDensity u).IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [goldbachSieveDensity_apply, goldbachSieveRootCount_mul u a b hab,
      Nat.cast_mul, mul_div_mul_comm]

/-- The local density at a prime is `1/p` or `2/p`. -/
theorem goldbachSieveDensity_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveDensity u p = if p ∣ u then 1 / (p : ℝ) else 2 / (p : ℝ) := by
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_prime u p hp]
  split_ifs <;> norm_num

/-- All prime local root densities are positive. -/
theorem goldbachSieveDensity_prime_pos (u p : ℕ) (hp : p.Prime) :
    0 < goldbachSieveDensity u p := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

/-- At odd primes the sieve is nondegenerate. At two, this requires an even target. -/
theorem goldbachSieveDensity_prime_lt_one (u p : ℕ) (hp : p.Prime)
    (hparity : p = 2 → 2 ∣ u) : goldbachSieveDensity u p < 1 := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h
  · rw [div_lt_one hpR]
    exact_mod_cast hp.one_lt
  · have hp2 : 2 < p := by
      have := hp.two_le
      by_contra hnot
      have heq : p = 2 := by omega
      exact h (heq ▸ hparity heq)
    rw [div_lt_one hpR]
    exact_mod_cast hp2

end Problem337

end

end OAI

/-! A harmonic lower bound for the Selberg normalizer by grouping multiples
of each marked prime according to their radical. No prime distribution input. -/
namespace CommonOrder.Sift
open Finset
open scoped Classical
noncomputable section

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def massTerm (d : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹

lemma term_nn (d : ℕ) : 0 ≤ massTerm d := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt : (1:ℝ) < p)).le)

lemma fiber (T : Finset ℕ) (d : ℕ)
    (ht : ∀ n ∈ T, n ≠ 0 ∧ rad n = d) :
    (∑ n ∈ T, (n:ℝ)⁻¹) ≤ massTerm d := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n:ℝ)⁻¹,by simp⟩, by
    intro x y
    simp [mul_comm]⟩
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) hf d.primeFactors).2
  have eq : d.primeFactors.filter Nat.Prime = d.primeFactors :=
    filter_true_of_mem fun _ h => Nat.prime_of_mem_primeFactors h
  rw [eq] at hs
  have hv (n : ℕ) (hn : n ∈ T) : d * (n/d) = n := by
    rw [←(ht n hn).2]
    exact Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd _)
  let g : T → Nat.factoredNumbers d.primeFactors := fun n => ⟨n.val/d, by
    rw [Nat.mem_factoredNumbers']
    intro p pp h
    have hd : p ∣ n.val := (dvd_mul_of_dvd_right h d).trans (dvd_of_eq (hv n.val n.property))
    have he : d.primeFactors = n.val.primeFactors := by
      rw [←(ht n.val n.property).2,rad,Nat.primeFactors_prod_primeFactors]
    rw [he]
    exact Nat.mem_primeFactors.mpr ⟨pp,hd,(ht n.val n.property).1⟩⟩
  have inj : Function.Injective g := by
    intro a b e
    have e' : a.val/d = b.val/d := congrArg Subtype.val e
    exact Subtype.ext ((hv _ a.property).symm.trans ((congrArg (d * ·) e').trans (hv _ b.property)))
  let G : T ↪ Nat.factoredNumbers d.primeFactors := ⟨g,inj⟩
  have low := hs.summable.sum_le_tsum (T.attach.map G) (by
    intro m _
    change (0:ℝ) ≤ (m.val:ℝ)⁻¹
    positivity)
  rw [hs.tsum_eq, sum_map] at low
  unfold massTerm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [←sum_attach T (fun n => (n:ℝ)⁻¹),mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  change (n.val:ℝ)⁻¹ = (d:ℝ)⁻¹ * ((n.val/d:ℕ):ℝ)⁻¹
  rw [←mul_inv,←Nat.cast_mul,hv n.val n.property]

def universeD (z : ℕ) := (primorial z).divisors.filter (· ≤ z)

lemma rad_mem {n z : ℕ} (hn : 0 < n) (hz : n ≤ z) :
    rad n ∈ universeD z := by
  apply mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨?_,primorial_ne_zero _⟩,
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)).trans hz⟩
  apply (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _)).mpr
  rw [primeFactors_primorial]
  intro p hp
  obtain ⟨pr,h,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn h).trans hz,pr⟩

lemma harmonic_slice {l J z : ℕ} (hl : l = 1 ∨ l.Prime) (hb : l*J ≤ z) :
    (l:ℝ)⁻¹ * (∑ n ∈ Icc 1 J, (n:ℝ)⁻¹) ≤
      ∑ d ∈ universeD z, if l ∣ d then massTerm d else 0 := by
  have lp : 0 < l := hl.elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos
  let T := (Icc 1 J).image (l * ·)
  have elems : ∀ n ∈ T, 0 < n ∧ n ≤ z ∧ l ∣ n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨u,v⟩ := mem_Icc.mp hi
    exact ⟨Nat.mul_pos lp u,(Nat.mul_le_mul_left l v).trans hb,dvd_mul_right _ _⟩
  have maps : ∀ n ∈ T, rad n ∈ universeD z := fun n hn =>
    rad_mem (elems n hn).1 (elems n hn).2.1
  calc
    _ = ∑ n ∈ T, (n:ℝ)⁻¹ := by
      unfold T
      rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_left lp he),mul_sum]
      simp only [Nat.cast_mul,mul_inv]
    _ ≤ _ := by
      rw [←sum_fiberwise_of_maps_to maps (fun n => (n:ℝ)⁻¹)]
      apply sum_le_sum
      intro d _
      split_ifs with hd
      · apply fiber
        intro n h
        obtain ⟨hn,h⟩ := mem_filter.mp h
        exact ⟨(elems n hn).1.ne',h⟩
      · apply le_of_eq
        apply sum_eq_zero
        intro n h
        obtain ⟨hn,rfl⟩ := mem_filter.mp h
        exfalso
        apply hd
        rcases hl with rfl | pl
        · exact one_dvd _
        exact dvd_prod_of_mem (fun b => b) (Nat.mem_primeFactors.mpr
          ⟨pl,(elems n hn).2.2,(elems n hn).1.ne'⟩)
end
end CommonOrder.Sift

/-! Sieve primes in the progression x = 1 + q n. The choice of u makes
x(u-x) vanish in one class at ordinary primes and two at the marked primes. -/
namespace CommonOrder.Sift
open OAI.Problem337 Finset
open scoped Classical
noncomputable section

def value (q n : ℕ) := q*n+1
def score (q u n : ℕ) := value q n * (u-value q n)

def sieve (q u z M : ℕ) (hu : 2 ∣ u) : BoundingSieve :=
  PrimePairSieve.imageSieve (range M) (score q u) (primorial z) (squarefree_primorial z)
    (goldbachSieveDensity u) (goldbachSieveDensity_isMultiplicative u)
    (fun p hp _ => goldbachSieveDensity_prime_pos u p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one u p hp (fun _ => hu))

variable {q u z M : ℕ} {I : Finset ℕ}

lemma rootcount (u d : ℕ) [NeZero d] :
    goldbachSieveRootCount u d =
      (univ.filter (fun x : ZMod d => x * ((u : ZMod d) - x) = 0)).card := by
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma rem_bound (hu : 2 ∣ u) (hbig : q*M+1 ≤ u) (hc : q.Coprime (primorial z))
    (d : ℕ) (hd : d ∣ primorial z) : |(sieve q u z M hu).rem d| ≤ (d:ℝ) := by
  let : NeZero d := ⟨ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hd⟩
  let e : Equiv.Perm (ZMod d) :=
    (Units.mulLeft (ZMod.unitOfCoprime q (hc.of_dvd_right hd))).trans (Equiv.addRight 1)
  let T := univ.filter (fun n : ZMod d => e n * ((u : ZMod d) - e n) = 0)
  have tc : T.card = goldbachSieveRootCount u d := by
    rw [rootcount]
    exact card_equiv e (fun i => by simp only [T,mem_filter,mem_univ,true_and])
  have hset : (range M).filter (fun n => d ∣ score q u n) =
      (range M).filter (fun n : ℕ => (n:ZMod d) ∈ T) := by
    apply filter_congr
    intro i hi
    have h : value q i ≤ u := (Nat.succ_le_succ
      (Nat.mul_le_mul_left q (mem_range.mp hi).le)).trans hbig
    have he : e (i:ZMod d) = ((value q i:ℕ):ZMod d) := by
      unfold value
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rfl
    simp only [T,mem_filter,mem_univ,true_and,he,score,← ZMod.natCast_eq_zero_iff _ d,
      Nat.cast_mul,Nat.cast_sub h]
  have hb := abs_card_range_zmod_mem_sub M T
  have td : (T.card:ℝ) ≤ d := by
    exact_mod_cast (card_le_univ T).trans_eq (ZMod.card d)
  unfold sieve BoundingSieve.rem
  rw [PrimePairSieve.imageSieve_multSum,hset]
  change |(_ : ℝ) - goldbachSieveDensity u d * ((range M).card:ℝ)| ≤ _
  rw [goldbachSieveDensity_apply,←tc,card_range,div_mul_eq_mul_div,mul_comm (T.card:ℝ)]
  exact hb.trans td

lemma density_bound (u d : ℕ) (hs : Squarefree d) :
    (goldbachSieveDensity u d)⁻¹ ≤ (d:ℝ) := by
  have h : (1:ℝ) ≤ goldbachSieveRootCount u d := by
    rw [goldbachSieveRootCount_squarefree u d hs]
    exact_mod_cast Finset.one_le_prod' (fun p (_ : p ∈ d.primeFactors) =>
      show 1 ≤ (if p ∣ u then (1:ℕ) else 2) by split <;> decide)
  rw [goldbachSieveDensity_apply,inv_div]
  exact div_le_self (by positivity) h

lemma finite_sieve (hu : 2 ∣ u) (hbig : q*M+1 ≤ u) (hc : q.Coprime (primorial z))
    (hz : 1 ≤ z) :
    (( (range M).filter (fun n => (primorial z).Coprime (score q u n))).card:ℝ) ≤
    (M:ℝ)/SelbergOptimal.normalizer (sieve q u z M hu) z + (z:ℝ)^6 := by
  let s := sieve q u z M hu
  let w := SelbergOptimal.optimalWeight s z
  have hr : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ (a:ℝ)*b := by
    intro a ha b hb
    have dv := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    exact (rem_bound hu hbig hc _ dv).trans (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
  have hw : ∑ a ∈ s.prodPrimes.divisors, |w a| * (a:ℝ) ≤ (z:ℝ)^3 := by
    let D := s.prodPrimes.divisors.filter (· ≤ z)
    have hc' : D.card ≤ z := by
      have sub : D ⊆ Icc 1 z := by
        intro i hi
        obtain ⟨hd,hi⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hi⟩
      simpa using card_le_card sub
    calc
      _ = ∑ a ∈ D, |w a| * (a:ℝ) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro a ha hn
        have lt : z < a := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨ha,h⟩)
        rw [show w a = 0 from SelbergOptimal.optimalWeight_eq_zero_of_lt _ lt,abs_zero,zero_mul]
      _ ≤ ∑ _ ∈ D, (z:ℝ)^2 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hd,le⟩ := mem_filter.mp ha
        have h1 : |w a| ≤ (a:ℝ) := (SelbergOptimal.abs_optimalWeight_le s hz
          (Nat.dvd_of_mem_divisors hd)).trans (density_bound u a
            (s.squarefree_of_mem_divisors_prodPrimes hd))
        have h2 : (a:ℝ) ≤ z := by exact_mod_cast le
        rw [sq]
        exact mul_le_mul (h1.trans h2) h2 (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
  have he := SelbergError.errSum_lambdaSquared_le_sq s w (fun n => (n:ℝ)) hr
  have hh := (SelbergOptimal.siftedSum_le s hz).trans (add_le_add le_rfl
    (he.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hw 2)))
  have hm : s.totalMass = (M:ℝ) := by simp [s,sieve,PrimePairSieve.imageSieve]
  rw [hm,←pow_mul] at hh
  have sv : s.siftedSum = (((range M).filter
      (fun n => (primorial z).Coprime (score q u n))).card:ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [sv] at hh
  exact hh

end
end CommonOrder.Sift

namespace CommonOrder.Sift
open OAI.Problem337 Finset
open scoped Classical
noncomputable section

def benefit (I : Finset ℕ) : ℝ := 1 + ∑ p ∈ I, (p:ℝ)⁻¹

lemma benefit_pos (I : Finset ℕ) : 0 < benefit I :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => by positivity)

variable {I : Finset ℕ} {z u J d : ℕ}

lemma root_lower (hs : Squarefree d) (hi : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u) :
    1 + (I.filter (· ∣ d)).card ≤ goldbachSieveRootCount u d := by
  let A := I.filter (· ∣ d)
  have sub : A ⊆ d.primeFactors := by
    intro p h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hi _ h).1,hp,hs.ne_zero⟩
  rw [goldbachSieveRootCount_squarefree _ _ hs]
  calc
    _ ≤ 2^A.card := by
      rw [add_comm]
      exact Nat.lt_two_pow_self
    _ = ∏ p ∈ A, if p ∣ u then (1:ℕ) else 2 := by
      rw [← Finset.prod_const]
      apply prod_congr rfl
      intro p hp
      rw [if_neg (hi _ (mem_filter.mp hp).1).2]
    _ ≤ _ := by
      rw [←prod_sdiff sub]
      exact Nat.le_mul_of_pos_left _ (prod_pos fun _ _ => by split <;> decide)

lemma term_lower (s : BoundingSieve) (hν : s.nu = goldbachSieveDensity u)
    (hs : Squarefree d) (hu : 2 ∣ u) (hi : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u) :
    massTerm d + (∑ l ∈ I, if l ∣ d then massTerm d else 0) ≤ s.selbergTerms d := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,←one_add_mul]
  rw [BoundingSieve.selbergTerms_apply,hν,goldbachSieveDensity_apply,div_eq_mul_inv]
  unfold massTerm
  rw [← mul_assoc]
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast root_lower hs hi
  · apply prod_le_prod
    · intro p hp
      have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le)
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      rw [←one_div (1 - (p:ℝ)⁻¹),←one_div (1 - goldbachSieveDensity u p)]
      apply one_div_le_one_div_of_le (sub_pos.mpr
        (goldbachSieveDensity_prime_lt_one u p pp (fun _ => hu)))
      apply sub_le_sub_left
      rw [goldbachSieveDensity_prime _ _ pp]
      split_ifs
      · simp
      · simpa [one_div] using (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) (Nat.cast_nonneg p))
  · apply prod_nonneg
    intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le)
  · positivity

lemma denominator (s : BoundingSieve) (hP : s.prodPrimes = primorial z)
    (hν : s.nu = goldbachSieveDensity u)
    (hu : 2 ∣ u) (hi : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u)
    (hj : J ≤ z) (hm : ∀ l ∈ I, l*J ≤ z) :
    benefit I * (∑ n ∈ Icc 1 J, (n:ℝ)⁻¹) ≤ SelbergOptimal.normalizer s z := by
  unfold SelbergOptimal.normalizer
  rw [hP,←sum_filter]
  refine le_trans ?_ (sum_le_sum (s:=universeD z) fun d hd =>
    term_lower s hν ((squarefree_primorial z).squarefree_of_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) hu hi)
  rw [sum_add_distrib,sum_comm (s:=universeD z) (t:=I),benefit,add_mul,sum_mul]
  apply add_le_add
  · simpa using harmonic_slice (l:=1) (.inl rfl) (by simpa using hj : 1*J ≤ z)
  · exact sum_le_sum fun l hl => harmonic_slice (.inr (hi l hl).1) (hm l hl)
end
end CommonOrder.Sift

/-! An unconditional common sieve estimate for two exceptional sets.
q = 1 handles missed marks. I = ∅ handles the central prime interval. -/
namespace CommonOrder.Sift
open Finset OAI.Problem337
open scoped Classical
noncomputable section

variable {q X z M J u p : ℕ} {I : Finset ℕ}

def pattern (I : Finset ℕ) (u z : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ≤ z → Nat.ModEq r u (if r ∈ I then 1 else 0)

lemma choose_pattern (I : Finset ℕ) (z A : ℕ) : ∃ u ≥ A, pattern I u z := by
  have hp (p : ℕ) (h : p ∈ Nat.primesLE z) := (Nat.mem_primesLE.mp h).2
  obtain ⟨m,h⟩ := Nat.chineseRemainderOfFinset (fun r => if r ∈ I then 1 else 0)
    id (Nat.primesLE z) (fun p h => (hp p h).ne_zero)
    (fun p ph r rh ne => (Nat.coprime_primes (hp p ph) (hp r rh)).mpr ne)
  refine ⟨m + primorial z*A, le_trans (Nat.le_mul_of_pos_left _ (primorial_pos _))
    (Nat.le_add_left _ _), ?_⟩
  intro r pr le
  have hd := dvd_mul_of_dvd_left (pr.dvd_primorial_iff.mpr le) A
  have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_left m
  rw [add_zero] at he
  exact he.trans (h r (Nat.mem_primesLE.mpr ⟨le,pr⟩))

lemma sieve_survivor (ht : pattern I u z) (hp : p.Prime) (h : z < p) (hb : p ≤ u)
    (hm : missed I p) : (primorial z).Coprime (p*(u-p)) := by
  apply Nat.coprime_of_dvd
  intro r pr hd bad
  have hz := pr.dvd_primorial_iff.mp hd
  have ne : ¬ r ∣ p := (pr.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes pr hp).mpr (by omega)))
  have he := (Nat.modEq_iff_dvd' hb).mpr ((pr.dvd_mul.mp bad).resolve_left ne)
  have ha := he.trans (ht r pr hz)
  split_ifs at ha with hi
  · exact hm ⟨r,hi,(Nat.modEq_iff_dvd' hp.one_le).mp ha.symm⟩
  · exact ne (Nat.modEq_zero_iff_dvd.mp ha)

lemma count_cover (ht : pattern I u z) (hq : 0 < q) (hb : q*M+1 ≤ u)
    (hm : X/q < M) :
    (sample X (fun p => marked q p ∧ missed I p)).card ≤
      z + ((range M).filter fun n => (primorial z).Coprime (score q u n)).card := by
  let T := (range M).filter fun n => (primorial z).Coprime (score q u n)
  have sub : sample X (fun p => marked q p ∧ missed I p) ⊆
      Icc 1 z ∪ T.image (value q) := by
    intro p hp
    simp only [sample,mem_filter] at hp
    obtain ⟨hx,pr,hd,miss⟩ := hp
    rcases le_or_gt p z with small|large
    · exact mem_union_left _ (mem_Icc.mpr ⟨pr.one_le,small⟩)
    obtain ⟨n,hn⟩ := hd
    have he : value q n = p := by unfold value;have := pr.pos;omega
    have hle : n < M := by
      apply lt_of_le_of_lt _ hm
      rw [Nat.le_div_iff_mul_le hq,mul_comm,←hn]
      exact (Nat.sub_le p 1).trans (Nat.lt_succ_iff.mp (mem_range.mp hx))
    have up : p ≤ u := by
      rw [←he]
      exact (Nat.succ_le_succ (Nat.mul_le_mul_left q hle.le)).trans hb
    refine mem_union_right _ (mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hle,?_⟩,he⟩)
    rw [score,he]
    exact sieve_survivor ht pr large up miss
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  simpa [T] using h1.trans (Nat.add_le_add_left card_image_le _)

lemma sieve_count (hz : 2 ≤ z) (hq : 0 < q) (hc : q.Coprime (primorial z))
    (hj : J ≤ z) (hJ : 0 < J)
    (hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧ l*J ≤ z) :
    ((sample X (fun p => marked q p ∧ missed I p)).card:ℝ) ≤
      z + (((X/q+1:ℕ):ℝ)/(benefit I*(∑ n ∈ Icc 1 J, (n:ℝ)⁻¹)) + (z:ℝ)^6) := by
  let M := X/q+1
  obtain ⟨u,hb,ht⟩ := choose_pattern I z (q*M+1)
  have hu : 2 ∣ u := by
    have ne : 2 ∉ I := fun h => (lt_irrefl 2) (hi 2 h).2.1
    exact Nat.modEq_zero_iff_dvd.mp (by simpa only [if_neg ne] using ht 2 Nat.prime_two hz)
  have hx : ∀ l ∈ I, Nat.Prime l ∧ ¬l ∣ u := by
    intro l hl
    have h := hi _ hl
    have ht' := ht l h.1 ((Nat.le_mul_of_pos_right l hJ).trans h.2.2)
    rw [if_pos hl] at ht'
    exact ⟨h.1, fun hd => h.1.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      (ht'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))⟩
  have hp : 0 < ∑ n ∈ Icc 1 J, (n:ℝ)⁻¹ :=
    sum_pos (fun i h => inv_pos.mpr (by exact_mod_cast (mem_Icc.mp h).1 : (0:ℝ) < i))
      ⟨1,mem_Icc.mpr ⟨le_rfl,hJ⟩⟩
  apply le_trans (b:= (z:ℝ) + (((range M).filter fun n =>
      (primorial z).Coprime (score q u n)).card:ℝ))
  · exact_mod_cast count_cover ht hq hb (Nat.lt_succ_self (X/q))
  refine add_le_add le_rfl ((finite_sieve hu hb hc (by omega)).trans
    (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (benefit_pos I) hp) ?_) le_rfl))
  exact denominator (sieve q u z M hu) rfl rfl hu hx hj fun l h => (hi _ h).2.2
end
end CommonOrder.Sift

/-! Elementary scale calculations for the sieve. -/
namespace CommonOrder.Grid
open Finset
noncomputable section

lemma harmonic_B (j : ℕ) : (j:ℝ) ≤ ∑ n ∈ Icc 1 (B j), (n:ℝ)⁻¹ := by
  have h := log_add_one_le_harmonic (B j)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans ?_ h
  refine le_trans ?_ (Real.log_le_log (show (0:ℝ) < B j by exact_mod_cast B_pos j)
    (by exact_mod_cast Nat.le_succ (B j) : (B j:ℝ) ≤ ((B j+1:ℕ):ℝ)))
  rw [log_B]
  nlinarith [Real.log_two_gt_d9]

lemma pi_grid {k X : ℕ} (x : InRange k X) (hk : 1 ≤ k) :
    (X:ℝ) ≤ 32768*(k:ℝ)^2*(X.primeCounting:ℝ) := by
  have pos := (B_pos _).trans_le x.1
  let a := Nat.log 256 X
  have h1 : B a ≤ X := Nat.pow_log_le_self _ pos.ne'
  have h2 : X < B (a+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ha : 2*k^2 < a+1 := B_mono.lt_iff_lt.mp (x.1.trans_lt h2)
  have hu : a ≤ 8*k^2 := by
    have hb : a < 2*(k+1)^2 := B_mono.lt_iff_lt.mp (h1.trans_lt x.2)
    nlinarith
  have al : 1 ≤ a := by nlinarith
  have ap : (0:ℝ) < a := by exact_mod_cast al
  have low := (div_le_iff₀ (by positivity : (0:ℝ) < 16*a)).mp (count_low a al)
  rw [B_succ] at h2
  have x' : (X:ℝ) ≤ B a*256 := by exact_mod_cast h2.le
  have hp : ((B a).primeCounting:ℝ) ≤ X.primeCounting := by
    exact_mod_cast Nat.monotone_primeCounting h1
  have high : (a:ℝ) ≤ 8*(k:ℝ)^2 := by exact_mod_cast hu
  linarith only [x',low,mul_le_mul hp high ap.le (Nat.cast_nonneg _)]

lemma room_for_error {k X q j : ℕ} (x : InRange k X) (h : q^2 ≤ B (3*k^2))
    (hj : 64*j ≤ k^2) : q * (B j)^16 ≤ X := by
  have hpow : (B j)^16 = B (16*j) := by unfold B;rw [mul_comm 16 j,pow_mul]
  rw [hpow]
  apply le_trans _ x.1
  have hp : (q * B (16*j))^2 ≤ (B (2*k^2))^2 := by
    rw [mul_pow]
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [sq (B (16*j)),sq (B (2*k^2)),←B_add,←B_add,←B_add]
    exact B_mono.monotone (by omega)
  unfold start
  nlinarith

lemma scalar_budget {X q z J j M : ℕ} {s b H : ℝ}
    (hq : 0 < q) (hj : 1 ≤ j) (hjJ : j ≤ J) (hz : z = J^2)
    (budget : q * J^16 ≤ X) (hm : q*M ≤ 2*X)
    (hb : 0 < b) (hub : b ≤ (J:ℝ)^2) (hh : (j:ℝ) ≤ H)
    (count : s ≤ (z:ℝ)+((M:ℝ)/(b*H)+(z:ℝ)^6)) :
    s * ((q:ℝ)*b*j) ≤ 4*X := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have hp := jp.trans_le hh
  have jl : (j:ℝ) ≤ J := by exact_mod_cast hjJ
  have Jp : (1:ℝ) ≤ J := by exact_mod_cast hj.trans hjJ
  have bud : (q:ℝ)*J^16 ≤ X := by exact_mod_cast budget
  have hmass : (q:ℝ)*M ≤ 2*X := by exact_mod_cast hm
  have e1 : (z:ℝ)^6 * ((q:ℝ)*b*j) ≤ X := by
    rw [hz,Nat.cast_pow]
    calc
      _ ≤ ((J:ℝ)^2)^6 * ((q:ℝ)*(J:ℝ)^2*J) := by gcongr
      _ = (q:ℝ)*J^15 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Jp (by decide : 15 ≤ 16)) qp.le).trans bud
  have e0 : (z:ℝ) * ((q:ℝ)*b*j) ≤ X := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) e1
    simpa only [pow_one] using pow_le_pow_right₀ (by
      rw [hz,Nat.cast_pow];exact one_le_pow₀ Jp : 1 ≤ (z:ℝ)) (by decide : 1 ≤ 6)
  have e2 : (M:ℝ)/(b*H) * ((q:ℝ)*b*j) ≤ 2*X := by
    calc
      _ ≤ (M:ℝ)/(b*H)*((q:ℝ)*b*H) := by gcongr
      _ = (q:ℝ)*M := by field_simp
      _ ≤ _ := hmass
  linarith only [e0,e1,e2,mul_le_mul_of_nonneg_right count (show 0 ≤ (q:ℝ)*b*j by positivity)]

end
end CommonOrder.Grid

namespace CommonOrder.Grid
open Finset Sift
open scoped Classical
noncomputable section

variable {k X q j d : ℕ} {I : Finset ℕ}

lemma small_benefit (hj : 1 ≤ j) (hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧ l ≤ B j) :
    benefit I ≤ (B j:ℝ)^2 := by
  have sub : I ⊆ Icc 1 (B j) := fun l h =>
    mem_Icc.mpr ⟨(hi _ h).1.one_le,(hi _ h).2.2⟩
  have hcard : I.card ≤ B j := by simpa using card_le_card sub
  have h : (2:ℝ) ≤ B j := by
    exact_mod_cast (show 2 ≤ B 1 by decide).trans (B_mono.monotone hj)
  unfold benefit
  calc
    _ ≤ 1 + ∑ _ ∈ I, (1:ℝ) := by
      apply add_le_add le_rfl
      exact sum_le_sum fun i u => (inv_lt_one_of_one_lt₀ (by exact_mod_cast
        (hi _ u).1.one_lt : (1:ℝ) < i)).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      nlinarith [show (I.card:ℝ) ≤ B j by exact_mod_cast hcard]

def C₀ : ℝ := 16777216
lemma C₀_pos : 0 < C₀ := by norm_num [C₀]

lemma bound_share (x : InRange k X) (hk : 64 ≤ k) (hj : j = k^2 / 64)
    (hq : 0 < q) (h : q^2 ≤ B (3*k^2)) (hc : q.Coprime (primorial ((B j)^2)))
    (hi : ∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧ l ≤ B j) :
    share X (fun p => marked q p ∧ missed I p) ≤ C₀/((q:ℝ)*benefit I) := by
  have hj1 : 1 ≤ j := by rw [hj]; exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by nlinarith)
  have hj2 : 64*j ≤ k^2 := hj.symm ▸ Nat.mul_div_le (k^2) 64
  have hj3 : k^2 ≤ 128*j := by omega
  have hjJ : j ≤ B j := B_mono.id_le j
  have jp : (0:ℝ) < j := by exact_mod_cast hj1
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have bp := benefit_pos I
  have hJ : 2 ≤ B j := (show 2 ≤ B 1 by decide).trans (B_mono.monotone hj1)
  have hz : 2 ≤ B j ^ 2 := by nlinarith
  have bud := room_for_error x h hj2
  have he : q ≤ X := (Nat.le_mul_of_pos_right q (by have := B_pos j;positivity)).trans bud
  have hm : q*(X/q+1) ≤ 2*X := by rw [mul_add,mul_one];have := Nat.mul_div_le X q;omega
  have count := sieve_count (X:=X) (I:=I) hz hq hc (by nlinarith : B j ≤ B j^2) (B_pos j)
    (fun l hl => ⟨(hi l hl).1,(hi l hl).2.1,by
      rw [sq];exact Nat.mul_le_mul_right _ (hi l hl).2.2⟩)
  have hsum := scalar_budget hq hj1 hjJ rfl bud hm bp (small_benefit hj1 hi) (harmonic_B j) count
  have hp := pi_grid x (by omega)
  have hπ : 0 < (X.primeCounting:ℝ) := by
    have hx : 1 < X := lt_of_lt_of_le (show 1 < start k by
      change B 0 < B (2*k^2);exact B_mono (by positivity)) x.1
    exact_mod_cast Nat.pos_of_ne_zero (mt Nat.primeCounting_eq_zero_iff.mp hx.not_ge)
  unfold share
  rw [div_le_div_iff₀ hπ (by positivity)]
  apply le_of_mul_le_mul_right _ jp
  have kt : (k:ℝ)^2 ≤ 128*j := by exact_mod_cast hj3
  unfold C₀
  linarith only [hsum,hp,mul_le_mul_of_nonneg_right kt hπ.le]

theorem central (x : InRange k X) (hk : 64 ≤ k) : Central k X C₀ := by
  intro q hq h1 h2
  let j := k^2 / 64
  have hj : 64*j ≤ k^2 := Nat.mul_div_le _ _
  have l : (B j)^2 < q := by
    by_contra! h
    have lt : ((B j)^2)^2 < B (k^2) := by
      rw [sq (B j),← B_add,sq (B (j+j)),←B_add]
      apply B_mono
      have h0 : 0 < k^2 := by positivity
      omega
    exact lt.not_ge (h1.trans (Nat.pow_le_pow_left h _))
  have hc : q.Coprime (primorial ((B j)^2)) := hq.coprime_iff_not_dvd.mpr
    (mt hq.dvd_primorial_iff.mp l.not_ge)
  have w := bound_share (I:=∅) x hk rfl hq.pos h2 hc (by simp)
  have he : (fun p => marked q p ∧ missed ∅ p) = marked q := by funext p;simp [missed]
  rw [he] at w
  simpa [benefit,div_eq_mul_inv] using w

theorem absence (x : InRange k X) (hk : 64 ≤ k) (hd : 64*d ≤ k)
    (hl : 1 ≤ d) :
    share X (missed (P k (d*k))) ≤ C₀ / (1 + (S (d*k)-S k)) := by
  let j := k^2 / 64
  have m : d*k ≤ j := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    nlinarith [Nat.mul_le_mul_right k hd]
  have ai : ∀ l ∈ P k (d*k), Nat.Prime l ∧ 2 < l ∧ l ≤ B j := by
    intro l hh
    obtain ⟨pr,a,b⟩ := mem_P.mp hh
    exact ⟨pr, ((show 2 ≤ B 1 by decide).trans
      (B_mono.monotone (by omega : 1 ≤ k))).trans_lt a,b.trans (B_mono.monotone m)⟩
  have w := bound_share (q:=1) x hk (show j = _ from rfl) Nat.one_pos
    (by rw [one_pow];exact B_pos _) (Nat.coprime_one_left _) ai
  have he : (fun p => marked 1 p ∧ missed (P k (d*k)) p) = missed (P k (d*k)) :=
    by funext p;simp [marked]
  have le : k ≤ d*k := Nat.le_mul_of_pos_left _ hl
  rw [he,Nat.cast_one,one_mul,benefit] at w
  rw [←total le]
  simpa only [one_div] using w
end
end CommonOrder.Grid

namespace CommonOrder
open Finset
noncomputable section

namespace Grid
variable {k d X l t : ℕ} {R : ℝ}

def headroom (X l t : ℕ) : Prop :=
  (l^2 * t * (Nat.log 2 X + 1)^3)^2 ≤ X

lemma room_log (x : InRange k X) (hk : 64 ≤ k) :
    (Nat.log 2 X + 1)^3 ≤ B k * B k := by
  have xhi := x.2
  rw [start,B_two] at xhi
  have hx := (B_pos _).trans_le x.1
  have low : 2^Nat.log 2 X ≤ X := Nat.pow_log_le_self _ hx.ne'
  have le : Nat.log 2 X < 8*(2*(k+1)^2) := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp (low.trans_lt xhi)
  have l : Nat.log 2 X + 1 ≤ 64*k^2 := by nlinarith
  have sqk : 64 ≤ k^2 := by nlinarith
  have l2 : 64*k^2 ≤ k^4 := by nlinarith [Nat.mul_le_mul_right (k^2) sqk]
  calc
    _ ≤ (k^4)^3 := Nat.pow_le_pow_left (l.trans l2) _
    _ = k^12 := by ring
    _ ≤ k^16 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = k^8*k^8 := by ring
    _ ≤ _ := Nat.mul_le_mul (polynomial k) (polynomial k)

lemma radical_room (x : InRange k X) (hk : 64 ≤ k) (r : Room k (2*d))
    (hl : l ∈ P k (d*k)) (ht : t ≤ B (lo k (2*d))) :
    headroom X l t := by
  have hlb := (mem_P.mp hl).2.2
  have he : d*k+d*k+lo k (2*d)+(k+k) ≤ k^2 := by
    have hen : 2 ≤ 2*d := r.two
    nlinarith [r.split,Nat.mul_le_mul_right k hen]
  have hu : l^2*t*(Nat.log 2 X+1)^3 ≤ B (k^2) := by
    rw [sq l]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlb hlb) ht) (room_log x hk))
    rw [←B_add,←B_add,←B_add,←B_add]
    exact B_mono.monotone he
  exact (Nat.pow_le_pow_left hu 2).trans (by
    rw [sq (B (k^2)),←B_add,←two_mul]
    exact x.1)

def cost (k : ℕ) : ℝ := 32768*(k:ℝ)^2

lemma cost_main (r : Room k d) (hr : 0 ≤ R) (h : 4718592*R ≤ k) :
    R * (cost k * (2*((8*k^2:ℕ):ℝ)) * tail (P k (d*k)) * harm (B (lo k d))) ≤ 1 := by
  have p : (0:ℝ) < B k := by exact_mod_cast B_pos _
  have pk : 1 ≤ (k:ℝ) := by
    exact_mod_cast (by have := r.positive;omega : 1 ≤ k)
  have hm : harm (B (lo k d)) ≤ ((8*k^2:ℕ):ℝ)+1 :=
    (harm_mono r.Y_low.le).trans (harm_power (8*k^2))
  have tn := tail_price (I:=P k (d*k)) (B_pos k) (fun _ h => (mem_P.mp h).2.1)
  have hn : 0 ≤ harm (B (lo k d)) := by unfold harm;exact sum_nonneg fun _ _ => by positivity
  have ub : (k:ℝ)^7 ≤ B k := by
    exact_mod_cast (Nat.pow_le_pow_right (by have := r.positive;omega : 0<k)
      (by decide : 7 ≤ 8)).trans (polynomial k)
  unfold cost
  calc
    _ ≤ R * ((32768*(k:ℝ)^2*(2*((8*k^2:ℕ):ℝ))) * (1/(B k:ℝ)) * (((8*k^2:ℕ):ℝ)+1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hr
      exact mul_le_mul (mul_le_mul_of_nonneg_left tn (by positivity)) hm hn (by positivity)
    _ ≤ 1 := by
      push_cast
      field_simp
      have h2 : (8:ℝ)*k^2+1 ≤ 9*(k:ℝ)^2 := by nlinarith [pk]
      linarith only [ub,mul_le_mul_of_nonneg_left h2 (show 0 ≤ R*(k:ℝ)^4 by positivity),
        mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ)^6 by positivity)]

end Grid
end
end CommonOrder

namespace CommonOrder.Grid
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {k d X : ℕ} {R : ℝ}

lemma middle_upper (x : InRange k X) (hk : 64 ≤ k) (r : Room k d) :
    share X (middle X (B (lo k d))) ≤ C₀ * (plan k d C₀).middleSum X := by
  apply le_trans (middle_cost X _ (B_pos _))
  change _ ≤ C₀ * ∑ q ∈ midMarks X (B (lo k d)), (1:ℝ)/q
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨pr,lq,uq⟩ := mem_P.mp (r.mid_subset x hq)
  apply central x hk q pr
  · rw [sq q]
    refine le_trans ?_ (Nat.mul_le_mul lq.le lq.le)
    rw [←B_add,←two_mul]
    exact B_mono.monotone r.lower.2
  · rw [sq q]
    refine le_trans (Nat.mul_le_mul uq uq) ?_
    rw [←B_add,←two_mul]
    exact B_mono.monotone r.upper

/-- Both the missed and middle bounds hold without any field hypothesis. -/
theorem unconditional (hr : 1 ≤ R) :
    ∃ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ X, InRange k X →
      Room k d ∧ Room k (2*d) ∧ 64 ≤ k ∧
      R * share X (missed (P k (d*k))) ≤ 1 ∧
      R * share X (middle X (B (lo k (2*d)))) ≤ 1 ∧
      R * (cost k * (2*((8*k^2:ℕ):ℝ)) * tail (P k (d*k)) * harm (B (lo k (2*d)))) ≤ 1 := by
  have h0 : 0 ≤ R := zero_le_one.trans hr
  obtain ⟨N,hN⟩ := exists_nat_gt (64 * (R*C₀))
  have np : 0 < N := by exact_mod_cast (lt_trans (by have := C₀_pos;positivity : (0:ℝ) < 64*(R*C₀)) hN)
  let d := 2^N
  have hd : 2 ≤ d := by simpa using Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) np
  refine ⟨d,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp window
  filter_upwards [mass,eventually_ge_atTop n,eventually_ge_atTop (64*d+64),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4718592*R)),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (R*C₀*(512*(4*((2*d:ℕ):ℝ)+6))))] with k wm kn large hrk big
  intro X x
  have r : Room k d := ⟨hd,by omega⟩
  have r' : Room k (2*d) := ⟨by omega,by omega⟩
  have hk : 64 ≤ k := by omega
  refine ⟨r,r',hk,?_,?_,?_⟩
  · have a : (N:ℝ) ≤ 64*(S (d*k)-S k) := wm N
    have pn : 0 < 1 + (S (d*k)-S k) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    apply (mul_le_mul_of_nonneg_left (absence x hk (by omega : 64*d ≤ k) (by omega)) h0).trans
    rw [←mul_div_assoc,div_le_iff₀ pn]
    linarith
  · exact (mul_le_mul_of_nonneg_left (middle_upper x hk r') h0).trans
      (r'.bound_window x h0 C₀_pos.le (hn _ (kn.trans r'.lower.1)) big)
  · have hle : lo k (2*d) ≤ lo k d := by unfold lo;gcongr;nlinarith
    have wh := harm_mono (B_mono.monotone hle)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wh ?_) h0)
      (cost_main r h0 hrk)
    unfold cost tail
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

end
end CommonOrder.Grid

/-! A bound on the sum of reciprocal degrees. This version of the sieve
estimate contains no ord, splitting, or prime-ideal premise. -/
namespace CommonOrder.Grid
open Finset Filter
open scoped Classical
noncomputable section
variable {k d X l Y L : ℕ} {R : ℝ}

lemma price_sum (pl : l.Prime) (hy : Y < 2^L) :
    (∑ t ∈ Icc 2 Y, (1:ℝ)/(fieldDegree l t)) ≤
      2*((2*(L:ℝ))*(1/(l:ℝ)^2) * harm Y) := by
  let W := 2*(L:ℝ)*(1/(l:ℝ)^2)
  let f := fun t => (1:ℝ)/(fieldDegree l t:ℝ)
  have lp := pl.pos
  let T := Icc 2 Y
  let A := T.filter fun t => l ∣ t
  let B' := T.filter fun t => ¬l ∣ t
  have first : ∑ t ∈ A, f t ≤ W*harm Y := by
    let g := fun i : ℕ => l*(i+1)
    have inj : Function.Injective g := by
      intro i j he
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left lp he)
    have sub : A ⊆ (range Y).image g := by
      intro t ht
      obtain ⟨ht,hd⟩ := mem_filter.mp ht
      obtain ⟨j,rfl⟩ := hd
      obtain ⟨lo,up⟩ := mem_Icc.mp ht
      have jp := Nat.pos_of_mul_pos_left (by omega : 0 < l*j)
      have le := (Nat.le_mul_of_pos_left j lp).trans up
      exact mem_image.mpr ⟨j-1,mem_range.mpr (by omega),by unfold g;rw [Nat.sub_add_cancel jp]⟩
    have sm (j : ℕ) (hj : j ∈ range Y) : j+1 < 2^L := lt_of_le_of_lt (mem_range.mp hj : j+1 ≤ Y) hy
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=f) sub (by intros;unfold f;positivity))
    rw [sum_image inj.injOn,harm,mul_sum]
    apply sum_le_sum
    intro j hj
    unfold g f fieldDegree W
    rw [Nat.lcm_eq_right (dvd_mul_right _ _)]
    simpa only [Nat.cast_add,Nat.cast_one] using
      field_price' pl (show 0 < j+1 by omega) (sm j hj)
  have second : ∑ t ∈ B', f t ≤ W*harm Y := by
    have hsub : B' ⊆ Icc 1 Y := by
      intro t ht
      obtain ⟨lo,up⟩ := mem_Icc.mp (mem_filter.mp ht).1
      exact mem_Icc.mpr ⟨by omega,up⟩
    calc
      _ ≤ ∑ t ∈ B', W*(1/(t:ℝ)) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht,nd⟩ := mem_filter.mp ht
        obtain ⟨lo,up⟩ := mem_Icc.mp ht
        unfold f fieldDegree
        rw [(pl.coprime_iff_not_dvd.mpr nd).lcm_eq_mul]
        exact field_price' pl (by omega : 0 < t) (up.trans_lt hy)
      _ ≤ ∑ t ∈ Icc 1 Y, W*(1/(t:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros;unfold W;positivity)
      _ = W*harm Y := by
        rw [←mul_sum,harm,range_eq_Ico]
        have he := Finset.sum_Ico_add' (fun i : ℕ => 1/(i:ℝ)) 0 Y (c:=1)
        simp only [zero_add,Nat.cast_add,Nat.cast_one,Ico_add_one_right_eq_Icc] at he
        rw [he]
  change ∑ t ∈ T, f t ≤ 2*(W*harm Y)
  rw [←sum_filter_add_sum_filter_not T (fun t => l ∣ t),two_mul]
  exact add_le_add first second

lemma total_price (x : InRange k X) (r : Room k (2*d)) :
    (∑ l ∈ P k (d*k), ∑ t ∈ Icc 2 (B (lo k (2*d))), (X:ℝ)/(fieldDegree l t)) ≤
    X.primeCounting * (2*(cost k*(2*((8*k^2:ℕ):ℝ))*tail (P k (d*k))*harm (B (lo k (2*d))))) := by
  calc
    _ = (X:ℝ) * (∑ l ∈ P k (d*k), ∑ t ∈ Icc 2 (B (lo k (2*d))), (1:ℝ)/(fieldDegree l t)) := by
      simp only [mul_sum,mul_one_div]
    _ ≤ (X:ℝ) * ∑ l ∈ P k (d*k),
       2*((2*((8*k^2:ℕ):ℝ))*(1/(l:ℝ)^2)*harm (B (lo k (2*d)))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ hl =>
        price_sum (mem_P.mp hl).1 r.Y_low) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum,←sum_mul,←mul_sum]
      have le : (X:ℝ) ≤ cost k*X.primeCounting := pi_grid x (by have := r.positive;omega)
      apply le_trans (mul_le_mul_of_nonneg_right le (by unfold harm;positivity))
      unfold tail
      exact le_of_eq (by ring)
end
end CommonOrder.Grid

open CommonOrder CommonOrder.Grid Finset Filter
open scoped Classical

theorem OMA.solution : OMA.R_mo_185683_R1.H1 := by
  intro ε he
  let R := 1 + 4/ε
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have rp := zero_lt_one.trans_le hr
  obtain ⟨d,h⟩ := unconditional hr
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [slabs n] with X hx
  obtain ⟨k,hk,x⟩ := hx
  obtain ⟨r,r',big,a,b,c⟩ := hn k hk X x
  let I := P k (d*k)
  let Y := B (lo k (2*d))
  refine ⟨I,Y,?_,?_⟩
  · intro l hl
    obtain ⟨pl,lt,bl⟩ := r.marking l hl
    refine ⟨pl,lt,?_⟩
    intro t ht
    have ty := (mem_Icc.mp ht).2
    exact ⟨lt_of_le_of_lt ty (r'.Y_low.trans_le (Nat.pow_le_pow_right (by decide) bl.le)),
      radical_room x big r' hl ty⟩
  have hA : (Nat.primesLE X).filter (fun p => ¬∃ l ∈ I, l ∣ p-1) =
      sample X (missed I) := by
    ext p
    simp only [sample,mem_filter,mem_range,Nat.mem_primesLE,Nat.lt_succ_iff,and_assoc]
    <;> rfl
  have hB : (Nat.primesLE X).filter (fun p => ∃ q : ℕ, q.Prime ∧ q ∣ p-1 ∧ Y < q ∧ q*Y ≤ X) =
      sample X (middle X Y) := by
    ext p
    simp only [sample,mem_filter,mem_range,Nat.mem_primesLE,Nat.lt_succ_iff,and_assoc]
    <;> rfl
  have hπ : 0 < (X.primeCounting:ℝ) := by
    have hX : 1 < X := lt_of_lt_of_le (show 1 < start k by
      change B 0 < B (2*k^2);exact B_mono (by positivity)) x.1
    exact_mod_cast Nat.pos_of_ne_zero (mt Nat.primeCounting_eq_zero_iff.mp hX.not_ge)
  have u := total_price x r'
  rw [mul_comm (X.primeCounting:ℝ)] at u
  have v := mul_le_mul_of_nonneg_left ((div_le_iff₀ hπ).mpr u) rp.le
  have er : 4 < R*ε := by unfold R;rw [add_mul,one_mul,div_mul_cancel₀ _ he.ne'];linarith
  rw [hA,hB]
  change share X (missed I) + share X (middle X Y) +
    (∑ l ∈ I, ∑ t ∈ Icc 2 Y, (X:ℝ)/(fieldDegree l t)) / X.primeCounting < ε
  apply lt_of_mul_lt_mul_left _ rp.le
  unfold I Y
  linarith only [a,b,c,v,er]
