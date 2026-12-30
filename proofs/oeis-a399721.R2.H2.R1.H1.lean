import OMAReductions.R_oeis_a399721_R2_H2_R1

-- Credit: @jdehorty (Justin Dehorty), with OpenAI Codex assistance.
-- Source: Geoffrey Caveney, OEIS A399721. Parent reduction by @wesleyfei1, #173163.
-- Number Rosette: https://doi.org/10.5281/zenodo.24490947
-- Both moves double the label modulo five. A return off the center must
-- traverse a whole number of four-step turns. This restricts the shift count.
-- Apache-2.0. Helper proofs adapted from @wesleyfei1’s R2 reduction.
namespace LucasR2

open OMA.S_oeis_a399721

theorem lucas_pos_pair (i : ℕ) : 0 < (lucasPair i).1 ∧ 0 < (lucasPair i).2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [lucasPair]
    exact ⟨ih.2, Nat.add_pos_left ih.1 _⟩

theorem lucas_pos (i : ℕ) : 0 < lucas i := (lucas_pos_pair i).1

theorem lucas_rec (i : ℕ) : lucas (i + 2) = lucas (i + 1) + lucas i := by
  simp only [lucas, lucasPair]
  omega

theorem lucas_lt_succ {i : ℕ} (hi : 1 ≤ i) : lucas i < lucas (i + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
  rw [lucas_rec]
  exact Nat.lt_add_of_pos_right (lucas_pos _)

theorem lucas_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : lucas i ≤ lucas j := by
  have hmono : StrictMono (fun a : ℕ => lucas (a+1)) :=
    strictMono_nat_of_lt_succ (fun a => lucas_lt_succ (by omega : 1 ≤ a+1))
  have h := hmono.monotone (show i-1 ≤ j-1 by omega)
  simpa only [show i-1+1=i by omega, show j-1+1=j by omega] using h

theorem lucas_ge_pow (i : ℕ) (hi : 2 ≤ i) : 2 ^ (i/2) ≤ lucas i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi4 : i < 4
    · interval_cases i <;> decide
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i=j+2 := ⟨i-2, by omega⟩
      have hpow := ih j (by omega) (by omega)
      have hmono := lucas_mono (by omega : 1 ≤ j) (show j ≤ j+1 by omega)
      rw [show (j+2)/2=j/2+1 by omega, pow_succ, lucas_rec]
      omega

theorem lucas_index_le {i m : ℕ} (hm : 3 ≤ m) (h : lucas i ≤ m) :
    i ≤ 2*m.log2+1 := by
  by_cases hi : i < 2
  · omega
  have h' : i/2 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr ((lucas_ge_pow i (by omega)).trans h)
  omega

def leader (m : ℕ) : ℕ :=
  Nat.findGreatest (fun i : ℕ => lucas i ≤ m) (2*m.log2+1)

theorem leader_spec {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ leader m ∧ lucas (leader m) ≤ m ∧ m < lucas (leader m+1) := by
  have hL : lucas 2 ≤ m := by change 3 ≤ m; exact hm
  have h₂ := lucas_index_le hm hL
  refine ⟨Nat.le_findGreatest h₂ hL, Nat.findGreatest_spec (P := fun i : ℕ => lucas i ≤ m) h₂ hL, ?_⟩
  by_contra! h
  have hu := Nat.le_findGreatest (P := fun i : ℕ => lucas i ≤ m) (lucas_index_le hm h) h
  change leader m+1 ≤ leader m at hu
  omega

/-- Descending Lucas indices, separated by at least two, with 0 and 2 excluded as a pair. -/
inductive LucasCanonical : List ℕ → Prop
  | nil : LucasCanonical []
  | one : LucasCanonical [1]
  | two : LucasCanonical [0]
  | cons {i : ℕ} {xs : List ℕ} (hi : 2 ≤ i) (hgap : ∀ j ∈ xs, j+2 ≤ i)
      (hzero : i = 2 → 0 ∉ xs) (hxs : LucasCanonical xs) : LucasCanonical (i::xs)

theorem greedy_valid : ∀ fuel m : ℕ, m ≤ fuel →
    LucasCanonical (greedyIndices fuel m) ∧ ∀ i ∈ greedyIndices fuel m, lucas i ≤ m
  | 0, m, h => by
    have hm : m=0 := by omega
    subst m
    exact ⟨.nil, by simp [greedyIndices]⟩
  | fuel+1, 0, _ => ⟨.nil, by simp [greedyIndices]⟩
  | fuel+1, 1, _ => ⟨.one, by simp [greedyIndices, lucas, lucasPair]⟩
  | fuel+1, 2, _ => ⟨.two, by simp [greedyIndices, lucas, lucasPair]⟩
  | fuel+1, m+3, h => by
    let i := leader (m+3)
    change LucasCanonical (i :: greedyIndices fuel (m+3-lucas i)) ∧ _
    have ⟨hi, hL, hR⟩ : 2 ≤ i ∧ lucas i ≤ m+3 ∧ m+3 < lucas (i+1) :=
      leader_spec (m := m+3) (by omega)
    have hrec : lucas (i+1) = lucas i + lucas (i-1) := by
      rw [show i+1=(i-1)+2 by omega, lucas_rec, show i-1+1=i by omega]
    rw [hrec] at hR
    have hlo : m+3-lucas i < lucas (i-1) :=
      (Nat.sub_lt_iff_lt_add hL).mpr (by simpa only [Nat.add_comm] using hR)
    have hpos := lucas_pos i
    have hr : m+3-lucas i ≤ fuel := by omega
    obtain ⟨hv, hweights⟩ := greedy_valid fuel (m+3-lucas i) hr
    have hz (he : i=2) : m+3-lucas i=0 := by
      have he' : lucas (i-1)=1 := by rw [he]; decide
      omega
    have rem_zero (n : ℕ) : greedyIndices n 0 = [] := by cases n <;> rfl
    refine ⟨.cons hi (fun j hj => ?_) (fun he => ?_) hv, ?_⟩
    · by_cases h2 : i=2
      · rw [hz h2, rem_zero] at hj
        exact (List.not_mem_nil hj).elim
      · by_contra! hbad
        have hmono := lucas_mono (show 1 ≤ i-1 by omega) (show i-1 ≤ j by omega)
        exact (not_lt_of_ge (hmono.trans (hweights j hj))) hlo
    · simp only [hz he, rem_zero, List.not_mem_nil, not_false_eq_true]
    · change ∀ j ∈ i :: greedyIndices fuel (m+3-lucas i), lucas j ≤ m+3
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hh
      · exact hL
      · exact (hweights j hh).trans (Nat.sub_le _ _)

/-- Every registered greedy Lucas representation satisfies the canonical digit rules. -/
theorem indices_canonical (n : ℕ) : LucasCanonical (indices n) := (greedy_valid n n le_rfl).1

theorem tail_nil_of_two {xs : List ℕ} (hgap : ∀ j ∈ xs, j+2 ≤ 2)
    (hzero : 0 ∉ xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons j ys =>
    have hj := hgap j (List.mem_cons_self ..)
    have hj0 : j=0 := by omega
    exact (hzero (List.mem_cons.mpr (Or.inl hj0.symm))).elim

theorem canonical_sum_lt {xs : List ℕ} (h : LucasCanonical xs) :
    ∀ j : ℕ, 1 ≤ j → (∀ i ∈ xs, i ≤ j) → (xs.map lucas).sum < lucas (j+1) := by
  induction h with
  | nil =>
    intro j _ _
    exact lucas_pos _
  | one =>
    intro j hj _
    have hw := lucas_mono (by decide : 1 ≤ 2) (show 2 ≤ j+1 by omega)
    have hw' : lucas 2 = 3 := rfl
    change 1 < lucas (j+1)
    omega
  | two =>
    intro j hj _
    have hw := lucas_mono (by decide : 1 ≤ 2) (show 2 ≤ j+1 by omega)
    have hw' : lucas 2 = 3 := rfl
    change 2 < lucas (j+1)
    omega
  | @cons i xs hi hgap hzero hxs ih =>
    intro j hj hb
    have hij := hb i (List.mem_cons_self ..)
    have htail : (xs.map lucas).sum < lucas (i-1) := by
      by_cases h2 : i=2
      · subst i
        rw [tail_nil_of_two hgap (hzero rfl)]
        decide
      · have hbound : 1 ≤ i-2 := by omega
        have hh := ih (i-2) hbound (fun t ht => by have := hgap t ht; omega)
        simpa only [show i-2+1=i-1 by omega] using hh
    have hrec : lucas (i+1) = lucas i + lucas (i-1) := by
      rw [show i+1=(i-1)+2 by omega, lucas_rec, show i-1+1=i by omega]
    have hlt : ((i::xs).map lucas).sum < lucas (i+1) := by
      simp only [List.map_cons, List.sum_cons, hrec]
      omega
    exact hlt.trans_le (lucas_mono (by omega : 1 ≤ i+1) (by omega))

theorem leader_eq {i m : ℕ} (hi : 2 ≤ i) (hm : lucas i ≤ m)
    (hnext : m < lucas (i+1)) : leader m=i := by
  have h3 := (lucas_mono (by decide : 1 ≤ 2) hi).trans hm
  change 3 ≤ m at h3
  have hic : i ≤ leader m := Nat.le_findGreatest (lucas_index_le h3 hm) hm
  apply le_antisymm _ hic
  by_contra! hbad
  have hh := (leader_spec h3).2.1
  have hmono := lucas_mono (by omega : 1 ≤ i+1) (by omega : i+1 ≤ leader m)
  exact (not_le_of_gt hnext) (hmono.trans hh)

theorem greedy_of_canonical {xs : List ℕ} (hc : LucasCanonical xs) :
    ∀ fuel : ℕ, (xs.map lucas).sum ≤ fuel → greedyIndices fuel (xs.map lucas).sum = xs := by
  induction hc with
  | nil => intro fuel _; cases fuel <;> rfl
  | one => intro fuel h; cases fuel with | zero => contradiction | succ t => rfl
  | two => intro fuel h; cases fuel with | zero => contradiction | succ t => rfl
  | @cons i xs hi hgap hzero hxs ih =>
    intro fuel hf
    let m := ((i::xs).map lucas).sum
    change m ≤ fuel at hf
    have hEq : m = lucas i + (xs.map lucas).sum := rfl
    have hLi : 3 ≤ lucas i := lucas_mono (by decide : 1 ≤ 2) hi
    have hmi : lucas i ≤ m := by omega
    have hm : 3 ≤ m := by omega
    have hnext : m < lucas (i+1) :=
      canonical_sum_lt (.cons hi hgap hzero hxs) i (by omega) (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hh
        · exact le_rfl
        · have := hgap t hh; omega)
    have hlead := leader_eq hi hmi hnext
    obtain ⟨f, rfl⟩ : ∃ f, fuel=f+1 := ⟨fuel-1, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, m=t+3 := ⟨m-3, by omega⟩
    change greedyIndices (f+1) m = i::xs
    rw [ht]
    change leader (t+3) :: greedyIndices f (t+3-lucas (leader (t+3))) = i::xs
    rw [← ht, hlead]
    have hr : m-lucas i = (xs.map lucas).sum := by omega
    rw [hr, ih f (by omega)]

/-- Admissibility also suffices for being the registered greedy representation. -/
theorem indices_of_canonical {xs : List ℕ} (h : LucasCanonical xs) :
    indices (xs.map lucas).sum = xs := greedy_of_canonical h _ le_rfl

theorem canonical_no_zero_two {xs : List ℕ} (hc : LucasCanonical xs) :
    ¬ (0 ∈ xs ∧ 2 ∈ xs) := by
  induction hc with
  | nil => simp
  | one => decide
  | two => decide
  | @cons i xs hi hgap hzero hxs ih =>
    rintro ⟨h0, h2⟩
    have h0' := (List.mem_cons.mp h0).resolve_left (by omega)
    rcases List.mem_cons.mp h2 with he | h2'
    · exact hzero he.symm h0'
    · exact ih ⟨h0',h2'⟩

theorem canonical_shift {xs : List ℕ} (hc : LucasCanonical xs) (h0 : 0 ∉ xs) :
    LucasCanonical (xs.map (·-1)) ↔ ¬ (1 ∈ xs ∧ 3 ∈ xs) := by
  constructor
  · intro h hbad
    apply canonical_no_zero_two h
    exact ⟨List.mem_map.mpr ⟨1,hbad.1,by decide⟩, List.mem_map.mpr ⟨3,hbad.2,by decide⟩⟩
  · induction hc with
    | nil => intro _; exact .nil
    | one => intro _; exact .two
    | two => intro _; exact (h0 (by simp)).elim
    | @cons i xs hi hgap hzero hxs ih =>
      intro hbad
      by_cases h2 : i=2
      · subst i
        rw [tail_nil_of_two hgap (hzero rfl)]
        exact .one
      · have h0' : 0 ∉ xs := fun h => h0 (List.mem_cons_of_mem _ h)
        have hn : ¬ (1 ∈ xs ∧ 3 ∈ xs) := fun h =>
          hbad ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
        change LucasCanonical ((i-1) :: xs.map (·-1))
        refine .cons (by omega) ?_ ?_ (ih h0' hn)
        · intro j hj
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
          have ht' : 1 ≤ t := by by_contra! h; exact h0' (by rwa [show t=0 by omega] at ht)
          have := hgap t ht
          omega
        · intro he hm
          obtain ⟨t,ht,ht'⟩ := List.mem_map.mp hm
          have ht0 : t ≠ 0 := fun hj => h0' (hj ▸ ht)
          have ht1 : t=1 := by omega
          have hi3 : i=3 := by omega
          exact hbad ⟨List.mem_cons_of_mem _ (ht1 ▸ ht), List.mem_cons.mpr (Or.inl hi3.symm)⟩

/-- The registered step doubles exactly at the two forbidden tail patterns.
Otherwise its digit list shifts down by one. -/
theorem lucas_step_tail_rule (n : ℕ) :
    step n = if 0 ∈ indices n ∨ (1 ∈ indices n ∧ 3 ∈ indices n) then 2*n
      else (((indices n).map (·-1)).map lucas).sum := by
  by_cases h0 : 0 ∈ indices n
  · simp [step, h0]
  · let shifted := (indices n).map (·-1)
    have hc : indices (shifted.map lucas).sum = shifted ↔ LucasCanonical shifted :=
      ⟨fun h => h ▸ indices_canonical _, indices_of_canonical⟩
    have he : indices (shifted.map lucas).sum = shifted ↔ ¬ (1 ∈ indices n ∧ 3 ∈ indices n) :=
      hc.trans (canonical_shift (indices_canonical n) h0)
    change (if 0 ∈ indices n then 2*n else
      if indices (shifted.map lucas).sum = shifted then (shifted.map lucas).sum else 2*n) = _
    by_cases hp : 1 ∈ indices n ∧ 3 ∈ indices n
    · rw [if_neg h0, if_neg (fun h => he.mp h hp), if_pos (Or.inr hp)]
    · rw [if_neg h0, if_pos (he.mpr hp), if_neg (not_or.mpr ⟨h0,hp⟩)]

theorem greedy_weight : ∀ fuel m : ℕ, m ≤ fuel → ((greedyIndices fuel m).map lucas).sum = m
  | 0, m, h => by
    have hm : m=0 := by omega
    subst m
    rfl
  | fuel+1, 0, _ => rfl
  | fuel+1, 1, _ => rfl
  | fuel+1, 2, _ => rfl
  | fuel+1, m+3, h => by
    let i := leader (m+3)
    have hi : lucas i ≤ m+3 := (leader_spec (m := m+3) (by omega)).2.1
    have hp := lucas_pos i
    change lucas i + ((greedyIndices fuel (m+3-lucas i)).map lucas).sum = m+3
    rw [greedy_weight fuel _ (by omega)]
    omega

theorem lucas_pair_mod5 (i : ℕ) : (lucasPair i).2 % 5 = (3*(lucasPair i).1) % 5 := by
  induction i with
  | zero => decide
  | succ i ih => simp only [lucasPair]; omega

theorem shift_mod5 : ∀ xs : List ℕ, 0 ∉ xs →
    (((xs.map (·-1)).map lucas).sum) % 5 = (2*(xs.map lucas).sum) % 5
  | [], _ => rfl
  | i::xs, h0 => by
    have hi : 0 < i := Nat.pos_of_ne_zero (fun h => h0 (List.mem_cons.mpr (Or.inl h.symm)))
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i=j+1 := ⟨i-1, by omega⟩
    have hj := lucas_pair_mod5 j
    have ht := shift_mod5 xs (fun h => h0 (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, Nat.add_sub_cancel] at ⊢
    simp only [lucas, lucasPair] at hj ⊢
    omega

theorem step_mod5 (n : ℕ) : step n % 5 = (2*n) % 5 := by
  rw [lucas_step_tail_rule]
  split_ifs with h
  · rfl
  · have h0 : 0 ∉ indices n := fun hz => h (Or.inl hz)
    rw [shift_mod5 _ h0, show ((indices n).map lucas).sum = n from greedy_weight n n le_rfl]

theorem iterate_basin (t n : ℕ) : (step^[t] n) % 5 = 0 ↔ n % 5 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_mod5]
    exact (show (2*step^[t] n) % 5 = 0 ↔ (step^[t] n) % 5 = 0 by omega).trans ih

abbrev downCount (n t : ℕ) : ℕ :=
  Nat.count (fun i =>
    0 ∉ indices (step^[i] n) ∧ ¬ (1 ∈ indices (step^[i] n) ∧ 3 ∈ indices (step^[i] n))) t

/-- An orbit confined above the cutoff admits a prefix with at least three downshifts per five steps. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → (∀ i : ℕ, 20000 < step^[i] n) → ∃ t : ℕ, 0 < t ∧
  3*t ≤ 5*Nat.count (fun i =>
    0 ∉ indices (step^[i] n) ∧ ¬ (1 ∈ indices (step^[i] n) ∧ 3 ∈ indices (step^[i] n))) t

end LucasR2

-- A399721.Conjugate
section

/-!
# How a distant Lucas digit affects low digits
The sum of conjugate powers controls the lowest occupied index.
The second Lucas coordinate is determined modulo five by the first.
Together these facts handle carries in an arbitrary multiple of a Lucas number.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio

noncomputable section

/-- Absolute value of the smaller root of X² = X + 1. -/
def q : ℝ := -ψ

lemma q_pos : 0 < q := neg_pos.mpr goldenConj_neg
lemma q_lt : q < 1 := neg_lt.mp neg_one_lt_goldenConj
lemma q_sq : q^2 + q = 1 := by unfold q; rw [neg_sq, goldenConj_sq]; ring
lemma q_bounds : 1/2 < q ∧ q < 2/3 := by
  constructor <;> nlinarith [q_sq, q_pos, q_lt]
lemma q_abs : |ψ| = q := abs_of_neg goldenConj_neg
lemma q_pow {i j : ℕ} (h : i ≤ j) : q^j ≤ q^i :=
  pow_le_pow_of_le_one q_pos.le q_lt.le h

def conjSum (xs : List ℕ) : ℝ := (xs.map (fun i => ψ ^ i)).sum

lemma gaps {xs : List ℕ} (h : LucasCanonical xs) :
    xs.reverse.Pairwise (fun i j => i + 2 ≤ j) := by
  rw [List.pairwise_reverse]
  induction h with
  | nil => simp
  | one => simp
  | two => simp
  | cons _ hgap _ _ ih => exact List.pairwise_cons.mpr ⟨hgap, ih⟩

/-- With least index i the remaining sum has magnitude at most q^(i+1).
This leaves at least q^(i+2) after cancellation. -/
lemma sparse_bounds {xs : List ℕ} (h : xs.Pairwise (fun i j => i + 2 ≤ j)) (m : ℕ)
    (hm : ∀ i ∈ xs, m ≤ i) :
    |conjSum xs| ≤ q^m * (1+q) ∧ ∀ j ∈ xs, q^(j+2) ≤ |conjSum xs| := by
  induction xs generalizing m with
  | nil =>
    simp only [conjSum, List.map_nil, List.sum_nil, abs_zero, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    have := q_pos
    positivity
  | cons i xs ih =>
    obtain ⟨hgap, hrest⟩ := List.pairwise_cons.mp h
    have hi := hm i (by simp)
    have ht : |conjSum xs| ≤ q^i * q := calc
      _ ≤ q^(i+2) * (1+q) := (ih hrest (i+2) hgap).1
      _ = q^i * q := by
        rw [pow_add, mul_assoc]
        have hh : q^2 * (1+q) = q := by
          linear_combination q * q_sq
        rw [hh]
    change |ψ^i + conjSum xs| ≤ _ ∧ ∀ j ∈ i :: xs, q^(j+2) ≤ |ψ^i + conjSum xs|
    constructor
    · have hu := abs_add_le (ψ^i) (conjSum xs)
      rw [abs_pow, q_abs] at hu
      apply le_trans _ (mul_le_mul_of_nonneg_right (q_pow hi) (by linarith [q_pos] : 0 ≤ 1+q))
      linarith only [hu, ht]
    · intro j hj
      have hij : i ≤ j := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · have := hgap j hj; omega
      apply le_trans (q_pow (show i+2 ≤ j+2 by omega))
      have hl := abs_sub_abs_le_abs_sub (ψ^i) (-conjSum xs)
      rw [abs_pow, q_abs, abs_neg, sub_neg_eq_add] at hl
      rw [pow_add]
      linarith only [hl, ht, congrArg (fun x : ℝ => q^i * x) q_sq]

lemma canonical_bounds {xs : List ℕ} (h : LucasCanonical xs) :
    |conjSum xs| ≤ 1+q ∧ ∀ i ∈ xs, q^(i+2) ≤ |conjSum xs| := by
  have hh := sparse_bounds (gaps h) 0 (fun i _ => Nat.zero_le i)
  simpa [conjSum] using hh

/-- The sum obtained by incrementing all occupied indices. -/
def up (xs : List ℕ) : ℕ := (xs.map (fun i => lucas (i+1))).sum

lemma up_mod (xs : List ℕ) : up xs % 5 = (3*(xs.map lucas).sum) % 5 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : lucas (i+1) % 5 = (3*lucas i) % 5 := lucas_pair_mod5 i
    change (lucas (i+1) + up xs) % 5 = (3*(lucas i + (xs.map lucas).sum)) % 5
    omega

lemma single_error (i : ℕ) :
    φ * lucas i - (lucas (i+1) : ℝ) = √5 * ψ^i := by
  induction i with
  | zero => change φ * (↑(2 : ℕ)) - (↑(1 : ℕ) : ℝ) = _; norm_num [goldenRatio]
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← ih, lucas_rec]
    push_cast
    linear_combination (lucas (i+1) : ℝ) * goldenRatio_add_goldenConj -
      (lucas i : ℝ) * goldenRatio_mul_goldenConj

lemma trace_error (xs : List ℕ) :
    φ * ((xs.map lucas).sum : ℝ) - (up xs : ℝ) = √5 * conjSum xs := by
  induction xs with
  | nil => simp [up, conjSum]
  | cons i xs ih =>
    change φ * (↑(lucas i + (xs.map lucas).sum) : ℝ) - ↑(lucas (i+1) + up xs) =
      √5 * (ψ^i + conjSum xs)
    simp only [Nat.cast_add]
    linarith only [ih, single_error i]

lemma weight (n : ℕ) : ((indices n).map lucas).sum = n := greedy_weight n n le_rfl

lemma up_residue (n : ℕ) : up (indices n) % 5 = (3*n) % 5 := by
  rw [up_mod, weight]

lemma coord (n : ℕ) :
    φ * (n : ℝ) - (up (indices n) : ℝ) = √5 * conjSum (indices n) := by
  simpa only [weight] using trace_error (indices n)

/-- Two candidates for the incremented sum in the same mod-5 class,
with real distance below five, must be equal. -/
lemma unique_coord {n a : ℕ} {z : ℝ} (hr : a % 5 = (3*n) % 5)
    (he : φ * (n : ℝ) - (a : ℝ) = √5 * z) (hz : |z| ≤ 1/3) :
    up (indices n) = a ∧ conjSum (indices n) = z := by
  have hq := (canonical_bounds (indices_canonical n)).1
  have hs : (0 : ℝ) < √5 := by positivity
  have hs' : √(5 : ℝ) < 9/4 := by rw [Real.sqrt_lt'] <;> norm_num
  have close : |(up (indices n) : ℝ) - (a : ℝ)| < 5 := calc
    _ = |√5 * (z - conjSum (indices n))| := by
      congr 1
      linarith only [coord n, he]
    _ = √5 * |z - conjSum (indices n)| := by rw [abs_mul, abs_of_pos hs]
    _ ≤ √5 * 2 := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      have ht := abs_add_le z (-conjSum (indices n))
      rw [abs_neg, ← sub_eq_add_neg] at ht
      linarith only [ht, hz, hq, q_bounds.2]
    _ < 5 := by linarith
  obtain ⟨hl, hu⟩ := abs_sub_lt_iff.mp close
  have h₁ : up (indices n) < 5 + a := by exact_mod_cast (sub_lt_iff_lt_add.mp hl)
  have h₂ : a < 5 + up (indices n) := by exact_mod_cast (sub_lt_iff_lt_add.mp hu)
  have hmod := up_residue n
  have ha : up (indices n) = a := by omega
  refine ⟨ha, mul_left_cancel₀ hs.ne' ?_⟩
  rw [← coord, ha, he]

/-- Exact separation and the shifted value for a high multiple of a Lucas number. -/
theorem high_multiple {w c k : ℕ} (hw : 1 ≤ w)
    (hsmall : (c : ℝ) * q^k < q^(w+2)) :
    (∀ i ∈ indices (c * lucas k), w ≤ i) ∧
    up (indices (c * lucas k)) = c * lucas (k+1) := by
  have hs : |(c : ℝ) * ψ^k| = (c : ℝ)*q^k := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, q_abs]
  have hu : |(c : ℝ) * ψ^k| ≤ 1/3 := by
    rw [hs]
    calc
      _ ≤ q^3 := hsmall.le.trans (q_pow (by omega))
      _ ≤ (2/3 : ℝ)^3 := pow_le_pow_left₀ q_pos.le q_bounds.2.le _
      _ ≤ _ := by norm_num
  have hm : (c * lucas (k+1)) % 5 = (3 * (c * lucas k)) % 5 := by
    have hk : lucas (k+1) % 5 = (3 * lucas k) % 5 := lucas_pair_mod5 k
    rw [mul_left_comm 3 c, Nat.mul_mod c, hk, ← Nat.mul_mod]
  have he : φ * ↑(c * lucas k) - (↑(c * lucas (k+1)) : ℝ) = √5 * ((c : ℝ) * ψ^k) := by
    simp only [Nat.cast_mul]
    linear_combination (c : ℝ) * single_error k
  obtain ⟨ha,hz⟩ := unique_coord hm he hu
  refine ⟨?_, ha⟩
  intro i hi
  have hl := (canonical_bounds (indices_canonical _)).2 i hi
  rw [hz, hs] at hl
  by_contra! hi'
  exact hsmall.not_ge ((q_pow (by omega : i+2 ≤ w+2)).trans hl)

/-- An explicit sufficient spacing. Two extra indices pay for each doubling. -/
lemma enough_space {w c b k : ℕ} (hc : c < 2^b) (hk : w + 2 + 2*b ≤ k) :
    (c : ℝ) * q^k < q^(w+2) := by
  have hq := q_pos
  have hc' : (c : ℝ) < (2 : ℝ)^b := by exact_mod_cast hc
  have h2 : 2*q^2 ≤ 1 := by linarith [q_sq, q_bounds.1]
  calc
    _ < (2 : ℝ)^b * q^k := mul_lt_mul_of_pos_right hc' (pow_pos hq _)
    _ ≤ (2 : ℝ)^b * q^(w+2+2*b) := mul_le_mul_of_nonneg_left (q_pow hk) (by positivity)
    _ = q^(w+2) * (2*q^2)^b := by rw [pow_add _ (w+2), pow_mul, mul_pow]; ring
    _ ≤ q^(w+2) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_one₀ (by positivity) h2
    _ = _ := mul_one _

end
end A399721

end

-- A399721.Window
section

/-!
# Lifting a low digit word past arbitrarily high thresholds
The width w observes positions 0 through w−1. Positions 0, 1 and 3
alone decide which operation is performed.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2

def SameDigits (w a b : ℕ) : Prop := ∀ i < w, i ∈ indices a ↔ i ∈ indices b

abbrev Down (n : ℕ) : Prop :=
  0 ∉ indices n ∧ ¬ (1 ∈ indices n ∧ 3 ∈ indices n)

lemma SameDigits.down {w a b : ℕ} (h : SameDigits w a b) (hw : 4 ≤ w) :
    Down a ↔ Down b := by
  unfold Down
  rw [h 0 (by omega), h 1 (by omega), h 3 (by omega)]

lemma append_canonical {w : ℕ} {xs ys : List ℕ} (hw : 3 ≤ w)
    (hxs : LucasCanonical xs) (hys : LucasCanonical ys)
    (hx : ∀ i ∈ xs, w ≤ i) (hy : ∀ j ∈ ys, j+2 ≤ w) :
    LucasCanonical (xs ++ ys) := by
  induction hxs with
  | nil => exact hys
  | one => have := hx 1 (by simp); omega
  | two => have := hx 0 (by simp); omega
  | @cons i xs hi hgap _ _ ih =>
    have hwi := hx i (by simp)
    apply LucasCanonical.cons hi _ (by omega) (ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)))
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hgap j h
    · exact (hy j h).trans hwi

lemma separate {w a b : ℕ} (hw : 3 ≤ w) (ha : ∀ i ∈ indices a, w ≤ i)
    (hb : ∀ j ∈ indices b, j+2 ≤ w) :
    indices (a+b) = indices a ++ indices b ∧ SameDigits w (a+b) b := by
  have h := indices_of_canonical (append_canonical hw (indices_canonical a) (indices_canonical b) ha hb)
  rw [List.map_append, List.sum_append, weight, weight] at h
  refine ⟨h, ?_⟩
  intro i hi
  rw [h, List.mem_append, or_iff_right (show i ∉ indices a from fun hh => hi.not_ge (ha i hh))]

lemma up_split {xs : List ℕ} (h : 0 ∉ xs) :
    up xs = (xs.map lucas).sum + ((xs.map (·-1)).map lucas).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : 1 ≤ i := Nat.pos_of_ne_zero fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have ht := ih (fun e => h (List.mem_cons_of_mem _ e))
    have hi' : lucas (i+1) = lucas i + lucas (i-1) := by
      rw [show i+1=(i-1)+2 by omega, lucas_rec, show i-1+1=i by omega]
    change lucas (i+1) + up xs =
      (lucas i + (xs.map lucas).sum) + (lucas (i-1) + ((xs.map (·-1)).map lucas).sum)
    omega

lemma up_down {n : ℕ} (h : Down n) : up (indices n) = n + step n := by
  rw [up_split h.1, weight, lucas_step_tail_rule, if_neg (not_or.mpr h)]

lemma double {n : ℕ} (h : ¬ Down n) : step n = 2*n := by
  rw [lucas_step_tail_rule, if_pos (by exact of_not_not (fun e => h (not_or.mp e)))]

/-- One step is additive across a sufficiently large gap, with its type
chosen by the low part alone. -/
theorem separated_step {w b c k : ℕ} (hw : 4 ≤ w)
    (hb : ∀ j ∈ indices b, j+2 ≤ w) (hk : 1 ≤ k)
    (hs : (c : ℝ) * q^k < q^(w+2)) :
    SameDigits w (c*lucas k+b) b ∧
    step (c*lucas k+b) = (if Down b then c*lucas (k-1) else (2*c)*lucas k) + step b := by
  obtain ⟨ha,hu⟩ := high_multiple (by omega : 1 ≤ w) hs
  obtain ⟨he,hwin⟩ := separate (by omega : 3 ≤ w) ha hb
  refine ⟨hwin, ?_⟩
  by_cases hd : Down b
  · rw [if_pos hd]
    have h1 := up_down ((hwin.down hw).mpr hd)
    have h2 := up_down hd
    have happ : up (indices (c*lucas k+b)) = up (indices (c*lucas k)) + up (indices b) := by
      rw [he, up, List.map_append, List.sum_append]; rfl
    have hk' : lucas (k+1) = lucas k + lucas (k-1) := by
      rw [show k+1=(k-1)+2 by omega, lucas_rec, show k-1+1=k by omega]
    rw [happ, hu, hk', Nat.mul_add, h2] at h1
    omega
  · rw [if_neg hd, double (mt (hwin.down hw).mp hd), double hd]
    ring

/-- The alternating low word, starting at 5. -/
def base (t : ℕ) : ℕ := if t % 2 = 0 then 5 else 10

lemma base_info (t : ℕ) :
    (∀ j ∈ indices (base t), j+2 ≤ 6) ∧ (Down (base t) ↔ t % 2 = 1) ∧
    step (base t) = base (t+1) := by
  by_cases ht : t % 2 = 0
  · rw [base, if_pos ht, base, if_neg (by omega), show t%2 = 0 from ht]
    rw [show indices 5 = [3,1] by decide, show step 5 = 10 by decide]
    simp [Down, show indices 5 = [3,1] by decide]
  · rw [base, if_neg ht, base, if_pos (by omega), show t%2 = 1 by omega]
    rw [show indices 10 = [4,2] by decide, show step 10 = 5 by decide]
    simp [Down, show indices 10 = [4,2] by decide]

end A399721

end

-- A399721.Shadow
section

/-!
# Arbitrarily long prefixes that miss three fifths

For a coefficient c and index k, start at c L_k + 5. Each double doubles
the coefficient and each downshift decrements k. A sufficiently high k
keeps the low word equal to 5, 10, 5, 10, ... up to the requested horizon.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2

/-- A sufficient initial Lucas index for width w, coefficient c and time t.
The bit length bounds the cost of the initial coefficient. -/
def spacing (w c t : ℕ) := w + 2 + 2 * (c.log2 + 1) + t + (t+1)/2

def seed (c k : ℕ) := c * lucas k + 5
def lifted (c k t : ℕ) := (c * 2^((t+1)/2)) * lucas (k - t/2) + base t

lemma lifted_step {w c k t : ℕ} (hw : 6 ≤ w) (hk : spacing w c t ≤ k) :
    SameDigits w (lifted c k t) (base t) ∧ step (lifted c k t) = lifted c k (t+1) := by
  unfold spacing at hk
  obtain ⟨hb, hd, hn⟩ := base_info t
  have hmul : c * 2^((t+1)/2) < 2^(c.log2+1+(t+1)/2) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)
  have hs := enough_space (w := w) (k := k-t/2) hmul (by omega)
  obtain ⟨hwin, hstep⟩ := separated_step (by omega : 4 ≤ w)
    (fun j hj => (hb j hj).trans hw) (by omega : 1 ≤ k-t/2) hs
  refine ⟨hwin, ?_⟩
  unfold lifted
  rw [hstep, hn]
  by_cases ht : t % 2 = 1
  · rw [if_pos (hd.mpr ht), show (t+1+1)/2=(t+1)/2 by omega,
      show k-(t+1)/2=k-t/2-1 by omega]
  · rw [if_neg (mt hd.mp ht), show (t+1+1)/2=(t+1)/2+1 by omega,
      show (t+1)/2=t/2 by omega, pow_succ]
    ring

lemma trace {w c k t : ℕ} (hw : 6 ≤ w) (hk : spacing w c t ≤ k) :
    step^[t] (seed c k) = lifted c k t ∧
    SameDigits w (step^[t] (seed c k)) (base t) ∧
    (Down (step^[t] (seed c k)) ↔ t % 2 = 1) ∧
    downCount (seed c k) t = t / 2 := by
  induction t with
  | zero =>
    have he : step^[0] (seed c k) = lifted c k 0 := by simp [seed, lifted, base]
    have hh := (lifted_step hw hk).1
    rw [he]
    exact ⟨rfl, hh, (hh.down (by omega)).trans (base_info 0).2.1, by simp [downCount]⟩
  | succ t ih =>
    have hk' : spacing w c t ≤ k := by unfold spacing at *; omega
    obtain ⟨he, _, hd, hc⟩ := ih hk'
    have hn : step^[t+1] (seed c k) = lifted c k (t+1) := by
      rw [Function.iterate_succ_apply', he, (lifted_step hw hk').2]
    have hh := (lifted_step hw hk).1
    rw [hn]
    refine ⟨rfl, hh, (hh.down (by omega)).trans (base_info _).2.1, ?_⟩
    unfold downCount at *
    rw [Nat.count_succ, hc]
    by_cases ht : t % 2 = 1
    · rw [if_pos (hd.mpr ht)]; omega
    · rw [if_neg (mt hd.mp ht)]; omega

lemma lucas_shift_bound (k d : ℕ) (h : d+2 ≤ k) :
    lucas k ≤ 2^d * lucas (k-d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hm := lucas_mono (show 1 ≤ k-d-2 by omega) (show k-d-2 ≤ k-(d+1) by omega)
    have hrec : lucas (k-d) = lucas (k-(d+1)) + lucas (k-d-2) := by
      convert lucas_rec (k-d-2) using 2 <;> congr 1 <;> omega
    rw [pow_succ, mul_assoc]
    exact (ih (by omega)).trans (Nat.mul_le_mul_left _ (by omega))

lemma lifted_ge {w c k t : ℕ} (hk : spacing w c t ≤ k) : seed c k ≤ lifted c k t := by
  unfold spacing at hk
  have hl := lucas_shift_bound k (t/2) (by omega)
  have hp : 2^(t/2) ≤ (2 : ℕ)^((t+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hh := Nat.mul_le_mul_left c (hl.trans (Nat.mul_le_mul_right _ hp))
  unfold seed lifted base
  rw [mul_assoc]
  apply Nat.add_le_add hh
  split <;> decide

/-- Even the least value of the finite segment can be the initial value.
All positive prefixes in the segment fail the desired frequency. -/
theorem shadow {w c k T : ℕ} (hw : 6 ≤ w) (hk : spacing w c T ≤ k) :
    ∀ t ≤ T, step^[t] (seed c k) = lifted c k t ∧
      SameDigits w (step^[t] (seed c k)) (base t) ∧
      seed c k ≤ step^[t] (seed c k) ∧
      downCount (seed c k) t = t/2 ∧
      (0 < t → 5 * downCount (seed c k) t < 3*t) := by
  intro t ht
  have hk' : spacing w c t ≤ k := by unfold spacing at *; omega
  obtain ⟨he, hs, _, hc⟩ := trace hw hk'
  exact ⟨he, hs, he.symm ▸ lifted_ge hk', hc, by omega⟩

end A399721

end

-- A399721.Obstruction
section

/-!
# Finite windows and remainder labels
The five-point rosette has centre 0 and outer labels 1, 2, 4, 3.
The same bad finite words occur at every starting label. Any fixed
additional modulus can even be made to reproduce the 5, 10 cycle.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2

lemma seed_large {c k B : ℕ} (hc : 0 < c) (hk : 2*B+2 ≤ k) : B < seed c k := by
  have h₁ : B < 2^B := Nat.lt_two_pow_self
  have h₂ : (2 : ℕ)^B ≤ 2^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ := lucas_ge_pow k (by omega)
  have h₄ := Nat.mul_le_mul_right (lucas k) (show 1 ≤ c by omega)
  unfold seed
  omega

/-- Both branches advance one label on the outer ring, fixing the centre. -/
theorem rosette (n t : ℕ) : (step^[t] n) % 5 = (2^t * n) % 5 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_mod5, Nat.mul_mod, ih, ← Nat.mul_mod,
      pow_succ', mul_assoc]

lemma lucas_phase (a : ℕ) : lucas (4*a+1) % 5 = 1 := by
  have next (k : ℕ) : lucas (k+1) % 5 = (3 * lucas k) % 5 := lucas_pair_mod5 k
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 4*(a+1)+1=4*a+1+1+1+1+1 by omega]
    have h1 := next (4*a+1)
    have h2 := next (4*a+1+1)
    have h3 := next (4*a+1+1+1)
    have h4 := next (4*a+1+1+1+1)
    omega

/-- A bad segment can start arbitrarily high, on any chosen mod-5 label.
The time bound T controls the segment only. -/
theorem every_label (w T B r : ℕ) :
    ∃ n, B < n ∧ n % 5 = r % 5 ∧
      ∀ t ≤ T, n ≤ step^[t] n ∧ SameDigits w (step^[t] n) (base t) ∧
        (step^[t] n) % 5 = (2^t * r) % 5 ∧ downCount n t = t/2 ∧
        (0 < t → 5 * downCount n t < 3*t) := by
  let W := max w 6
  let c := r+5
  let a := spacing W c T + B + 1
  let k := 4*a + 1
  have hk : spacing W c T ≤ k := by unfold k a; omega
  have hb : 2*B+2 ≤ k := by unfold k a; omega
  have hr : seed c k % 5 = r % 5 := by
    unfold seed c k
    rw [Nat.add_mod, Nat.mul_mod, lucas_phase]
    omega
  refine ⟨seed c k, seed_large (by unfold c; omega) hb, hr, ?_⟩
  intro t ht
  obtain ⟨_,hd,hl,hc,hf⟩ := shadow (le_max_right w 6) hk t ht
  refine ⟨hl, fun i hi => hd i (hi.trans_le (le_max_left _ _)), ?_, hc, hf⟩
  rw [rosette, Nat.mul_mod, hr, ← Nat.mul_mod]

/-- Every finite prefix of the low cycle, including its residues for *any*
fixed positive modulus M, is realized by a genuine orbit above B. -/
theorem every_modulus (w T B M : ℕ) (hM : 0 < M) :
    ∃ n, B < n ∧ ∀ t ≤ T,
      n ≤ step^[t] n ∧ SameDigits w (step^[t] n) (base t) ∧
      (step^[t] n) % M = base t % M ∧ downCount n t = t/2 ∧
      (0 < t → 5 * downCount n t < 3*t) := by
  let k := spacing (max w 6) M T + 2*B+2
  have hk : spacing (max w 6) M T ≤ k := by unfold k; omega
  refine ⟨seed M k, seed_large hM (by unfold k; omega), ?_⟩
  intro t ht
  obtain ⟨he,hd,hl,hc,hf⟩ := shadow (le_max_right w 6) hk t ht
  refine ⟨hl, fun i hi => hd i (hi.trans_le (le_max_left _ _)), ?_, hc, hf⟩
  rw [he, lifted, mul_assoc, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

/-- The proposed finite substitute for R2.H2. It tests both staying high
and obtaining the downshift certificate up to one common finite horizon. -/
def BoundedH2 (T : ℕ) : Prop :=
  ∀ n : ℕ, 20000 < n → (∀ i ≤ T, 20000 < step^[i] n) →
    ∃ t ≤ T, 0 < t ∧ 3*t ≤ 5*downCount n t

theorem no_uniform_horizon : ¬ ∃ T, BoundedH2 T := by
  rintro ⟨T, h⟩
  obtain ⟨n,hn,hh⟩ := every_modulus 6 T 20000 5 (by decide)
  obtain ⟨t,ht,hp,hc⟩ := h n hn (fun i hi => hn.trans_le (hh i hi).1)
  exact ((hh t ht).2.2.2.2 hp).not_ge hc

end A399721

end

-- A399721.Rigidity
section

/-!
# Distinct integers cannot agree on the low four digits forever

For two starts with matching observations at successive times, the signed
difference of their errors is multiplied by 2 or by −φ. The mod-5 law
rules out an extra carry. This also gives a bound on finite agreement.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

def err (n : ℕ) : ℝ := φ * n - up (indices n)

lemma indices_nodup (n : ℕ) : (indices n).Nodup := by
  have hh := gaps (indices_canonical n)
  rw [List.pairwise_reverse] at hh
  exact hh.imp (fun {_ _} h => by omega)

lemma tail_bound (n : ℕ) :
    |conjSum ((indices n).filter (fun i => decide (¬ i < 4)))| ≤ 1/4 := by
  let p : ℕ → Bool := fun i => decide (¬ i < 4)
  have hh := (gaps (indices_canonical n)).filter p
  rw [List.filter_reverse] at hh
  have hb := (sparse_bounds hh 4 (by
    intro i hi
    have := (List.mem_filter.mp (List.mem_reverse.mp hi)).2
    simpa [p] using this)).1
  have hq : q^4 * (1+q) ≤ 1/4 := by
    have h1 : q ≤ 5/8 := by nlinarith [q_sq, q_pos]
    have h2 : q^4 * (1+q) = 2*q-1 := by
      linear_combination (q^3 + q - 1) * q_sq
    linarith
  simpa only [conjSum, List.map_reverse, List.sum_reverse, p] using hb.trans hq

lemma err_close {x y : ℕ} (h : SameDigits 4 x y) : |err x - err y| ≤ 9/8 := by
  let lo : ℕ → Bool := fun i => decide (i < 4)
  have hp : ((indices x).filter lo).Perm ((indices y).filter lo) := by
    apply (List.perm_ext_iff_of_nodup ((indices_nodup x).filter lo)
      ((indices_nodup y).filter lo)).mpr
    intro i
    by_cases hi : i < 4
    · simp [lo, hi, h i hi]
    · simp [lo, hi]
  have hl := (hp.map (fun i => ψ^i)).sum_eq
  let hi : ℕ → Bool := fun i => decide (¬ i < 4)
  have he (n : ℕ) : conjSum (indices n) =
      conjSum ((indices n).filter lo) + conjSum ((indices n).filter hi) :=
    (List.sum_map_filter_add_sum_map_filter_not (fun i => i < 4) (fun i => ψ^i) _).symm
  have hh : conjSum ((indices x).filter lo) = conjSum ((indices y).filter lo) := hl
  have ht : |conjSum (indices x) - conjSum (indices y)| ≤ 1/2 := by
    rw [he x, he y, hh, add_sub_add_left_eq_sub]
    apply le_trans (abs_sub_le _ 0 _)
    rw [sub_zero, zero_sub, abs_neg]
    exact (add_le_add (tail_bound x) (tail_bound y)).trans (by norm_num)
  unfold err
  rw [coord, coord, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : √(5 : ℝ) ≤ 9/4 := by rw [Real.sqrt_le_iff]; norm_num
  exact (mul_le_mul hs ht (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma down_up {x : ℕ} (h : Down x) : up (indices (step x)) = x := by
  rw [lucas_step_tail_rule, if_neg (not_or.mpr h),
    indices_of_canonical ((canonical_shift (indices_canonical x) h.1).mpr h.2)]
  rw [up, List.map_map]
  refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) (weight x)
  intro i hi
  have hpos : 1 ≤ i := Nat.pos_of_ne_zero fun e => h.1 (e ▸ hi)
  simp [Nat.sub_add_cancel hpos]

lemma err_down {x : ℕ} (h : Down x) : err (step x) = -φ * err x := by
  unfold err
  rw [down_up h, up_down h, Nat.cast_add]
  linear_combination (x : ℝ) * goldenRatio_sq

/-- Agreement before and after doubling removes the possible multiple-of-five carry. -/
lemma err_double {x y : ℕ} (h : SameDigits 4 x y) (hh : SameDigits 4 (2*x) (2*y)) :
    err (2*x) - err (2*y) = 2 * (err x - err y) := by
  let a := up (indices (2*x)) + 2 * up (indices y)
  let b := up (indices (2*y)) + 2 * up (indices x)
  have hmod : a%5 = b%5 := by
    unfold a b
    have h1 := up_residue (2*x)
    have h2 := up_residue (2*y)
    have h3 := up_residue x
    have h4 := up_residue y
    omega
  have he : (a : ℝ) - b = 2 * (err x - err y) - (err (2*x) - err (2*y)) := by
    unfold a b err
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hc : |(a : ℝ) - b| < 5 := by
    rw [he]
    apply lt_of_le_of_lt (abs_sub_le _ 0 _)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [err_close h, err_close hh]
  obtain ⟨hl, hu⟩ := abs_sub_lt_iff.mp hc
  have h₁ : a < 5+b := by exact_mod_cast (sub_lt_iff_lt_add.mp hl)
  have h₂ : b < 5+a := by exact_mod_cast (sub_lt_iff_lt_add.mp hu)
  rw [show a=b by omega, sub_self] at he
  linarith only [he]

lemma expand {x y : ℕ} (h : SameDigits 4 x y) (hh : SameDigits 4 (step x) (step y)) :
    |err (step x) - err (step y)| =
      (if Down x then φ else 2) * |err x - err y| := by
  by_cases hd : Down x
  · rw [if_pos hd, err_down hd, err_down ((h.down le_rfl).mp hd),
      ← mul_sub, abs_mul, abs_neg, abs_of_pos goldenRatio_pos]
  · rw [double hd, double (mt (h.down le_rfl).mpr hd)] at hh ⊢
    rw [err_double h hh, if_neg hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- Expansion factor of a prefix. Time T counts transitions, not observations. -/
def gain (x T : ℕ) : ℝ := 2^(T-downCount x T) * φ^(downCount x T)

lemma gain_step (x t : ℕ) :
    gain x (t+1) = (if Down (step^[t] x) then φ else 2) * gain x t := by
  have hle : downCount x t ≤ t := Nat.count_le _
  by_cases hd : Down (step^[t] x)
  · have hc : downCount x (t+1) = downCount x t + 1 := by
      simp only [downCount, Nat.count_succ, if_pos hd]
    rw [if_pos hd, gain, gain, hc, Nat.add_sub_add_right, pow_succ]
    ring
  · have hc : downCount x (t+1) = downCount x t := by
      simp only [downCount, Nat.count_succ, if_neg hd, add_zero]
    rw [if_neg hd, gain, gain, hc, show t+1-downCount x t=t-downCount x t+1 by omega,
      pow_succ]
    ring

lemma gain_min (x T : ℕ) : φ^T ≤ gain x T := by
  have hle : downCount x T ≤ T := Nat.count_le _
  calc
    _ = φ^(T-downCount x T) * φ^(downCount x T) := by rw [← pow_add, Nat.sub_add_cancel hle]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ goldenRatio_pos.le goldenRatio_lt_two.le _)
      (pow_nonneg goldenRatio_pos.le _)

lemma error_growth {x y T : ℕ} (h : ∀ t ≤ T, SameDigits 4 (step^[t] x) (step^[t] y)) :
    |err (step^[T] x) - err (step^[T] y)| = gain x T * |err x - err y| := by
  induction T with
  | zero => simp [gain, downCount]
  | succ t ih =>
    have hlast := h (t+1) le_rfl
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hlast ⊢
    rw [expand (h t (by omega)) hlast, ih (fun i hi => h i (by omega)), gain_step, mul_assoc]

/-- The product of the two conjugate errors is a nonzero integer. -/
lemma norm_min {d u : ℤ} (hd : d ≠ 0) :
    1 ≤ |φ * (d : ℝ) - u| * |ψ * (d : ℝ) - u| := by
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hn {r : ℝ} (hr : Irrational r) : r * (d : ℝ) - u ≠ 0 :=
    fun h => hr.ne_rational u d ((eq_div_iff hd').mpr (sub_eq_zero.mp h))
  let a := u^2 - d*u - d^2
  have he : (φ * (d : ℝ) - u) * (ψ * (d : ℝ) - u) = (a : ℝ) := by
    unfold a
    push_cast
    linear_combination (d : ℝ)^2 * goldenRatio_mul_goldenConj -
      (d : ℝ) * (u : ℝ) * goldenRatio_add_goldenConj
  have ha : a ≠ 0 := by
    apply (Int.cast_ne_zero (α := ℝ)).mp
    rw [← he]
    exact mul_ne_zero (hn goldenRatio_irrational) (hn goldenConj_irrational)
  rw [← abs_mul, he]
  exact_mod_cast Int.one_le_abs ha

lemma error_min {x y : ℕ} (hxy : x ≠ y) (h : SameDigits 4 x y) :
    1 ≤ |err x - err y| * (9/8 + 9/4 * |(x : ℝ) - y|) := by
  let d : ℤ := (x : ℤ) - y
  let u : ℤ := (up (indices x) : ℤ) - up (indices y)
  have hd : d ≠ 0 := by unfold d; omega
  have h1 : φ * (d : ℝ) - u = err x - err y := by
    unfold d u err
    push_cast
    ring
  have h2 : ψ * (d : ℝ) - u = (err x - err y) - √5 * ((x : ℝ) - y) := by
    rw [← h1, ← goldenRatio_sub_goldenConj]
    unfold d; push_cast; ring
  have hn := norm_min (u := u) hd
  rw [h1, h2] at hn
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans (abs_sub_le _ 0 _)
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add (err_close h)
    (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (abs_nonneg _))

/-- A finite upper bound for matching four-digit histories of distinct starts. -/
theorem agreement_bound {x y T : ℕ} (hxy : x ≠ y)
    (h : ∀ t ≤ T, SameDigits 4 (step^[t] x) (step^[t] y)) :
    gain x T ≤ 3 * |(x : ℝ) - y| + 2 := by
  have hmin : 1 ≤ |err x - err y| * (9/8 + 9/4 * |(x : ℝ) - y|) :=
    error_min hxy (by simpa using h 0 (Nat.zero_le T))
  have he := err_close (h T le_rfl)
  rw [error_growth h] at he
  have hg : 0 ≤ gain x T := (pow_nonneg goldenRatio_pos.le _).trans (gain_min _ _)
  calc
    _ = gain x T * 1 := (mul_one _).symm
    _ ≤ gain x T * (|err x - err y| * (9/8 + 9/4 * |(x : ℝ) - y|)) :=
      mul_le_mul_of_nonneg_left hmin hg
    _ ≤ 9/8 * (9/8 + 9/4 * |(x : ℝ) - y|) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by linarith [abs_nonneg ((x : ℝ) - y)]

/-- Infinite agreement forces equality of the starting integers. -/
theorem four_digits_determine_start {x y : ℕ}
    (h : ∀ t, SameDigits 4 (step^[t] x) (step^[t] y)) : x = y := by
  by_contra hxy
  obtain ⟨T,hT⟩ := pow_unbounded_of_one_lt (3 * |(x : ℝ) - y| + 2) one_lt_goldenRatio
  exact hT.not_ge ((gain_min x T).trans (agreement_bound hxy (fun t _ => h t)))

lemma orbit_five (t : ℕ) : step^[t] 5 = base t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, (base_info _).2.2]

/-- The infinite limit of the finite counterexamples has just one realization. -/
theorem only_five {n : ℕ} (h : ∀ t, SameDigits 4 (step^[t] n) (base t)) : n = 5 :=
  four_digits_determine_start (fun t => by rw [orbit_five]; exact h t)

/-- A period of the four low digits is a period of the integer orbit. -/
theorem periodic_digits {n a p : ℕ}
    (h : ∀ t, SameDigits 4 (step^[t+a] n) (step^[t+(a+p)] n)) :
    step^[a] n = step^[a+p] n := by
  apply four_digits_determine_start
  intro t
  simpa only [Function.iterate_add_apply] using h t

end
end A399721

end

-- A399721.Alternation
section

/-!
# The alternating branch word has exactly one integer realization

Distinguish the two causes of doubling via the sign of the error. A
double, a shift and another double cannot switch that sign. The signed
carry is then constant on an infinite alternating trajectory.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

lemma no_adjacent {xs : List ℕ} (hc : LucasCanonical xs) (i : ℕ) :
    ¬ (i ∈ xs ∧ i+1 ∈ xs) := by
  induction hc with
  | nil => simp
  | one => simp; omega
  | two => simp
  | @cons j xs _ gap _ _ ih =>
    rintro ⟨ha,hb⟩
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · omega
    · have := gap _ hb; omega
    · have := gap _ ha; omega
    · exact ih ⟨ha,hb⟩

lemma double_digits {x : ℕ} (h : ¬ Down x) :
    SameDigits 4 x 2 ∨ SameDigits 4 x 6 ∨ SameDigits 4 x 5 := by
  have hc := indices_canonical x
  have h01 : ¬ (0 ∈ indices x ∧ 1 ∈ indices x) := no_adjacent hc 0
  have h12 : ¬ (1 ∈ indices x ∧ 2 ∈ indices x) := no_adjacent hc 1
  have h02 := canonical_no_zero_two hc
  have h2 : indices 2 = [0] := by decide
  have h6 : indices 6 = [3,0] := by decide
  have h5 : indices 5 = [3,1] := by decide
  by_cases h0 : 0 ∈ indices x
  · have h1 : 1 ∉ indices x := fun e => h01 ⟨h0,e⟩
    have hn : 2 ∉ indices x := fun e => h02 ⟨h0,e⟩
    by_cases h3 : 3 ∈ indices x
    · right; left; intro i hi; rw [h6]
      interval_cases i <;> simp [h0, h1, hn, h3]
    · left; intro i hi; rw [h2]
      interval_cases i <;> simp [h0, h1, hn, h3]
  · have ⟨h1,h3⟩ : 1 ∈ indices x ∧ 3 ∈ indices x := by
      by_contra hn; exact h ⟨h0,hn⟩
    have hn : 2 ∉ indices x := fun e => h12 ⟨h1,e⟩
    right; right; intro i hi; rw [h5]
    interval_cases i <;> simp [h0, h1, hn, h3]

lemma short_error {x y : ℕ} (h : SameDigits 4 x y) (hy : ∀ i ∈ indices y, i < 4) :
    |err x - err y| ≤ 9/16 := by
  let lo : ℕ → Bool := fun i => decide (i < 4)
  have hp : ((indices x).filter lo).Perm (indices y) := by
    apply (List.perm_ext_iff_of_nodup ((indices_nodup x).filter lo) (indices_nodup y)).mpr
    intro i
    by_cases hi : i < 4
    · simp [lo, hi, h i hi]
    · simp [lo, hi, show i ∉ indices y from fun e => hi (hy i e)]
  have he : conjSum (indices x) = conjSum (indices y) +
      conjSum ((indices x).filter (fun i => decide (¬ i < 4))) := by
    have hh : conjSum ((indices x).filter lo) = conjSum (indices y) :=
      (hp.map (fun i => ψ^i)).sum_eq
    rw [← hh]
    exact (List.sum_map_filter_add_sum_map_filter_not (fun i => i < 4) (fun i => ψ^i) _).symm
  unfold err
  rw [coord, coord, ← mul_sub, he, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : √(5 : ℝ) ≤ 9/4 := by rw [Real.sqrt_le_iff]; norm_num
  exact (mul_le_mul hs (tail_bound x) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma double_error {x : ℕ} (h : ¬ Down x) : 11/10 < |err x| ∧ |err x| ≤ 45/16 := by
  have hs : (223:ℝ)/100 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hu : √(5:ℝ) < 9/4 := by rw [Real.sqrt_lt'] <;> norm_num
  have hφ : (323:ℝ)/200 < φ ∧ φ < 13/8 := by unfold goldenRatio; constructor <;> linarith
  rw [lt_abs, abs_le]
  rcases double_digits h with ha | ha | ha
  · have he := abs_sub_le_iff.mp (short_error ha (by rw [show indices 2 = [0] by decide]; simp))
    have e : err 2 = φ * 2 - 1 := by unfold err; rw [show up (indices 2) = 1 by decide]; norm_num
    rw [e] at he
    exact ⟨Or.inl (by linarith), by constructor <;> linarith⟩
  · have he := abs_sub_le_iff.mp (short_error ha (by rw [show indices 6 = [3,0] by decide]; simp))
    have e : err 6 = φ * 6 - 8 := by unfold err; rw [show up (indices 6) = 8 by decide]; norm_num
    rw [e] at he
    exact ⟨Or.inl (by linarith), by constructor <;> linarith⟩
  · have he := abs_sub_le_iff.mp (short_error ha (by rw [show indices 5 = [3,1] by decide]; simp))
    have e : err 5 = φ * 5 - 10 := by unfold err; rw [show up (indices 5) = 10 by decide]; norm_num
    rw [e] at he
    exact ⟨Or.inr (by linarith), by constructor <;> linarith⟩

/-- When a double is followed by a shift, the signed correction is a
multiple of five. This uses the second coordinate on the same rosette. -/
lemma double_shift_carry {x : ℕ} (hd : ¬ Down x) (hs : Down (step x)) :
    ∃ j : ℤ, 2 * err x + q * err (step (step x)) = 5 * (j : ℝ) := by
  let c : ℤ := (up (indices (2*x)) : ℤ) - 2 * up (indices x)
  have hc : c = 5*(c/5) := by
    have h₁ := up_residue (2*x)
    have h₂ := up_residue x
    unfold c; omega
  refine ⟨c/5, ?_⟩
  have hq : q * (-φ) = -1 := by unfold q; rw [neg_mul_neg, goldenConj_mul_goldenRatio]
  rw [err_down hs, ← mul_assoc q, hq, neg_one_mul, double hd]
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hc
  change (c : ℝ) = ↑(5*(c/5)) at hreal
  rw [Int.cast_mul, Int.cast_ofNat] at hreal
  rw [← hreal]
  unfold c err
  push_cast
  ring

lemma q_range : 3/5 < q ∧ q < 2/3 := by
  exact ⟨by nlinarith [q_sq,q_pos], q_bounds.2⟩

lemma positive_carry {r s : ℝ} (hr : 11/10 < r) (hu : r ≤ 45/16)
    (hs : 11/10 < |s|) (hv : |s| ≤ 45/16)
    (hm : ∃ j : ℤ, 2*r+q*s = 5*(j : ℝ)) : 0 < s ∧ 2*r+q*s = 5 := by
  obtain ⟨j, hj⟩ := hm
  have hq := q_pos
  have hupper : |q*s| ≤ 2/3 * (45/16) := by
    rw [abs_mul, abs_of_pos hq]
    exact mul_le_mul q_range.2.le hv (abs_nonneg _) (by norm_num)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hupper
  have h0 : (0 : ℝ) < j := by linarith
  have h2 : (j : ℝ) < 2 := by linarith
  have hj1 : j = 1 := by
    have h₀ : 0 < j := by exact_mod_cast h0
    have h₂ : j < 2 := by exact_mod_cast h2
    omega
  rw [hj1, Int.cast_one, mul_one] at hj
  refine ⟨?_, hj⟩
  by_contra! h
  rw [abs_of_nonpos h] at hs
  have ht := mul_lt_mul_of_pos_left hs hq
  linarith [q_range.1]

/-- On a D,S,D segment the two doubles have the same sign, and that
sign fixes the correction to +5 or −5. -/
theorem carry_sign {x : ℕ} (hd : ¬ Down x) (hs : Down (step x))
    (hd' : ¬ Down (step (step x))) :
    (0 < err (step (step x)) ↔ 0 < err x) ∧
    2 * err x + q * err (step (step x)) = (if 0 < err x then 5 else -5) := by
  obtain ⟨hr,hu⟩ := double_error hd
  obtain ⟨ht,hv⟩ := double_error hd'
  have hm := double_shift_carry hd hs
  by_cases hp : 0 < err x
  · rw [abs_of_pos hp] at hr hu
    obtain ⟨hp',he⟩ := positive_carry hr hu ht hv hm
    exact ⟨iff_of_true hp' hp, by rw [if_pos hp]; exact he⟩
  · rw [abs_of_nonpos (le_of_not_gt hp)] at hr hu
    have hm' : ∃ j : ℤ, 2 * -err x + q * -err (step (step x)) = 5 * (j : ℝ) := by
      obtain ⟨j,hj⟩ := hm
      refine ⟨-j, ?_⟩
      rw [Int.cast_neg]; linarith only [hj]
    obtain ⟨hp',he⟩ := positive_carry hr hu (by rwa [abs_neg]) (by rwa [abs_neg]) hm'
    exact ⟨iff_of_false (by linarith) hp, by rw [if_neg hp]; linarith only [he]⟩

lemma err_injective : Function.Injective err := by
  intro x y he
  by_contra hxy
  have hn := norm_min (d := (x:ℤ)-y) (u := (up (indices x):ℤ)-up (indices y)) (by omega)
  have hz : φ * (↑((x:ℤ)-y) : ℝ) - ↑((up (indices x):ℤ)-up (indices y)) = 0 := by
    unfold err at he
    push_cast
    linarith only [he]
  rw [hz, abs_zero, zero_mul] at hn
  norm_num at hn

lemma bounded_carry (E : ℕ → ℝ) (c : ℝ) (hb : ∀ i, |E i| ≤ 45/16)
    (hc : ∀ i, 2 * E i + q * E (i+1) = c) : E 0 = E 1 := by
  have hg (i : ℕ) : 2 * |E i - E (i+1)| ≤ |E (i+1) - E (i+2)| := by
    have he : 2 * (E i - E (i+1)) = -q * (E (i+1) - E (i+2)) := by
      linarith only [hc i, hc (i+1)]
    have ha := congrArg abs he
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_neg, abs_of_pos q_pos] at ha
    rw [ha]
    exact mul_le_of_le_one_left (abs_nonneg _) q_lt.le
  have hp (i : ℕ) : 2^i * |E 0 - E 1| ≤ |E i - E (i+1)| := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hg i)
  by_contra he
  have hpos : 0 < |E 0 - E 1| := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (6 / |E 0 - E 1|) (by norm_num : (1:ℝ)<2)
  have hh := ((div_lt_iff₀ hpos).mp hi).trans_le (hp i)
  have hu := abs_sub_le (E i) 0 (E (i+1))
  rw [sub_zero, zero_sub, abs_neg] at hu
  linarith only [hu, hh, hb i, hb (i+1)]

/-- A genuine orbit alternating double, downshift, double, downshift, ...
forever must start at 5. This hypothesis specifies only the operations. -/
theorem alternating_only_five {n : ℕ}
    (h : ∀ t, Down (step^[t] n) ↔ t%2 = 1) : n = 5 := by
  let x (i : ℕ) := step^[2*i] n
  have hd (i : ℕ) : ¬ Down (x i) := by unfold x; rw [h]; omega
  have hs (i : ℕ) : Down (step (x i)) := by
    unfold x; rw [← Function.iterate_succ_apply' step (2*i) n, h]; omega
  have hn (i : ℕ) : x (i+1) = step (step (x i)) := by
    unfold x
    rw [show 2*(i+1)=2*i+1+1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hc (i : ℕ) : (0 < err (x (i+1)) ↔ 0 < err (x i)) ∧
      2*err (x i) + q*err (x (i+1)) = (if 0 < err (x i) then 5 else -5) := by
    rw [hn]
    exact carry_sign (hd i) (hs i) (by rw [← hn]; exact hd (i+1))
  have hg (i : ℕ) : 0 < err (x i) ↔ 0 < err (x 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hc i).1.trans ih
  have hfix : x 0 = x 1 := by
    apply err_injective
    apply bounded_carry (fun i => err (x i)) (if 0 < err (x 0) then 5 else -5)
      (fun i => (double_error (hd i)).2)
    intro i
    simp only [(hc i).2, hg i]
  have he : step (step n) = n := (hn 0).symm.trans hfix.symm
  have hD : step n = 2*n := double (hd 0)
  have hS : Down (step n) := hs 0
  have h1 := down_up hS
  have h2 := up_down hS
  rw [he, hD] at h1
  rw [he, hD] at h2
  have ha := (hc 0).2
  change 2*err n + q * err (x 1) = (if 0 < err n then 5 else -5) at ha
  rw [hn 0] at ha
  change 2*err n + q*err (step (step n)) = _ at ha
  rw [err_down hS, ← mul_assoc q, show q * -φ = -1 by
    unfold q; rw [neg_mul_neg, goldenConj_mul_goldenRatio], hD] at ha
  have hb : 2*err n + -1 * err (2*n) = -(n : ℝ) := by
    unfold err
    rw [h1,h2]; push_cast; ring
  rw [hb] at ha
  have hv : (n:ℝ) = 5 := by split at ha <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hv

/-- Every starting value above the cutoff breaks this particular pattern. -/
theorem alternating_breaks {n : ℕ} (hn : 20000 < n) :
    ∃ t, ¬ (Down (step^[t] n) ↔ t%2 = 1) := by
  by_contra! h
  have := alternating_only_five h
  omega

end
end A399721

end

-- A399721.Graph
section

/-!
# Obstruction for any fixed finite observation graph

Each edge must have a real witness above B, including its endpoint.
The proof repeats an even-length walk in the graph. It never repeats
an integer by assumption.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2

universe u
variable {S : Type u}

/-- Exact projected edge relation. The proposition d records a downshift. -/
def Edge (B : ℕ) (observe : ℕ → S) (a : S) (d : Prop) (b : S) : Prop :=
  ∃ x, B < x ∧ B < step x ∧ observe x = a ∧ observe (step x) = b ∧ (Down x ↔ d)

lemma true_alternation (B T : ℕ) :
    ∃ n, ∀ t ≤ T, B < step^[t] n ∧ (Down (step^[t] n) ↔ t%2 = 1) := by
  obtain ⟨n,hn,_,hh⟩ := every_label 4 T B 1
  refine ⟨n, fun t ht => ?_⟩
  have hm := hh t ht
  exact ⟨hn.trans_le hm.1, (hm.2.1.down le_rfl).trans (base_info t).2.1⟩

lemma repeat_even [Fintype S] (f : ℕ → S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ f (2*i) = f (2*j) := by
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => f (2*i.val)) (by simp)
  have hne := Fin.val_ne_of_ne hn
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i.val,j.val,h,by omega,he⟩
  · exact ⟨j.val,i.val,h,by omega,he.symm⟩

/-- No finite observation of the current integer suffices to force
three fifths on *all graph paths* via the exact high-to-high edges. -/
theorem alternating_graph_path [Fintype S] (B : ℕ) (observe : ℕ → S) :
    ∃ path : ℕ → S, ∃ p : ℕ, 0 < p ∧
      (∀ t, path (t+p) = path t) ∧
      (∀ t, Edge B observe (path t) (t%2 = 1) (path (t+1))) := by
  obtain ⟨n,hn⟩ := true_alternation B (2 * Fintype.card S)
  let f := fun t => observe (step^[t] n)
  obtain ⟨i,j,hij,hj,he⟩ := repeat_even f
  let p := 2*(j-i)
  have hp : 0 < p := by unfold p; omega
  let path := fun t => f (2*i + t%p)
  refine ⟨path,p,hp,fun t => ?_,fun t => ?_⟩
  · unfold path
    rw [Nat.add_mod_right]
  · let s := 2*i + t%p
    have hlt := Nat.mod_lt t hp
    have hs : s+1 ≤ 2 * Fintype.card S := by unfold s; unfold p at *; omega
    have hpar : s % 2 = t % 2 := by
      have := Nat.mod_mod_of_dvd t (show 2 ∣ p from ⟨j-i, rfl⟩)
      unfold s; omega
    have hnext : f (s+1) = path (t+1) := by
      unfold path s
      rw [← Nat.mod_add_mod t p 1, Nat.add_assoc]
      by_cases hz : t%p + 1 = p
      · rw [hz, Nat.mod_self, Nat.add_zero, show 2*i+p=2*j by unfold p; omega]
        exact he.symm
      · rw [Nat.mod_eq_of_lt (by omega : t%p+1 < p)]
    refine ⟨step^[s] n, (hn s (by omega)).1, ?_, rfl, ?_, ?_⟩
    · rw [← Function.iterate_succ_apply' step s n]
      exact (hn _ hs).1
    · rw [← Function.iterate_succ_apply' step s n]
      exact hnext
    · rw [← hpar]
      exact (hn s (by omega)).2

lemma alternating_count (t : ℕ) : Nat.count (fun i => i%2 = 1) t = t/2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.count_succ, ih]; split <;> omega

/-- The all-paths requirement corresponding to the open frequency test. -/
def GraphForces (B : ℕ) (observe : ℕ → S) : Prop :=
  ∀ (path : ℕ → S) (d : ℕ → Prop) [DecidablePred d],
    (∀ t, Edge B observe (path t) (d t) (path (t+1))) →
    ∃ t, 0 < t ∧ 3*t ≤ 5*Nat.count d t

theorem no_finite_graph [Fintype S] (B : ℕ) (observe : ℕ → S) :
    ¬ GraphForces B observe := by
  intro hg
  obtain ⟨path,_,_,_,he⟩ := alternating_graph_path B observe
  obtain ⟨t,ht,hc⟩ := hg path (fun i => i%2 = 1) he
  rw [alternating_count] at hc
  omega

end A399721

end

-- A399721.Balance
section

/-!
# The remaining frequency question

A pair is counted at its first time index. Pairs overlap. The
quantitative condition below is equivalent to R2.H2. The qualitative
existence of arbitrarily late equal pairs is unconditional above the cutoff.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2

abbrev S (n t : ℕ) := Down (step^[t] n)

def ss (n k : ℕ) := Nat.count (fun i => S n i ∧ S n (i+1)) k
def dd (n k : ℕ) := Nat.count (fun i => ¬ S n i ∧ ¬ S n (i+1)) k

/-- For a double first, the final operation accounts for the boundary term. -/
lemma pair_identity {n : ℕ} (hd : ¬ Down n) (k : ℕ) :
    2 * downCount n (k+1) + dd n k + (if S n k then 0 else 1) = (k+1) + ss n k := by
  have c (i : ℕ) : downCount n (i+1) = downCount n i + (if S n i then 1 else 0) :=
    Nat.count_succ _ _
  induction k with
  | zero =>
    have h : ¬ S n 0 := hd
    rw [c, if_neg h, if_neg h]
    simp [ss, dd, downCount]
  | succ k ih =>
    have a : dd n (k+1) = dd n k + (if ¬ S n k ∧ ¬ S n (k+1) then 1 else 0) :=
      Nat.count_succ _ _
    have b : ss n (k+1) = ss n k + (if S n k ∧ S n (k+1) then 1 else 0) :=
      Nat.count_succ _ _
    rw [a, b, c (k+1)]
    clear a b c
    split_ifs at ih ⊢ <;> first | omega | tauto

def PairGoal : Prop :=
  ∀ n : ℕ, 20000 < n → (∀ i : ℕ, 20000 < step^[i] n) → ¬ Down n →
    ∃ k : ℕ, S n k ∧ k+1 + 5 * dd n k ≤ 5 * ss n k

lemma last_shift {n t : ℕ} (ht : 0 < t) (h : 3*t ≤ 5*downCount n t) :
    ∃ k, S n k ∧ 3*(k+1) ≤ 5*downCount n (k+1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hs : S n k
    · exact ⟨k,hs,h⟩
    · have he : downCount n (k+1) = downCount n k := by
        simp only [downCount, Nat.count_succ, if_neg hs, add_zero]
      rw [he] at h
      apply ih _ (by omega)
      by_contra! h0
      have := (Nat.count_le (n := k) (fun i => S n i))
      change downCount n k ≤ k at this
      omega

/-- Exact reformulation of the open hypothesis. Neither side is assumed true. -/
theorem h2_iff_pair_goal : H2 ↔ PairGoal := by
  constructor
  · intro h n hn high hd
    obtain ⟨t,ht,hc⟩ := h n hn high
    obtain ⟨k,hk,hf⟩ := last_shift (n := n) ht hc
    have hp := pair_identity hd k
    rw [if_pos hk] at hp
    exact ⟨k,hk,by omega⟩
  · intro h n hn high
    change ∃ t : ℕ, 0 < t ∧ 3*t ≤ 5*downCount n t
    by_cases hd : Down n
    · refine ⟨1,by decide,?_⟩
      have hh : S n 0 := hd
      have h1 : downCount n 1 = 1 := by
        simp only [downCount, Nat.count_succ, if_pos hh, Nat.count_zero, zero_add]
      omega
    · obtain ⟨k,hk,hf⟩ := h n hn high hd
      have hp := pair_identity hd k
      rw [if_pos hk] at hp
      exact ⟨k+1,by omega,by omega⟩

/-- If an orbit stays high, equal neighboring operations must recur
arbitrarily late. No lower density is asserted here. -/
theorem recurring_pairs {n : ℕ} (high : ∀ t : ℕ, 20000 < step^[t] n) (a : ℕ) :
    ∃ t ≥ a, S n t ↔ S n (t+1) := by
  by_contra h
  have flip (t : ℕ) (ht : a ≤ t) : S n (t+1) ↔ ¬ S n t := by
    have hn : ¬ (S n t ↔ S n (t+1)) := fun he => h ⟨t,ht,he⟩
    tauto
  obtain ⟨b,hb,hd⟩ : ∃ b ≥ a, ¬ S n b := by
    by_cases hs : S n a
    · exact ⟨a+1, by omega, fun hh => (flip a le_rfl).mp hh hs⟩
    · exact ⟨a,le_rfl,hs⟩
  have alt (i : ℕ) : S n (i+b) ↔ i%2 = 1 := by
    induction i with
    | zero => simpa using hd
    | succ i ih =>
      rw [show i.succ+b=i+b+1 by omega, flip _ (by omega), ih]
      omega
  have hf : step^[b] n = 5 := by
    apply alternating_only_five
    intro i
    rw [← Function.iterate_add_apply]
    exact alt i
  have := high b
  omega

end A399721

end

-- A399721.Carry
section

/-!
# Exact carry intervals for the mod-5 Lucas map

The error E(x) = φ x − U(x) always lies in the same open interval of length
five. A double has one of two signed corrections. A shift needs none.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

lemma phi_tight : 1618033 / 1000000 < φ ∧ φ < 1618034 / 1000000 := by
  have h₁ : (2236066:ℝ)/1000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h₂ : √(5:ℝ) < 2236068/1000000 := by rw [Real.sqrt_lt'] <;> norm_num
  unfold goldenRatio
  constructor <;> linarith

lemma phi_q : q = φ - 1 := by unfold q; linarith [goldenRatio_add_goldenConj]
lemma sqrt_phi : √5 = 2*φ-1 := by unfold goldenRatio; ring

/-- Every endpoint used below has a strictly negative coefficient of φ.
It cannot be E(x) for any natural number x. -/
lemma avoid (x a : ℕ) (b : ℤ) (ha : 0 < a) : err x ≠ (b:ℝ) - a*φ := by
  intro h
  have hp : (0:ℝ) < (x:ℝ)+a := by positivity
  apply goldenRatio_irrational.ne_rational (b + up (indices x)) ((x:ℤ) + a)
  rw [eq_div_iff (by push_cast; exact hp.ne')]
  unfold err at h
  push_cast
  linarith only [h]

lemma tail_sharp {w x y : ℕ} (h : SameDigits w x y) (hy : ∀ i ∈ indices y, i < w) :
    |err x - err y| ≤ √5 * (q^w * (1+q)) := by
  let lo := fun i : ℕ => decide (i < w)
  let hi := fun i : ℕ => decide (¬i < w)
  have hp : ((indices x).filter lo).Perm (indices y) := by
    apply (List.perm_ext_iff_of_nodup ((indices_nodup x).filter lo) (indices_nodup y)).mpr
    intro i
    by_cases hx : i < w
    · simp [lo,hx,h i hx]
    · simp [lo,hx, show i ∉ indices y from fun e => hx (hy i e)]
  have he : conjSum (indices x) = conjSum (indices y) + conjSum ((indices x).filter hi) := by
    have hh : conjSum ((indices x).filter lo) = conjSum (indices y) :=
      (hp.map (fun i => ψ^i)).sum_eq
    rw [← hh]
    exact (List.sum_map_filter_add_sum_map_filter_not (fun i => i < w) (fun i => ψ^i) _).symm
  have hh := (gaps (indices_canonical x)).filter hi
  rw [List.filter_reverse] at hh
  have hb := (sparse_bounds hh w (by
    intro i hmem
    have := (List.mem_filter.mp (List.mem_reverse.mp hmem)).2
    simpa [hi] using this)).1
  unfold err
  rw [coord, coord, ← mul_sub, he, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [conjSum, List.map_reverse, List.sum_reverse] using hb

lemma extend_four {x y : ℕ} (h : SameDigits 4 x y) (h3 : 3 ∈ indices y) :
    SameDigits 5 x y := by
  have h3' := (h 3 (by decide)).mpr h3
  have hx : 4 ∉ indices x := fun e => no_adjacent (indices_canonical x) 3 ⟨h3',e⟩
  have hy : 4 ∉ indices y := fun e => no_adjacent (indices_canonical y) 3 ⟨h3,e⟩
  intro i hi
  by_cases hh : i = 4
  · subst i; exact iff_of_false hx hy
  · exact h i (by omega)

lemma tail_four : √5 * (q^4 * (1+q)) = 7-4*φ := by
  rw [sqrt_phi, phi_q]
  linear_combination (2*φ^4 - 7*φ^3 + 11*φ^2 - 10*φ + 7) * goldenRatio_sq

lemma tail_five : √5 * (q^5 * (1+q)) = 7*φ-11 := by
  rw [show √5 * (q^5 * (1+q)) = (√5 * (q^4*(1+q))) * q by ring,
    tail_four, phi_q]
  linear_combination -4 * goldenRatio_sq

lemma tail_six : √5 * (q^6 * (1+q)) = 18-11*φ := by
  rw [show √5 * (q^6 * (1+q)) = (√5 * (q^5*(1+q))) * q by ring,
    tail_five, phi_q]
  linear_combination 7 * goldenRatio_sq

lemma double_range {x : ℕ} (h : ¬ Down x) :
    (1-2*φ < err x ∧ err x < 8-6*φ) ∨ (3-φ < err x ∧ err x < 6-2*φ) := by
  have hd : err x ≠ 6-2*φ := by simpa using avoid x 2 6 (by decide)
  have hc : err x ≠ 3-φ := by simpa using avoid x 1 3 (by decide)
  have hb : err x ≠ 8-6*φ := by simpa using avoid x 6 8 (by decide)
  have ha : err x ≠ 1-2*φ := by simpa using avoid x 2 1 (by decide)
  have ⟨hl,hu⟩ := phi_tight
  rcases double_digits h with hh|hh|hh
  · have he := abs_sub_le_iff.mp (tail_sharp hh (by rw [show indices 2 = [0] by decide]; simp))
    have e : err 2 = 2*φ - 1 := by unfold err; rw [show up (indices 2) = 1 by decide]; norm_num; ring
    rw [e, tail_four] at he
    exact Or.inr ⟨by linarith, lt_of_le_of_ne (by linarith) hd⟩
  · have hi : indices 6 = [3,0] := by decide
    have he := abs_sub_le_iff.mp (tail_sharp (extend_four hh (by simp [hi])) (by simp [hi]))
    have e : err 6 = 6*φ - 8 := by unfold err; rw [show up (indices 6) = 8 by decide]; norm_num; ring
    rw [e, tail_five] at he
    exact Or.inr ⟨lt_of_le_of_ne (by linarith) hc.symm, by linarith⟩
  · have hi : indices 5 = [3,1] := by decide
    have he := abs_sub_le_iff.mp (tail_sharp (extend_four hh (by simp [hi])) (by simp [hi]))
    have e : err 5 = 5*φ - 10 := by unfold err; rw [show up (indices 5) = 10 by decide]; norm_num; ring
    rw [e, tail_five] at he
    refine Or.inl ⟨lt_of_le_of_ne (by linarith) ha.symm, lt_of_le_of_ne ?_ hb⟩
    have h5 := extend_four hh (by simp [hi])
    by_cases hv : 5 ∈ indices x
    · have hv' : indices 16 = [5,3,1] := by decide
      have h6 : SameDigits 6 x 16 := by
        intro i hi'
        by_cases h' : i = 5
        · subst i; simp [hv',hv]
        rw [h5 i (by omega),hi,hv']
        simp [h']
      have he6 := abs_sub_le_iff.mp (tail_sharp h6 (by simp [hv']))
      have e6 : err 16 = 16*φ - 28 := by
        unfold err; rw [show up (indices 16) = 28 by decide]; norm_num; ring
      rw [e6,tail_six] at he6
      linarith
    · have h6 : SameDigits 6 x 5 := by
        intro i hi'
        by_cases h' : i = 5
        · subst i; simp [hi,hv]
        exact h5 i (by omega)
      have he6 := abs_sub_le_iff.mp (tail_sharp h6 (by simp [hi]))
      rw [e,tail_six] at he6
      linarith

lemma err_range (x : ℕ) : 1-2*φ < err x ∧ err x < 6-2*φ := by
  obtain ⟨hl,hu⟩ := phi_tight
  by_cases h : Down x
  · have hb : |err (step x)| ≤ √5 * φ := by
      unfold err
      rw [coord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      linarith only [(canonical_bounds (indices_canonical (step x))).1, phi_q]
    rw [err_down h, abs_mul, abs_neg, abs_of_pos goldenRatio_pos, mul_comm _ φ] at hb
    have hz := abs_le.mp (le_of_mul_le_mul_left hb goldenRatio_pos)
    have ha : err x ≠ 1-2*φ := by simpa using avoid x 2 1 (by decide)
    exact ⟨lt_of_le_of_ne (by linarith [sqrt_phi]) ha.symm, by linarith [sqrt_phi]⟩
  · rcases double_range h with h | h <;> constructor <;> linarith

lemma shift_range {x : ℕ} (h : Down x) :
    8-6*φ < err x ∧ err x < 3-φ := by
  have he := err_range (step x)
  rw [err_down h] at he
  constructor
  · apply lt_of_mul_lt_mul_left _ goldenRatio_pos.le
    linarith only [he.2,goldenRatio_sq]
  · apply lt_of_mul_lt_mul_left _ goldenRatio_pos.le
    linarith only [he.1,goldenRatio_sq]

/-- The residue law picks the unique allowed multiple of five. -/
lemma carry_code (x : ℕ) :
    ∃ j : ℤ, 2 * err x - err (2*x) = 5 * (j : ℝ) := by
  let c : ℤ := (up (indices (2*x)) : ℤ) - 2 * up (indices x)
  have hc : c = 5*(c/5) := by
    have h₁ := up_residue (2*x)
    have h₂ := up_residue x
    unfold c; omega
  refine ⟨c/5, ?_⟩
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hc
  change (c : ℝ) = ↑(5*(c/5)) at hreal
  rw [Int.cast_mul, Int.cast_ofNat] at hreal
  rw [← hreal]
  unfold c err
  push_cast
  ring

lemma low_rule {x : ℕ} (he : err x < 8-6*φ) :
    ¬ Down x ∧ err (step x) = 2*err x + 5 := by
  have hd : ¬ Down x := fun h => he.not_ge (shift_range h).1.le
  obtain ⟨j,hj⟩ := carry_code x
  obtain ⟨ha,hb⟩ := err_range (2*x)
  have huh := (err_range x).1
  have ht := phi_tight
  have h₁ : -(2:ℝ) < j := by linarith
  have h₂ : (j:ℝ) < 0 := by linarith
  have h1 : -2 < j := by exact_mod_cast h₁
  have h2 : j < 0 := by exact_mod_cast h₂
  rw [show j = -1 by omega, Int.cast_neg, Int.cast_one] at hj
  exact ⟨hd, by rw [double hd]; linarith only [hj]⟩

lemma high_rule {x : ℕ} (he : 3-φ < err x) :
    ¬ Down x ∧ err (step x) = 2*err x - 5 := by
  have hd : ¬ Down x := fun h => he.not_ge (shift_range h).2.le
  obtain ⟨j,hj⟩ := carry_code x
  obtain ⟨ha,hb⟩ := err_range (2*x)
  have huh := (err_range x).2
  have ht := phi_tight
  have h₁ : (0:ℝ) < j := by linarith
  have h₂ : (j:ℝ) < 2 := by linarith
  have h1 : 0 < j := by exact_mod_cast h₁
  have h2 : j < 2 := by exact_mod_cast h₂
  rw [show j = 1 by omega, Int.cast_one] at hj
  exact ⟨hd, by rw [double hd]; linarith only [hj]⟩

theorem down_exact (x : ℕ) : Down x ↔ 8-6*φ < err x ∧ err x < 3-φ := by
  refine ⟨shift_range, fun h => ?_⟩
  by_contra hn
  rcases double_range hn with h'|h' <;> linarith only [h,h']

lemma gain_first (x t : ℕ) :
    gain x (t+1) = gain (step x) t * (if Down x then φ else 2) := by
  induction t with
  | zero =>
    rw [gain_step]
    simp [gain, downCount]
    rfl
  | succ t ih =>
    rw [gain_step x (t+1), gain_step (step x), Function.iterate_succ_apply step t x, ih, mul_assoc]

lemma exact_expansion {x y : ℕ} (h :
    (err x < 8-6*φ ∧ err y < 8-6*φ) ∨
    (Down x ∧ Down y) ∨
    (3-φ < err x ∧ 3-φ < err y)) :
    |err (step x) - err (step y)| = (if Down x then φ else 2) * |err x - err y| := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [(low_rule hx).2, (low_rule hy).2, if_neg (low_rule hx).1,
      add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  · rw [err_down hx,err_down hy,if_pos hx, ← mul_sub,abs_mul,abs_neg,abs_of_pos goldenRatio_pos]
  · rw [(high_rule hx).2, (high_rule hy).2, if_neg (high_rule hx).1,
      sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

end
end A399721

end

-- A399721.IntegerMap
section

/-!
# Exact integer recurrence with a second Lucas coordinate
One quadratic comparison locates each cut, without a square root or digit scan.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio

def coords (x : ℕ) : ℕ × ℕ := (x,up (indices x))

def below (a b : ℕ) : Prop := a*a + a*b < b*b
instance (a b : ℕ) : Decidable (below a b) := by unfold below; infer_instance

theorem below_iff {a b : ℕ} (ha : 0 < a) :
    below a b ↔ (a:ℝ)*φ < b := by
  have ht : 0 < (b:ℝ) - (a:ℝ)*ψ := by
    have hn := mul_neg_of_pos_of_neg (by exact_mod_cast ha : 0 < (a:ℝ)) goldenConj_neg
    linarith only [hn,Nat.cast_nonneg (α:=ℝ) b]
  have he : ((b:ℝ)-a*φ)*(b-a*ψ) = (b:ℝ)*b - (a*a+a*b) := by
    linear_combination (a:ℝ)^2 * goldenRatio_mul_goldenConj -
      (a:ℝ)*(b:ℝ) * goldenRatio_add_goldenConj
  have hh : below a b ↔ (a:ℝ)*a+a*b < (b:ℝ)*b := by unfold below; norm_cast
  rw [hh,← sub_pos,← he, mul_pos_iff_of_pos_right ht, sub_pos]

def tick (v : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  let (x,u) := v
  if below (x+6) (u+8) then ((2*x,2*u-5),0)
  else if below (x+1) (u+3) then ((u-x,x),1)
  else ((2*x,2*u+5),0)

lemma below_lower (x : ℕ) : below (x+6) (up (indices x)+8) ↔ err x < 8-6*φ := by
  rw [below_iff (by omega)]
  unfold err
  push_cast
  constructor <;> intro h <;> linarith only [h]

lemma below_upper (x : ℕ) : below (x+1) (up (indices x)+3) ↔ err x < 3-φ := by
  rw [below_iff (by omega)]
  unfold err
  push_cast
  constructor <;> intro h <;> linarith only [h]

/-- The counter increments by exactly one on a registered downshift. -/
theorem tick_correct (x : ℕ) :
    tick (coords x) = (coords (step x), if Down x then 1 else 0) := by
  unfold coords
  simp only [tick]
  by_cases hl : below (x+6) (up (indices x)+8)
  · obtain ⟨hd,he⟩ := low_rule ((below_lower x).mp hl)
    rw [double hd] at he
    unfold err at he
    push_cast at he
    have hu : up (indices (2*x)) + 5 = 2*up (indices x) := by
      exact_mod_cast (show (up (indices (2*x)):ℝ)+5 = 2*up (indices x) by linarith only [he])
    rw [if_pos hl, if_neg hd, double hd, ← hu, Nat.add_sub_cancel]
  rw [if_neg hl]
  by_cases hu : below (x+1) (up (indices x)+3)
  · have hne : err x ≠ 8-6*φ := by simpa using avoid x 6 8 (by decide)
    have hd := (down_exact x).mpr ⟨lt_of_le_of_ne (le_of_not_gt (mt (below_lower x).mpr hl))
      hne.symm,(below_upper x).mp hu⟩
    rw [if_pos hu, if_pos hd, down_up hd, up_down hd, Nat.add_sub_cancel_left]
  · have hne : err x ≠ 3-φ := by simpa using avoid x 1 3 (by decide)
    obtain ⟨hd,he⟩ := high_rule (lt_of_le_of_ne
      (le_of_not_gt (mt (below_upper x).mpr hu)) hne.symm)
    rw [double hd] at he
    unfold err at he
    push_cast at he
    have ha : up (indices (2*x)) = 2*up (indices x)+5 := by
      exact_mod_cast (show (up (indices (2*x)):ℝ) = 2*up (indices x)+5 by linarith only [he])
    rw [if_neg hu, if_neg hd, double hd, ha]

lemma count_add (n a b : ℕ) :
    downCount n (a+b) = downCount n a + downCount (step^[a] n) b := by
  unfold downCount
  rw [Nat.count_add]
  simp only [Nat.add_comm a,Function.iterate_add_apply]

/-- The last component says that every positive prefix has strictly
fewer than three shifts per five operations. -/
structure Prefix where
  pos : ℕ × ℕ
  shifts : ℕ
  missed : Bool
  deriving DecidableEq

def run (v : ℕ × ℕ) : ℕ → Prefix
  | 0 => ⟨v,0,true⟩
  | t+1 =>
    let p := run v t
    let z := tick p.pos
    let d := p.shifts + z.2
    ⟨z.1,d,p.missed && decide (5*d < 3*(t+1))⟩

theorem run_correct (n t : ℕ) :
    (run (coords n) t).pos = coords (step^[t] n) ∧
    (run (coords n) t).shifts = downCount n t ∧
    ((run (coords n) t).missed = true ↔ ∀ j, 0 < j → j ≤ t → 5*downCount n j < 3*j) := by
  induction t with
  | zero => simp [run,downCount]; intro j h h0; omega
  | succ t ih =>
    have hc : downCount n (t+1) = downCount n t + if Down (step^[t] n) then 1 else 0 :=
      Nat.count_succ _ _
    simp only [run,ih.1,tick_correct,ih.2.1,←hc,Bool.and_eq_true,decide_eq_true_eq,ih.2.2,
      Function.iterate_succ_apply',true_and]
    constructor
    · rintro ⟨h,hh⟩ j hp hj
      by_cases he : j = t+1
      · subst j; exact hh
      · exact h j hp (by omega)
    · intro h
      exact ⟨fun j hp hj => h j hp (by omega),h _ (by omega) le_rfl⟩

end A399721

end

-- A399721.Cells
section

/-!
# A finite interval certificate

The 18 endpoints are algebraic numbers, all of the form b − a φ with
a positive integer a. Each open cell maps into consecutive cells. No
claim about realizing arbitrary graph paths is needed for the upper bound.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

def wall : ℕ → ℝ
  | 0 => 1 - 2*φ
  | 1 => 48 - 31*φ
  | 2 => 37 - 24*φ
  | 3 => 8 - 6*φ
  | 4 => 73 - 46*φ
  | 5 => 62 - 39*φ
  | 6 => 33 - 21*φ
  | 7 => 4 - 3*φ
  | 8 => 87 - 54*φ
  | 9 => 7 - 4*φ
  | 10 => 54 - 33*φ
  | 11 => 101 - 62*φ
  | 12 => 79 - 48*φ
  | 13 => 3 - 1*φ
  | 14 => 21 - 12*φ
  | 15 => 39 - 23*φ
  | 16 => 46 - 27*φ
  | 17 => 6 - 2*φ
  | _ => 0

def firstCell : ℕ → ℕ
  | 0 => 9
  | 1 => 11
  | 2 => 12
  | 3 => 16
  | 4 => 15
  | 5 => 14
  | 6 => 13
  | 7 => 10
  | 8 => 7
  | 9 => 6
  | 10 => 5
  | 11 => 1
  | 12 => 0
  | 13 => 0
  | 14 => 2
  | 15 => 4
  | 16 => 8
  | _ => 0

def pastCell : ℕ → ℕ
  | 0 => 11
  | 1 => 12
  | 2 => 14
  | 3 => 17
  | 4 => 16
  | 5 => 15
  | 6 => 14
  | 7 => 13
  | 8 => 10
  | 9 => 7
  | 10 => 6
  | 11 => 5
  | 12 => 1
  | 13 => 2
  | 14 => 4
  | 15 => 8
  | 16 => 9
  | _ => 0

def mass : ℕ → ℕ
  | 0 => 175111
  | 1 => 696537
  | 2 => 341367
  | 3 => 433483
  | 4 => 664453
  | 5 => 252693
  | 6 => 284261
  | 7 => 836052
  | 8 => 1329220
  | 9 => 162332
  | 10 => 144305
  | 11 => 1219710
  | 12 => 100000
  | 13 => 497770
  | 14 => 442492
  | 15 => 1163527
  | 16 => 759075
  | _ => 0

def Next (i : ℕ) := Finset.Ico (firstCell i) (pastCell i)
def Cell (i x : ℕ) := wall i < err x ∧ err x < wall (i+1)
def rate : ℝ := 175111 / 100000

lemma wall_ne (x i : ℕ) (hi : i ≤ 17) : err x ≠ wall i := by
  interval_cases i
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 2 1 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 31 48 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 24 37 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 6 8 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 46 73 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 39 62 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 21 33 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 3 4 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 54 87 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 4 7 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 33 54 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 62 101 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 48 79 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 1 3 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 12 21 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 23 39 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 27 46 (by decide)
  · simpa only [wall, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one] using avoid x 2 6 (by decide)

lemma wall_inc (i : ℕ) (hi : i < 17) : wall i < wall (i+1) := by
  obtain ⟨hl,hu⟩ := phi_tight
  interval_cases i <;> norm_num only [wall, Nat.reduceAdd] <;> linarith only [hl,hu]

lemma wall_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 17) : wall i ≤ wall j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (wall_inc j (by omega)).le

lemma all_cells (x : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 17)
    (h : wall a < err x ∧ err x < wall b) :
    ∃ i ∈ Finset.Ico a b, Cell i x := by
  have he : ∃ j, a ≤ j ∧ err x < wall j := ⟨b,hab,h.2⟩
  let j := Nat.find he
  have hs : a ≤ j ∧ err x < wall j := Nat.find_spec he
  have hle : j ≤ b := Nat.find_min' he ⟨hab,h.2⟩
  have hn : j ≠ a := by intro e; exact h.1.not_gt (e ▸ hs.2)
  have hlt : j-1 < Nat.find he := by change j-1<j; omega
  have h₁ : ¬ err x < wall (j-1) := fun hh => Nat.find_min he hlt ⟨by omega,hh⟩
  refine ⟨j-1, Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
    lt_of_le_of_ne (le_of_not_gt h₁) (wall_ne x _ (by omega)).symm, ?_⟩
  rw [show j-1+1=j by omega]; exact hs.2

lemma starts (x : ℕ) : ∃ i ∈ Finset.range 17, Cell i x := by
  obtain ⟨i,hi,hx⟩ := all_cells x (by decide : 0 ≤ 17) le_rfl (err_range x)
  exact ⟨i, Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2, hx⟩

lemma index_checks : ∀ i : Fin 17,
    firstCell i ≤ pastCell i ∧ pastCell i ≤ 17 ∧ 100000 ≤ mass i ∧
    100000 * (∑ j ∈ Next i, mass j) ≤ 175111 * mass i := by
  decide +kernel

lemma total_mass : (∑ i ∈ Finset.range 17, mass i) ≤ 96 * 100000 := by
  decide +kernel

lemma cell_low {i x : ℕ} (h : Cell i x) (hi : i < 3) : err x < 8-6*φ :=
  h.2.trans_le (wall_mono (j:=3) hi (by decide))

lemma cell_mid {i x : ℕ} (h : Cell i x) (h₁ : 3 ≤ i) (h₂ : i < 13) : Down x := by
  rw [down_exact]
  exact ⟨(wall_mono h₁ (by omega)).trans_lt h.1, by
    simpa only [wall, one_mul] using h.2.trans_le (wall_mono (j:=13) h₂ (by decide))⟩

lemma cell_high {i x : ℕ} (h : Cell i x) (h₁ : 13 ≤ i) (hi : i < 17) :
    3-φ < err x := by
  simpa only [wall, one_mul] using (wall_mono h₁ (by omega)).trans_lt h.1

lemma same_cell {i x y : ℕ} (hi : i < 17) (hx : Cell i x) (hy : Cell i y) :
    |err (step x) - err (step y)| = (if Down x then φ else 2) * |err x - err y| := by
  apply exact_expansion
  by_cases hl : i < 3
  · exact Or.inl ⟨cell_low hx hl,cell_low hy hl⟩
  by_cases hm : i < 13
  · exact Or.inr (Or.inl ⟨cell_mid hx (by omega) hm,cell_mid hy (by omega) hm⟩)
  exact Or.inr (Or.inr ⟨cell_high hx (by omega) hi,cell_high hy (by omega) hi⟩)

lemma maps_low (i : ℕ) (hi : i < 3) :
    wall (firstCell i) = 2 * wall i + 5 ∧
    wall (pastCell i) = 2 * wall (i+1) + 5 := by
  interval_cases i <;> norm_num [firstCell,pastCell,wall] <;> constructor <;> ring

lemma maps_middle (i : ℕ) (ha : 3 ≤ i) (hb : i < 13) :
    wall (firstCell i) = -φ * wall (i+1) ∧
    wall (pastCell i) = -φ * wall i := by
  interval_cases i <;> norm_num only [firstCell,pastCell,wall,Nat.reduceAdd] <;>
    constructor <;> linarith only [goldenRatio_sq]

lemma maps_high (i : ℕ) (ha : 13 ≤ i) (hi : i < 17) :
    wall (firstCell i) = 2 * wall i - 5 ∧
    wall (pastCell i) = 2 * wall (i+1) - 5 := by
  interval_cases i <;> norm_num only [firstCell,pastCell,wall,Nat.reduceAdd] <;> constructor <;> ring

theorem transition {i x : ℕ} (hi : i < 17) (h : Cell i x) :
    ∃ j ∈ Next i, Cell j (step x) := by
  have hc := index_checks ⟨i,hi⟩
  apply all_cells (step x) hc.1 hc.2.1
  by_cases hl : i < 3
  · rw [(maps_low _ hl).1,(maps_low _ hl).2,(low_rule (cell_low h hl)).2]
    constructor <;> linarith only [h.1,h.2]
  by_cases hm : i < 13
  · have hh := maps_middle i (by omega) hm
    rw [hh.1,hh.2,err_down (cell_mid h (by omega) hm)]
    exact ⟨mul_lt_mul_of_neg_left h.2 (neg_neg_of_pos goldenRatio_pos),
      mul_lt_mul_of_neg_left h.1 (neg_neg_of_pos goldenRatio_pos)⟩
  have hh := maps_high i (by omega) hi
  rw [hh.1,hh.2,(high_rule (cell_high h (by omega) hi)).2]
  constructor <;> linarith only [h.1,h.2]

end
end A399721

end

-- A399721.Packing
section

/-!
# Packing integer starts by expanded error

For any finite set of starts we can label each start by its current value.
Under an exact error expansion large enough to separate every pair, a
weighted recursion through the real cells bounds the number of starts.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
open Finset
noncomputable section

lemma range_width (x y : ℕ) : |err x - err y| < 5 := by
  rw [abs_sub_lt_iff]
  obtain ⟨hx,hx'⟩ := err_range x
  obtain ⟨hy,hy'⟩ := err_range y
  constructor <;> linarith

/-- A separated family cannot have two members in an unrefined interval
once the remaining number of steps reaches zero. -/
def Apart (A : Finset ℕ) (f : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 5 ≤ gain (f x) t * |err (f x) - err (f y)|

lemma apart_sub {A B : Finset ℕ} {f : ℕ → ℕ} {t : ℕ}
    (h : Apart A f t) (hsub : B ⊆ A) : Apart B f t :=
  fun x hx y hy => h x (hsub hx) y (hsub hy)

lemma apart_step {A : Finset ℕ} {f : ℕ → ℕ} {t i : ℕ} (hi : i < 17)
    (h : Apart A f (t+1)) (hc : ∀ x ∈ A, Cell i (f x)) :
    Apart A (fun x => step (f x)) t := by
  intro x hx y hy hxy
  have hh := h x hx y hy hxy
  rw [gain_first, mul_assoc, ← same_cell hi (hc x hx) (hc y hy)] at hh
  exact hh

lemma cover_card {A J : Finset ℕ} (P : ℕ → ℕ → Prop) [∀ j, DecidablePred (P j)]
    (h : ∀ x ∈ A, ∃ j ∈ J, P j x) :
    (A.card : ℝ) ≤ ∑ j ∈ J, ((A.filter (P j)).card : ℝ) := by
  have hs : A ⊆ J.biUnion (fun j => A.filter (P j)) := by
    intro x hx
    obtain ⟨j,hj,hp⟩ := h x hx
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,hp⟩⟩
  have hh := (card_le_card hs).trans card_biUnion_le
  exact_mod_cast hh

lemma rate_pos : 0 < rate := by unfold rate; norm_num

lemma weight_step {i : ℕ} (hi : i < 17) :
    (∑ j ∈ Next i, (mass j : ℝ)) ≤ (mass i : ℝ) * rate := by
  have hh : (100000:ℝ) * (∑ j ∈ Next i, (mass j : ℝ)) ≤ 175111 * (mass i : ℝ) := by
    exact_mod_cast (index_checks ⟨i,hi⟩).2.2.2
  unfold rate
  linarith only [hh]

theorem cell_packing (t : ℕ) (A : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < 17)
    (hc : ∀ x ∈ A, Cell i (f x)) (h : Apart A f t) :
    (A.card : ℝ)*100000 ≤ (mass i : ℝ)*rate^t := by
  classical
  induction t generalizing A f i with
  | zero =>
    have hs : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra hxy
      have hh := h x hx y hy hxy
      simp [gain,downCount] at hh
      exact (range_width _ _).not_ge hh
    rw [pow_zero,mul_one]
    have hu : 100000 ≤ mass i := (index_checks ⟨i,hi⟩).2.2.1
    exact_mod_cast (show A.card*100000 ≤ mass i by omega)
  | succ t ih =>
    let g := fun x => step (f x)
    let P := fun j x => Cell j (g x)
    let B := fun j => A.filter (P j)
    have ha : Apart A g t := apart_step hi h hc
    have hcover : (A.card : ℝ) ≤ ∑ j ∈ Next i, ((B j).card : ℝ) :=
      cover_card P (fun x hx => transition hi (hc x hx))
    have hsum : ∀ j ∈ Next i, ((B j).card : ℝ)*100000 ≤ (mass j : ℝ)*rate^t := by
      intro j hj
      have hj' : j < 17 := (mem_Ico.mp hj).2.trans_le (index_checks ⟨i,hi⟩).2.1
      exact ih (B j) g j hj' (fun x hx => (mem_filter.mp hx).2)
        (apart_sub ha (filter_subset _ _))
    calc
      _ ≤ (∑ j ∈ Next i, ((B j).card : ℝ))*100000 :=
        mul_le_mul_of_nonneg_right hcover (by norm_num)
      _ ≤ ∑ j ∈ Next i, (mass j:ℝ)*rate^t := by rw [sum_mul]; exact sum_le_sum hsum
      _ ≤ ((mass i:ℝ)*rate)*rate^t := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (weight_step hi) (pow_nonneg rate_pos.le _)
      _ = _ := by rw [pow_succ']; ring

theorem packing {t : ℕ} (A : Finset ℕ) (h : Apart A id t) :
    (A.card : ℝ) ≤ 96*rate^t := by
  classical
  let B := fun i => A.filter (Cell i)
  have hcover : (A.card : ℝ) ≤ ∑ i ∈ range 17, ((B i).card : ℝ) :=
    cover_card Cell (fun x _ => starts x)
  have hsum : ∀ i ∈ range 17, ((B i).card : ℝ)*100000 ≤ (mass i:ℝ)*rate^t := by
    intro i hi
    exact cell_packing t (B i) id i (mem_range.mp hi) (fun x hx => (mem_filter.mp hx).2)
      (apart_sub h (filter_subset _ _))
  have hw : (∑ i ∈ range 17, (mass i : ℝ)) ≤ 96*100000 := by exact_mod_cast total_mass
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ)<100000)
  calc
    _ ≤ (∑ i ∈ range 17, ((B i).card : ℝ))*100000 :=
      mul_le_mul_of_nonneg_right hcover (by norm_num)
    _ ≤ ∑ i ∈ range 17, (mass i:ℝ)*rate^t := by rw [sum_mul]; exact sum_le_sum hsum
    _ ≤ (96*100000)*rate^t := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg rate_pos.le _)
    _ = _ := by ring

end
end A399721

end

-- A399721.Height
section

/-!
# The height-dependent separation estimate

For two starts congruences on the five-point rosette make the algebraic
norm of their error difference a multiple of five. A run with at most
three shifts per five operations expands this difference by at least
4φ³ per five operations, averaged over the full run.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
open Finset
noncomputable section

lemma norm_five {d u : ℤ} (hd : d ≠ 0) (h : ∃ k : ℤ, u = 3*d - 5*k) :
    5 ≤ |φ * (d : ℝ) - u| * |ψ * (d : ℝ) - u| := by
  obtain ⟨k,hk⟩ := h
  let v : ℤ := d^2 - 5*d*k + 5*k^2
  have he : (φ*(d:ℝ) - u)*(ψ*(d:ℝ) - u) = 5 * (v:ℝ) := by
    have he' : (φ*(d:ℝ) - u)*(ψ*(d:ℝ) - u) =
        (u:ℝ)^2 - (d:ℝ)*u - (d:ℝ)^2 := by
      linear_combination (d:ℝ)^2 * goldenRatio_mul_goldenConj -
        (d:ℝ) * (u:ℝ) * goldenRatio_add_goldenConj
    rw [he',hk]
    unfold v
    push_cast
    ring
  have hn := norm_min (u := u) hd
  rw [← abs_mul,he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)] at hn ⊢
  have hv : v ≠ 0 := by
    intro h0; rw [h0,Int.cast_zero,abs_zero,mul_zero] at hn; norm_num at hn
  have hab : (1:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast Int.one_le_abs hv
  linarith only [hab]

/-- No digit assumptions or agreement are required here. -/
theorem height_separation {x y : ℕ} (hne : x ≠ y) :
    5 ≤ |err x - err y| * (5 + 3*|(x:ℝ)-y|) := by
  let d : ℤ := (x:ℤ) - y
  let u : ℤ := (up (indices x):ℤ) - up (indices y)
  have hd : d ≠ 0 := by unfold d; omega
  have hm : ∃ k : ℤ, u = 3*d - 5*k := by
    refine ⟨(3*d-u)/5, ?_⟩
    have hx := up_residue x
    have hy := up_residue y
    unfold d u; omega
  have h1 : φ * (d:ℝ) - u = err x - err y := by
    unfold d u err
    push_cast
    ring
  have h2 : ψ * (d:ℝ) - u = (err x - err y) - √5 * ((x:ℝ)-y) := by
    rw [← h1,← goldenRatio_sub_goldenConj]
    unfold d; push_cast; ring
  have hn := norm_five hd hm
  rw [h1,h2] at hn
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans (abs_sub_le _ 0 _)
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add (range_width x y).le
    (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (abs_nonneg _))

/-- Lower expansion per five steps, rounded down for an integer certificate. -/
def growth : ℝ := 847/50

lemma growth_gt : 1 < growth := by norm_num [growth]

lemma growth_bound_five : growth ≤ 2^2 * φ^3 := by
  have he : φ^3 = 2*φ + 1 := by linear_combination (φ+1)*goldenRatio_sq
  unfold growth
  rw [he]
  linarith only [phi_tight.1]

theorem expansion_of_few_shifts {x m : ℕ} (h : downCount x (5*m) ≤ 3*m) :
    growth^m ≤ gain x (5*m) := by
  let s := downCount x (5*m)
  have hs : s ≤ 3*m := h
  have hp := goldenRatio_pos
  calc
    _ ≤ ((2:ℝ)^2 * φ^3)^m :=
      pow_le_pow_left₀ (le_trans zero_le_one growth_gt.le) growth_bound_five m
    _ = (2:ℝ)^(2*m) * (φ^(3*m-s) * φ^s) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs]
    _ ≤ (2:ℝ)^(2*m) * (2^(3*m-s) * φ^s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp.le goldenRatio_lt_two.le _) (by positivity)) (by positivity)
    _ = gain x (5*m) := by
      rw [← mul_assoc,← pow_add,show 2*m+(3*m-s)=5*m-s by omega]; rfl

lemma apart_of_height {m N : ℕ} {A : Finset ℕ}
    (hN : 5 + 3*(N:ℝ) ≤ growth^m)
    (diam : ∀ x ∈ A, ∀ y ∈ A, |(x:ℝ) - y| ≤ N)
    (h : ∀ x ∈ A, downCount x (5*m) ≤ 3*m) : Apart A id (5*m) := by
  intro x hx y hy hne
  have hle : 5 + 3*|(x:ℝ) - y| ≤ gain x (5*m) := by
    apply le_trans _ (expansion_of_few_shifts (h x hx))
    apply le_trans _ hN
    linarith only [diam x hx y hy]
  change 5 ≤ gain x (5*m) * |err x - err y|
  rw [mul_comm]
  exact (height_separation hne).trans (mul_le_mul_of_nonneg_left hle (abs_nonneg _))

/-- A uniform estimate for any finite set in an interval of length N.
Even equality with the target shift fraction is included in this count. -/
theorem few_shifts_card {A : Finset ℕ} {m N : ℕ}
    (hN : 5 + 3*(N:ℝ) ≤ growth^m)
    (diam : ∀ x ∈ A, ∀ y ∈ A, |(x:ℝ)-y| ≤ N)
    (h : ∀ x ∈ A, downCount x (5*m) ≤ 3*m) :
    (A.card : ℝ) ≤ 96 * rate^(5*m) :=
  packing A (apart_of_height hN diam h)

end
end A399721

end

-- A399721.Density
section

/-!
# A uniform power saving for missed prefixes

For intervals of N consecutive starts, use 5 times the first exponent m
for which (847/50)^m reaches 5+3N. The number of starts still missing
a qualifying prefix is bounded by 13056 N^(99/100), uniformly in the
left endpoint. This concerns finite prefixes, not convergence of orbits.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2
open Finset
noncomputable section

/-- The small gap in growth rates is verified with rational arithmetic. -/
lemma rate_fifth : rate^5 ≤ 8233/500 := by norm_num [rate]

theorem rate_gap : (rate^5)^100 ≤ growth^99 := by
  apply (pow_le_pow_left₀ (pow_nonneg rate_pos.le _) rate_fifth 100).trans
  norm_num [growth]

lemma scale_exists (N : ℕ) : ∃ m : ℕ, 5 + 3*(N:ℝ) ≤ growth^m :=
  (pow_unbounded_of_one_lt (5 + 3*(N:ℝ)) growth_gt).imp (fun _ h => h.le)

def blocks (N : ℕ) := Nat.find (scale_exists N)
def horizon (N : ℕ) := 5 * blocks N

lemma blocks_spec (N : ℕ) : 5 + 3*(N:ℝ) ≤ growth^(blocks N) :=
  Nat.find_spec (scale_exists N)

lemma blocks_pos (N : ℕ) : 0 < blocks N := by
  by_contra! h
  have ht := blocks_spec N
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at ht
  linarith [Nat.cast_nonneg (α:=ℝ) N]

lemma blocks_upper {N : ℕ} (hN : 1 ≤ N) :
    growth^(blocks N - 1) ≤ 8*(N:ℝ) := by
  have hp := blocks_pos N
  have ht : blocks N - 1 < Nat.find (scale_exists N) := by
    change blocks N - 1 < blocks N; omega
  have h := lt_of_not_ge (Nat.find_min (scale_exists N) ht)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [h,hn]

lemma scaled_card {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (h : (A.card:ℝ) ≤ 96 * rate^(horizon N)) :
    (A.card : ℝ)^100 ≤ 13056^100 * (N:ℝ)^99 := by
  let k := blocks N - 1
  have hs : blocks N = k+1 := by have := blocks_pos N; unfold k; omega
  have hr := rate_pos
  have hg := growth_gt
  have ha : (A.card:ℝ) ≤ (96*17) * (rate^5)^k := by
    apply h.trans
    unfold horizon
    rw [hs,pow_mul,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [rate_fifth]) (by norm_num)) (by positivity)
  calc
    _ ≤ ((96*17) * (rate^5)^k)^100 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha _
    _ = (96*17:ℝ)^100 * ((rate^5)^100)^k := by rw [mul_pow, ← pow_mul (rate^5), ← pow_mul (rate^5), Nat.mul_comm k]
    _ ≤ (96*17:ℝ)^100 * (growth^99)^k := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rate_gap _) (by norm_num)
    _ = (96*17:ℝ)^100 * (growth^k)^99 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 99]
    _ ≤ (96*17:ℝ)^100 * (8*(N:ℝ))^99 := by
      have hp : 0 < growth := lt_trans zero_lt_one hg
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg hp.le _) (blocks_upper hN) _) (by norm_num)
    _ ≤ _ := by
      rw [mul_pow (8:ℝ), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num

/-- Includes even starts that meet the three-fifths target with equality
at this time, or that may already have succeeded earlier. -/
def slow (a N : ℕ) : Finset ℕ :=
  (Ico a (a+N)).filter (fun x => downCount x (horizon N) ≤ 3*blocks N)

/-- A single common horizon works for all but O(N^0.99) starts, with
no restriction on the position of the interval or on the future orbit. -/
theorem slow_power (a N : ℕ) (hN : 1 ≤ N) :
    ((slow a N).card : ℝ)^100 ≤ 13056^100 * (N:ℝ)^99 := by
  apply scaled_card hN
  apply few_shifts_card (blocks_spec N)
  · intro x hx y hy
    have h1 := mem_Ico.mp (mem_filter.mp hx).1
    have h2 := mem_Ico.mp (mem_filter.mp hy).1
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast (by omega : _ ≤ _)
  · intro x hx; exact (mem_filter.mp hx).2

/-- Strict success at one time implies a qualifying prefix ending in a shift. -/
lemma qualifying_last {n t : ℕ} (h : 3*t < 5 * downCount n t) :
    ∃ k < t, S n k ∧ 3*(k+1) < 5*downCount n (k+1) := by
  induction t with
  | zero => simp [downCount] at h
  | succ k ih =>
    by_cases hs : S n k
    · exact ⟨k,by omega,hs,h⟩
    · have he : downCount n (k+1) = downCount n k := by
        simp only [downCount,Nat.count_succ,if_neg hs,add_zero]
      rw [he] at h
      obtain ⟨j,hj,ha,hb⟩ := ih (by omega)
      exact ⟨j,by omega,ha,hb⟩

/-- Success in the first T steps, in the exact pair notation of R2.H2. -/
def PairWithin (n T : ℕ) : Prop := Down n ∨
  ∃ k < T, S n k ∧ k+1 + 5*dd n k ≤ 5*ss n k

theorem outside_slow {a N n : ℕ} (hn : n ∈ Ico a (a+N)) (hd : ¬ Down n)
    (hf : n ∉ slow a N) :
    ∃ k < horizon N, S n k ∧ k+1 + 5*dd n k < 5*ss n k := by
  have hs : 3*blocks N < downCount n (horizon N) :=
    lt_of_not_ge fun h => hf (mem_filter.mpr ⟨hn,h⟩)
  obtain ⟨k,hk,he,hb⟩ := qualifying_last (n:=n) (t:=horizon N) (by unfold horizon at *; omega)
  have hp := pair_identity hd k
  rw [if_pos he] at hp
  exact ⟨k,hk,he,by omega⟩

def misses (a N : ℕ) : Finset ℕ := by
  classical
  exact (Ico a (a+N)).filter (fun n => ¬ PairWithin n (horizon N))

theorem misses_power (a N : ℕ) (hN : 1 ≤ N) :
    ((misses a N).card : ℝ)^100 ≤ 13056^100 * (N:ℝ)^99 := by
  classical
  have hsub : misses a N ⊆ slow a N := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    by_contra hf
    have hd : ¬ Down n := fun h => hb (Or.inl h)
    obtain ⟨k,hk,he,hc⟩ := outside_slow ha hd hf
    exact hb (Or.inr ⟨k,hk,he,hc.le⟩)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hsub)) _).trans
    (slow_power a N hN)

/-- The fraction of exceptions tends to zero uniformly over all intervals. -/
theorem almost_all_pairs (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, ((misses a N).card:ℝ) < ε * N := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((13056:ℝ)^100 / ε^100)
  refine ⟨M+1, fun N hN a => ?_⟩
  have hn : (M:ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hn' : 0 < (N:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg M) hn
  have ht := (div_lt_iff₀ (by positivity : 0 < ε^100)).mp (hM.trans hn)
  apply (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 100 ≠ 0)).mp
  refine (misses_power a N (by omega)).trans_lt ?_
  calc
    _ < ((N:ℝ) * ε^100) * (N:ℝ)^99 := mul_lt_mul_of_pos_right ht (by positivity)
    _ = _ := by rw [mul_pow, show (N:ℝ)^100 = (N:ℝ)^99 * N from pow_succ _ 99]; ring

end
end A399721

end

-- A399721.Potential
section

/-!
# An exact height for the infinite-orbit premise

A downshift divides the height by φ. A double multiplies by two and
adds or subtracts five. Above the cutoff the resulting relative error
is small enough to separate two neighboring rational slopes.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

/-- Conjugate coordinate, chosen positive for all positive integers. -/
def height (x : ℕ) : ℝ := (up (indices x):ℝ) - ψ*x

lemma height_eq (x : ℕ) : height x = √5*x - err x := by
  unfold height err
  rw [←goldenRatio_sub_goldenConj]; ring

lemma height_large {x : ℕ} (hx : 20000 < x) : 40000 < height x := by
  have ht : (20001:ℝ) ≤ x := by exact_mod_cast (show 20001 ≤ x by omega)
  have hs : (21:ℝ)/10 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hm := mul_le_mul hs.le ht (by norm_num) (Real.sqrt_nonneg _)
  have he := (err_range x).2
  rw [height_eq]
  linarith only [hm,he,phi_tight.1]

lemma height_down {x : ℕ} (h : Down x) : height (step x) * φ = height x := by
  unfold height
  rw [down_up h, up_down h,Nat.cast_add]
  linear_combination (x:ℝ)*goldenRatio_add_goldenConj -
    (step x:ℝ)*goldenConj_mul_goldenRatio

lemma height_double {x : ℕ} (h : ¬ Down x) :
    height (step x) = 2*height x - 5 ∨ height (step x) = 2*height x + 5 := by
  rw [height_eq,height_eq]
  rcases double_range h with hl|hu
  · left; rw [(low_rule hl.2).2,double h]; push_cast; ring
  · right; rw [(high_rule hu.1).2,double h]; push_cast; ring

def lower : ℝ := 15999/8000
def upper : ℝ := 16001/8000

lemma lower_pos : 0 < lower := by norm_num [lower]
lemma upper_pos : 0 < upper := by norm_num [upper]

lemma double_factors {x : ℕ} (hx : 20000 < x) (hd : ¬ Down x) :
    height x * lower ≤ height (step x) ∧ height (step x) ≤ height x * upper := by
  have hl := height_large hx
  unfold lower upper
  rcases height_double hd with he|he <;> constructor <;> linarith only [he,hl]

lemma orbit_heights {x : ℕ} (t : ℕ) (high : ∀ i < t, 20000 < step^[i] x) :
    height x * lower^(t-downCount x t) ≤ height (step^[t] x) * φ^(downCount x t) ∧
    height (step^[t] x) * φ^(downCount x t) ≤ height x * upper^(t-downCount x t) := by
  induction t with
  | zero => simp [downCount]
  | succ t ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => high i (by omega))
    have hd : downCount x t ≤ t := Nat.count_le _
    by_cases hs : S x t
    · have hc : downCount x (t+1) = downCount x t+1 := by
        simp only [downCount,Nat.count_succ,if_pos hs]
      rw [hc,Nat.add_sub_add_right,pow_succ',Function.iterate_succ_apply',←mul_assoc,
        height_down hs]
      exact ⟨h1,h2⟩
    · have hc : downCount x (t+1) = downCount x t := by
        simp only [downCount,Nat.count_succ,if_neg hs,add_zero]
      obtain ⟨ha,hb⟩ := double_factors (high t (by omega)) hs
      rw [hc,show t+1-downCount x t=t-downCount x t+1 by omega,
        pow_succ lower,pow_succ upper,Function.iterate_succ_apply']
      have hp := pow_nonneg goldenRatio_pos.le (downCount x t)
      constructor
      · calc
          _ = (height x * lower^(t-downCount x t))*lower := by ring
          _ ≤ (height (step^[t] x)*φ^(downCount x t))*lower :=
            mul_le_mul_of_nonneg_right h1 lower_pos.le
          _ = (height (step^[t] x)*lower)*φ^(downCount x t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ha hp
      · calc
          _ ≤ (height (step^[t] x)*upper)*φ^(downCount x t) :=
            mul_le_mul_of_nonneg_right hb hp
          _ = (height (step^[t] x)*φ^(downCount x t))*upper := by ring
          _ ≤ (height x*upper^(t-downCount x t))*upper :=
            mul_le_mul_of_nonneg_right h2 upper_pos.le
          _ = _ := by ring

lemma upper_gap : upper^59 < φ^85 := by
  have h₁ : upper^59 < (1618033/1000000:ℝ)^85 := by norm_num [upper]
  exact h₁.trans_le (pow_le_pow_left₀ (by norm_num) phi_tight.1.le _)

lemma lower_gap : φ^36 < lower^25 := by
  have h₁ : (1618034/1000000:ℝ)^36 < lower^25 := by norm_num [lower]
  exact (pow_le_pow_left₀ goldenRatio_pos.le phi_tight.2.le _).trans_lt h₁

/-- A short rational comparison for paths with at least 85 shifts per
144 operations. The prefix length need not be divisible by 144. -/
lemma upper_contract {d s : ℕ} (h : 85*d ≤ 59*s) (hp : 0 < d+s) :
    upper^d < φ^s := by
  have hu := upper_pos
  have hφ := goldenRatio_pos
  by_cases hd : d = 0
  · rw [hd,pow_zero]
    exact one_lt_pow₀ one_lt_goldenRatio (by omega)
  apply (pow_lt_pow_iff_left₀ (pow_nonneg hu.le d) (pow_nonneg hφ.le s)
    (by decide : 59 ≠ 0)).mp
  rw [←pow_mul,←pow_mul,Nat.mul_comm d,Nat.mul_comm s,pow_mul upper]
  exact (pow_lt_pow_left₀ upper_gap (by positivity) hd).trans_le (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_lt_goldenRatio.le h)

lemma lower_grow {d s : ℕ} (h : 25*s ≤ 36*d) (hp : 0 < d+s) :
    φ^s < lower^d := by
  have hl := lower_pos
  have hφ := goldenRatio_pos
  apply (pow_lt_pow_iff_left₀ (pow_nonneg hφ.le s) (pow_nonneg hl.le d)
    (by decide : 25 ≠ 0)).mp
  rw [←pow_mul,←pow_mul,Nat.mul_comm s,Nat.mul_comm d,pow_mul lower]
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ lower_gap (by positivity) (by omega : d ≠ 0))
  rw [←pow_mul]; exact pow_le_pow_right₀ one_lt_goldenRatio.le h

lemma height_falls {x t : ℕ} (high : ∀ i < t, 20000 < step^[i] x) (ht : 0 < t)
    (hf : 85*t ≤ 144*downCount x t) : height (step^[t] x) < height x := by
  have hh : 20000 < x := high 0 ht
  have hp : 0 < height x := by linarith only [height_large hh]
  have hle : downCount x t ≤ t := Nat.count_le _
  have hcf := upper_contract (d:=t-downCount x t) (s:=downCount x t) (by omega) (by omega)
  exact lt_of_mul_lt_mul_right ((orbit_heights t high).2.trans_lt
    (mul_lt_mul_of_pos_left hcf hp)) (pow_nonneg goldenRatio_pos.le _)

lemma height_rises {x t : ℕ} (high : ∀ i < t, 20000 < step^[i] x) (ht : 0 < t)
    (hf : 61*downCount x t ≤ 36*t) : height x < height (step^[t] x) := by
  have hh : 20000 < x := high 0 ht
  have hp : 0 < height x := by linarith only [height_large hh]
  have hle : downCount x t ≤ t := Nat.count_le _
  have hcg := lower_grow (d:=t-downCount x t) (s:=downCount x t) (by omega) (by omega)
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hcg hp).trans_le
    (orbit_heights t high).1) (pow_nonneg goldenRatio_pos.le _)

/-- A high orbit has a least height because height grows at least
linearly with its integer argument. -/
lemma minimum_height (n : ℕ) :
    ∃ j : ℕ, ∀ t : ℕ, height (step^[j] n) ≤ height (step^[t] n) := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt (height n + 5)
  have bound (x : ℕ) (h : height x ≤ height n) : x < B := by
    have hx : (x : ℝ) ≤ √5*x := by
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by rw [Real.le_sqrt] <;> norm_num)
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [height_eq x] at h
    linarith only [h,hB,hx,(err_range x).2,phi_tight.1]
  let F := (Finset.range B).filter (fun x => ∃ j : ℕ, step^[j] n = x)
  have hn : n ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (bound n le_rfl),0,rfl⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image F height ⟨n,hn⟩
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨j,fun t => ?_⟩
  rw [hj]
  by_cases h : height (step^[t] n) ≤ height n
  · exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound _ h),t,rfl⟩)
  · exact (hmin n hn).trans (le_of_not_ge h)

def StaysHigh (x : ℕ) := ∀ i : ℕ, 20000 < step^[i] x

/-- Any orbit avoiding the cutoff contains a tail with a strict cap
on the shift fraction at *every* positive time. -/
theorem sparse_tail {n : ℕ} (h : StaysHigh n) :
    ∃ j : ℕ, StaysHigh (step^[j] n) ∧
      ∀ t : ℕ, 0 < t → 144*downCount (step^[j] n) t < 85*t := by
  obtain ⟨j,hj⟩ := minimum_height n
  have hh (t : ℕ) : 20000 < step^[t] (step^[j] n) := by
    rw [←Function.iterate_add_apply]; exact h _
  refine ⟨j,hh,fun t ht => ?_⟩
  by_contra! hf
  have he := height_falls (x:=step^[j] n) (fun i _ => hh i) ht hf
  rw [←Function.iterate_add_apply] at he
  exact he.not_ge (hj _)

def WeakerFrequency : Prop :=
  ∀ n : ℕ, StaysHigh n → ∃ t : ℕ, 0 < t ∧ 85*t ≤ 144*downCount n t

theorem h2_iff_weaker : H2 ↔ WeakerFrequency := by
  constructor
  · intro h n hn
    obtain ⟨t,ht,hc⟩ := h n (hn 0) hn
    change 3*t ≤ 5*downCount n t at hc
    exact ⟨t,ht,by omega⟩
  · intro h n _ hn
    obtain ⟨j,hh,hb⟩ := sparse_tail (n:=n) hn
    obtain ⟨t,ht,hs⟩ := h _ hh
    exact ((hb t ht).not_ge hs).elim

def WeakerPairs : Prop :=
  ∀ n : ℕ, StaysHigh n → ¬ Down n →
    ∃ k : ℕ, S n k ∧ 13*(k+1) + 72*dd n k ≤ 72*ss n k

lemma last_weak {n t : ℕ} (ht : 0 < t) (h : 85*t ≤ 144*downCount n t) :
    ∃ k, S n k ∧ 85*(k+1) ≤ 144*downCount n (k+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : S n t
    · exact ⟨t,hs,h⟩
    have he : downCount n (t+1) = downCount n t := by
      simp only [downCount, Nat.count_succ, if_neg hs, add_zero]
    have hl : downCount n t ≤ t := Nat.count_le _
    rw [he] at h
    exact ih (by omega) (by omega)

/-- The original 1/5 pair surplus can be weakened to 13/72 by using
the height minimum on the full high orbit. -/
theorem h2_iff_weaker_pairs : H2 ↔ WeakerPairs := by
  rw [h2_iff_weaker]
  constructor
  · intro h n hn hd
    obtain ⟨t,ht,hc⟩ := h n hn
    obtain ⟨k,hk,hb⟩ := last_weak ht hc
    have hp := pair_identity hd k
    rw [if_pos hk] at hp
    exact ⟨k,hk,by omega⟩
  · intro h n hn
    by_cases hd : Down n
    · refine ⟨1,by decide,?_⟩
      have hh : S n 0 := hd
      have h1 : downCount n 1 = 1 := by
        simp only [downCount,Nat.count_succ,if_pos hh,Nat.count_zero,zero_add]
      omega
    · obtain ⟨k,hk,hb⟩ := h n hn hd
      have hp := pair_identity hd k
      rw [if_pos hk] at hp
      exact ⟨k+1,by omega,by omega⟩

lemma outer_period {x t : ℕ} (hx : x % 5 ≠ 0) (he : step^[t] x = x) : t%4 = 0 := by
  have h := rosette x t
  rw [he,show t= t%4 + 4*(t/4) by omega,pow_add,pow_mul, Nat.mul_mod, Nat.mul_mod (2^(t%4)),
    Nat.pow_mod (2^4),show 2^4 % 5 = 1 by decide,one_pow, Nat.mod_eq_of_lt (by decide : 1 < 5),
    mul_one,Nat.mod_mod,← Nat.mul_mod] at h
  have h4 : t%4 < 4 := Nat.mod_lt _ (by decide)
  generalize t%4 = k at *
  interval_cases k <;> norm_num at h ⊢ <;> omega

/-- A hypothetical return entirely above the cutoff must obey the
two strict slope inequalities. -/
theorem return_window {x t : ℕ} (ht : 0 < t) (high : ∀ i < t, 20000 < step^[i] x)
    (he : step^[t] x = x) :
    36*t < 61*downCount x t ∧ 144*downCount x t < 85*t := by
  constructor
  · by_contra! h
    have hl := height_rises high ht h
    rw [he] at hl
    exact hl.false
  · by_contra! h
    have hl := height_falls high ht h
    rw [he] at hl
    exact hl.false

theorem return_length {x t : ℕ} (ht : 0 < t) (high : ∀ i < t, 20000 < step^[i] x)
    (he : step^[t] x = x) : 205 ≤ t ∧ (x % 5 ≠ 0 → 388 ≤ t) := by
  obtain ⟨hl,hu⟩ := return_window ht high he
  constructor
  · omega
  · intro hx
    have hm := outer_period hx he
    have hb : 144*downCount x t + 4 ≤ 85*t := by omega
    omega

end
end A399721

end

-- A399721.Escape
section

/-!
# A necessary escape rate for any nonperiodic high orbit

The height minimum gives a tail with a uniform cumulative shift cap.
Summing overlapping windows on that tail converts the power saving for
starts into a restriction on the number of distinct visits in a box.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Finset
noncomputable section

def Capped (n : ℕ) := ∀ t : ℕ, 0 < t → 144*downCount n t < 85*t

/-- The sum of the shift counts of T overlapping windows of length h
is bounded by the h cumulative counts just beyond the segment. -/
lemma windows_upper (x T h : ℕ) :
    (∑ i ∈ range T, downCount (step^[i] x) h) ≤
    ∑ j ∈ range h, downCount x (T+j) := by
  have hh := sum_range_add (downCount x) T h
  have he := sum_range_add (downCount x) h T
  rw [Nat.add_comm h T,hh] at he
  have hw : (∑ i ∈ range T, downCount x (h+i)) =
      (∑ i ∈ range T, downCount x i) + ∑ i ∈ range T, downCount (step^[i] x) h := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm h i, count_add]
  rw [hw] at he
  omega

lemma windows_cap {x : ℕ} (hc : Capped x) (T h : ℕ) (hT : 0 < T) :
    144*(∑ i ∈ range T, downCount (step^[i] x) h) ≤ h * (85*(T+h)) := by
  apply (Nat.mul_le_mul_left 144 (windows_upper x T h)).trans
  rw [mul_sum]
  have hh : (∑ j ∈ range h, 144 * downCount x (T+j)) ≤
      ∑ _j ∈ range h, 85*(T+h) := by
    apply sum_le_sum
    intro j hj
    have hlt := mem_range.mp hj
    have := hc (T+j) (by omega)
    omega
  simpa only [sum_const,card_range,smul_eq_mul] using hh

lemma windows_lower {x a N T : ℕ} (box : ∀ i < T, step^[i] x ∈ Ico a (a+N))
    (inj : Function.Injective (fun i : ℕ => step^[i] x)) :
    T * (3*horizon N) ≤ 5 * (∑ i ∈ range T, downCount (step^[i] x) (horizon N)) +
      (slow a N).card * (3*horizon N) := by
  let P := fun i => step^[i] x ∈ slow a N
  have hk : ((range T).filter P).card ≤ (slow a N).card := by
    apply card_le_card_of_injOn (fun i => step^[i] x) _ inj.injOn
    exact fun i hi => (mem_filter.mp hi).2
  have hsum : (∑ _i ∈ range T, 3*horizon N) ≤
      ∑ i ∈ range T, (5*downCount (step^[i] x) (horizon N) +
        if P i then 3*horizon N else 0) := by
    apply sum_le_sum
    intro i hi
    by_cases h : P i
    · rw [if_pos h]; omega
    · have hb : 3*blocks N < downCount (step^[i] x) (horizon N) :=
        lt_of_not_ge fun he => h (mem_filter.mpr ⟨box _ (mem_range.mp hi),he⟩)
      rw [if_neg h]
      unfold horizon at *; omega
  rw [sum_add_distrib,←mul_sum _ _ 5,←sum_filter,sum_const,card_range,smul_eq_mul,
    sum_const,smul_eq_mul] at hsum
  exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

theorem visit_bound {x a N T : ℕ} (hc : Capped x)
    (inj : Function.Injective (fun i : ℕ => step^[i] x))
    (box : ∀ i < T, step^[i] x ∈ Ico a (a+N)) :
    7*T ≤ 425*horizon N + 432*(slow a N).card := by
  by_cases ht : T = 0
  · simp [ht]
  have hh : 0 < horizon N := by unfold horizon; have := blocks_pos N; omega
  have hu := windows_cap hc T (horizon N) (by omega)
  have hl := windows_lower box inj
  apply Nat.le_of_mul_le_mul_left _ hh
  linarith only [hu,hl]

lemma horizon_cost (N : ℕ) : (horizon N:ℝ) ≤ 5*rate^(horizon N) := by
  have hr : 2 ≤ rate^5 := by norm_num [rate]
  have hp : (blocks N:ℝ) ≤ 2^blocks N := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=blocks N)).le
  unfold horizon
  rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (hp.trans (pow_le_pow_left₀ (by norm_num) hr _)) (by norm_num)

/-- If the first T values of a capped, injective orbit fit into any interval
of length N, T is O(N^(99/100)). This bounds the running span, not each value. -/
theorem span_power {x a N T : ℕ} (hN : 1 ≤ N) (hc : Capped x)
    (inj : Function.Injective (fun i : ℕ => step^[i] x))
    (box : ∀ i < T, step^[i] x ∈ Ico a (a+N)) :
    (T:ℝ)^100 ≤ 900000^100 * (N:ℝ)^99 := by
  have hs : ((slow a N).card:ℝ) ≤ 96*rate^(horizon N) := by
    apply few_shifts_card (blocks_spec N)
    · intro v hv w hw
      have h1 := mem_Ico.mp (mem_filter.mp hv).1
      have h2 := mem_Ico.mp (mem_filter.mp hw).1
      rw [abs_sub_le_iff]
      constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast (by omega : _ ≤ _)
    · intro v hv; exact (mem_filter.mp hv).2
  have hw : 7*(T:ℝ) ≤ 425*(horizon N:ℝ)+432*((slow a N).card:ℝ) := by
    exact_mod_cast visit_bound hc inj box
  have hv : (T:ℝ) ≤ 6300*rate^(horizon N) := by
    linarith only [hw,hs,horizon_cost N,pow_pos rate_pos (horizon N)]
  let k := blocks N - 1
  have ht : blocks N = k+1 := by have := blocks_pos N; unfold k; omega
  have hr := rate_pos
  have hu : (T:ℝ) ≤ (6300*17) * (rate^5)^k := by
    apply hv.trans
    unfold horizon
    rw [ht,pow_mul,pow_succ',←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [rate_fifth]) (by norm_num)) (by positivity)
  calc
    _ ≤ ((6300*17) * (rate^5)^k)^100 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu _
    _ = (6300*17:ℝ)^100 * ((rate^5)^100)^k := by
      rw [mul_pow,←pow_mul (rate^5),←pow_mul (rate^5),Nat.mul_comm k]
    _ ≤ (6300*17:ℝ)^100 * (growth^99)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rate_gap _) (by norm_num)
    _ = (6300*17:ℝ)^100 * (growth^k)^99 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 99]
    _ ≤ (6300*17:ℝ)^100 * (8*(N:ℝ))^99 := by
      have hp : 0 < growth := lt_trans zero_lt_one growth_gt
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hp.le _) (blocks_upper hN) _)
        (by norm_num)
    _ ≤ _ := by
      rw [mul_pow (8:ℝ), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num

/-- On a returning segment the lower bounds depend on whether the
starting residue is the central label of the five-point rosette. -/
def HighReturn : Prop :=
  ∃ x t : ℕ, StaysHigh x ∧ step^[t] x = x ∧ 205 ≤ t ∧
    (x%5 ≠ 0 → 388 ≤ t) ∧
    36*t < 61*downCount x t ∧ 144*downCount x t < 85*t

/-- A necessary condition on a tail of any escaping orbit. -/
def FastEscape : Prop :=
  ∃ x : ℕ, StaysHigh x ∧ Capped x ∧ Function.Injective (fun i : ℕ => step^[i] x) ∧
    ∀ a N T : ℕ, 1 ≤ N → (∀ i < T, step^[i] x ∈ Ico a (a+N)) →
      (T:ℝ)^100 ≤ 900000^100 * (N:ℝ)^99

lemma high_forbids_h2 {n : ℕ} (h : StaysHigh n) : ¬ H2 := by
  intro hh
  obtain ⟨j,hj,hc⟩ := sparse_tail h
  obtain ⟨t,ht,hf⟩ := h2_iff_weaker.mp hh _ hj
  exact (hc t ht).not_ge hf

lemma of_collision {x i j : ℕ} (hx : StaysHigh x) (hij : i < j)
    (he : step^[i] x = step^[j] x) : HighReturn := by
  have hh : StaysHigh (step^[i] x) := by
    intro t
    rw [← Function.iterate_add_apply]
    exact hx _
  have hp : step^[j-i] (step^[i] x) = step^[i] x := by
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le]; exact he.symm
  have ht : 0 < j-i := by omega
  obtain ⟨ha,hb⟩ := return_length ht (fun k _ => hh k) hp
  exact ⟨_,_,hh,hp,ha,hb,return_window ht (fun k _ => hh k) hp⟩

/-- Exact remaining alternatives. No exclusion of either alternative is assumed. -/
theorem h2_failure_iff : ¬ H2 ↔ HighReturn ∨ FastEscape := by
  constructor
  · intro hn
    have he : ∃ x : ℕ, StaysHigh x := by
      by_contra h
      exact hn (fun n _ high => (h ⟨n,high⟩).elim)
    obtain ⟨x,hx⟩ := he
    obtain ⟨j,hj,hc⟩ := sparse_tail hx
    let y := step^[j] x
    have hh : StaysHigh y := hj
    have hf : Capped y := hc
    by_cases hi : Function.Injective (fun i : ℕ => step^[i] y)
    · right
      exact ⟨y,hh,hf,hi,fun _ _ _ hN hbox => span_power hN hf hi hbox⟩
    · left
      unfold Function.Injective at hi
      push Not at hi
      obtain ⟨i,k,hik,hne⟩ := hi
      rcases lt_or_gt_of_ne hne with h|h
      · exact of_collision hh h hik
      · exact of_collision hh h hik.symm
  · rintro (⟨x,_,hx,_⟩|⟨x,hx,_⟩) <;> exact high_forbids_h2 hx

end
end A399721

end

-- A399721.FoldTransport
section

/-!
# Matching a size fold to a common time advance

At the same time on every arm, the high starts with more than three
shifts per five steps move strictly inside the half-sized interval.
Injection on a forward-invariant family gives a bound on all visits, with
a correction for the change of arm. A whole orbit need not be monotone.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset
noncomputable section

lemma tight_height {x : ℕ} (hx : 20000 < x) :
    2*(x:ℝ) < height x ∧ height x < 3*(x:ℝ) := by
  have h : (20000:ℝ) < x := by exact_mod_cast hx
  have hs : (21:ℝ)/10 < √5 ∧ √5 < (23:ℝ)/10 := by
    constructor
    · rw [Real.lt_sqrt] <;> norm_num
    · rw [Real.sqrt_lt'] <;> norm_num
  have ha := mul_lt_mul_of_pos_right hs.1 (by linarith : 0 < (x:ℝ))
  have hb := mul_lt_mul_of_pos_right hs.2 (by linarith : 0 < (x:ℝ))
  rw [height_eq]
  obtain ⟨he,he'⟩ := err_range x
  obtain ⟨hf,hf'⟩ := phi_tight
  constructor <;> linarith

lemma match_gain {s m : ℕ} (hs : 3*m < s) (hle : s ≤ 5*m) :
    3*upper^(5*m-s) < φ^s := by
  have hφ := goldenRatio_pos
  have hu : 1 < upper := by norm_num [upper]
  have hg : upper^2 ≤ φ^3 := by
    exact le_trans (by norm_num [upper] : upper^2 ≤ (1618033/1000000:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) phi_tight.1.le _)
  have hb : 3 < upper*φ := by unfold upper; linarith only [phi_tight.1]
  calc
    _ < (upper * φ)*upper^(5*m-s) := mul_lt_mul_of_pos_right hb (pow_pos upper_pos _)
    _ = upper^(5*m-s+1)*φ := by rw [pow_succ]; ring
    _ ≤ upper^(2*m)*φ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu.le (by omega)) hφ.le
    _ ≤ φ^(3*m)*φ := by
      rw [pow_mul,pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hg _) hφ.le
    _ ≤ _ := by rw [←pow_succ]; exact pow_le_pow_right₀ one_lt_goldenRatio.le hs

theorem fold_contract {x m : ℕ} (hh : StaysHigh x)
    (hs : 3*m < downCount x (5*m)) : 2 * step^[5*m] x < x := by
  let y := step^[5*m] x
  have hg := match_gain hs (Nat.count_le _)
  have hx : 20000 < x := hh 0
  have hv : 0 < height x := by linarith only [height_large hx]
  have hu := (orbit_heights (x:=x) (5*m) (fun i _ => hh i)).2
  have hp : 0 < φ^(downCount x (5*m)) := pow_pos goldenRatio_pos _
  have hf : 3*height y < height x := by
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold y
    linarith only [hu,mul_lt_mul_of_pos_left hg hv]
  have hb : 2*(y:ℝ) < (x:ℝ) := by
    have hy : 20000 < y := hh _
    linarith only [hf,(tight_height hy).1,(tight_height hx).2]
  exact_mod_cast hb

/-- A forward-closed set on which step is one-to-one, above the cutoff.
Examples are a nonrepeating high orbit and the union of all high cycles. -/
structure HighFamily (X : Set ℕ) : Prop where
  high : ∀ x ∈ X, 20000 < x
  next : Set.MapsTo step X X
  inj : Set.InjOn step X

lemma HighFamily.stays {X : Set ℕ} (h : HighFamily X) {x} (hx : x ∈ X) : StaysHigh x :=
  fun i => h.high _ ((h.next.iterate i) hx)

def values (x : ℕ) : Set ℕ := Set.range (fun i : ℕ => step^[i] x)

lemma family_of_injective {x : ℕ} (hh : StaysHigh x)
    (hi : Function.Injective (fun i : ℕ => step^[i] x)) : HighFamily (values x) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact hh i
  · rintro _ ⟨i,rfl⟩
    exact ⟨i+1,Function.iterate_succ_apply' step i x⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    have hs : i+1 = j+1 := hi (by
      change step^[i+1] x = step^[j+1] x
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact he)
    exact congrArg (fun t => step^[t] x) (by omega : i=j)

def returning : Set ℕ := {x | StaysHigh x ∧ ∃ p : ℕ, 0 < p ∧ step^[p] x = x}

theorem family_returns : HighFamily returning := by
  constructor
  · exact fun _ h => h.1 0
  · rintro x ⟨hh,p,hp,he⟩
    refine ⟨fun i => ?_,p,hp,?_⟩
    · rw [←Function.iterate_succ_apply]; exact hh _
    · rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',he]
  · rintro x ⟨_,p,hp,hx⟩ y ⟨_,q,hq,hy⟩ h
    have rep (z d : ℕ) (hd : step^[d] z = z) (k : ℕ) : step^[d*k] z = z := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,Function.iterate_add_apply,hd,ih]
    have hxy : step^[p*q] x = step^[p*q] y := by
      rw [show p*q=(p*q-1)+1 by have := Nat.mul_pos hp hq; omega]
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h]
    rwa [rep x p hx q,Nat.mul_comm,rep y q hy p] at hxy

open scoped Classical in
def sectionOf (X : Set ℕ) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun x => x ∈ X)

lemma mem_section {x a b : ℕ} {X : Set ℕ} :
    x ∈ sectionOf X a b ↔ a ≤ x ∧ x < b ∧ x ∈ X := by
  classical
  simp only [sectionOf, mem_filter,mem_Ico,and_assoc]

/-- The inner population and the exceptional part pay for every starting
point. The source and target may be different rosette arms. -/
lemma transport {X A B : Set ℕ} (h : HighFamily X) (N : ℕ)
    (hsub : A ⊆ X) (hmap : Set.MapsTo (step^[horizon (2*N)]) A B) :
    (sectionOf A 0 (2*N)).card ≤ (sectionOf B 0 N).card +
      ((sectionOf A 0 (2*N)) ∩ slow 0 (2*N)).card := by
  let V := sectionOf A 0 (2*N)
  let U := V ∩ slow 0 (2*N)
  have hu : U ⊆ V := inter_subset_left
  have hn : ∀ x ∈ V \ U, x ∈ A ∧ x < 2*N ∧ 3*blocks (2*N) < downCount x (horizon (2*N)) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨_,hl,hm⟩ := mem_section.mp ha
    refine ⟨hm,hl,lt_of_not_ge fun hs => hb (mem_inter.mpr ⟨ha,?_⟩)⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa using hl⟩,hs⟩
  have hd : (V \ U).card ≤ (sectionOf B 0 N).card := by
    apply card_le_card_of_injOn (step^[horizon (2*N)])
    · intro x hx
      obtain ⟨hm,hl,hc⟩ := hn x hx
      have hf := fold_contract (h.stays (hsub hm)) hc
      unfold horizon at *
      exact mem_section.mpr ⟨Nat.zero_le _,by omega,hmap hm⟩
    · exact (h.inj.iterate h.next _).mono (fun _ hx => hsub (hn _ hx).1)
  rw [← card_sdiff_add_card_eq_card hu]
  exact Nat.add_le_add_right hd _

def arm (X : Set ℕ) (r : ℕ) := {x | x ∈ X ∧ x % 5 = r % 5}

/-- Fold from label r to its time-advanced label. Keeping the inner
population on the destination arm is essential. -/
theorem matched_arm {X : Set ℕ} (h : HighFamily X) (N r : ℕ) :
    (sectionOf (arm X r) 0 (2*N)).card ≤
    (sectionOf (arm X (2^horizon (2*N)*r)) 0 N).card +
    ((sectionOf (arm X r) 0 (2*N)) ∩ slow 0 (2*N)).card := by
  apply transport h N (fun _ hx => hx.1)
  intro x hx
  refine ⟨(h.next.iterate _) hx.1,?_⟩
  rw [rosette, Nat.mul_mod, hx.2, ← Nat.mul_mod]

theorem band_bound {X : Set ℕ} (h : HighFamily X) (N : ℕ) :
    (sectionOf X N (2*N)).card ≤ (slow 0 (2*N)).card := by
  have ht := transport h N (A:=X) (B:=X) (Set.Subset.refl X) (h.next.iterate _)
  have hu : sectionOf X 0 N ⊆ sectionOf X 0 (2*N) := by
    intro x hx; rw [mem_section] at *; exact ⟨by omega,by omega,hx.2.2⟩
  have he : sectionOf X N (2*N) = sectionOf X 0 (2*N) \ sectionOf X 0 N := by
    ext x
    by_cases hx : x ∈ X <;> simp [mem_section,hx]; omega
  have hi : ((sectionOf X 0 (2*N)) ∩ slow 0 (2*N)).card ≤ (slow 0 (2*N)).card :=
    card_le_card inter_subset_right
  rw [he,card_sdiff_of_subset hu]
  omega

end
end A399721

end

-- A399721.Slopes
section

/-!
# Return slopes matched to the four outer labels

At height above 400,000 the two bounding fractions 713/1208 and
399/676 have determinant four. The two cross differences are positive
integers on a return and are multiples of four outside the center.
-/
namespace A399721.Deep
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

def Remote (x : ℕ) : Prop := ∀ i : ℕ, 200000 < step^[i] x

lemma height_large {x : ℕ} (hx : 200000 < x) : 400000 < height x := by
  have hh : 20000 < x := by omega
  have hp : (200000:ℝ) < x := by exact_mod_cast hx
  linarith only [(tight_height hh).1,hp]

def lower : ℝ := 159999/80000
def upper : ℝ := 160001/80000

lemma lower_pos : 0 < lower := by norm_num [lower]
lemma upper_pos : 0 < upper := by norm_num [upper]

lemma double_factors {x : ℕ} (hx : 200000 < x) (hd : ¬ Down x) :
    height x * lower ≤ height (step x) ∧ height (step x) ≤ height x * upper := by
  have hl := height_large hx
  unfold lower upper
  rcases height_double hd with he|he <;> constructor <;> linarith only [he,hl]

lemma orbit_heights {x : ℕ} (t : ℕ) (high : ∀ i < t, 200000 < step^[i] x) :
    height x * lower^(t-downCount x t) ≤ height (step^[t] x) * φ^(downCount x t) ∧
    height (step^[t] x) * φ^(downCount x t) ≤ height x * upper^(t-downCount x t) := by
  induction t with
  | zero => simp [downCount]
  | succ t ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => high i (by omega))
    have hd : downCount x t ≤ t := Nat.count_le _
    by_cases hs : S x t
    · have hc : downCount x (t+1) = downCount x t+1 := by
        simp only [downCount,Nat.count_succ,if_pos hs]
      rw [hc,Nat.add_sub_add_right,pow_succ',Function.iterate_succ_apply',←mul_assoc,
        height_down hs]
      exact ⟨h1,h2⟩
    · have hc : downCount x (t+1) = downCount x t := by
        simp only [downCount,Nat.count_succ,if_neg hs,add_zero]
      obtain ⟨ha,hb⟩ := double_factors (high t (by omega)) hs
      rw [hc,show t+1-downCount x t=t-downCount x t+1 by omega,
        pow_succ lower,pow_succ upper,Function.iterate_succ_apply']
      have hp := pow_nonneg goldenRatio_pos.le (downCount x t)
      constructor
      · calc
          _ = (height x * lower^(t-downCount x t))*lower := by ring
          _ ≤ (height (step^[t] x)*φ^(downCount x t))*lower :=
            mul_le_mul_of_nonneg_right h1 lower_pos.le
          _ = (height (step^[t] x)*lower)*φ^(downCount x t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ha hp
      · calc
          _ ≤ (height (step^[t] x)*upper)*φ^(downCount x t) :=
            mul_le_mul_of_nonneg_right hb hp
          _ = (height (step^[t] x)*φ^(downCount x t))*upper := by ring
          _ ≤ (height x*upper^(t-downCount x t))*upper :=
            mul_le_mul_of_nonneg_right h2 upper_pos.le
          _ = _ := by ring

lemma phi_precision : 1618033988/1000000000 < φ ∧ φ < 1618033989/1000000000 := by
  have hl : (2236067976:ℝ)/1000000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hu : √(5:ℝ) < 2236067978/1000000000 := by rw [Real.sqrt_lt'] <;> norm_num
  unfold goldenRatio
  constructor <;> linarith

lemma upper_gap : upper^277 < φ^399 := by
  have he : (160001/80000:ℝ)^277 < (1618033988/1000000000:ℝ)^399 := by
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (160001:ℕ)^277 * 1000000000^399 < 1618033988^399 * 80000^277 by decide +kernel)
  exact he.trans_le (pow_le_pow_left₀ (by norm_num) phi_precision.1.le _)

lemma lower_gap : φ^713 < lower^495 := by
  have he : (1618033989/1000000000:ℝ)^713 < (159999/80000:ℝ)^495 := by
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (1618033989:ℕ)^713 * 80000^495 < 159999^495 * 1000000000^713 by decide +kernel)
  exact (pow_le_pow_left₀ goldenRatio_pos.le phi_precision.2.le _).trans_lt he

lemma upper_contract {d s : ℕ} (h : 399*d ≤ 277*s) (hp : 0 < d+s) :
    upper^d < φ^s := by
  have hu := upper_pos
  have hφ := goldenRatio_pos
  by_cases hd : d = 0
  · rw [hd,pow_zero]
    exact one_lt_pow₀ one_lt_goldenRatio (by omega)
  apply (pow_lt_pow_iff_left₀ (pow_nonneg hu.le d) (pow_nonneg hφ.le s)
    (by decide : 277 ≠ 0)).mp
  rw [←pow_mul,←pow_mul,Nat.mul_comm d,Nat.mul_comm s,pow_mul upper]
  exact (pow_lt_pow_left₀ upper_gap (by positivity) hd).trans_le (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_lt_goldenRatio.le h)

lemma lower_grow {d s : ℕ} (h : 495*s ≤ 713*d) (hp : 0 < d+s) :
    φ^s < lower^d := by
  have hl := lower_pos
  have hφ := goldenRatio_pos
  apply (pow_lt_pow_iff_left₀ (pow_nonneg hφ.le s) (pow_nonneg hl.le d)
    (by decide : 495 ≠ 0)).mp
  rw [←pow_mul,←pow_mul,Nat.mul_comm s,Nat.mul_comm d,pow_mul lower]
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ lower_gap (by positivity) (by omega : d ≠ 0))
  rw [←pow_mul]; exact pow_le_pow_right₀ one_lt_goldenRatio.le h

lemma height_falls {x t : ℕ} (high : ∀ i < t, 200000 < step^[i] x) (ht : 0 < t)
    (hf : 399*t ≤ 676*downCount x t) : height (step^[t] x) < height x := by
  have hh : 200000 < x := high 0 ht
  have hp : 0 < height x := by linarith only [height_large hh]
  have hle : downCount x t ≤ t := Nat.count_le _
  have hcf := upper_contract (d:=t-downCount x t) (s:=downCount x t) (by omega) (by omega)
  exact lt_of_mul_lt_mul_right ((orbit_heights t high).2.trans_lt
    (mul_lt_mul_of_pos_left hcf hp)) (pow_nonneg goldenRatio_pos.le _)

lemma height_rises {x t : ℕ} (high : ∀ i < t, 200000 < step^[i] x) (ht : 0 < t)
    (hf : 1208*downCount x t ≤ 713*t) : height x < height (step^[t] x) := by
  have hh : 200000 < x := high 0 ht
  have hp : 0 < height x := by linarith only [height_large hh]
  have hle : downCount x t ≤ t := Nat.count_le _
  have hcg := lower_grow (d:=t-downCount x t) (s:=downCount x t) (by omega) (by omega)
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hcg hp).trans_le
    (orbit_heights t high).1) (pow_nonneg goldenRatio_pos.le _)

lemma last_weak {n t : ℕ} (ht : 0 < t) (h : 399*t ≤ 676*downCount n t) :
    ∃ k, S n k ∧ 399*(k+1) ≤ 676*downCount n (k+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : S n t
    · exact ⟨t,hs,h⟩
    have he : downCount n (t+1) = downCount n t := by
      simp only [downCount, Nat.count_succ, if_neg hs, add_zero]
    have hl : downCount n t ≤ t := Nat.count_le _
    rw [he] at h
    exact ih (by omega) (by omega)

/-- The time labels outside the center must return after a multiple of four. -/
theorem clock_gap {x t : ℕ} (hh : Remote x) (ht : 0 < t) (he : step^[t] x = x) :
    713*t < 1208*downCount x t ∧ 676*downCount x t < 399*t ∧
    471 ≤ t ∧ (x%5 ≠ 0 → 1884 ≤ t) := by
  have hl : 713*t < 1208*downCount x t := by
    by_contra! hc
    have hh' := height_rises (x:=x) (fun i _ => hh i) ht hc
    rw [he] at hh'; exact hh'.false
  have hu : 676*downCount x t < 399*t := by
    by_contra! hc
    have hh' := height_falls (x:=x) (fun i _ => hh i) ht hc
    rw [he] at hh'; exact hh'.false
  refine ⟨hl,hu,by omega,fun hx => ?_⟩
  have hm := outer_period hx he
  have ha : 713*t + 4 ≤ 1208*downCount x t := by omega
  have hb : 676*downCount x t + 4 ≤ 399*t := by omega
  omega

/-- In a high orbit a point of minimum height has every positive
prefix below the new threshold. -/
lemma minimum_cap {n : ℕ} (hn : Remote n) :
    ∃ j : ℕ, Remote (step^[j] n) ∧
      ∀ t : ℕ, 0 < t → 676*downCount (step^[j] n) t < 399*t := by
  obtain ⟨j,hj⟩ := minimum_height n
  have hh : Remote (step^[j] n) := by
    intro t; rw [← Function.iterate_add_apply]; exact hn _
  refine ⟨j,hh,fun t ht => ?_⟩
  by_contra! hf
  have he := height_falls (x:=step^[j] n) (fun i _ => hh i) ht hf
  rw [←Function.iterate_add_apply] at he
  exact he.not_ge (hj _)

end
end A399721.Deep

end

section

/-!
# A scalar version of the Lucas rule

Compute the next move directly from three floors. This also gives an
independent way to check the descent range without propagating the
second coordinate during the walk.
-/
namespace A399721.Joint
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

def theta : ℝ := (5-√5)/10
def K (m : ℕ) : ℤ := ⌊theta*m⌋

set_option maxHeartbeats 1600000 in
lemma theta_eq : theta = (3-φ)/5 := by rw [theta,sqrt_phi];ring

set_option maxHeartbeats 1600000 in
lemma floor_lift (x : ℕ) : 5*K (x+2) = 3*(x:ℤ)-up (indices x) := by
  let z := (3*(x:ℤ)-up (indices x))/5
  have h : 5*z = 3*(x:ℤ)-up (indices x) := by
    have := up_residue x
    unfold z;omega
  have hr : 5*(z:ℝ) = 3*(x:ℝ)-up (indices x) := by exact_mod_cast h
  have he : K (x+2) = z := by
    rw [K,Int.floor_eq_iff,theta_eq]
    have hh := err_range x
    unfold err at hh
    push_cast
    constructor <;> linarith only [hr,hh]
  rw [he,h]

end
end A399721.Joint

end

section

/-!
# A parallel descent certificate using ordinary natural-number arithmetic

Each lane occupies 192 bits. The active origin advances only after a strict
drop. All arithmetic is pure and all finite certificates use decide +kernel.
The width and the range check are part of the proof of soundness.
-/
namespace A399721.Wide

def radix : Nat := 2^192
def half : Nat := 2^191
def ceiling : Nat := 2^90
def num : Nat := 11825896447871834976429068427
def den : Nat := 7308805952221443105020355490
def slope : Nat := 1305229994398510322997

def ones (n : Nat) := ((1 <<< (n*192))-1)/(radix-1)
def ramp (n : Nat) := (n*(1 <<< (n*192))-ones n)/(radix-1)-ones n
def initU (d s : Nat) := 3*s-5*((((s+2*d)*slope) >>> 72) &&& ((2^50-1)*d))
def flag (d v : Nat) := (v >>> 191) &&& d
def mask (v : Nat) := (v <<< 192)-v
def sel (a b m : Nat) := a ^^^ ((a ^^^ b) &&& m)

def verify (d goal : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,s,_,_ => Nat.beq (flag d (half*d+s-goal)) d
  | n+1,s,x,u =>
    if (x &&& ((radix-ceiling)*d)) != 0 then false else
    let e := half*d+den*u-num*x
    let lo := flag d (e-(6*num-8*den+1)*d)
    let hi := flag d (e+(3*den-num-1)*d)
    let middle := mask (hi-lo)
    let xx := sel (2*x) (u-x) middle
    let uu := sel (2*u+5*d-5*(lo+hi)) x middle
    let win := flag d ((half-1)*d+s-xx)
    let m := mask win
    let s' := s+win
    verify d goal n s' (sel xx s' m) (sel uu (initU d s') m)

/-- Lane i starts at a+i*w and proves w consecutive strict descents.
Fuel is a scheduling hint. The checker rejects a lane that falls short. -/
def test (n a w fuel : Nat) :=
  let d := ones n
  let s := d*a+ramp n*w
  verify d (s+d*w) fuel s s (initU d s)

/-- Consecutive batches use 256 lanes of 320 starts apiece. -/
def certificate (j fuel : Nat) : Bool :=
  Nat.ble fuel 8192 && test 256 (1800001+81920*j) 320 fuel

end A399721.Wide

end

section

/-! # Assembly of adjacent certificates. The endpoints are half-open. -/
namespace A399721.Wide

def Valid (j : Nat) : Prop := ∃ f, certificate j f = true
def Span (a b : Nat) : Prop := ∀ j, a ≤ j → j < b → Valid j

set_option maxHeartbeats 1600000 in
theorem single (j f : Nat) (h : certificate j f = true) : Span j (j+1) := by
  intro i hi hu
  have : i=j := by omega
  subst i
  exact ⟨f,h⟩

set_option maxHeartbeats 1600000 in
theorem glue {a b c : Nat} (h : Span a b) (k : Span b c) : Span a c := by
  intro i hi hu
  by_cases hb : i < b
  · exact h i hi hb
  exact k i (by omega) hu

end A399721.Wide

end

section

/-! # Ordinary natural numbers as finite vectors of 192-bit entries -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

def weave (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * radix^i

structure Packed (n v : ℕ) (f : ℕ → ℕ) : Prop where
  eq : v=weave n f
  small : ∀ i, i<n → f i<radix

set_option maxHeartbeats 1600000 in
lemma weave_next (n : ℕ) (f : ℕ → ℕ) :
    weave (n+1) f=radix*weave n (fun j => f (j+1))+f 0 := by
  unfold weave
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

set_option maxHeartbeats 1600000 in
lemma Packed.bits (hp : Packed n v f) (i : ℕ) (hj : j<192) :
    v.testBit (192*i+j) = if i<n then (f i).testBit j else false := by
  induction n generalizing v f i with
  | zero => simp [hp.eq,weave]
  | succ n ih =>
    have hl : f 0<2^192 := hp.small 0 (by omega)
    have htail : Packed n (weave n (fun k => f (k+1))) (fun k => f (k+1)) :=
      ⟨rfl, fun k hk => hp.small _ (by omega)⟩
    rw [hp.eq,weave_next,radix,Nat.testBit_two_pow_mul_add _ hl]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega : ¬192*(i+1)+j<192),show 192*(i+1)+j-192=192*i+j by omega]
      simpa only [Nat.succ_lt_succ_iff] using ih htail i

set_option maxHeartbeats 1600000 in
lemma all_bits (h : ∀ i j : ℕ, j<192 → v.testBit (192*i+j)=w.testBit (192*i+j)) : v=w := by
  apply Nat.eq_of_testBit_eq
  intro b
  have hh := h (b/192) (b%192) (by omega)
  rwa [show 192*(b/192)+b%192=b by omega] at hh

set_option maxHeartbeats 1600000 in
lemma Packed.at_eq (hp : Packed n v f) (hq : Packed n v h) (hi : i<n) : f i=h i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<192
  · simpa only [if_pos hi] using (hp.bits i hj).symm.trans (hq.bits i hj)
  have hh : radix≤2^j := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 192≤j)
  rw [Nat.testBit_lt_two_pow ((hp.small _ hi).trans_le hh),
    Nat.testBit_lt_two_pow ((hq.small _ hi).trans_le hh)]

set_option maxHeartbeats 1600000 in
lemma Packed.map_eq (hp : Packed n v f) (he : ∀ i, i<n → f i=h i) : Packed n v h := by
  refine ⟨?_,fun i hi => (he i hi) ▸ hp.small i hi⟩
  rw [hp.eq]
  exact sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)])

set_option maxHeartbeats 1600000 in
lemma Packed.of_bit (hs : ∀ i, i<n → f i<radix)
    (hb : ∀ i j : ℕ, j<192 → v.testBit (192*i+j) =
      if i<n then (f i).testBit j else false) : Packed n v f := by
  have hp : Packed n (weave n f) f := ⟨rfl,hs⟩
  exact ⟨all_bits (fun i j hj => (hb i j hj).trans (hp.bits i hj).symm),hs⟩

set_option maxHeartbeats 1600000 in
lemma Packed.add (hp : Packed n v f) (hq : Packed n w h)
    (hs : ∀ i, i<n → f i+h i<radix) : Packed n (v+w) (fun i => f i+h i) := by
  refine ⟨?_,hs⟩
  rw [hp.eq,hq.eq]
  simp only [weave,add_mul,sum_add_distrib]

set_option maxHeartbeats 1600000 in
lemma Packed.mul (hp : Packed n v f) (a : ℕ)
    (hs : ∀ i, i<n → a*f i<radix) : Packed n (a*v) (fun i => a*f i) := by
  refine ⟨?_,hs⟩
  rw [hp.eq]
  simp only [weave,mul_sum,mul_assoc]

set_option maxHeartbeats 1600000 in
lemma Packed.sub (hp : Packed n v f) (hq : Packed n w h)
    (hs : ∀ i, i<n → h i≤f i) : Packed n (v-w) (fun i => f i-h i) := by
  have hl (i : ℕ) (hi : i<n) : f i-h i<radix := (Nat.sub_le _ _).trans_lt (hp.small _ hi)
  have hh : Packed n (weave n (fun i => f i-h i)) (fun i => f i-h i) := ⟨rfl,hl⟩
  have hq' : Packed n (weave n (fun i => f i-h i)+w) f :=
    (hh.add hq (fun i hi => by rw [Nat.sub_add_cancel (hs i hi)];exact hp.small i hi)).map_eq
      (fun i hi => Nat.sub_add_cancel (hs i hi))
  exact ⟨by rw [hp.eq,←hq'.eq,Nat.add_sub_cancel],hl⟩

end A399721.Wide

end

section

/-! # The constant and ascending vectors and an arbitrary low field of each entry -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

set_option maxHeartbeats 1600000 in
lemma sh (n : ℕ) : 1 <<< (n*192)=radix^n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.mul_comm, pow_mul,radix]

set_option maxHeartbeats 1600000 in
lemma uniform_id (n : ℕ) : weave n (fun _ => 1)*(radix-1)+1=radix^n := by
  induction n with
  | zero => simp [weave]
  | succ n ih =>
    rw [weave_next,pow_succ,←ih]
    have he : radix=radix-1+1 := by decide
    generalize weave n (fun _ => 1)=v
    generalize hz : radix-1=u at *
    rw [he]
    ring

set_option maxHeartbeats 1600000 in
lemma factor_of_id {a b c d : ℕ} (hc : 0<c) (h : a*c+d=b) : (b-d)/c=a := by
  rw [←h,Nat.add_sub_cancel,Nat.mul_div_cancel _ hc]

set_option maxHeartbeats 1600000 in
lemma uniform (n : ℕ) : Packed n (ones n) (fun _ => 1) := by
  refine ⟨?_,fun _ _ => by decide⟩
  rw [ones,sh]
  exact factor_of_id (by decide) (uniform_id n)

set_option maxHeartbeats 1600000 in
lemma Packed.scalar (hp : Packed n v (fun _ => 1)) (ha : a<radix) :
    Packed n (a*v) (fun _ => a) := by
  simpa using hp.mul a (fun _ _ => by simpa using ha)

set_option maxHeartbeats 1600000 in
lemma column (n : ℕ) (ha : a<radix) : Packed n (a*ones n) (fun _ => a) :=
  (uniform n).scalar ha

set_option maxHeartbeats 1600000 in
lemma asc_id (n : ℕ) :
    (weave n id + weave n (fun _ => 1))*(radix-1) + weave n (fun _ => 1) = n*radix^n := by
  induction n with
  | zero => simp [weave]
  | succ n ih =>
    have hv (f : ℕ → ℕ) : weave (n+1) f=weave n f+f n*radix^n := sum_range_succ _ _
    rw [hv,hv,one_mul,id_eq,pow_succ]
    have hz : radix-1+1=radix := by decide
    calc
      _ = (weave n id+weave n (fun _ => 1))*(radix-1)+weave n (fun _ => 1)+
          (n+1)*radix^n*(radix-1)+radix^n := by ring
      _ = (n+1)*radix^n*(radix-1+1) := by rw [ih];ring
      _ = _ := by rw [hz];ring

set_option maxHeartbeats 1600000 in
lemma ascending (hn : n<radix) : Packed n (ramp n) id := by
  refine ⟨?_,fun i hi => hi.trans hn⟩
  rw [ramp,sh,(uniform n).eq,factor_of_id (by decide : 0<radix-1) (asc_id n),Nat.add_sub_cancel]

set_option maxHeartbeats 1600000 in
lemma Packed.slice (hp : Packed n v f) (hw : a+b≤192) :
    Packed n ((v >>> a) &&& ((2^b-1)*ones n)) (fun i => (f i / 2^a)%2^b) := by
  have h0 : 2^b≤radix := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤192)
  have h1 : 0<2^b := Nat.two_pow_pos _
  have hl := column n (show 2^b-1<radix by omega)
  refine Packed.of_bit (fun i _ => (Nat.mod_lt _ h1).trans_le h0) ?_
  intro i j hj
  rw [Nat.testBit_and,hl.bits i hj]
  by_cases hi : i<n
  · rw [if_pos hi,if_pos hi,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    by_cases h : j<b
    · rw [Nat.testBit_shiftRight,show a+(192*i+j)=192*i+(a+j) by omega,
        hp.bits i (show a+j<192 by omega),if_pos hi,Nat.testBit_div_two_pow,Nat.add_comm j a]
      simp [h]
    simp [h]
  simp [hi]

set_option maxHeartbeats 1600000 in
lemma Packed.flag (hp : Packed n v f) :
    Packed n (Wide.flag (ones n) v) (fun i => f i/half) := by
  have hh := hp.slice (by decide : 191+1≤192)
  rw [show 2^1-1=1 by decide,one_mul] at hh
  apply hh.map_eq
  intro i hi
  have hs := hp.small i hi
  change (f i/half)%2=f i/half
  exact Nat.mod_eq_of_lt (by unfold radix at hs; unfold half;omega)

end A399721.Wide

end

section

/-! # Boolean masks select a whole entry and certify the common range bound -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

set_option maxHeartbeats 1600000 in
lemma Packed.select (hp : Packed n v f) (hq : Packed n w h) (hm : Packed n m l)
    (hb : ∀ i, i<n → l i=0 ∨ l i=1) :
    Packed n (sel v w (mask m)) (fun i => if l i=1 then h i else f i) := by
  have hk : mask m=(radix-1)*m := by
    rw [mask,Nat.shiftLeft_eq,radix,Nat.sub_mul,one_mul,mul_comm]
  rw [hk]
  have hmul := hm.mul (radix-1) (by
    intro i hi
    rcases hb i hi with he|he <;> rw [he] <;> simp [radix])
  refine Packed.of_bit (fun i hi => by split;exact hq.small _ hi;exact hp.small _ hi) ?_
  intro i j hj
  rw [sel,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,hp.bits _ hj,hq.bits _ hj,hmul.bits _ hj]
  by_cases hi : i<n
  · rcases hb i hi with he|he
    · simp [hi,he]
    simp only [hi,if_true,he,mul_one,radix,Nat.testBit_two_pow_sub_one,hj,decide_true]
    cases Nat.testBit (f i) j <;> cases Nat.testBit (h i) j <;> decide
  simp [hi]

set_option maxHeartbeats 1600000 in
lemma Packed.guard (hp : Packed n v f) (hwidth : b<192)
    (hg : v &&& ((radix-2^b)*ones n)=0) (hi : i<n) : f i<2^b := by
  have hc : radix-2^b<radix := Nat.sub_lt (by decide) (Nat.two_pow_pos _)
  have hm := column n hc
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hu : j<192
  · have hb := congrArg (fun v => Nat.testBit v (192*i+j)) hg
    rw [Nat.testBit_and,hp.bits i hu,hm.bits i hu,if_pos hi,if_pos hi] at hb
    have he : (radix-2^b).testBit j=true := by
      have hd : radix-2^b=2^b*(2^(192-b)-1) := by
        rw [Nat.mul_sub,←pow_add,Nat.add_sub_of_le hwidth.le,mul_one,radix]
      rw [hd,Nat.testBit_two_pow_mul]
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj,
        decide_eq_true (show j-b<192-b by omega)]
      rfl
    simpa [he] using hb
  apply Nat.testBit_lt_two_pow
  exact (hp.small _ hi).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 192≤j))

set_option maxHeartbeats 1600000 in
lemma top_iff (ha : a<radix) : a/half = if half≤a then 1 else 0 := by
  unfold half radix at *
  split <;> omega

set_option maxHeartbeats 1600000 in
lemma Packed.ge (hp : Packed n v f) (hq : Packed n w h)
    (hu : ∀ i, i<n → f i<half) (hv : ∀ i, i<n → h i<half) :
    Packed n (Wide.flag (ones n) (half*ones n+v-w)) (fun i => if h i≤f i then 1 else 0) := by
  have h1 := (column n (show half<radix by decide)).add hp (by
    intro i hi;have := hu i hi;unfold half radix at *;omega)
  have hz := h1.sub hq (by intro i hi;have := hv i hi;omega)
  apply hz.flag.map_eq
  intro i hi
  rw [top_iff (hz.small _ hi)]
  have hh : 0<half := by decide
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
lemma Packed.lt (hp : Packed n v f) (hq : Packed n w h)
    (hu : ∀ i, i<n → f i<half) (hv : ∀ i, i<n → h i<half) :
    Packed n (Wide.flag (ones n) ((half-1)*ones n+v-w)) (fun i => if h i<f i then 1 else 0) := by
  have h1 := (column n (show half-1<radix by decide)).add hp (by
    intro i hi;have := hu i hi;unfold half radix at *;omega)
  have hz := h1.sub hq (by intro i hi;have := hv i hi;omega)
  apply hz.flag.map_eq
  intro i hi
  rw [top_iff (hz.small _ hi)]
  have hh : 0<half := by decide
  split_ifs <;> omega

end A399721.Wide

end

section

/-! # Exact linear comparisons and an exact fast formula for the starting coordinate -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Joint

set_option maxHeartbeats 1600000 in
lemma phi_bounds :
    num < (den:ℝ)*φ ∧ (den:ℝ)*φ < num+1/(den:ℝ) := by
  have h1 : (2*(num:ℝ)-den)/den < √(5:ℝ) := by
    rw [Real.lt_sqrt] <;> norm_num [den,num]
  have h2 : √(5:ℝ) < (2*((num:ℝ)+1/den)-den)/den := by
    rw [Real.sqrt_lt'] <;> norm_num [den,num]
  unfold goldenRatio
  norm_num [den,num] at *
  constructor <;> linarith only [h1,h2]

set_option maxHeartbeats 1600000 in
theorem compare (ha : 0<a) (hu : a<den) :
    num*a<den*b ↔ below a b := by
  rw [below_iff ha]
  have hp : (0:ℝ)<a := by exact_mod_cast ha
  have hd : (0:ℝ)<den := by norm_num [den]
  have hu' : (a:ℝ)<den := by exact_mod_cast hu
  have hh : 1/(den:ℝ)*a<1 := by rw [one_div,inv_mul_lt_iff₀ hd, mul_one];exact hu'
  rw [←mul_lt_mul_iff_right₀ hd]
  constructor
  · intro h
    have h' : (num:ℝ)*a+1≤den*b := by exact_mod_cast h
    linarith only [h',hh,mul_lt_mul_of_pos_right phi_bounds.2 hp]
  intro h
  have h' : (num:ℝ)*a<(den:ℝ)*b := by
    linarith only [h,mul_lt_mul_of_pos_right phi_bounds.1 hp]
  exact_mod_cast h'

set_option maxHeartbeats 1600000 in
lemma slope_bounds :
    (slope:ℝ)<theta*2^72 ∧ theta*2^72<(slope:ℝ)+1 := by
  have h1 : 2236067977499789696409173/10^24 < √(5:ℝ) := by
    rw [Real.lt_sqrt] <;> norm_num
  have h2 : √(5:ℝ)<2236067977499789696409174/10^24 := by
    rw [Real.sqrt_lt'] <;> norm_num
  unfold slope theta
  constructor <;> linarith only [h1,h2]

def estimate (a : ℕ) := a*slope/2^72

set_option maxHeartbeats 1600000 in
lemma estimate_exact (ha : 0<a) (hu : a≤2^33) : K a=(estimate a:ℤ) := by
  have ht : estimate a*2^72≤a*slope := Nat.div_mul_le_self _ _
  have ht' : a*slope < (estimate a+1)*2^72 := by
    have := Nat.mod_add_div (a*slope) (2^72)
    have := Nat.mod_lt (a*slope) (by decide : 0<2^72)
    rw [add_mul,one_mul,mul_comm (estimate a)]
    unfold estimate
    omega
  have h1 : (estimate a:ℝ)*2^72≤a*(slope:ℝ) := by exact_mod_cast ht
  have h2 : (a:ℝ)*slope < ((estimate a:ℝ)+1)*2^72 := by exact_mod_cast ht'
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hu' : (a:ℝ)≤2^33 := by exact_mod_cast hu
  have hj : theta*a<estimate a+1+(a:ℝ)/2^72 := by
    linarith only [h2,mul_lt_mul_of_pos_left slope_bounds.2 ha']
  rw [K,Int.floor_eq_iff,Int.cast_natCast]
  refine ⟨by linarith only [h1,mul_lt_mul_of_pos_left slope_bounds.1 ha'],?_⟩
  by_contra! hn
  let c : ℤ := 3*(a:ℤ)-5*((estimate a:ℤ)+1)
  have he : (c:ℝ)=3*a-5*((estimate a:ℝ)+1) := by unfold c;push_cast;rfl
  rw [theta_eq] at hn hj
  have hl : |φ*(a:ℝ)-c|<5/2^39 := by
    rw [abs_lt];constructor <;> linarith only [hn,hj,hu',he]
  have hr : |ψ*(a:ℝ)-c|≤4*2^33 := by
    have hv : (1:ℝ)<φ := one_lt_goldenRatio
    have hq := mul_le_mul_of_nonneg_right phi_tight.2.le ha'.le
    have hq' := mul_le_mul_of_nonneg_right hv.le ha'.le
    have hs := congrArg (fun z : ℝ => z*a) goldenRatio_add_goldenConj
    rw [abs_le];constructor <;> linarith only [hs,hq,hq',hn,hj,hu',he,ha']
  have h := norm_min (d:=(a:ℤ)) (u:=c) (by omega)
  rw [Int.cast_natCast] at h
  linarith only [h,mul_le_mul hl.le hr (abs_nonneg _) (by norm_num)]

set_option maxHeartbeats 1600000 in
lemma init_eq (hx : x≤8500000000) : 3*x-5*estimate (x+2)=up (indices x) := by
  have h := floor_lift x
  rw [estimate_exact (by omega) (by omega)] at h
  omega

end A399721.Wide

end

section

/-! # Bounds and correctness of one branch decision -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

open OMA.S_oeis_a399721 LucasR2 Real goldenRatio

def limit : ℕ := 2^92
def U (x : ℕ) := up (indices x)
def E (x u : ℕ) := half+den*u-num*x
def cutL : ℕ := 6*num-8*den+1
def cutG : ℕ := 3*den-num-1
def left (x u : ℕ) := (E x u-cutL)/half
def gate (x u : ℕ) := (E x u+cutG)/half

set_option maxHeartbeats 1600000 in
lemma sizes (hx : 5≤x) : x≤U x ∧ U x≤2*x := by
  by_cases he : x=5
  · subst x;decide +kernel
  have ht : (6:ℝ)≤x := by exact_mod_cast (show 6≤x by omega)
  have h := err_range x
  unfold err at h
  have hs := mul_le_mul_of_nonneg_right phi_tight.1.le (Nat.cast_nonneg (α:=ℝ) x)
  have hu := mul_le_mul_of_nonneg_right phi_tight.2.le (Nat.cast_nonneg (α:=ℝ) x)
  unfold U
  exact_mod_cast (show (x:ℝ)≤up (indices x) ∧ (up (indices x):ℝ)≤2*x by
    constructor <;> linarith only [ht,hs,hu,h.1,h.2,phi_tight.1,phi_tight.2])

set_option maxHeartbeats 1600000 in
lemma rangeE (hx : x<limit) (hu : u≤2*x) :
    num*x<half ∧ half+den*u<radix ∧ cutL≤E x u ∧ E x u+cutG<radix := by
  unfold E cutL cutG num den half radix limit at *
  omega

set_option maxHeartbeats 1600000 in
lemma signals (hx : x<limit) (hu : u≤2*x) :
    left x u=(if below (x+6) (u+8) then 1 else 0) ∧
    gate x u=(if below (x+1) (u+3) then 1 else 0) := by
  obtain ⟨h0,h1,h2,h3⟩ := rangeE hx hu
  have hl : E x u-cutL<radix := by omega
  have h4 : x+6<den := by unfold den limit at *;omega
  rw [left,gate,top_iff hl,top_iff h3]
  simp only [←compare (by omega) h4,
    ←compare (by omega) (by omega : x+1<den)]
  unfold E cutL cutG num den half at *
  constructor <;> split_ifs <;> omega

def chosen (x u : ℕ) := gate x u-left x u
def moveX (x u : ℕ) := if chosen x u=1 then u-x else 2*x
def moveU (x u : ℕ) := if chosen x u=1 then x else 2*u+5-5*(left x u+gate x u)

set_option maxHeartbeats 1600000 in
lemma branch (hl : 5≤x) (hx : x<limit) :
    left x (U x)≤gate x (U x) ∧ gate x (U x)≤1 := by
  have hu := (sizes hl).2
  rw [(signals hx hu).1,(signals hx hu).2]
  have hr : below (x+6) (U x+8) → below (x+1) (U x+3) := by
    intro h
    exact (below_upper x).mpr (by linarith only [(below_lower x).mp h,phi_tight.1])
  by_cases he : below (x+6) (U x+8)
  · simp only [if_pos he,if_pos (hr he),le_refl,and_self]
  rw [if_neg he]; split <;> omega

set_option maxHeartbeats 1600000 in
lemma scalar_correct (hl : 5≤x) (hx : x<limit) :
    moveX x (U x)=step x ∧ moveU x (U x)=U (step x) := by
  have hu := (sizes hl).2
  have hm : (moveX x (U x), moveU x (U x))=(tick (coords x)).1 := by
    have hr : below (x+6) (U x+8) → below (x+1) (U x+3) := by
      intro h
      exact (below_upper x).mpr (by linarith only [(below_lower x).mp h,phi_tight.1])
    rw [moveX,moveU,chosen,(signals hx hu).1,(signals hx hu).2]
    change _ = (tick (x,U x)).1
    by_cases he : below (x+6) (U x+8)
    · simp only [tick,if_pos he,if_pos (hr he)]
      simp
    by_cases he' : below (x+1) (U x+3)
    · simp [tick,he,he']
    simp [tick,he,he']
  rw [tick_correct] at hm
  exact Prod.mk.inj hm

end A399721.Wide

end

section

/-! # The input vector and every subsequent restart have exact Lucas coordinates -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

set_option maxHeartbeats 1600000 in
lemma init_pack (hp : Packed n v f) (hh : ∀ i, i<n → f i≤8500000000) :
    Packed n (initU (ones n) v) (fun i => U (f i)) := by
  have h1 := hp.add (column n (by decide : 2<radix))
    (by intro i hi;have := hh _ hi;unfold radix;omega)
  have h2 := h1.mul slope (by intro i hi;have := hh _ hi;unfold radix slope;omega)
  have h3 := h2.slice (by decide : 72+50≤192)
  rw [mul_comm slope] at h3
  have h4 : Packed n ((((v+2*ones n)*slope) >>> 72) &&& ((2^50-1)*ones n))
      (fun i => estimate (f i+2)) := by
    apply h3.map_eq
    intro i hi
    rw [mul_comm slope,estimate]
    exact Nat.mod_eq_of_lt (by have := hh _ hi;unfold slope;omega)
  have h5 := h4.mul 5 (by
    intro i hi;have := hh _ hi;unfold estimate slope radix;omega)
  have h6 := hp.mul 3 (by intro i hi;have := hh _ hi;unfold radix;omega)
  have hl (i : ℕ) (hi : i<n) : 5*estimate (f i+2)≤3*f i := by
    have hx := hh _ hi
    have ht := Joint.floor_lift (f i)
    rw [estimate_exact (by omega) (by omega)] at ht
    omega
  exact (h6.sub h5 hl).map_eq (fun i hi => init_eq (hh i hi))

set_option maxHeartbeats 1600000 in
lemma origins (hn : n<radix) (ha : a<radix) (hb : a+n*w<radix) :
    Packed n (ones n*a+ramp n*w) (fun i => a+i*w) := by
  rw [Nat.mul_comm (ones n),Nat.mul_comm (ramp n)]
  have hp := (ascending hn).mul w (by
    intro i hi
    change w*i < radix
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hi.le).trans_lt ((Nat.le_add_left _ _).trans_lt hb))
  have hs := (column n ha).add hp (by
    intro i hi
    change a+w*i<radix
    rw [Nat.mul_comm w]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans_lt hb)
  exact hs.map_eq fun i _ => by simp [Nat.mul_comm w]

set_option maxHeartbeats 1600000 in
lemma goal_pack (hp : Packed n v f) (hw : w<radix) (hs : ∀ i, i<n → f i+w<radix) :
    Packed n (v+ones n*w) (fun i => f i+w) := by
  rw [Nat.mul_comm (ones n)]
  exact hp.add (column n hw) hs

end A399721.Wide

end

section

/-! # A vector of independently selected shift and signed doubling operations -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

open OMA.S_oeis_a399721

def basis (d x u : ℕ) := half*d+den*u-num*x
def neg (d x u : ℕ) := flag d (basis d x u-cutL*d)
def upper (d x u : ℕ) := flag d (basis d x u+cutG*d)
def mid (d x u : ℕ) := upper d x u-neg d x u
def nextX (d x u : ℕ) := sel (2*x) (u-x) (mask (mid d x u))
def nextU (d x u : ℕ) := sel (2*u+5*d-5*(neg d x u+upper d x u)) x (mask (mid d x u))

set_option maxHeartbeats 1600000 in
lemma plane (hp : Packed n x f) (hq : Packed n u (fun i => U (f i)))
    (hl : ∀ i, i<n → 5≤f i) (hu : ∀ i, i<n → f i<limit) :
    Packed n (neg (ones n) x u) (fun i => left (f i) (U (f i))) ∧
    Packed n (upper (ones n) x u) (fun i => gate (f i) (U (f i))) := by
  have h (i : ℕ) (hi : i<n) := rangeE (hu i hi) (sizes (hl i hi)).2
  have h1 := hp.mul num (fun i hi => (h i hi).1.trans (by decide : half<radix))
  have h2 := hq.mul den (fun i hi =>
    lt_of_le_of_lt (Nat.le_add_left _ _) (h i hi).2.1)
  have h3 := (column n (by decide : half<radix)).add h2 (fun i hi => (h i hi).2.1)
  have h4 : Packed n (basis (ones n) x u) (fun i => E (f i) (U (f i))) :=
    h3.sub h1 (fun i hi => (h i hi).1.le.trans (Nat.le_add_right _ _))
  exact ⟨(h4.sub (column n (by decide : cutL<radix)) (fun i hi => (h i hi).2.2.1)).flag,
    (h4.add (column n (by decide : cutG<radix)) (fun i hi => (h i hi).2.2.2)).flag⟩

set_option maxHeartbeats 1600000 in
lemma advance (hp : Packed n x f) (hq : Packed n u (fun i => U (f i)))
    (hl : ∀ i, i<n → 5≤f i) (hu : ∀ i, i<n → f i<limit) :
    Packed n (nextX (ones n) x u) (fun i => step (f i)) ∧
    Packed n (nextU (ones n) x u) (fun i => U (step (f i))) := by
  obtain ⟨hn,hh⟩ := plane hp hq hl hu
  have h (i : ℕ) (hi : i<n) := branch (hl i hi) (hu i hi)
  have h0 (i : ℕ) (hi : i<n) := sizes (hl i hi)
  have h1 (i : ℕ) (hi : i<n) : 2*U (f i)+5<radix := by
    have hx := (h0 i hi).2;have hy := hu i hi
    unfold limit at hy;unfold radix;omega
  have h2 := hp.mul 2 (by
    intro i hi;have := hu i hi;unfold limit at this;unfold radix;omega)
  have h3 := hq.sub hp (fun i hi => (h0 i hi).1)
  have hm : Packed n (mid (ones n) x u) (fun i => chosen (f i) (U (f i))) :=
    hh.sub hn (fun i hi => (h i hi).1)
  have hv (i : ℕ) (hi : i<n) :
      chosen (f i) (U (f i))=0 ∨ chosen (f i) (U (f i))=1 := by
    have := h i hi;unfold chosen;omega
  have ha := hn.add hh (by
    intro i hi;have := h i hi;unfold radix;omega)
  have hb := ha.mul 5 (by
    intro i hi;have := h i hi;unfold radix;omega)
  have hc := (hq.mul 2 (by intro i hi;have := h1 i hi;omega)).add
    (column n (by decide : 5<radix)) h1
  have hd := hc.sub hb (by
    intro i hi;have h' := h i hi;have hh' := h0 i hi;have := hl i hi;omega)
  exact ⟨(h2.select h3 hm hv).map_eq fun i hi => (scalar_correct (hl i hi) (hu i hi)).1,
    (hd.select hp hm hv).map_eq fun i hi => (scalar_correct (hl i hi) (hu i hi)).2⟩

set_option maxHeartbeats 1600000 in
lemma one_upper (hl : 5≤x) (hu : x<limit) : step x<half := by
  rw [←(scalar_correct hl hu).1]
  have := sizes hl
  unfold moveX
  unfold limit at hu
  unfold half
  split <;> omega

end A399721.Wide

end

section

/-! # Restart only the lanes whose current orbit has strictly decreased -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

open OMA.S_oeis_a399721

def passed (s x : ℕ) := if step x<s then 1 else 0
def succS (s x : ℕ) := s+passed s x
def succX (s x : ℕ) := if passed s x=1 then succS s x else step x

def done (d s x u : ℕ) := flag d ((half-1)*d+s-nextX d x u)
def ns (d s x u : ℕ) := s+done d s x u
def nx (d s x u : ℕ) := sel (nextX d x u) (ns d s x u) (mask (done d s x u))
def nu (d s x u : ℕ) := sel (nextU d x u) (initU d (ns d s x u)) (mask (done d s x u))

def Reached (s x : ℕ) := ∃ j, step^[j] s=x

structure State (s x t : ℕ) : Prop where
  lo : 5≤ s
  cur : s≤x
  hi : s+t≤8500000000
  trace : Reached s x

set_option maxHeartbeats 1600000 in
lemma State.keep (h : State s x (t+1)) : State (succS s x) (succX s x) t := by
  obtain ⟨hl,hc,hu,⟨i,he⟩⟩ := h
  by_cases hp : step x<s
  · have hh : passed s x=1 := if_pos hp
    rw [succX,if_pos hh,succS,hh]
    exact ⟨by omega,le_rfl,by omega,0,rfl⟩
  have hh : passed s x=0 := if_neg hp
  rw [succX,if_neg (by omega : passed s x≠1),succS,hh,Nat.add_zero]
  exact ⟨hl,le_of_not_gt hp,by omega,i+1,by rw [Function.iterate_succ_apply',he]⟩

def Drop (s : ℕ) := ∃ j, step^[j] s<s

set_option maxHeartbeats 1600000 in
lemma State.finished (h : State s x (t+1)) (ha : s≤a) (hb : a<succS s x) : Drop a := by
  obtain ⟨i,he⟩ := h.trace
  unfold succS passed at hb
  split at hb
  · rename_i hd
    have h0 : a=s := by omega
    subst a
    exact ⟨i+1,by rw [Function.iterate_succ_apply',he];exact hd⟩
  omega

structure Active (n t s x u : ℕ) (h f : ℕ → ℕ) : Prop where
  origins : Packed n s h
  current : Packed n x f
  lifted : Packed n u (fun i => U (f i))
  valid : ∀ i, i<n → State (h i) (f i) t

set_option maxHeartbeats 1600000 in
theorem Active.tick (ha : Active n (t+1) s x u h f) (hb : b≤92)
    (hg : x &&& ((radix-2^b)*ones n)=0) :
    Active n t (ns (ones n) s x u) (nx (ones n) s x u) (nu (ones n) s x u)
      (fun i => succS (h i) (f i)) (fun i => succX (h i) (f i)) := by
  have hl (i : ℕ) (hi : i<n) : 5≤f i := (ha.valid i hi).lo.trans (ha.valid i hi).cur
  have hu (i : ℕ) (hi : i<n) : f i<limit :=
    (ha.current.guard (by omega : b<192) hg hi).trans_le (Nat.pow_le_pow_right (by decide) hb)
  have hv (i : ℕ) (hi : i<n) := (ha.valid i hi).keep
  obtain ⟨hp,hq⟩ := advance ha.current ha.lifted hl hu
  have hm : Packed n (done (ones n) s x u) (fun i => passed (h i) (f i)) :=
    ha.origins.lt hp (by intro i hi;have := (ha.valid i hi).hi;unfold half;omega)
      (fun i hi => one_upper (hl i hi) (hu i hi))
  have hbit (i : ℕ) (_ : i<n) : passed (h i) (f i)=0 ∨ passed (h i) (f i)=1 := by
    unfold passed; split <;> omega
  have hs (i : ℕ) (hi : i<n) : succS (h i) (f i)≤8500000000 := by have := (hv i hi).hi;omega
  have hb : Packed n (ns (ones n) s x u) (fun i => succS (h i) (f i)) :=
    ha.origins.add hm (by
      intro i hi
      change succS (h i) (f i)<radix
      exact (hs i hi).trans_lt (by decide))
  refine ⟨hb,hp.select hb hm hbit,?_,hv⟩
  apply (hq.select (init_pack hb hs) hm hbit).map_eq
  intro i _
  unfold succX
  split <;> rfl

end A399721.Wide

end

section

/-! # A true packed result proves strict descent of every listed origin -/
namespace A399721.Wide
open Finset

variable {n v w x y z u i j k a b t m s d p q g : ℕ} {f h l : ℕ → ℕ}

open OMA.S_oeis_a399721

set_option maxHeartbeats 1600000 in
lemma finish (ha : Active n 0 s x u h f)
    (hb : Packed n g l) (hl : ∀ i, i<n → l i<half)
    (he : verify (ones n) g 0 s x u=true) (hi : i<n) : l i≤h i := by
  rw [verify,Nat.beq_eq] at he
  have hm := ha.origins.ge hb
    (by intro j hj;have := (ha.valid _ hj).hi;unfold half;omega) hl
  rw [he] at hm
  have hh := hm.at_eq (uniform n) hi
  split at hh <;> omega

set_option maxHeartbeats 1600000 in
lemma verified (ha : Active n t s x u h f)
    (hb : Packed n g l) (hl : ∀ i, i<n → l i<half)
    (he : verify (ones n) g t s x u=true) :
    ∀ i, i<n → ∀ a, h i≤a → a<l i → Drop a := by
  induction t generalizing s x u f h with
  | zero =>
    intro i hi a ha' hb'
    have := finish ha hb hl he hi
    omega
  | succ t ih =>
    rw [verify] at he
    split at he
    · contradiction
    rename_i hg
    have hv : x &&& ((radix-ceiling)*ones n)=0 := by simpa using hg
    have hh := ih (ha.tick (by decide : 90≤92) hv) he
    intro i hi a ha' hb'
    by_cases hn : a<succS (h i) (f i)
    · exact (ha.valid i hi).finished ha' hn
    exact hh i hi a (le_of_not_gt hn) hb'

set_option maxHeartbeats 1600000 in
theorem test_spec (hn : n<radix) (ha : 5≤a) (hw : 0<w)
    (hb : a+n*w+t≤8500000000) (he : test n a w t=true)
    (h1 : a≤b) (h2 : b<a+n*w) : Drop b := by
  have hw' : w≤n*w := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by intro hn';subst n;simp at h2;omega))
  have hh := origins hn (show a<radix by unfold radix;omega)
    (show a+n*w<radix by unfold radix;omega)
  have bound (i : ℕ) (hi : i<n) : a+i*w+w≤8500000000 ∧ a+i*w+t≤8500000000 := by
    have hj := Nat.mul_le_mul_right w (show i+1≤n from hi)
    rw [add_mul,one_mul] at hj
    omega
  have hu : Active n t (ones n*a+ramp n*w) (ones n*a+ramp n*w)
      (initU (ones n) (ones n*a+ramp n*w)) (fun i => a+i*w) (fun i => a+i*w) :=
    ⟨hh,hh,init_pack hh (by intro i hi;have := bound i hi;omega),
      fun i hi => ⟨by omega,le_rfl,(bound i hi).2,0,rfl⟩⟩
  have hg := goal_pack hh (show w<radix by unfold radix;omega)
    (by intro i hi; exact (bound i hi).1.trans_lt (by decide : 8500000000<radix))
  let i := (b-a)/w
  have hi : i<n := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have h3 : a+i*w≤b := by have : i*w≤b-a := Nat.div_mul_le_self _ _;omega
  have h4 : b<a+i*w+w := by
    have hm := Nat.mod_lt (b-a) hw
    have ht := Nat.mod_add_div (b-a) w
    rw [Nat.mul_comm] at ht
    unfold i
    omega
  exact verified hu hg (fun j hj => (bound j hj).1.trans_lt (by decide : 8500000000<half))
    he i hi b h3 h4

end A399721.Wide

end

section
namespace A399721.Check
open OMA.S_oeis_a399721
lemma survives {n : ℕ} (hh : StaysHigh n) (t : ℕ) : StaysHigh (step^[t] n) := by
  intro i; rw [←Function.iterate_add_apply]; exact hh _

-- A single contiguous strict-descent certificate supplies all three cutoffs.
-- Each batch covers 256 lanes of 320 consecutive starts, or 81,920 starts.
-- The 98 batches cover [20,001, 8,048,160]. Each lane advances only after
-- a strict drop, so a least start whose orbit stays above 20,000 must lie
-- beyond this interval. The weaker bound of 8,000,000 suffices below.
def batch (j : ℕ) := Wide.test 256 (20001+81920*j) 320 3250
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row0 : batch 0 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row1 : batch 1 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row2 : batch 2 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row3 : batch 3 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row4 : batch 4 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row5 : batch 5 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row6 : batch 6 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row7 : batch 7 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row8 : batch 8 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row9 : batch 9 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row10 : batch 10 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row11 : batch 11 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row12 : batch 12 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row13 : batch 13 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row14 : batch 14 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row15 : batch 15 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row16 : batch 16 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row17 : batch 17 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row18 : batch 18 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row19 : batch 19 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row20 : batch 20 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row21 : batch 21 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row22 : batch 22 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row23 : batch 23 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row24 : batch 24 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row25 : batch 25 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row26 : batch 26 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row27 : batch 27 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row28 : batch 28 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row29 : batch 29 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row30 : batch 30 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row31 : batch 31 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row32 : batch 32 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row33 : batch 33 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row34 : batch 34 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row35 : batch 35 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row36 : batch 36 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row37 : batch 37 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row38 : batch 38 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row39 : batch 39 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row40 : batch 40 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row41 : batch 41 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row42 : batch 42 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row43 : batch 43 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row44 : batch 44 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row45 : batch 45 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row46 : batch 46 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row47 : batch 47 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row48 : batch 48 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row49 : batch 49 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row50 : batch 50 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row51 : batch 51 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row52 : batch 52 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row53 : batch 53 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row54 : batch 54 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row55 : batch 55 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row56 : batch 56 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row57 : batch 57 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row58 : batch 58 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row59 : batch 59 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row60 : batch 60 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row61 : batch 61 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row62 : batch 62 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row63 : batch 63 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row64 : batch 64 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row65 : batch 65 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row66 : batch 66 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row67 : batch 67 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row68 : batch 68 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row69 : batch 69 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row70 : batch 70 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row71 : batch 71 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row72 : batch 72 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row73 : batch 73 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row74 : batch 74 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row75 : batch 75 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row76 : batch 76 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row77 : batch 77 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row78 : batch 78 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row79 : batch 79 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row80 : batch 80 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row81 : batch 81 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row82 : batch 82 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row83 : batch 83 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row84 : batch 84 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row85 : batch 85 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row86 : batch 86 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row87 : batch 87 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row88 : batch 88 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row89 : batch 89 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row90 : batch 90 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row91 : batch 91 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row92 : batch 92 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row93 : batch 93 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row94 : batch 94 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row95 : batch 95 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row96 : batch 96 = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem row97 : batch 97 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked (j : ℕ) (hj : j < 98) : batch j = true := by
  interval_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97

theorem strong_floor {x : ℕ} (hx : StaysHigh x) : 8000000 < x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_contra! hu
    have hl : 20000 < x := hx 0
    let j := (x-20001)/81920
    have h1 : 20001+81920*j ≤ x := by unfold j; omega
    have h2 : x < 20001+81920*j+256*320 := by unfold j; omega
    obtain ⟨i,hi⟩ := Wide.test_spec (by decide : 256<Wide.radix)
      (show 5≤20001+81920*j by omega) (by decide : 0<320)
      (t:=3250) (by omega) (checked j (by omega)) h1 h2
    exact (ih _ hi (survives hx i)).not_ge (hi.le.trans hu)
end A399721.Check

namespace A399721
open OMA.S_oeis_a399721 LucasR2
theorem raised_cutoff {n : ℕ} (h : StaysHigh n) : Deep.Remote n :=
  fun i => lt_trans (by decide : 200000<8000000) (Check.strong_floor (Check.survives h i))
theorem sharpened_return {n t : ℕ} (h : StaysHigh n) (ht : 0 < t) (he : step^[t] n = n) :
    713*t < 1208*downCount n t ∧ 676*downCount n t < 399*t ∧
    471 ≤ t ∧ (n%5 ≠ 0 → 1884 ≤ t) :=
  Deep.clock_gap (raised_cutoff h) ht he

/-- This is the next sufficient threshold. Its truth remains open. -/
def FoldPairs : Prop :=
  ∀ n : ℕ, StaysHigh n → ¬ Down n →
    ∃ k : ℕ, S n k ∧ 61*(k+1) + 338*dd n k ≤ 338*ss n k

theorem h2_iff_fold_pairs : H2 ↔ FoldPairs := by
  constructor
  · intro h n hn hd
    obtain ⟨k,hk,hf⟩ := h2_iff_weaker_pairs.mp h n hn hd
    exact ⟨k,hk,by omega⟩
  · intro h n _ high
    obtain ⟨j,hj,hcap⟩ := Deep.minimum_cap (raised_cutoff (n:=n) high)
    let y := step^[j] n
    have hy : StaysHigh y := Check.survives high j
    have cap : ∀ t : ℕ, 0 < t → 676*downCount y t < 399*t := hcap
    exfalso
    by_cases hd : Down y
    · have hh : S y 0 := hd
      have ht := cap 1 (by decide)
      have h1 : downCount y 1 = 1 := by
        simp only [downCount,Nat.count_succ,if_pos hh,Nat.count_zero,zero_add]
      omega
    obtain ⟨k,hk,hf⟩ := h y hy hd
    have hp := pair_identity hd k
    rw [if_pos hk] at hp
    have := cap (k+1) (by omega)
    omega

theorem weaker_iff_fold : WeakerPairs ↔ FoldPairs :=
  h2_iff_weaker_pairs.symm.trans h2_iff_fold_pairs

end A399721

end

-- A399721.Bands
section

/-!
# Reciprocal summability from the matched doubling intervals
The summation covers all distinct points, including visits that return
to an interval arbitrarily late. No bound on running time is used.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Finset
noncomputable section

lemma band_power {X : Set ℕ} (h : HighFamily X) {N : ℕ} (hp : 1 ≤ N) :
    ((sectionOf X N (2*N)).card:ℝ)^100 ≤ 13056^100 * (2*(N:ℝ))^99 := by
  have he := slow_power 0 (2*N) (by omega)
  push_cast at he
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (band_bound h N)) 100).trans he

lemma dyadic_count {X : Set ℕ} (h : HighFamily X) (k : ℕ) :
    ((sectionOf X (2^k) (2*2^k)).card:ℝ) ≤ 26112 * (199/100:ℝ)^k := by
  have hk : (0:ℕ) < 2^k := by positivity
  have hb := band_power h (N:=2^k) (by omega)
  have hr : (2:ℝ)^99 ≤ (199/100:ℝ)^100 := by norm_num
  push_cast at hb
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 100 ≠ 0)).mp
  apply hb.trans
  rw [mul_pow (2:ℝ),← mul_assoc, mul_pow (26112:ℝ),
    ←pow_mul (2:ℝ) k, Nat.mul_comm k 99, pow_mul,←pow_mul (199/100:ℝ),
    Nat.mul_comm k 100,pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)

def reciprocal (x : ℕ) : ℝ := 1/(x:ℝ)

lemma dyadic_sum {X : Set ℕ} (h : HighFamily X) (k : ℕ) :
    (∑ x ∈ sectionOf X (2^k) (2*2^k), reciprocal x) ≤ 26112 * (199/200:ℝ)^k := by
  let A := sectionOf X (2^k) (2*2^k)
  have hu : (∑ x ∈ A, reciprocal x) ≤ ∑ _x ∈ A, 1/(2:ℝ)^k := by
    apply sum_le_sum
    intro x hx
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (mem_section.mp hx).1
  rw [sum_const,nsmul_eq_mul] at hu
  apply hu.trans
  calc
    _ ≤ (26112 * (199/100:ℝ)^k) * (1/(2:ℝ)^k) :=
      mul_le_mul_of_nonneg_right (dyadic_count h k) (by positivity)
    _ = _ := by
      rw [show (199/200:ℝ) = (199/100:ℝ)/2 by norm_num, div_pow (199/100:ℝ) 2 k]
      ring

lemma folded_series {X : Set ℕ} (h : HighFamily X) (k : ℕ) :
    (∑ x ∈ sectionOf X 0 (2^k), reciprocal x) ≤
      26112 * ∑ j ∈ range k, (199/200:ℝ)^j := by
  classical
  induction k with
  | zero =>
    have he : sectionOf X 0 (2^0) = ∅ := by
      ext x
      simp only [mem_section, pow_zero, notMem_empty, iff_false]
      rintro ⟨_,hl,hx⟩
      have := h.high x hx; omega
    rw [he]; simp
  | succ k ih =>
    have ht : sectionOf X 0 (2^(k+1)) =
        sectionOf X 0 (2^k) ∪ sectionOf X (2^k) (2*2^k) := by
      ext x
      by_cases hx : x ∈ X <;> simp [mem_section,hx,pow_succ']; omega
    have hd : Disjoint (sectionOf X 0 (2^k)) (sectionOf X (2^k) (2*2^k)) := by
      rw [disjoint_left]
      intro x hx hy
      exact (mem_section.mp hx).2.1.not_ge (mem_section.mp hy).1
    rw [ht,sum_union hd,sum_range_succ,mul_add]
    exact add_le_add ih (dyadic_sum h k)

theorem finite_reciprocal {X : Set ℕ} (h : HighFamily X) (A : Finset ℕ)
    (ha : ∀ x ∈ A, x ∈ X) : (∑ x ∈ A, reciprocal x) ≤ 5222400 := by
  obtain ⟨k,hk⟩ := exists_nat_subset_range A
  have hsub : A ⊆ sectionOf X 0 (2^k) := by
    intro x hx
    exact mem_section.mpr ⟨Nat.zero_le x,(mem_range.mp (hk hx)).trans Nat.lt_two_pow_self,ha _ hx⟩
  have hg := geom_sum_mul (199/200:ℝ) k
  have hp : 0 ≤ (199/200:ℝ)^k := by positivity
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by unfold reciprocal; positivity)).trans
  apply (folded_series h k).trans
  linarith only [hg,hp]

theorem summable_family {X : Set ℕ} (h : HighFamily X) :
    Summable (fun x : X => reciprocal x.val) := by
  apply summable_of_sum_le (c:=(5222400:ℝ)) (fun x => by unfold reciprocal; positivity)
  intro A
  have hj : Set.InjOn (fun x : X => x.val) (↑A) := Subtype.val_injective.injOn
  have hh := finite_reciprocal h (A.image (fun x : X => x.val)) (by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact x.property)
  rwa [sum_image hj] at hh

/-- This single series includes all distinct members of all high cycles. -/
theorem summable_returns : Summable (fun x : returning => reciprocal x.val) :=
  summable_family family_returns

/-- An infinite high trajectory without repetition has a summable
reciprocal series in chronological order. -/
theorem summable_orbit {n : ℕ} (hh : StaysHigh n)
    (hi : Function.Injective (fun t : ℕ => step^[t] n)) :
    Summable (fun t : ℕ => reciprocal (step^[t] n)) := by
  apply summable_of_sum_le (c:=(5222400:ℝ)) (fun _ => by unfold reciprocal; positivity)
  intro A
  have hj := finite_reciprocal (family_of_injective hh hi) (A.image (fun i => step^[i] n))
    (by intro x hx; obtain ⟨i,_,he⟩ := mem_image.mp hx; exact ⟨i,he⟩)
  rwa [sum_image hi.injOn] at hj

end
end A399721

end

-- A399721.Chronology
section

/-!
# Accumulated carry in chronological order

Divide the actual height by the ideal multiplier 2^d / φ^s. On any
nonrepeating high orbit the correction has an absolutely convergent
logarithm. The limiting ratio is strictly positive.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Finset Real goldenRatio Filter Topology
noncomputable section

def doubles (x t : ℕ) := t - downCount x t

/-- The ideal growth over t operations, with the signed carries omitted. -/
def factor (x t : ℕ) : ℝ := 2^(doubles x t) / φ^(downCount x t)
def reduced (x t : ℕ) := height (step^[t] x) / factor x t

lemma factor_pos (x t : ℕ) : 0 < factor x t := by
  have := goldenRatio_pos
  unfold factor; positivity

lemma factor_next (x t : ℕ) :
    factor x (t+1) = factor x t * (if S x t then φ⁻¹ else 2) := by
  have ht : downCount x t ≤ t := Nat.count_le _
  have hp := goldenRatio_pos
  by_cases hs : S x t
  · have hc : downCount x (t+1) = downCount x t+1 := by
      simp only [downCount,Nat.count_succ,if_pos hs]
    rw [if_pos hs]
    unfold factor doubles
    rw [hc,Nat.add_sub_add_right,pow_succ,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  · have hc : downCount x (t+1) = downCount x t := by
      simp only [downCount,Nat.count_succ,if_neg hs,add_zero]
    rw [if_neg hs]
    unfold factor doubles
    rw [hc,show t+1-downCount x t=t-downCount x t+1 by omega,pow_succ]
    ring

def corr (x : ℕ) : ℝ := if Down x then 0 else log (height (step x) / (2*height x))

lemma corr_bound {x : ℕ} (hx : 20000 < x) : |corr x| ≤ 3 * reciprocal x := by
  have he := (tight_height hx).1
  have hh := height_large hx
  have hy : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu : 0 < height x := by linarith
  unfold corr reciprocal
  by_cases hd : Down x
  · rw [if_pos hd,abs_zero]; positivity
  have ha : height (step x) ≤ 2*height x+5 ∧ 2*height x-5 ≤ height (step x) := by
    rcases height_double hd with h|h <;> constructor <;> linarith
  have hv : 0 < height (step x) := by linarith
  rw [if_neg hd,abs_le,mul_one_div]
  constructor
  · have hlog := log_le_sub_one_of_pos (by positivity : 0 < 2*height x / height (step x))
    rw [←inv_div, log_inv, inv_div] at hlog
    have hfrac : (2*height x)/height (step x) ≤ 3/(x:ℝ)+1 := by
      rw [div_le_iff₀ hv, add_mul, one_mul,div_mul_eq_mul_div]
      have h5 : (5:ℝ) ≤ 3*height (step x)/(x:ℝ) := by
        rw [le_div_iff₀ hy]; linarith
      linarith
    linarith
  · apply (log_le_sub_one_of_pos (by positivity : 0 < height (step x) / (2*height x))).trans
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < 2*height x),add_mul,one_mul,
      div_mul_eq_mul_div]
    have h5 : (5:ℝ) ≤ 3*(2*height x)/(x:ℝ) := by
      rw [le_div_iff₀ hy]; linarith
    linarith

lemma log_step {x : ℕ} (hx : StaysHigh x) (t : ℕ) :
    log (reduced x (t+1)) - log (reduced x t) = corr (step^[t] x) := by
  have hu : 0 < height (step^[t] x) := by linarith only [height_large (hx t)]
  have hv : 0 < height (step (step^[t] x)) := by
    rw [← Function.iterate_succ_apply' step t x]
    linarith only [height_large (hx (t+1))]
  have hp := factor_pos x t
  have hφ := goldenRatio_pos
  unfold reduced
  rw [Function.iterate_succ_apply',factor_next,corr]
  by_cases hs : S x t
  · have he : height (step (step^[t] x)) = height (step^[t] x) / φ :=
      (eq_div_iff hφ.ne').mpr (height_down hs)
    rw [if_pos hs,if_pos hs,he,←div_eq_mul_inv,div_div_div_cancel_right₀ hφ.ne',sub_self]
  · rw [if_neg hs,if_neg hs,log_div hv.ne' (by positivity),log_div hu.ne' hp.ne',
      log_div hv.ne' (by positivity),log_mul hp.ne' (by norm_num),log_mul (by norm_num) hu.ne']
    ring

theorem log_identity {x : ℕ} (hx : StaysHigh x) (t : ℕ) :
    log (reduced x t) = log (height x) + ∑ i ∈ range t, corr (step^[i] x) := by
  simp_rw [← log_step hx]
  rw [sum_range_sub (fun i => log (reduced x i)),show reduced x 0 = height x by simp [reduced, factor, doubles, downCount]]
  ring

theorem correction_summable {x : ℕ} (hx : StaysHigh x)
    (hi : Function.Injective (fun t : ℕ => step^[t] x)) :
    Summable (fun t : ℕ => |corr (step^[t] x)|) :=
  ((summable_orbit hx hi).mul_left 3).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun i => corr_bound (hx i))

theorem positive_limit {x : ℕ} (hx : StaysHigh x)
    (hi : Function.Injective (fun t : ℕ => step^[t] x)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (reduced x) atTop (𝓝 L) := by
  have hsum : Summable (fun i => corr (step^[i] x)) :=
    (correction_summable hx hi).of_norm_bounded (fun i => by simp)
  let L := log (height x) + ∑' i, corr (step^[i] x)
  have hlog : Tendsto (fun t => log (reduced x t)) atTop (𝓝 L) := by
    simp_rw [log_identity hx]
    exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  refine ⟨exp L,exp_pos _,?_⟩
  apply (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr
  intro t
  have hp : 0 < height (step^[t] x) := by linarith only [height_large (hx t)]
  exact exp_log (div_pos hp (factor_pos x t))

/-- An escape needs more than a positive drift at selected observation times. -/
theorem inverse_factor_summable {x : ℕ} (hx : StaysHigh x)
    (hi : Function.Injective (fun t : ℕ => step^[t] x)) :
    Summable (fun t : ℕ => (factor x t)⁻¹) := by
  obtain ⟨L,hL,hl⟩ := positive_limit hx hi
  have he : ∀ᶠ t in atTop, reduced x t < L+1 := hl.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  apply (summable_nat_add_iff k).mp
  have hs := (summable_nat_add_iff k).mpr ((summable_orbit hx hi).mul_left (L+1))
  apply hs.of_nonneg_of_le (fun i => (inv_pos.mpr (factor_pos x (i+k))).le)
  intro i
  have hb := hk (i+k) (by omega)
  unfold reduced at hb
  have ht := (tight_height (hx (i+k))).1
  have hp := factor_pos x (i+k)
  have hv : 0 < (step^[i+k] x:ℝ) := by
    exact_mod_cast (show 0 < step^[i+k] x by have := hx (i+k); omega)
  change (factor x (i+k))⁻¹ ≤ (L+1) * (1/(step^[i+k] x:ℝ))
  rw [mul_one_div,le_div_iff₀ hv,mul_comm,←div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right (by linarith) hp.le).trans hb.le

end
end A399721

end

-- A399721.Phase
section

/-!
# A logarithmic fold matched to both operations

One turn is log(2φ). In this coordinate a shift differs from an ideal
double by exactly one turn. We retain the integer turn count in the lift.
The actual folded phase of an escaping high path is dense even on each
fixed time progression, including the four rosette labels separately.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Filter Topology
noncomputable section

def turn : ℝ := log 2 + log φ
lemma turn_pos : 0 < turn := add_pos (log_pos (by norm_num)) (log_pos one_lt_goldenRatio)
instance : Fact (0 < turn) := ⟨turn_pos⟩
def angle (x : ℕ) : AddCircle turn := ↑(log (height x))

lemma phi_power_irr {k : ℕ} (hk : 0 < k) : Irrational (φ^k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← goldenRatio_mul_fib_succ_add_fib]
  exact (goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (Nat.succ_pos m)).ne').add_natCast _

lemma turn_irrational : Irrational (log 2 / turn) := by
  rintro ⟨r,hr⟩
  rw [Rat.cast_def] at hr
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hx : 0 < (r.num : ℝ) / r.den :=
    hr.symm ▸ div_pos (log_pos (by norm_num : (1:ℝ)<2)) turn_pos
  have hn : 0 < r.num := by
    have hh : (0:ℝ) < r.num := (lt_div_iff₀ hd).mp hx |>.trans_le' (by simp)
    exact_mod_cast hh
  let k := r.num.toNat
  have hk : 0 < k := by unfold k; omega
  have he : (k:ℝ) = r.num := by
    exact_mod_cast (Int.toNat_of_nonneg hn.le)
  have hlog : (r.den:ℝ)*log 2 = (k:ℝ) * log 2 + (k:ℝ) * log φ := by
    have h := (div_eq_div_iff hd.ne' turn_pos.ne').mp hr
    rw [he]; unfold turn at h; linarith only [h]
  have hp := congrArg exp hlog
  rw [exp_add,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log goldenRatio_pos,
    exp_log (by norm_num : (0:ℝ)<2)] at hp
  apply ((phi_power_irr hk).natCast_mul (by positivity : (2:ℕ)^k ≠ 0)).ne_nat (2^r.den)
  push_cast
  exact hp.symm

lemma lift_exact {x : ℕ} (hh : StaysHigh x) (t : ℕ) :
    log (height (step^[t] x)) =
    log (reduced x t) + (t:ℝ)*log 2 - (downCount x t:ℝ)*turn := by
  have hp : 0 < height (step^[t] x) := by linarith only [height_large (hh t)]
  have hz := goldenRatio_pos
  have hcnt : downCount x t ≤ t := Nat.count_le _
  unfold reduced
  rw [log_div hp.ne' (factor_pos x t).ne']
  unfold factor turn doubles
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hcnt]
  ring

lemma phase_exact {x : ℕ} (hh : StaysHigh x) (t : ℕ) :
    angle (step^[t] x) = (↑(log (reduced x t)) : AddCircle turn) +
      t • (↑(log 2) : AddCircle turn) := by
  unfold angle
  rw [lift_exact hh,←nsmul_eq_mul,←nsmul_eq_mul,AddCircle.coe_sub,AddCircle.coe_add,
    AddCircle.coe_nsmul,AddCircle.coe_nsmul,AddCircle.coe_period,smul_zero,sub_zero]

lemma turn_dense (d : ℕ) (hd : 0 < d) :
    DenseRange (fun k : ℕ => k • (d • (↑(log 2) : AddCircle turn))) := by
  rw [←denseRange_zsmul_iff_nsmul, ←AddCircle.coe_nsmul, AddCircle.denseRange_zsmul_coe_iff,
    nsmul_eq_mul, mul_div_assoc]
  exact turn_irrational.natCast_mul hd.ne'

lemma lim_offset {x : ℕ} (hh : StaysHigh x)
    (hi : Function.Injective (fun t : ℕ => step^[t] x)) :
    ∃ b : AddCircle turn, Tendsto (fun t => (↑(log (reduced x t)) : AddCircle turn)) atTop (𝓝 b) := by
  obtain ⟨L,hL,ht⟩ := positive_limit hh hi
  exact ⟨↑(log L), (AddCircle.continuous_mk' turn).continuousAt.tendsto.comp (ht.log hL.ne')⟩

theorem progressions_dense {x : ℕ} (hh : StaysHigh x)
    (hi : Function.Injective (fun t : ℕ => step^[t] x)) (a d : ℕ) (hd : 0 < d) :
    DenseRange (fun k : ℕ => angle (step^[a+d*k] x)) := by
  obtain ⟨b,hb⟩ := lim_offset hh hi
  rw [Metric.denseRange_iff]
  intro y ε hε
  have hp : 0 < ε/2 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hb (ε/2) hp)
  let u : AddCircle turn := ↑(log 2)
  let c := (a+d*K) • u
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (turn_dense d hd) (y-b-c) (ε/2) hp
  refine ⟨K+j,?_⟩
  have hb' := hK (a+d*(K+j)) (by nlinarith)
  have ht : (a+d*(K+j)) • u = c + j • (d • u) := by
    unfold c; rw [Nat.mul_add,←Nat.add_assoc,add_nsmul,mul_nsmul]
  rw [phase_exact hh]
  change dist y (_ + (a+d*(K+j)) • u) < ε
  rw [ht]
  have he : y = b + (c + (y-b-c)) := by abel
  nth_rw 1 [he]
  apply lt_of_le_of_lt (dist_add_add_le ..)
  rw [dist_add_left,dist_comm b]
  exact (add_lt_add hb' hj).trans_eq (add_halves ε)

lemma same_label (x a k : ℕ) :
    (step^[a+4*k] x)%5 = (step^[a] x)%5 := by
  rw [rosette,rosette,pow_add,pow_mul,mul_assoc,Nat.mul_mod,Nat.mul_mod ((2^4)^k),
    Nat.pow_mod (2^4),show 2^4 % 5 = 1 by decide,one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 5),one_mul,Nat.mod_mod,←Nat.mul_mod]

end
end A399721

end

-- A399721.Signed
section

/-!
# Signed carry estimates on the return clock
A negative height carry either passes its loss to a smaller reciprocal
weight, or is followed after two shifts by a compensating positive carry.
All constants are rational and proved in the kernel.
-/

namespace A399721.Signed
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

def NegD (x : ℕ) := err x < 8-6*φ
def PosD (x : ℕ) := 3-φ < err x
instance (x : ℕ) : Decidable (NegD x) := by unfold NegD; infer_instance

def w (x : ℕ) : ℝ := 894000 / (2*height x-5)
def charge (x : ℕ) : ℝ := -178800000*corr x - (if Down x then 0 else 479)

lemma high_height {x : ℕ} (hx : 200000 < x) : 447210 < height x := by
  have ht : (200001:ℝ) ≤ x := by exact_mod_cast (show 200001 ≤ x by omega)
  have hp : (2236066:ℝ)/1000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hh := mul_le_mul hp.le ht (by norm_num) (Real.sqrt_nonneg _)
  rw [height_eq]
  linarith only [hh,(err_range x).2, phi_tight.1]

lemma weight_bounds {x : ℕ} (hx : 200000 < x) : 0 < w x ∧ w x ≤ 1 := by
  have hh := high_height hx
  have hp : 0 < 2*height x-5 := by linarith
  unfold w
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma neg_height {x : ℕ} (hd : NegD x) : height (step x) = 2*height x-5 := by
  obtain ⟨hn,he⟩ := low_rule hd
  rw [height_eq,height_eq,he,double hn]; push_cast; ring

lemma pos_height {x : ℕ} (hd : PosD x) : height (step x) = 2*height x+5 := by
  obtain ⟨hn,he⟩ := high_rule hd
  rw [height_eq,height_eq,he,double hn]; push_cast; ring

lemma charge_shift {x : ℕ} (hs : Down x) : charge x = 0 := by
  simp only [charge,corr,if_pos hs]; ring

lemma charge_neg {x : ℕ} (hx : 200000 < x) (hd : NegD x) :
    charge x ≤ 1000*w x - 479 := by
  have hh := high_height hx
  have hp : 0 < 2*height x-5 := by linarith
  have hp' : 0 < 2*height x := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hp' hp)
  rw [←inv_div,log_inv,inv_div] at hl
  have he : 2*height x/(2*height x-5) - 1 = 5/(2*height x-5) := by
    rw [div_sub_one hp.ne']; ring
  rw [he] at hl
  unfold charge corr w
  rw [if_neg (low_rule hd).1,if_neg (low_rule hd).1, neg_height hd]
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

lemma charge_pos {x : ℕ} (hx : 200000 < x) (hd : PosD x) :
    charge x ≤ -(894000000/(2*height x+5)) - 479 := by
  have hh := high_height hx
  have hp : 0 < 2*height x+5 := by linarith
  have hp' : 0 < 2*height x := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hp' hp)
  rw [←inv_div,log_inv,inv_div] at hl
  have he : 2*height x/(2*height x+5) - 1 = -5/(2*height x+5) := by
    rw [div_sub_one hp.ne']; ring
  rw [he] at hl
  unfold charge corr
  rw [if_neg (high_rule hd).1,if_neg (high_rule hd).1, pos_height hd]
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

lemma charge_pos_simple {x : ℕ} (hx : 200000 < x) (hd : PosD x) :
    charge x ≤ -479 := by
  have hh := high_height hx
  have hp : 0 < 2*height x+5 := by linarith
  exact (charge_pos hx hd).trans (by linarith only [div_pos (by norm_num : (0:ℝ)<894000000) hp])

lemma charge_le {x : ℕ} (hx : 200000 < x) : charge x ≤ 521 := by
  by_cases h : Down x
  · rw [charge_shift h]; norm_num
  rcases double_range h with he|he
  · linarith only [charge_neg hx he.2,(weight_bounds hx).2]
  · linarith only [charge_pos_simple hx he.1]

lemma next_negative {x : ℕ} (hn : NegD x) (hy : ¬ Down (step x)) :
    PosD (step x) ∧ NegD (step (step x)) := by
  have he := (low_rule hn).2
  have ht := phi_tight
  have ha := err_range x
  have hp : PosD (step x) := by
    rcases double_range hy with h|h
    · exfalso; linarith
    · exact h.1
  refine ⟨hp,?_⟩
  unfold NegD at *
  rw [(high_rule hp).2]
  linarith

lemma after_one {x : ℕ} (hn : NegD x) (hs : Down (step x))
    (hz : ¬ Down (step (step x))) : NegD (step (step x)) := by
  have he := (low_rule hn).2
  have hl := (err_range x).1
  have hp := phi_tight
  have hy : 0 < err (step x) := by linarith
  have ht : err (step (step x)) < 0 := by
    rw [err_down hs]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos goldenRatio_pos) hy
  rcases double_range hz with hh|hh
  · exact hh.2
  · exfalso; linarith

lemma after_two {x : ℕ} (hn : NegD x) (hs : Down (step x))
    (hs' : Down (step (step x))) : PosD (step (step (step x))) := by
  have he := (low_rule hn).2
  have hl := (err_range x).1
  have hy : 7-4*φ < err (step x) := by linarith only [hl,he]
  unfold PosD
  rw [err_down hs',err_down hs, ←mul_assoc, neg_mul_neg,←sq]
  have ht : φ^2*(7-4*φ) = 3-φ := by linear_combination (3-4*φ)*goldenRatio_sq
  exact ht.symm.trans_lt (mul_lt_mul_of_pos_left hy (pow_pos goldenRatio_pos 2))

lemma dd_weight {x : ℕ} (hx : 200000 < x) (hn : NegD x) (hp : PosD (step x)) :
    w (step (step x)) ≤ 81/100 * w x := by
  have hh := high_height hx
  unfold w
  rw [pos_height hp,neg_height hn,←mul_div_assoc]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma ds_weight {x : ℕ} (hx : 200000 < x) (hn : NegD x) (hs : Down (step x)) :
    809/1000 * w x ≤ w (step (step x)) ∧ w (step (step x)) ≤ 81/100 * w x := by
  have hh := high_height hx
  have he := height_down hs
  rw [neg_height hn] at he
  have ht : 0 < height (step (step x)) := pos_of_mul_pos_left
    (by rw [he]; linarith : 0 < height (step (step x))*φ) goldenRatio_pos.le
  have hl := mul_lt_mul_of_pos_left phi_tight.1 ht
  have hu := mul_lt_mul_of_pos_left phi_tight.2 ht
  have ha : 0 < 2*height x-5 := by linarith
  have hb : 0 < 2*height (step (step x))-5 := by linarith only [he,hu,hh]
  unfold w
  rw [←mul_div_assoc,←mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ ha hb]; linarith only [he,hl,hh]
  · rw [div_le_div_iff₀ hb ha]; linarith only [he,hu,hh]

lemma offset_after_two {x : ℕ} (hx : 200000 < x) (hn : NegD x)
    (hs : Down (step x)) (hs' : Down (step (step x)))
    (ha : 200000 < step (step (step x))) :
    charge (step (step (step x))) ≤ -1300*w x - 479 := by
  have he := height_down hs
  rw [neg_height hn] at he
  have hh : height (step (step (step x)))*(φ+1) = 2*height x-5 := by
    rw [←goldenRatio_sq,sq,←mul_assoc,height_down hs',he]
  have hl := high_height ha
  have ht := high_height hx
  have hm := mul_lt_mul_of_pos_left phi_tight.1 (by linarith only [hl] :
    0 < height (step (step (step x))))
  apply (charge_pos ha (after_two hn hs hs')).trans
  have hd : 1300*w x ≤ 894000000/(2*height (step (step (step x)))+5) := by
    unfold w; rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [hm,hh,hl]
  linarith only [hd]

end
end A399721.Signed

end

-- A399721.Amortized
section

/-!
# Five affine bounds for accumulation of the signed carry

The normalized reciprocal height w is in (0,1]. The maximum below
accounts for the next zero, one, two, three, or four cheap returns to a
negative carry. The last bound also absorbs any additional such return.
-/

namespace A399721.Signed
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset
noncomputable section

def credit (u : ℝ) := max (-300*u-958) (max (758*u-1437)
    (max (1614*u-1916) (max (2308*u-2395) (2870*u-2874))))

lemma lines (u : ℝ) :
    -300*u-958 ≤ credit u ∧ 758*u-1437 ≤ credit u ∧ 1614*u-1916 ≤ credit u ∧
    2308*u-2395 ≤ credit u ∧ 2870*u-2874 ≤ credit u := by
  unfold credit
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

lemma credit_range {u : ℝ} (hu : 0 < u ∧ u ≤ 1) : -1258 ≤ credit u ∧ credit u ≤ 0 := by
  refine ⟨by linarith only [(lines u).1,hu.2],?_⟩
  unfold credit
  simp only [max_le_iff]
  repeat' constructor
  all_goals linarith only [hu.1,hu.2]

lemma transfer {u v b : ℝ} (hu : 0 < u ∧ u ≤ 1) (hv : 0 < v)
    (hz : v ≤ 81/100*u)
    (hb : (809/1000*u ≤ v ∧ b=479) ∨ b=958) :
    1000*u - b + credit v ≤ credit u := by
  obtain ⟨_,h1,h2,h3,h4⟩ := lines u
  have hl : 479 ≤ b := by rcases hb with h|h <;> linarith
  rw [←le_sub_iff_add_le']
  conv_lhs => unfold credit
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases hb with h|h
    · linarith only [h.1,h.2,h1,hu.1]
    · linarith only [h,h1,hu.2,hv]
  · linarith only [h2,hz,hu.1,hl]
  · linarith only [h3,hz,hu.1,hl]
  · linarith only [h4,hz,hu.1,hl]
  · linarith only [h4,hz,hu.2,hl]

def balance (x : ℕ) : ℝ := if NegD x then credit (w x) else 0

lemma balance_range {x : ℕ} (hx : 200000 < x) : -1258 ≤ balance x ∧ balance x ≤ 0 := by
  unfold balance
  split
  · exact credit_range (weight_bounds hx)
  · norm_num

def cost (x t : ℕ) := ∑ i ∈ range t, charge (step^[i] x)

lemma cost_succ (x t : ℕ) : cost x (t+1) = charge x + cost (step x) t := by
  unfold cost
  rw [Nat.add_comm, sum_range_add]
  simp only [sum_range_one,Function.iterate_zero,id_eq, Nat.add_comm 1,
    Function.iterate_succ_apply]

lemma tail_remote {x : ℕ} (h : Deep.Remote x) : Deep.Remote (step x) := by
  intro i
  rw [←Function.iterate_succ_apply]; exact h _

lemma short_bound {x : ℕ} (hh : Deep.Remote x) (t : ℕ) : cost x t ≤ 521*(t:ℝ) := by
  unfold cost
  have ht := sum_le_card_nsmul (range t) (fun i => charge (step^[i] x)) (521:ℝ)
    (fun i _ => charge_le (hh i))
  simpa only [card_range,nsmul_eq_mul,mul_comm (521:ℝ)] using ht

theorem budget {x : ℕ} (hh : Deep.Remote x) (t : ℕ) :
    cost x t ≤ 5000 + balance x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hx : 200000 < x := hh 0
    have hy := tail_remote hh
    have hz := tail_remote hy
    have hv := tail_remote hz
    have hw := tail_remote hv
    have hh1 : 200000 < step x := hy 0
    have hh2 : 200000 < step (step x) := hz 0
    have hh3 : 200000 < step (step (step x)) := hv 0
    by_cases hshort : t < 4
    · have hb : (t:ℝ) < 4 := by exact_mod_cast hshort
      linarith only [short_bound hh t,hb,(balance_range hx).1]
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, t=k+4 := ⟨t-4,by omega⟩
    rw [cost_succ]
    by_cases hneg : NegD x
    · rw [balance, if_pos hneg, cost_succ]
      have c1 := charge_neg hx hneg
      by_cases hs : Down (step x)
      · rw [charge_shift hs]
        by_cases hs' : Down (step (step x))
        · rw [cost_succ,charge_shift hs',cost_succ]
          have hb := ih k (by omega) hw
          have hc := offset_after_two hx hneg hs hs' hh3
          have he := (balance_range (x:=step (step (step (step x)))) (hw 0)).2
          linarith only [hb,hc,c1,he,(lines (w x)).1]
        · have hnext := after_one hneg hs hs'
          have hb := ih (k+2) (by omega) hz
          rw [balance,if_pos hnext] at hb
          have he := ds_weight hx hneg hs
          have hf := transfer (weight_bounds hx) (weight_bounds hh2).1 he.2
            (Or.inl ⟨he.1,rfl⟩)
          linarith only [hb,hf,c1]
      · obtain ⟨hpos,hn⟩ := next_negative hneg hs
        have hb := ih (k+2) (by omega) hz
        rw [balance,if_pos hn] at hb
        have he := dd_weight hx hneg hpos
        have hf := transfer (weight_bounds hx) (weight_bounds hh2).1 he (Or.inr rfl)
        linarith only [hb,hf,c1,charge_pos_simple hh1 hpos]
    · rw [balance,if_neg hneg]
      have hb := ih (k+3) (by omega) hy
      have he : charge x ≤ 0 := by
        by_cases hd : Down x
        · rw [charge_shift hd]
        · rcases double_range hd with ha|ha
          · exact (hneg ha.2).elim
          · linarith only [charge_pos_simple hx ha.1]
      linarith only [hb,he,(balance_range hh1).2]

lemma cost_add (x t u : ℕ) :
    cost x (t+u) = cost x t + cost (step^[t] x) u := by
  unfold cost
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm t i,Function.iterate_add_apply]

/-- Repetition cancels the one-time allowance at the end of a prefix. -/
theorem cycle_budget {x t : ℕ} (hh : Deep.Remote x) (he : step^[t] x = x) : cost x t ≤ 0 := by
  have hr (k : ℕ) : cost x (t*k) = (k:ℝ)*cost x t := by
    induction k with
    | zero => simp [cost]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,cost_add,he,ih,Nat.cast_succ]
      ring
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt (5000/cost x t)
  have hu := budget hh (t*k)
  rw [hr] at hu
  have hx : 200000 < x := hh 0
  linarith only [(balance_range hx).2,hu,(div_lt_iff₀ hp).mp hk]

end
end A399721.Signed

end

-- A399721.Opposite
section

/-!
# Recovering the missing sign from the order of the operations

An unsigned word sees D and S only. Across a pair of opposite carries
the sum of errors expands. Three separating cuts carry this fact
forward until the next double. With matching carries the difference
of errors expands instead.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

def Agree (x y t : ℕ) : Prop := ∀ i < t, S x i ↔ S y i

lemma Agree.first {x y t : ℕ} (h : Agree x y (t+1)) : Down x ↔ Down y := h 0 (by omega)
lemma Agree.tail {x y t : ℕ} (h : Agree x y (t+1)) : Agree (step x) (step y) t := by
  intro i hi
  simpa only [S, Function.iterate_succ_apply] using h (i+1) (by omega)

def splitAt (c : ℝ) (x y : ℕ) : Prop :=
  (err x < c ∧ c < err y) ∨ (err y < c ∧ c < err x)

def Opposed (x y : ℕ) : Prop :=
  splitAt (7-4*φ) x y ∨ splitAt (4-3*φ) x y ∨ splitAt (3-φ) x y

lemma opposite_moves {x y : ℕ} (ho : Opposed x y) (hx : ¬ Down x) (hy : ¬ Down y) :
    (err x < 8-6*φ ∧ 3-φ < err y) ∨ (err y < 8-6*φ ∧ 3-φ < err x) := by
  obtain ⟨hl,hu⟩ := phi_tight
  rcases double_range hx with ha|ha <;> rcases double_range hy with hb|hb
  · rcases ho with h|h|h <;> rcases h with h|h <;> exfalso <;> linarith
  · exact Or.inl ⟨ha.2,hb.1⟩
  · exact Or.inr ⟨hb.2,ha.1⟩
  · rcases ho with h|h|h <;> rcases h with h|h <;> exfalso <;> linarith

lemma shifted_cut {x y : ℕ} (hx : Down x) (hy : Down y) {c : ℝ} (h : splitAt c x y) :
    splitAt (-φ*c) (step x) (step y) := by
  unfold splitAt
  rw [err_down hx, err_down hy]
  have hn := neg_neg_of_pos goldenRatio_pos
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inr ⟨mul_lt_mul_of_neg_left hb hn,mul_lt_mul_of_neg_left ha hn⟩
  · exact Or.inl ⟨mul_lt_mul_of_neg_left hb hn,mul_lt_mul_of_neg_left ha hn⟩

/-- The first cut flips to the second, then to the positive doubling
threshold. A third consecutive shift cannot preserve the two sides. -/
lemma opposed_step {x y : ℕ} (h : Down x ↔ Down y) (hxy : Opposed x y) :
    Opposed (step x) (step y) ∧
    |err (step x)+err (step y)| = (if Down x then φ else 2)*|err x+err y| := by
  by_cases hx : Down x
  · have hy := h.mp hx
    refine ⟨?_,?_⟩
    · rcases hxy with ho | ho | ho
      · have hs := shifted_cut hx hy ho
        rw [show -φ*(7-4*φ) = 4-3*φ by linear_combination 4*goldenRatio_sq] at hs
        exact Or.inr (Or.inl hs)
      · have hs := shifted_cut hx hy ho
        rw [show -φ*(4-3*φ) = 3-φ by linear_combination 3*goldenRatio_sq] at hs
        exact Or.inr (Or.inr hs)
      · rcases ho with h|h <;> exfalso <;> linarith only [h,(shift_range hx).2,(shift_range hy).2]
    · rw [err_down hx,err_down hy,if_pos hx,←mul_add,abs_mul,abs_neg,abs_of_pos goldenRatio_pos]
  have hy := mt h.mpr hx
  have hb := err_range x
  have hc := err_range y
  rw [if_neg hx]
  rcases opposite_moves hxy hx hy with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · refine ⟨Or.inl (Or.inr ?_),?_⟩
    · rw [(low_rule ha).2,(high_rule hd).2]; constructor <;> linarith
    · rw [(low_rule ha).2,(high_rule hd).2,show 2*err x+5+(2*err y-5)=2*(err x+err y) by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  · refine ⟨Or.inl (Or.inl ?_),?_⟩
    · rw [(low_rule ha).2,(high_rule hd).2]; constructor <;> linarith
    · rw [(low_rule ha).2,(high_rule hd).2,show 2*err x-5+(2*err y+5)=2*(err x+err y) by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma aligned_step {x y : ℕ} (h : Down x ↔ Down y) (ho : ¬ Opposed x y) :
    |err (step x)-err (step y)| = (if Down x then φ else 2)*|err x-err y| := by
  apply exact_expansion
  by_cases hx : Down x
  · exact Or.inr (Or.inl ⟨hx,h.mp hx⟩)
  have hy := mt h.mpr hx
  have ht := phi_tight
  rcases double_range hx with ha|ha <;> rcases double_range hy with hb|hb
  · exact Or.inl ⟨ha.2,hb.2⟩
  · exact (ho (Or.inr (Or.inr (Or.inl ⟨by linarith,hb.1⟩)))).elim
  · exact (ho (Or.inr (Or.inr (Or.inr ⟨by linarith,ha.1⟩)))).elim
  · exact Or.inr (Or.inr ⟨ha.1,hb.1⟩)

lemma sum_norm {x y : ℕ} (h : 0 < x+y) :
    5 ≤ |err x+err y| * (height x + height y) := by
  let d : ℤ := (x:ℤ)+y
  let u : ℤ := (up (indices x):ℤ)+up (indices y)
  have hd : d ≠ 0 := by unfold d; omega
  have hm : ∃ k : ℤ, u = 3*d - 5*k := by
    refine ⟨(3*d-u)/5,?_⟩
    have hx := up_residue x
    have hy := up_residue y
    unfold d u; omega
  have he : φ*(d:ℝ)-u = err x+err y := by unfold d u err; push_cast; ring
  have hs : ψ*(d:ℝ)-u = -(height x+height y) := by unfold d u height; push_cast; ring
  have hp (n : ℕ) : 0 ≤ height n := by
    unfold height; have := goldenConj_neg
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg this.le (Nat.cast_nonneg n)).trans
      (Nat.cast_nonneg _))
  have hn := norm_five hd hm
  rw [he,hs,abs_neg,abs_of_nonneg (add_nonneg (hp x) (hp y))] at hn
  exact hn

lemma sum_bound (x y : ℕ) : |err x+err y| < 6 := by
  have hx := err_range x
  have hy := err_range y
  have hp := phi_tight
  rw [abs_lt]; constructor <;> linarith

lemma opposed_growth {x y t : ℕ} (h : Agree x y t) (ho : Opposed x y) :
    gain x t * |err x + err y| < 6 := by
  induction t generalizing x y with
  | zero => simpa [gain,downCount] using sum_bound x y
  | succ t ih =>
    obtain ⟨hn,he⟩ := opposed_step h.first ho
    rw [gain_first,mul_assoc,←he]
    exact ih h.tail hn

lemma height_nn (n : ℕ) : 0 ≤ height n := by
  unfold height
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg goldenConj_neg.le (Nat.cast_nonneg n)).trans
    (Nat.cast_nonneg _))

lemma envelope (x : ℕ) : height (step x)+5 ≤ (if Down x then φ else 2)*(height x+5) := by
  have ht := height_nn (step x)
  by_cases hx : Down x
  · rw [if_pos hx,←height_down hx]
    nlinarith only [ht,one_lt_goldenRatio,goldenRatio_sq,
      mul_nonneg ht (sub_nonneg.mpr one_lt_goldenRatio.le)]
  · rw [if_neg hx]
    rcases height_double hx with he|he <;> linarith only [he]

lemma room (x y : ℕ) : 0 ≤ height x + height y + 10 := by
  linarith only [height_nn x,height_nn y]

lemma gain_nn (x t : ℕ) : 0 ≤ gain x t :=
  (pow_nonneg goldenRatio_pos.le t).trans (gain_min x t)

/-- A single quadratic budget covers the transition from equal to
opposite signs. It does not require the signs as input. -/
theorem binary_budget {x y t : ℕ} (h : Agree x y t) :
    gain x t * |err x - err y|^2 ≤ 30 * (height x + height y + 10) := by
  have hsmall (a b : ℕ) : |err a - err b|^2 ≤ 25 := by
    have := range_width a b
    nlinarith only [this, abs_nonneg (err a - err b)]
  induction t generalizing x y with
  | zero =>
    have hz : gain x 0 = 1 := by simp [gain,downCount]
    rw [hz,one_mul]
    linarith only [hsmall x y, height_nn x, height_nn y]
  | succ t ih =>
    by_cases ho : Opposed x y
    · by_cases hp : 0 < x+y
      · have hn := sum_norm hp
        have hg := opposed_growth h ho
        have h1 := mul_le_mul_of_nonneg_left hn (gain_nn x (t+1))
        have h2 := mul_le_mul_of_nonneg_right hg.le (add_nonneg (height_nn x) (height_nn y))
        have h3 := mul_le_mul_of_nonneg_left (hsmall x y) (gain_nn x (t+1))
        linarith only [h1,h2,h3]
      · have he : x=y := by omega
        rw [he, sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
        exact mul_nonneg (by norm_num) (room y y)
    · have hb := ih h.tail
      have ha := envelope x
      have hc := envelope y
      have hg : (if Down y then φ else (2:ℝ)) = (if Down x then φ else (2:ℝ)) := by
        simp only [h.first]
      rw [hg] at hc
      rw [aligned_step h.first ho] at hb
      have hp : 0 < (if Down x then φ else (2:ℝ)) := by split; exact goldenRatio_pos; norm_num
      rw [gain_first]
      apply le_of_mul_le_mul_left _ hp
      linarith only [hb,ha,hc]

lemma binary_length_bound {x y t : ℕ} (h : Agree x y t) (hne : x ≠ y) :
    25*φ^t ≤ 30 * (height x + height y + 10) * (5+3*|(x:ℝ)-y|)^2 := by
  have hg := gain_nn x t
  have hs := height_separation hne
  have hsq : (25:ℝ) ≤ (|err x - err y| * (5+3*|(x:ℝ)-y|))^2 := by
    exact le_trans (by norm_num : (25:ℝ) ≤ 5^2) (pow_le_pow_left₀ (by norm_num) hs _)
  calc
    _ ≤ gain x t * 25 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (gain_min x t) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsq hg).trans (by
      rw [mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (binary_budget h) (sq_nonneg _))

theorem binary_determines_start {x y : ℕ} (h : ∀ t, S x t ↔ S y t) : x = y := by
  by_contra hne
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt
    (30 * (height x + height y + 10) * (5+3*|(x:ℝ)-y|)^2) one_lt_goldenRatio
  have hb := binary_length_bound (t:=t) (fun i _ => h i) hne
  linarith only [ht,hb,pow_pos goldenRatio_pos t]

theorem periodic_operations {x a p : ℕ} (h : ∀ t, S x (t+a) ↔ S x (t+(a+p))) :
    step^[a] x = step^[a+p] x := by
  apply binary_determines_start
  intro t
  simpa only [S,Function.iterate_add_apply] using h t

end
end A399721

end

-- A399721.Decode
section

/-!
# Finite decoding of the binary itinerary
The digit/fold match here is between the chronological D/S record and
the integer state. No four-digit observations or carry signs are supplied.
-/

namespace A399721
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

lemma upper_height_simple (x : ℕ) : height x < 3*((x:ℝ)+1) := by
  rw [height_eq]
  have hs : √(5:ℝ) ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  have ht := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg x)
  linarith only [ht, (err_range x).1,phi_tight.2]

lemma enough_binary (k : ℕ) : 480 * ((2:ℝ)^k)^3 < φ^(5*k+13) := by
  have hp := goldenRatio_pos
  have h1 : (480:ℝ) < φ^13 := by
    exact lt_of_lt_of_le (by norm_num : (480:ℝ)< (1618033/1000000:ℝ)^13)
      (pow_le_pow_left₀ (by norm_num) phi_tight.1.le _)
  have h2 : (2:ℝ)^3 ≤ φ^5 := by
    exact le_trans (by norm_num : (2:ℝ)^3 ≤ (1618033/1000000:ℝ)^5)
      (pow_le_pow_left₀ (by norm_num) phi_tight.1.le _)
  rw [pow_add,pow_mul,←pow_mul (2:ℝ),Nat.mul_comm k 3,pow_mul,mul_comm (480:ℝ)]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (pow_le_pow_left₀ (by norm_num) h2 k) h1 (by norm_num) (by positivity)

/-- Up to 2^k−1, the first 5k+13 decisions identify the start uniquely. -/
theorem decode_binary {x y k : ℕ} (hx : x < 2^k) (hy : y < 2^k)
    (hw : Agree x y (5*k+13)) : x = y := by
  by_contra hne
  let B := (2:ℝ)^k
  have hp : 1 ≤ B := one_le_pow₀ (by norm_num)
  have ha : (x:ℝ)+1 ≤ B := by unfold B; exact_mod_cast (show x+1 ≤ 2^k by omega)
  have hb : (y:ℝ)+1 ≤ B := by unfold B; exact_mod_cast (show y+1 ≤ 2^k by omega)
  have ht : height x + height y + 10 ≤ 16 * B := by
    linarith only [ha,hb,hp,upper_height_simple x,upper_height_simple y]
  have hd : |(x:ℝ)-y| ≤ B-1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith only [ha,hb,Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y]
  have hs : (5+3*|(x:ℝ)-y|)^2 ≤ (5*B)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hd,hp]) _
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 30))
    hs (sq_nonneg _) (by linarith)
  have hlo := (binary_length_bound hw hne).trans hu
  have hc : 480*B^3 < φ^(5*k+13) := enough_binary k
  linarith only [hlo,hc]

/-- On a high orbit even an eventual period in just the operations must
satisfy the restrictions proved for actual integer returns. -/
theorem period_of_moves {x a p : ℕ} (hh : StaysHigh x) (hp : 0 < p)
    (hr : ∀ t, S x (t+a) ↔ S x (t+(a+p))) :
    471 ≤ p ∧ (x%5 ≠ 0 → 1884 ≤ p) := by
  have he : step^[p] (step^[a] x) = step^[a] x := by
    rw [←Function.iterate_add_apply,Nat.add_comm]
    exact (periodic_operations hr).symm
  have ht := (sharpened_return (Check.survives hh a) hp he).2.2
  exact ⟨ht.1,fun hn => ht.2 (mt (iterate_basin a x).mp hn)⟩

end
end A399721

end

-- A399721.ReturnGap
section

/-!
# Sharper return obstruction from the signed correction
No use of a real logarithm approximation is made in the numerical gap.
-/

namespace A399721.Signed
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset
noncomputable section

lemma charge_identity (x t : ℕ) :
    cost x t = -178800000 * (∑ i ∈ range t, corr (step^[i] x)) -
      479*(doubles x t:ℝ) := by
  induction t with
  | zero => simp [cost,doubles,downCount]
  | succ t ih =>
    have hc : downCount x (t+1) = downCount x t + if S x t then 1 else 0 := Nat.count_succ _ _
    have hle : downCount x t ≤ t := Nat.count_le _
    have hu : cost x (t+1) = cost x t + charge (step^[t] x) := sum_range_succ _ t
    rw [hu,ih,sum_range_succ,charge]
    by_cases hs : S x t
    · have hd : doubles x (t+1) = doubles x t := by unfold doubles; rw [hc,if_pos hs]; omega
      rw [hd,if_pos hs]
      ring
    · have hd : doubles x (t+1) = doubles x t + 1 := by unfold doubles; rw [hc,if_neg hs]; omega
      rw [hd,if_neg hs,Nat.cast_add,Nat.cast_one]
      ring

lemma return_identity {x t : ℕ} (hx : StaysHigh x) (he : step^[t] x = x) :
    (∑ i ∈ range t, corr (step^[i] x)) =
      (downCount x t:ℝ)*log φ - (doubles x t:ℝ)*log 2 := by
  have ht := lift_exact hx t
  rw [he,log_identity hx,turn] at ht
  have hle : downCount x t ≤ t := Nat.count_le _
  unfold doubles
  rw [Nat.cast_sub hle]
  linarith only [ht]

lemma signed_gap :
    278*(178800000*log φ) < 193 * (178800000*log 2 - 479) := by
  let r : ℝ := 199999463/100000000
  have hr : 0 < r := by norm_num [r]
  have ht : (1618033989/1000000000:ℝ)^278 < r^193 := by
    unfold r
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (1618033989:ℕ)^278 * 100000000^193 <
      199999463^193 * 1000000000^278 by decide +kernel)
  have hp := goldenRatio_pos
  have hpow := (pow_le_pow_left₀ hp.le Deep.phi_precision.2.le 278).trans_lt ht
  have ha := log_lt_log (by positivity) hpow
  rw [log_pow,log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hl := log_le_sub_one_of_pos (by positivity : 0 < r/2)
  rw [log_div hr.ne' (by norm_num)] at hl
  simp only [r] at hl
  linarith only [ha,hl]

theorem lower_return {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (he : step^[t] x = x) : 278*t < 471*downCount x t := by
  have hc := cycle_budget (raised_cutoff hx) he
  rw [charge_identity,return_identity hx he] at hc
  by_contra! h
  have hl : downCount x t ≤ t := Nat.count_le _
  have h1 : 193*downCount x t ≤ 278*doubles x t := by unfold doubles; omega
  have h2 : 0 < doubles x t := by unfold doubles; omega
  have h1' : 193*(downCount x t:ℝ) ≤ 278*(doubles x t:ℝ) := by exact_mod_cast h1
  have h2' : 0 < (doubles x t:ℝ) := by exact_mod_cast h2
  have ha := mul_lt_mul_of_pos_right signed_gap h2'
  have hb := mul_le_mul_of_nonneg_right h1' (log_pos one_lt_goldenRatio).le
  linarith only [ha,hb,hc]

/-- A = 471s−278t and B = 399t−676s are positive integers.
Their combination 676A+471B is exactly t. Off the center, 4 divides B. -/
theorem return_restriction {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (he : step^[t] x = x) :
    278*t < 471*downCount x t ∧ 676*downCount x t < 399*t ∧
    1147 ≤ t ∧ (x%5 ≠ 0 → 2560 ≤ t) := by
  have hl := lower_return hx ht he
  have hu := (sharpened_return hx ht he).2.1
  refine ⟨hl,hu,by omega,fun ha => ?_⟩
  have hm := outer_period ha he
  have hb : 676*downCount x t + 4 ≤ 399*t := by omega
  omega

theorem move_period {x a p : ℕ} (hx : StaysHigh x) (hp : 0 < p)
    (hr : ∀ t, S x (t+a) ↔ S x (t+(a+p))) :
    1147 ≤ p ∧ (x%5 ≠ 0 → 2560 ≤ p) := by
  have he : step^[p] (step^[a] x) = step^[a] x := by
    rw [←Function.iterate_add_apply,Nat.add_comm]
    exact (periodic_operations hr).symm
  have ht := (return_restriction (Check.survives hx a) hp he).2.2
  exact ⟨ht.1,fun hn => ht.2 (mt (iterate_basin a x).mp hn)⟩

end
end A399721.Signed

end

namespace A399721.Integral
def bound (x : ℕ) : ℕ := if x%5=0 then 5200000 else 1800000
theorem all_high {x : ℕ} (hx : StaysHigh x) : bound x < x := by
  have := Check.strong_floor hx
  unfold bound
  split <;> omega
end A399721.Integral
-- A399721.Reweighted
section

/-!
# Recalibrating the signed loss at nine times the old floor

The five affine credit lines from Signed.transfer are unchanged.
Scaling the previous reciprocal weight by nine is permitted precisely
because its new upper bound is one. This file is independent of the scan.
-/

namespace A399721.Reweighted
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset
open Signed
noncomputable section

def Far (x : ℕ) := ∀ i : ℕ, 1800000 < step^[i] x
def w9 (x : ℕ) : ℝ := 9*Signed.w x
def charge9 (x : ℕ) : ℝ := -1609200000*corr x - (if Down x then 0 else 479)

lemma height_floor {x : ℕ} (hx : 1800000 < x) : 4024000 < height x := by
  have ht : (1800000:ℝ) < x := by exact_mod_cast hx
  have hp : (2236066:ℝ)/1000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hh := mul_le_mul hp.le ht.le (by norm_num) (Real.sqrt_nonneg _)
  rw [height_eq]
  linarith only [hh,(err_range x).2,phi_tight.1]

lemma weights {x : ℕ} (hx : 1800000 < x) : 0 < w9 x ∧ w9 x ≤ 1 := by
  have hh := height_floor hx
  have hp : 0 < 2*height x-5 := by linarith
  unfold w9 Signed.w
  rw [←mul_div_assoc]
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma correction {x : ℕ} (hd : ¬Down x) : charge9 x = 9*Signed.charge x+8*479 := by
  unfold charge9 Signed.charge
  rw [if_neg hd]; ring

lemma charge9_neg {x : ℕ} (hx : 1800000 < x) (hd : NegD x) :
    charge9 x ≤ 1000*w9 x-479 := by
  rw [correction (low_rule hd).1,w9]
  linarith only [Signed.charge_neg (x:=x) (by omega) hd]

lemma charge9_pos {x : ℕ} (hx : 1800000 < x) (hd : PosD x) : charge9 x ≤ -479 := by
  rw [correction (high_rule hd).1]
  linarith only [Signed.charge_pos_simple (x:=x) (by omega) hd]

lemma charge9_shift {x : ℕ} (h : Down x) : charge9 x = 0 := by
  simp only [charge9,corr,if_pos h,mul_zero,sub_self]

lemma charge9_le {x : ℕ} (hx : 1800000 < x) : charge9 x ≤ 521 := by
  by_cases h : Down x
  · rw [charge9_shift h]; norm_num
  rcases double_range h with he|he
  · linarith only [charge9_neg hx he.2,(weights hx).2]
  · linarith only [charge9_pos hx he.1]

lemma ds9 {x : ℕ} (hx : 1800000 < x) (hn : NegD x) (hs : Down (step x)) :
    809/1000*w9 x ≤ w9 (step (step x)) ∧ w9 (step (step x)) ≤ 81/100*w9 x := by
  unfold w9
  have hh := Signed.ds_weight (x:=x) (by omega) hn hs
  constructor <;> linarith only [hh]

lemma dd9 {x : ℕ} (hx : 1800000 < x) (hn : NegD x) (hp : PosD (step x)) :
    w9 (step (step x)) ≤ 81/100*w9 x := by
  unfold w9
  linarith only [Signed.dd_weight (x:=x) (by omega) hn hp]

lemma offset9 {x : ℕ} (hx : 1800000 < x) (hn : NegD x)
    (hs : Down (step x)) (hs' : Down (step (step x)))
    (ha : 1800000 < step (step (step x))) :
    charge9 (step (step (step x))) ≤ -1300*w9 x - 479 := by
  rw [correction (high_rule (after_two hn hs hs')).1,w9]
  linarith only [Signed.offset_after_two (x:=x) (by omega) hn hs hs' (by omega)]

def balance9 (x : ℕ) : ℝ := if NegD x then credit (w9 x) else 0

lemma balance_range9 {x : ℕ} (hx : 1800000 < x) : -1258 ≤ balance9 x ∧ balance9 x ≤ 0 := by
  unfold balance9
  split
  · exact credit_range (weights hx)
  · norm_num

def cost9 (x t : ℕ) := ∑ i ∈ range t, charge9 (step^[i] x)

lemma cost_succ9 (x t : ℕ) : cost9 x (t+1) = charge9 x + cost9 (step x) t := by
  unfold cost9
  rw [Nat.add_comm, sum_range_add]
  simp only [sum_range_one,Function.iterate_zero,id_eq, Nat.add_comm 1,
    Function.iterate_succ_apply]

lemma tail_far {x : ℕ} (h : Far x) : Far (step x) := by
  intro i
  rw [←Function.iterate_succ_apply]; exact h _

lemma short_bound9 {x : ℕ} (hh : Far x) (t : ℕ) : cost9 x t ≤ 521*(t:ℝ) := by
  unfold cost9
  have ht := sum_le_card_nsmul (range t) (fun i => charge9 (step^[i] x)) (521:ℝ)
    (fun i _ => charge9_le (hh i))
  simpa only [card_range,nsmul_eq_mul,mul_comm (521:ℝ)] using ht

theorem budget9 {x : ℕ} (hh : Far x) (t : ℕ) :
    cost9 x t ≤ 5000 + balance9 x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hx : 1800000 < x := hh 0
    have hy := tail_far hh
    have hz := tail_far hy
    have hv := tail_far hz
    have hw := tail_far hv
    have hh1 : 1800000 < step x := hy 0
    have hh2 : 1800000 < step (step x) := hz 0
    have hh3 : 1800000 < step (step (step x)) := hv 0
    by_cases hshort : t < 4
    · have hb : (t:ℝ) < 4 := by exact_mod_cast hshort
      linarith only [short_bound9 hh t,hb,(balance_range9 hx).1]
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, t=k+4 := ⟨t-4,by omega⟩
    rw [cost_succ9]
    by_cases hneg : NegD x
    · rw [balance9, if_pos hneg, cost_succ9]
      have c1 := charge9_neg hx hneg
      by_cases hs : Down (step x)
      · rw [charge9_shift hs]
        by_cases hs' : Down (step (step x))
        · rw [cost_succ9,charge9_shift hs',cost_succ9]
          have hb := ih k (by omega) hw
          have hc := offset9 hx hneg hs hs' hh3
          have he := (balance_range9 (x:=step (step (step (step x)))) (hw 0)).2
          linarith only [hb,hc,c1,he,(lines (w9 x)).1]
        · have hnext := after_one hneg hs hs'
          have hb := ih (k+2) (by omega) hz
          rw [balance9,if_pos hnext] at hb
          have he := ds9 hx hneg hs
          have hf := transfer (weights hx) (weights hh2).1 he.2
            (Or.inl ⟨he.1,rfl⟩)
          linarith only [hb,hf,c1]
      · obtain ⟨hpos,hn⟩ := next_negative hneg hs
        have hb := ih (k+2) (by omega) hz
        rw [balance9,if_pos hn] at hb
        have he := dd9 hx hneg hpos
        have hf := transfer (weights hx) (weights hh2).1 he (Or.inr rfl)
        linarith only [hb,hf,c1,charge9_pos hh1 hpos]
    · rw [balance9,if_neg hneg]
      have hb := ih (k+3) (by omega) hy
      have he : charge9 x ≤ 0 := by
        by_cases hd : Down x
        · rw [charge9_shift hd]
        · rcases double_range hd with ha|ha
          · exact (hneg ha.2).elim
          · linarith only [charge9_pos hx ha.1]
      linarith only [hb,he,(balance_range9 hh1).2]

lemma cost_add9 (x t u : ℕ) :
    cost9 x (t+u) = cost9 x t + cost9 (step^[t] x) u := by
  unfold cost9
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm t i,Function.iterate_add_apply]

/-- Repetition cancels the one-time allowance at the end of a prefix. -/
theorem cycle_budget9 {x t : ℕ} (hh : Far x) (he : step^[t] x = x) : cost9 x t ≤ 0 := by
  have hr (k : ℕ) : cost9 x (t*k) = (k:ℝ)*cost9 x t := by
    induction k with
    | zero => simp [cost9]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,cost_add9,he,ih,Nat.cast_succ]
      ring
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt (5000/cost9 x t)
  have hu := budget9 hh (t*k)
  rw [hr] at hu
  have hx : 1800000 < x := hh 0
  linarith only [(balance_range9 hx).2,hu,(div_lt_iff₀ hp).mp hk]

lemma charge_identity9 (x t : ℕ) :
    cost9 x t = -1609200000 * (∑ i ∈ range t, corr (step^[i] x)) -
      479*(doubles x t:ℝ) := by
  induction t with
  | zero => simp [cost9,doubles,downCount]
  | succ t ih =>
    have hc : downCount x (t+1) = downCount x t + if S x t then 1 else 0 := Nat.count_succ _ _
    have hle : downCount x t ≤ t := Nat.count_le _
    have hu : cost9 x (t+1) = cost9 x t + charge9 (step^[t] x) := sum_range_succ _ t
    rw [hu,ih,sum_range_succ,charge9]
    by_cases hs : S x t
    · have hd : doubles x (t+1) = doubles x t := by unfold doubles; rw [hc,if_pos hs]; omega
      rw [hd,if_pos hs]
      ring
    · have hd : doubles x (t+1) = doubles x t + 1 := by unfold doubles; rw [hc,if_neg hs]; omega
      rw [hd,if_neg hs,Nat.cast_add,Nat.cast_one]
      ring

lemma signed_gap9 :
    1511*(1609200000*log φ) < 1049 * (1609200000*log 2 - 479) := by
  let r : ℝ := 199999939/100000000
  have hr : 0 < r := by norm_num [r]
  have ht : (1618033989/1000000000:ℝ)^1511 < r^1049 := by
    unfold r
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (1618033989:ℕ)^1511 * 100000000^1049 <
      199999939^1049 * 1000000000^1511 by decide +kernel)
  have hp := goldenRatio_pos
  have hpow := (pow_le_pow_left₀ hp.le Deep.phi_precision.2.le 1511).trans_lt ht
  have ha := log_lt_log (by positivity) hpow
  rw [log_pow,log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hl := log_le_sub_one_of_pos (by positivity : 0 < r/2)
  rw [log_div hr.ne' (by norm_num)] at hl
  simp only [r] at hl
  linarith only [ha,hl]

theorem lower_return9 {x t : ℕ} (hx : Far x) (ht : 0 < t)
    (he : step^[t] x = x) : 1511*t < 2560*downCount x t := by
  have hc := cycle_budget9 hx he
  rw [charge_identity9,Signed.return_identity (x:=x) (fun i => by have := hx i; omega) he] at hc
  by_contra! h
  have hl : downCount x t ≤ t := Nat.count_le _
  have h1 : 1049*downCount x t ≤ 1511*doubles x t := by unfold doubles; omega
  have h2 : 0 < doubles x t := by unfold doubles; omega
  have h1' : 1049*(downCount x t:ℝ) ≤ 1511*(doubles x t:ℝ) := by exact_mod_cast h1
  have h2' : 0 < (doubles x t:ℝ) := by exact_mod_cast h2
  have ha := mul_lt_mul_of_pos_right signed_gap9 h2'
  have hb := mul_le_mul_of_nonneg_right h1' (log_pos one_lt_goldenRatio).le
  linarith only [ha,hb,hc]

end
end A399721.Reweighted

end

-- A399721.ArmWindow
section

/-!
# Return constraints after the nested-arm descent scan
The central arm uses its larger lower height. On the outer arms the
four-step return law yields an extra integer divisibility.
-/

namespace A399721.Integral
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio
noncomputable section

lemma raised {x : ℕ} (hx : StaysHigh x) (t : ℕ) : bound x < step^[t] x := by
  have h := all_high (Check.survives hx t)
  have he : bound (step^[t] x) = bound x := by unfold bound; simp only [iterate_basin]
  rwa [he] at h

lemma far {x : ℕ} (hx : StaysHigh x) : Reweighted.Far x := by
  intro i
  have h := raised hx i
  unfold bound at h; split at h <;> omega

def outerCap : ℝ := 1440001/720000
def centerCap : ℝ := 4600001/2300000

lemma inner_height {x : ℕ} (hx : 5200000 < x) : 11500000 < height x := by
  have ht : (5200000:ℝ) < x := by exact_mod_cast hx
  have hp : (2236066:ℝ)/1000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hh := mul_le_mul hp.le ht.le (by norm_num) (Real.sqrt_nonneg _)
  rw [height_eq]
  linarith only [hh,(err_range x).2,phi_tight.1]

lemma inner_gap : centerCap^856 < φ^1233 := by
  have h : (4600001/2300000:ℝ)^856 < (1618033988/1000000000:ℝ)^1233 := by
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (4600001:ℕ)^856 * 1000000000^1233 <
      1618033988^1233 * 2300000^856 by decide +kernel)
  exact h.trans_le (pow_le_pow_left₀ (by norm_num) Deep.phi_precision.1.le _)

lemma outer_gap : outerCap^663 < φ^955 := by
  have h : (1440001/720000:ℝ)^663 < (1618033988/1000000000:ℝ)^955 := by
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (1440001:ℕ)^663 * 1000000000^955 <
      1618033988^955 * 720000^663 by decide +kernel)
  exact h.trans_le (pow_le_pow_left₀ (by norm_num) Deep.phi_precision.1.le _)

lemma height_cap {x : ℕ} {r : ℝ} (hr : 0 < r)
    (h : ∀ i : ℕ, 2*height (step^[i] x)+5 ≤ height (step^[i] x)*r) (t : ℕ) :
    height (step^[t] x)*φ^(downCount x t) ≤ height x*r^(t-downCount x t) := by
  induction t with
  | zero => simp [downCount]
  | succ t ih =>
    have hd : downCount x t ≤ t := Nat.count_le _
    by_cases hs : S x t
    · have hc : downCount x (t+1) = downCount x t+1 := by
        simp only [downCount,Nat.count_succ,if_pos hs]
      rw [hc,Nat.add_sub_add_right,pow_succ',Function.iterate_succ_apply',←mul_assoc,
        height_down hs]
      exact ih
    · have hc : downCount x (t+1) = downCount x t := by
        simp only [downCount,Nat.count_succ,if_neg hs,add_zero]
      rw [hc,show t+1-downCount x t=t-downCount x t+1 by omega,pow_succ r,
        Function.iterate_succ_apply']
      have hf : height (step (step^[t] x)) ≤ height (step^[t] x)*r := by
        rcases height_double hs with he|he <;> linarith only [he,h t]
      have hb := mul_le_mul_of_nonneg_right hf (pow_nonneg goldenRatio_pos.le (downCount x t))
      linarith only [hb,mul_le_mul_of_nonneg_right ih hr.le]

lemma drop {x t a b : ℕ} {r : ℝ} (hx : StaysHigh x) (ht : 0 < t)
    (hr : 0 < r) (hb : 0 < b) (hg : r^b < φ^a)
    (h : ∀ i : ℕ, 2*height (step^[i] x)+5 ≤ height (step^[i] x)*r)
    (hf : a*(t-downCount x t) ≤ b*downCount x t) :
    height (step^[t] x) < height x := by
  let d := t-downCount x t
  let s := downCount x t
  have hφ := goldenRatio_pos
  have he : r^d < φ^s := by
    by_cases hd : d = 0
    · have hsp : s ≠ 0 := by unfold d at hd; unfold s; omega
      rw [hd,pow_zero]; exact one_lt_pow₀ one_lt_goldenRatio hsp
    apply (pow_lt_pow_iff_left₀ (pow_nonneg hr.le d) (pow_nonneg hφ.le s) hb.ne').mp
    rw [←pow_mul,←pow_mul,Nat.mul_comm d,Nat.mul_comm s,pow_mul r]
    exact (pow_lt_pow_left₀ hg (by positivity) hd).trans_le
      (by rw [←pow_mul];exact pow_le_pow_right₀ one_lt_goldenRatio.le hf)
  have hp : 0 < height x := by linarith only [height_large (x:=x) (hx 0)]
  exact lt_of_mul_lt_mul_right ((height_cap hr h t).trans_lt
    (mul_lt_mul_of_pos_left he hp)) (pow_nonneg hφ.le _)

lemma inner_drop {x t : ℕ} (hx : StaysHigh x) (hm : x%5 = 0)
    (ht : 0 < t) (hf : 1233*t ≤ 2089*downCount x t) :
    height (step^[t] x) < height x := by
  refine drop hx ht (by norm_num [centerCap] : 0 < centerCap)
    (by decide : 0<856) inner_gap ?_ (by omega)
  intro i
  have hh := raised hx i
  rw [bound,if_pos hm] at hh
  unfold centerCap; linarith only [inner_height hh]

lemma outer_drop {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (hf : 955*t ≤ 1618*downCount x t) :
    height (step^[t] x) < height x := by
  refine drop hx ht (by norm_num [outerCap] : 0 < outerCap)
    (by decide : 0<663) outer_gap ?_ (by omega)
  intro i
  unfold outerCap; linarith only [Reweighted.height_floor (far hx i)]

theorem window {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t) (he : step^[t] x = x) :
    1511*t < 2560*downCount x t ∧
    (if x%5=0 then 2089*downCount x t < 1233*t ∧ 4649 ≤ t
      else 1618*downCount x t < 955*t ∧ 5796 ≤ t) := by
  have hl := Reweighted.lower_return9 (far hx) ht he
  refine ⟨hl,?_⟩
  split
  · rename_i hm
    have hu : 2089*downCount x t < 1233*t := by
      by_contra! h
      have hh := inner_drop hx hm ht h
      rw [he] at hh; exact hh.false
    exact ⟨hu,by omega⟩
  · rename_i hm
    have hu : 1618*downCount x t < 955*t := by
      by_contra! h
      have hh := outer_drop hx ht h
      rw [he] at hh; exact hh.false
    have hc := outer_period hm he
    have ha : 1511*t+4 ≤ 2560*downCount x t := by omega
    have hb : 1618*downCount x t + 2 ≤ 955*t := by omega
    exact ⟨hu,by omega⟩

theorem first_return_bound {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (he : step^[t] x = x) : 4649 ≤ t ∧ (x%5≠0 → 5796 ≤ t) := by
  have hh := (window hx ht he).2
  split at hh <;> omega

/-- A sufficient pair threshold on each arm. The assertion is open. -/
def Target : Prop := ∀ n : ℕ, StaysHigh n → ¬ Down n →
  ∃ k : ℕ, S n k ∧ (if n%5=0 then 377*(k+1)+2089*dd n k ≤ 2089*ss n k
    else 146*(k+1)+809*dd n k ≤ 809*ss n k)

theorem h2_iff_target : H2 ↔ Target := by
  constructor
  · intro h n hn hd
    obtain ⟨k,hk,hf⟩ := h2_iff_fold_pairs.mp h n hn hd
    exact ⟨k,hk,by split <;> omega⟩
  · intro h n _ hn
    obtain ⟨j,hj⟩ := minimum_height n
    let x := step^[j] n
    have hh : StaysHigh x := Check.survives hn j
    have hlo (i : ℕ) : height x ≤ height (step^[i] x) := by
      unfold x; rw [←Function.iterate_add_apply]; exact hj _
    exfalso
    by_cases hd : Down x
    · have hs : S x 0 := hd
      have h1 : downCount x 1 = 1 := by
        simp only [downCount,Nat.count_succ,if_pos hs,Nat.count_zero,zero_add]
      exact (outer_drop hh (by decide : 0<1) (by omega)).not_ge (hlo _)
    obtain ⟨k,hk,hf⟩ := h x hh hd
    have hp := pair_identity hd k
    rw [if_pos hk] at hp
    split at hf
    · rename_i hm
      exact (inner_drop hh hm (by omega : 0<k+1) (by omega)).not_ge (hlo _)
    · exact (outer_drop hh (by omega : 0<k+1) (by omega)).not_ge (hlo _)

end
end A399721.Integral

end

namespace A399721.Order
theorem negative_floor {x : ℕ} (hx : StaysHigh x) (_hm : x%5=0)
    (_hn : Signed.NegD x) : 8000000 < x := Check.strong_floor hx
end A399721.Order
-- A399721.CentralLoss
section

/-!
# A central return must have shift frequency strictly above 2744/4649

Only negative carries need the improved lower bound on the source.
Other steps use the original elementary height estimates.
-/

namespace A399721.Order.Loss
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset Signed
noncomputable section

def Central (x : ℕ) := StaysHigh x ∧ x%5=0

lemma central_tail {x : ℕ} (hh : Central x) (t : ℕ) : Central (step^[t] x) :=
  ⟨Check.survives hh.1 t,(iterate_basin t x).mpr hh.2⟩

lemma large {x : ℕ} (hx : Central x) : 200000 < x := raised_cutoff hx.1 0

def w40 (x : ℕ) : ℝ := 40*Signed.w x
def charge40 (x : ℕ) : ℝ := -7152000000*corr x - (if Down x then 0 else 479)

lemma height_floor {x : ℕ} (hx : 8000000 < x) : 17888000 < height x := by
  have ht : (8000000:ℝ) < x := by exact_mod_cast hx
  have hp : (2236066:ℝ)/1000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hh := mul_le_mul hp.le ht.le (by norm_num) (Real.sqrt_nonneg _)
  rw [height_eq]
  linarith only [hh,(err_range x).2,phi_tight.1]

lemma weights {x : ℕ} (hx : Central x) (hn : NegD x) : 0 < w40 x ∧ w40 x ≤ 1 := by
  have hh := height_floor (negative_floor hx.1 hx.2 hn)
  have hp : 0 < 2*height x-5 := by linarith
  unfold w40 Signed.w
  rw [←mul_div_assoc]
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma correction {x : ℕ} (hd : ¬Down x) : charge40 x = 40*Signed.charge x+39*479 := by
  unfold charge40 Signed.charge
  rw [if_neg hd]; ring

lemma charge40_neg {x : ℕ} (hx : Central x) (hd : NegD x) :
    charge40 x ≤ 1000*w40 x-479 := by
  rw [correction (low_rule hd).1,w40]
  linarith only [Signed.charge_neg (x:=x) (large hx) hd]

lemma charge40_pos {x : ℕ} (hx : Central x) (hd : PosD x) : charge40 x ≤ -479 := by
  rw [correction (high_rule hd).1]
  linarith only [Signed.charge_pos_simple (x:=x) (large hx) hd]

lemma charge40_shift {x : ℕ} (h : Down x) : charge40 x = 0 := by
  simp only [charge40,corr,if_pos h,mul_zero,sub_self]

lemma charge40_le {x : ℕ} (hx : Central x) : charge40 x ≤ 521 := by
  by_cases h : Down x
  · rw [charge40_shift h]; norm_num
  rcases double_range h with he|he
  · linarith only [charge40_neg hx he.2,(weights hx he.2).2]
  · linarith only [charge40_pos hx he.1]

lemma ds40 {x : ℕ} (hx : Central x) (hn : NegD x) (hs : Down (step x)) :
    809/1000*w40 x ≤ w40 (step (step x)) ∧ w40 (step (step x)) ≤ 81/100*w40 x := by
  unfold w40
  have hh := Signed.ds_weight (x:=x) (large hx) hn hs
  constructor <;> linarith only [hh]

lemma dd40 {x : ℕ} (hx : Central x) (hn : NegD x) (hp : PosD (step x)) :
    w40 (step (step x)) ≤ 81/100*w40 x := by
  unfold w40
  linarith only [Signed.dd_weight (x:=x) (large hx) hn hp]

lemma offset40 {x : ℕ} (hx : Central x) (hn : NegD x)
    (hs : Down (step x)) (hs' : Down (step (step x)))
    (ha : Central (step (step (step x)))) :
    charge40 (step (step (step x))) ≤ -1300*w40 x - 479 := by
  rw [correction (high_rule (after_two hn hs hs')).1,w40]
  linarith only [Signed.offset_after_two (x:=x) (large hx) hn hs hs' (large ha)]

def balance40 (x : ℕ) : ℝ := if NegD x then credit (w40 x) else 0

lemma balance_range40 {x : ℕ} (hx : Central x) : -1258 ≤ balance40 x ∧ balance40 x ≤ 0 := by
  unfold balance40
  split
  · exact credit_range (weights hx (by assumption))
  · norm_num

def cost40 (x t : ℕ) := ∑ i ∈ range t, charge40 (step^[i] x)

lemma cost_succ40 (x t : ℕ) : cost40 x (t+1) = charge40 x + cost40 (step x) t := by
  unfold cost40
  rw [Nat.add_comm, sum_range_add]
  simp only [sum_range_one,Function.iterate_zero,id_eq, Nat.add_comm 1,
    Function.iterate_succ_apply]

lemma next {x : ℕ} (hh : Central x) : Central (step x) := central_tail hh 1

lemma short_bound40 {x : ℕ} (hh : Central x) (t : ℕ) : cost40 x t ≤ 521*(t:ℝ) := by
  unfold cost40
  have ht := sum_le_card_nsmul (range t) (fun i => charge40 (step^[i] x)) (521:ℝ)
    (fun i _ => charge40_le (central_tail hh i))
  simpa only [card_range,nsmul_eq_mul,mul_comm (521:ℝ)] using ht

theorem budget40 {x : ℕ} (hh : Central x) (t : ℕ) :
    cost40 x t ≤ 5000 + balance40 x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hx : Central x := hh
    have hy := next hh
    have hz := next hy
    have hv := next hz
    have hw := next hv
    have hh1 : Central (step x) := hy
    have hh2 : Central (step (step x)) := hz
    have hh3 : Central (step (step (step x))) := hv
    by_cases hshort : t < 4
    · have hb : (t:ℝ) < 4 := by exact_mod_cast hshort
      linarith only [short_bound40 hh t,hb,(balance_range40 hx).1]
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, t=k+4 := ⟨t-4,by omega⟩
    rw [cost_succ40]
    by_cases hneg : NegD x
    · rw [balance40, if_pos hneg, cost_succ40]
      have c1 := charge40_neg hx hneg
      by_cases hs : Down (step x)
      · rw [charge40_shift hs]
        by_cases hs' : Down (step (step x))
        · rw [cost_succ40,charge40_shift hs',cost_succ40]
          have hb := ih k (by omega) hw
          have hc := offset40 hx hneg hs hs' hh3
          have he := (balance_range40 (x:=step (step (step (step x)))) hw).2
          linarith only [hb,hc,c1,he,(lines (w40 x)).1]
        · have hnext := after_one hneg hs hs'
          have hb := ih (k+2) (by omega) hz
          rw [balance40,if_pos hnext] at hb
          have he := ds40 hx hneg hs
          have hf := transfer (weights hx hneg) (weights hh2 hnext).1 he.2
            (Or.inl ⟨he.1,rfl⟩)
          linarith only [hb,hf,c1]
      · obtain ⟨hpos,hn⟩ := next_negative hneg hs
        have hb := ih (k+2) (by omega) hz
        rw [balance40,if_pos hn] at hb
        have he := dd40 hx hneg hpos
        have hf := transfer (weights hx hneg) (weights hh2 hn).1 he (Or.inr rfl)
        linarith only [hb,hf,c1,charge40_pos hh1 hpos]
    · rw [balance40,if_neg hneg]
      have hb := ih (k+3) (by omega) hy
      have he : charge40 x ≤ 0 := by
        by_cases hd : Down x
        · rw [charge40_shift hd]
        · rcases double_range hd with ha|ha
          · exact (hneg ha.2).elim
          · linarith only [charge40_pos hx ha.1]
      linarith only [hb,he,(balance_range40 hh1).2]

lemma cost_add40 (x t u : ℕ) :
    cost40 x (t+u) = cost40 x t + cost40 (step^[t] x) u := by
  unfold cost40
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm t i,Function.iterate_add_apply]

/-- Repetition cancels the one-time allowance at the end of a prefix. -/
theorem cycle_budget40 {x t : ℕ} (hh : Central x) (he : step^[t] x = x) : cost40 x t ≤ 0 := by
  have hr (k : ℕ) : cost40 x (t*k) = (k:ℝ)*cost40 x t := by
    induction k with
    | zero => simp [cost40]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,cost_add40,he,ih,Nat.cast_succ]
      ring
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt (5000/cost40 x t)
  have hu := budget40 hh (t*k)
  rw [hr] at hu
  have hx : Central x := hh
  linarith only [(balance_range40 hx).2,hu,(div_lt_iff₀ hp).mp hk]

lemma charge_identity40 (x t : ℕ) :
    cost40 x t = -7152000000 * (∑ i ∈ range t, corr (step^[i] x)) -
      479*(doubles x t:ℝ) := by
  induction t with
  | zero => simp [cost40,doubles,downCount]
  | succ t ih =>
    have hc : downCount x (t+1) = downCount x t + if S x t then 1 else 0 := Nat.count_succ _ _
    have hle : downCount x t ≤ t := Nat.count_le _
    have hu : cost40 x (t+1) = cost40 x t + charge40 (step^[t] x) := sum_range_succ _ t
    rw [hu,ih,sum_range_succ,charge40]
    by_cases hs : S x t
    · have hd : doubles x (t+1) = doubles x t := by unfold doubles; rw [hc,if_pos hs]; omega
      rw [hd,if_pos hs]
      ring
    · have hd : doubles x (t+1) = doubles x t + 1 := by unfold doubles; rw [hc,if_neg hs]; omega
      rw [hd,if_neg hs,Nat.cast_add,Nat.cast_one]
      ring

lemma signed_gap40 :
    2744*(7152000000*log φ) < 1905 * (7152000000*log 2 - 479) := by
  let r : ℝ := 1999999865/1000000000
  have hr : 0 < r := by norm_num [r]
  have ht : (1618033989/1000000000:ℝ)^2744 < r^1905 := by
    unfold r
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (1618033989:ℕ)^2744 * 1000000000^1905 <
      1999999865^1905 * 1000000000^2744 by decide +kernel)
  have hp := goldenRatio_pos
  have hpow := (pow_le_pow_left₀ hp.le Deep.phi_precision.2.le 2744).trans_lt ht
  have ha := log_lt_log (by positivity) hpow
  rw [log_pow,log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hl := log_le_sub_one_of_pos (by positivity : 0 < r/2)
  rw [log_div hr.ne' (by norm_num)] at hl
  simp only [r] at hl
  linarith only [ha,hl]

theorem lower_return40 {x t : ℕ} (hx : Central x) (ht : 0 < t)
    (he : step^[t] x = x) : 2744*t < 4649*downCount x t := by
  have hc := cycle_budget40 hx he
  rw [charge_identity40,Signed.return_identity hx.1 he] at hc
  by_contra! h
  have hl : downCount x t ≤ t := Nat.count_le _
  have h1 : 1905*downCount x t ≤ 2744*doubles x t := by unfold doubles; omega
  have h2 : 0 < doubles x t := by unfold doubles; omega
  have h1' : 1905*(downCount x t:ℝ) ≤ 2744*(doubles x t:ℝ) := by exact_mod_cast h1
  have h2' : 0 < (doubles x t:ℝ) := by exact_mod_cast h2
  have ha := mul_lt_mul_of_pos_right signed_gap40 h2'
  have hb := mul_le_mul_of_nonneg_right h1' (log_pos one_lt_goldenRatio).le
  linarith only [ha,hb,hc]

end
end A399721.Order.Loss

end

-- A399721.UpperCarry
section

/-!
# An upper bound for positive height carries
After a positive double, a double zero or two shifts later has negative
sign. After one shift the reciprocal height changes by a known ratio.
Three shifts require a large initial height. These facts give a three-line
upper bound for the cumulative positive correction on a full period.
-/
namespace A399721.Credit
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset Signed Reweighted
noncomputable section

def size (x : ℕ) := 4024000 / height x
def expense (x : ℕ) := 1609600000*corr x - if Down x then 0 else 740
def price (w : ℝ) := max (540-540*w) (max (568*w-200) (1461*w-940))
def reserve (x : ℕ) := if NegD x then (0 : ℝ) else if Down x then 540 else price (size x)

lemma size_bounds {x : ℕ} (hx : 1800000 < x) : 0 < size x ∧ size x ≤ 1 := by
  have hh := height_floor hx
  have hp : 0 < height x := by linarith
  unfold size
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

lemma lines3 (u : ℝ) : 540-540*u ≤ price u ∧ 568*u-200 ≤ price u ∧
    1461*u-940 ≤ price u := by
  unfold price
  exact ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

lemma price_bounds {u : ℝ} (h : 0 < u ∧ u ≤ 1) : 0 ≤ price u ∧ price u ≤ 540 := by
  refine ⟨by linarith only [h.2,(lines3 u).1],?_⟩
  unfold price
  simp only [max_le_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

lemma price_step {u v : ℝ} (hu : 0 < u ∧ u ≤ 1)
    (hl : 8/10*u ≤ v) (hh : v ≤ 81/100*u) :
    1000*u-740 + price v ≤ price u := by
  obtain ⟨_,h1,h2⟩ := lines3 u
  rw [←le_sub_iff_add_le']
  conv_lhs => unfold price
  simp only [max_le_iff]
  exact ⟨by linarith only [hl,h1],by linarith only [h2,hh,hu.1],
    by linarith only [h2,hh,hu.2]⟩

lemma cap {x : ℕ} (hx : 1800000 < x) : 0 ≤ reserve x ∧ reserve x ≤ 540 := by
  unfold reserve
  split_ifs <;> first | exact price_bounds (size_bounds hx) | norm_num

lemma shift_case {x : ℕ} (hx : Down x) : expense x = 0 ∧ reserve x = 540 := by
  have hn : ¬NegD x := fun h => (low_rule h).1 hx
  simp only [expense, reserve,corr,if_pos hx,if_neg hn,mul_zero,sub_zero,and_self]

lemma minus_case {x : ℕ} (hh : 1800000 < x) (hx : NegD x) :
    expense x ≤ -740 ∧ reserve x = 0 := by
  have ht := height_floor hh
  have hv : 0 < 2*height x := by linarith
  have he : 0 < (2*height x-5)/(2*height x) := div_pos (by linarith) hv
  have h := log_le_sub_one_of_pos he
  have hu : (2*height x-5)/(2*height x) ≤ 1 := by
    rw [div_le_iff₀ hv]; linarith
  unfold expense reserve corr
  rw [if_pos hx,if_neg (low_rule hx).1,if_neg (low_rule hx).1,neg_height hx]
  exact ⟨by linarith only [h,hu],rfl⟩

lemma plus_case {x : ℕ} (hh : 1800000 < x) (hx : PosD x) :
    expense x ≤ 1000*size x-740 ∧ reserve x = price (size x) := by
  have hn : ¬NegD x := by unfold NegD PosD at *; linarith [phi_tight.1]
  have hd := (high_rule hx).1
  have hp : 0 < height x := by linarith only [height_floor hh]
  have hlog := log_le_sub_one_of_pos (by positivity : 0 < (2*height x+5)/(2*height x))
  have he : (2*height x+5)/(2*height x)-1 = 5/(2*height x) := by
    rw [div_sub_one (by positivity)]; ring
  rw [he] at hlog
  refine ⟨?_,by rw [reserve,if_neg hn,if_neg hd]⟩
  unfold expense corr size
  rw [if_neg hd,if_neg hd,pos_height hx]
  apply sub_le_sub_right
  apply (mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ (1609600000:ℝ))).trans
  apply le_of_eq; field_simp; ring

lemma charge_bound {x : ℕ} (hh : 1800000 < x) : expense x ≤ 260 := by
  by_cases h : Down x
  · rw [(shift_case h).1]; norm_num
  rcases double_range h with he|he
  · linarith only [(minus_case hh he.2).1]
  · linarith only [(plus_case hh he.1).1,(size_bounds hh).2]

lemma plus_immediate {x : ℕ} (hx : PosD x) (hd : ¬Down (step x)) : NegD (step x) := by
  rcases double_range hd with he|he
  · exact he.2
  · exfalso; linarith only [he.1,(high_rule hx).2,(err_range x).2,phi_tight.1]

lemma plus_two {x : ℕ} (hx : PosD x) (hs : Down (step x))
    (ht : Down (step (step x))) (hd : ¬ Down (step (step (step x)))) :
    NegD (step (step (step x))) := by
  rcases double_range hd with he|he
  · exact he.2
  have hh : err (step x) < 7-4*φ := by linarith only [(high_rule hx).2,(err_range x).2]
  have hm := he.1
  rw [err_down ht,err_down hs,←mul_assoc,neg_mul_neg,←sq] at hm
  have hc : φ^2*(7-4*φ) = 3-φ := by linear_combination (3-4*φ)*goldenRatio_sq
  exact (lt_asymm hm (by rw [←hc]; exact mul_lt_mul_of_pos_left hh (pow_pos goldenRatio_pos 2))).elim

lemma size_after_one {x : ℕ} (hh : 1800000 < x) (hx : PosD x)
    (hs : Down (step x)) (hz : 1800000 < step (step x)) :
    8/10*size x ≤ size (step (step x)) ∧ size (step (step x)) ≤ 81/100*size x := by
  have hh' := height_floor hh
  have hz' := height_floor hz
  have hp : 0 < height x := by linarith
  have hv : 0 < height (step (step x)) := by linarith
  have he := height_down hs
  rw [pos_height hx] at he
  have hl := mul_lt_mul_of_pos_left phi_tight.1 hv
  have hu := mul_lt_mul_of_pos_left phi_tight.2 hv
  unfold size
  rw [←mul_div_assoc,←mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ hp hv]; linarith only [he,hu,hl,hh']
  · rw [div_le_div_iff₀ hv hp]; linarith only [he,hu,hl,hh']

lemma size_after_three {x : ℕ} (hh : Far x) (hx : PosD x) (hs : Down (step x))
    (ht : Down (step (step x))) (hu : Down (step (step (step x)))) : size x ≤ 12/25 := by
  let z := step (step (step (step x)))
  have hv : 4024000 < height z := height_floor (x:=z) (by
    have he := hh 4
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,z] using he)
  have he : height z * φ^3 = 2*height x+5 := by
    unfold z
    rw [pow_succ',←mul_assoc,height_down hu,sq,←mul_assoc,height_down ht,
      height_down hs,pos_height hx]
  have h1 : (21:ℝ)/5 < φ^3 := by
    exact (by norm_num : (21:ℝ)/5 < (1618033/1000000:ℝ)^3).trans_le
      (pow_le_pow_left₀ (by norm_num) phi_tight.1.le _)
  have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < height z)
  unfold size; rw [div_le_iff₀ (by linarith : 0 < height x)]
  linarith only [h2,hv,he]

end
end A399721.Credit

end

-- A399721.TierPrice
section

/-!
# Chronological compensation for positive carries
Use u = 1000·4024000 / H. The bins below encode how long a sequence
of positive carries spaced by one shift can keep earning a net gain.
Their upper endpoints are rational. No floating point is used.
-/
namespace A399721.Order.Gain
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset Signed Reweighted Credit
noncomputable section

def mass (x : ℕ) : ℝ := 1000*size x
def tax (x : ℕ) : ℝ := 1609600000*corr x - if Down x then 0 else 361
def tier (u : ℝ) : ℝ :=
  if 500 < u then -211 else if 405 < u then 0 else if 329 < u then -139
  else if 267 < u then -184 else if 239 < u then -154 else -122

lemma tier_bounds (u : ℝ) : -211 ≤ tier u ∧ tier u ≤ 0 := by
  unfold tier; split_ifs <;> norm_num

set_option maxHeartbeats 600000 in
lemma spaced {u v : ℝ} (h : u ≤ 500) (hl : 8/10*u ≤ v) (hh : v ≤ 81/100*u) :
    u-361+tier v ≤ tier u := by
  unfold tier
  split_ifs <;> linarith

lemma postponed {u v : ℝ} (h : u ≤ 480) (hl : 21/10*u ≤ v) :
    u-361+(if 500 < v then -211 else 0) ≤ tier u := by
  unfold tier
  split_ifs <;> linarith

def fund (x : ℕ) : ℝ :=
  if NegD x then -mass x-361 else
  if Down x then (if 500 < mass x then -211 else 0) else tier (mass x)

lemma mass_bounds {x : ℕ} (hx : StaysHigh x) : 0 < mass x ∧ mass x ≤ 1000 := by
  unfold mass
  have hh := size_bounds (x:=x) (Integral.far hx 0)
  constructor <;> linarith only [hh]

lemma cap_fund {x : ℕ} (hx : StaysHigh x) :
    -1361 ≤ fund x ∧ fund x ≤ (if 500 < mass x then -211 else 0) := by
  have hm := mass_bounds hx
  unfold fund tier
  split_ifs <;> constructor <;> linarith only [hm]

lemma nonpos {x : ℕ} (hx : StaysHigh x) : fund x ≤ 0 := by
  apply (cap_fund hx).2.trans; split <;> norm_num

lemma shift {x : ℕ} (hx : StaysHigh x) (hs : Down x) :
    tax x = 0 ∧ fund (step x) ≤ fund x := by
  refine ⟨by simp only [tax,corr,if_pos hs,mul_zero,sub_zero],?_⟩
  have hn : ¬NegD x := fun h => (low_rule h).1 hs
  conv_rhs => rw [fund,if_neg hn,if_pos hs]
  apply (cap_fund (Check.survives hx 1)).2.trans
  change (if 500 < mass (step x) then (-211:ℝ) else 0) ≤ _
  have hh : 0 < height (step x) := by
    linarith only [height_floor (x:=step x) (Integral.far hx 1)]
  have hle : mass x ≤ mass (step x) := by
    unfold mass size
    rw [← height_down hs]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hh
      (le_mul_of_one_le_right hh.le one_lt_goldenRatio.le)) (by norm_num)
  split_ifs <;> linarith

lemma minus {x : ℕ} (hx : StaysHigh x) (hn : NegD x) :
    tax x ≤ -mass x-361 ∧ fund x = -mass x-361 := by
  refine ⟨?_,by rw [fund,if_pos hn]⟩
  have ht := height_floor (x:=x) (Integral.far hx 0)
  have hp : 0 < height x := by linarith
  have he : 0 < (2*height x-5)/(2*height x) := div_pos (by linarith) (by positivity)
  have h := log_le_sub_one_of_pos he
  rw [div_sub_one (by positivity),sub_right_comm,sub_self,zero_sub] at h
  unfold tax mass size corr
  rw [if_neg (low_rule hn).1,if_neg (low_rule hn).1,neg_height hn]
  apply sub_le_sub_right
  apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1609600000:ℝ))).trans
  apply le_of_eq; field_simp; ring

lemma plus {x : ℕ} (hx : StaysHigh x) (hp : PosD x) :
    tax x ≤ mass x-361 ∧ fund x = tier (mass x) := by
  have hn : ¬NegD x := by unfold NegD PosD at *; linarith [phi_tight.1]
  refine ⟨?_,by rw [fund,if_neg hn,if_neg (high_rule hp).1]⟩
  have hh := (plus_case (x:=x) (Integral.far hx 0) hp).1
  unfold expense at hh
  unfold tax mass
  rw [if_neg (high_rule hp).1] at hh ⊢
  linarith only [hh]

lemma tax_bound {x : ℕ} (hx : StaysHigh x) : tax x ≤ 639 := by
  by_cases hs : Down x
  · rw [(shift hx hs).1]; norm_num
  rcases double_range hs with h|h
  · linarith only [(minus hx h.2).1,(mass_bounds hx).1]
  · linarith only [(plus hx h.1).1,(mass_bounds hx).2]

end
end A399721.Order.Gain

end

-- A399721.TierSteps
section

/-!
# Transport of the reciprocal height through a run of shifts

The one numerical input to the upper estimate is isolated as SpacedBound.
A positive double followed by zero or two shifts and a double incurs an
opposing carry. With three shifts the reciprocal height has more than doubled.
-/
namespace A399721.Order.Gain
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset Signed Reweighted Credit
noncomputable section

def SpacedBound : Prop := ∀ x : ℕ, StaysHigh x → PosD x → Down (step x) →
  PosD (step (step x)) → mass x ≤ 500

lemma tail {x : ℕ} (hx : StaysHigh x) : StaysHigh (step x) := Check.survives hx 1

lemma mass_pos {x : ℕ} (hx : StaysHigh x) : 0 < height x := by
  linarith only [height_floor (x:=x) (Integral.far hx 0)]

lemma grow {x : ℕ} (hx : StaysHigh x) (hs : Down x) : mass x ≤ mass (step x) := by
  unfold mass size
  rw [←height_down hs]
  have hh := mass_pos (tail hx)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hh
    (le_mul_of_one_le_right hh.le one_lt_goldenRatio.le)) (by norm_num)

lemma start {x : ℕ} (hx : StaysHigh x) (hp : PosD x) : 49/100*mass x ≤ mass (step x) := by
  have he := pos_height hp
  have hl := height_floor (x:=x) (Integral.far hx 0)
  unfold mass size
  rw [←mul_assoc,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (mass_pos hx) (mass_pos (tail hx))]
  linarith only [he,hl]

lemma opposes {x y : ℕ} (hx : StaysHigh x) (hp : PosD x) (hy : StaysHigh y)
    (hn : NegD y) (hm : mass (step x) ≤ mass y) : tax x + fund y ≤ fund x := by
  obtain ⟨hc,he⟩ := plus hx hp
  linarith only [hc,he,(minus hy hn).2,hm,start hx hp,(mass_bounds hx).2,(tier_bounds (mass x)).1]

lemma one_shift (h : SpacedBound) {x : ℕ} (hx : StaysHigh x) (hp : PosD x)
    (hs : Down (step x)) (hd : ¬Down (step (step x))) :
    tax x + fund (step (step x)) ≤ fund x := by
  have hz := tail (tail hx)
  rcases double_range hd with hn|hn
  · exact opposes hx hp hz hn.2 (grow (tail hx) hs)
  have h1 := size_after_one (x:=x) (Integral.far hx 0) hp hs (Integral.far hz 0)
  have hh := spaced (v:=mass (step (step x))) (h x hx hp hs hn.1)
    (by unfold mass; linarith only [h1]) (by unfold mass; linarith only [h1])
  linarith only [plus hx hp,(plus hz hn.1).2,hh]

lemma three {x : ℕ} (hx : StaysHigh x) (hp : PosD x) (hs : Down (step x))
    (ht : Down (step (step x))) (hu : Down (step (step (step x)))) :
    tax x + fund (step (step (step (step x)))) ≤ fund x := by
  let z := step (step (step (step x)))
  have hz : StaysHigh z := tail (tail (tail (tail hx)))
  have he : height z * φ^3 = 2*height x+5 := by
    unfold z
    rw [pow_succ',←mul_assoc,height_down hu,sq,←mul_assoc,height_down ht,
      height_down hs,pos_height hp]
  have hr : (423:ℝ)/100 < φ^3 := by
    exact (by norm_num : (423:ℝ)/100 < (1618033/1000000:ℝ)^3).trans_le
      (pow_le_pow_left₀ (by norm_num) phi_tight.1.le _)
  have h1 := mul_lt_mul_of_pos_left hr (mass_pos hz)
  have h2 : 21/10*mass x ≤ mass z := by
    unfold mass size
    rw [←mul_assoc,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (mass_pos hx) (mass_pos hz)]
    linarith only [he,h1,height_floor (x:=z) (Integral.far hz 0)]
  have hh : mass x ≤ 480 := by
    unfold mass; linarith only [size_after_three (Integral.far hx) hp hs ht hu]
  change tax x + fund z ≤ fund x
  linarith only [(cap_fund hz).2,postponed hh h2,plus hx hp]

end
end A399721.Order.Gain

end

-- A399721.UpperWindow
section

/-!
# Three-line compensation on the outer arms

For the positive carry the next zero or two shifts force a negative
double. One shift transports the price, and at least three shifts
force a reciprocal height at most 12/25.
-/

namespace A399721.Credit
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset Signed Reweighted
noncomputable section

def total (x t : ℕ) := ∑ i ∈ range t, expense (step^[i] x)

lemma total_succ (x t : ℕ) : total x (t+1) = expense x + total (step x) t := by
  unfold total
  rw [Nat.add_comm, sum_range_add]
  simp only [sum_range_one,Function.iterate_zero,id_eq, Nat.add_comm 1,
    Function.iterate_succ_apply]

lemma small_cost {x : ℕ} (hh : Far x) (t : ℕ) : total x t ≤ 260*(t:ℝ) := by
  unfold total
  have ht := sum_le_card_nsmul (range t) (fun i => expense (step^[i] x)) (260:ℝ)
    (fun i _ => charge_bound (hh i))
  simpa only [card_range,nsmul_eq_mul,mul_comm (260:ℝ)] using ht

theorem budget_upper {x : ℕ} (hh : Far x) (t : ℕ) :
    total x t ≤ 1000 + reserve x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hx : 1800000 < x := hh 0
    have hy := tail_far hh
    have hz := tail_far hy
    have hv := tail_far hz
    have hw := tail_far hv
    have hh1 : 1800000 < step x := hy 0
    have hh2 : 1800000 < step (step x) := hz 0
    have hh3 : 1800000 < step (step (step x)) := hv 0
    by_cases hshort : t < 4
    · have hb : (t:ℝ) ≤ 3 := by exact_mod_cast (show t ≤ 3 by omega)
      linarith only [small_cost hh t,hb,(cap hx).1]
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, t=k+4 := ⟨t-4,by omega⟩
    rw [total_succ]
    by_cases hd : Down x
    · rw [(shift_case hd).1,(shift_case hd).2]
      linarith only [ih (k+3) (by omega) hy,(cap hh1).2]
    rcases double_range hd with hn|hu
    · linarith only [(minus_case hx hn.2).1,ih (k+3) (by omega) hy,(cap hh1).2,(cap hx).1]
    have hpos : PosD x := hu.1
    have ⟨hc,he⟩ := plus_case hx hpos
    by_cases hs : Down (step x)
    · rw [total_succ,(shift_case hs).1]
      by_cases ht : Down (step (step x))
      · rw [total_succ,(shift_case ht).1]
        by_cases hu' : Down (step (step (step x)))
        · linarith only [hc,he,(lines3 (size x)).1,size_after_three hh hpos hs ht hu',
            ih (k+1) (by omega) hv,(cap hh3).2]
        · have hv' := (minus_case hh3 (plus_two hpos hs ht hu')).2
          linarith only [hc,he,(lines3 (size x)).2.1,(size_bounds hx).2,
            ih (k+1) (by omega) hv,hv']
      · have hm := size_after_one hx hpos hs hh2
        have ht' := price_step (size_bounds hx) hm.1 hm.2
        have hp : reserve (step (step x)) ≤ price (size (step (step x))) := by
          unfold reserve
          rw [if_neg ht]
          split
          · exact (price_bounds (size_bounds hh2)).1
          · exact le_rfl
        linarith only [hc,he,ht',hp,ih (k+2) (by omega) hz]
    · have hm := (minus_case hh1 (plus_immediate hpos hs)).2
      linarith only [hc,he,(lines3 (size x)).2.1,(size_bounds hx).2,
        ih (k+3) (by omega) hy,hm]

lemma total_add (x t u : ℕ) :
    total x (t+u) = total x t + total (step^[t] x) u := by
  unfold total
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm t i,Function.iterate_add_apply]

/-- Repetition cancels the one-time allowance at the end of a prefix. -/
theorem period_budget {x t : ℕ} (hh : Far x) (he : step^[t] x = x) : total x t ≤ 0 := by
  have hr (k : ℕ) : total x (t*k) = (k:ℝ)*total x t := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,total_add,he,ih,Nat.cast_succ]
      ring
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt (1540/total x t)
  have hu := budget_upper hh (t*k)
  rw [hr] at hu
  have hx : 1800000 < x := hh 0
  linarith only [(cap hx).2,hu,(div_lt_iff₀ hp).mp hk]

lemma total_identity (x t : ℕ) :
    total x t = 1609600000 * (∑ i ∈ range t, corr (step^[i] x)) -
      740*(doubles x t:ℝ) := by
  induction t with
  | zero => simp [total,doubles,downCount]
  | succ t ih =>
    have hc : downCount x (t+1) = downCount x t + if S x t then 1 else 0 := Nat.count_succ _ _
    have hle : downCount x t ≤ t := Nat.count_le _
    have hu : total x (t+1) = total x t + expense (step^[t] x) := sum_range_succ _ t
    rw [hu,ih,sum_range_succ,expense]
    by_cases hs : S x t
    · have hd : doubles x (t+1) = doubles x t := by unfold doubles; rw [hc,if_pos hs]; omega
      rw [hd,if_pos hs]
      ring
    · have hd : doubles x (t+1) = doubles x t + 1 := by unfold doubles; rw [hc,if_neg hs]; omega
      rw [hd,if_neg hs,Nat.cast_add,Nat.cast_one]
      ring

lemma gap_upper :
    2375 * (1609600000*log 2+740) < 3421 * (1609600000*log φ) := by
  let r : ℝ := 2000000923/1000000000
  have hr : 0 < r := by norm_num [r]
  have ht : r^2375 < (1618033988/1000000000:ℝ)^3421 := by
    unfold r
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (2000000923:ℕ)^2375 * 1000000000^3421 <
      1618033988^3421 * 1000000000^2375 by decide +kernel)
  have hpow := ht.trans_le (pow_le_pow_left₀ (by norm_num) Deep.phi_precision.1.le _)
  have ha := log_lt_log (by positivity) hpow
  rw [log_pow,log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 2/r)
  rw [log_div (by norm_num) hr.ne'] at hl
  simp only [r] at hl
  linarith only [ha,hl]

theorem upper_return {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (he : step^[t] x = x) : 5796*downCount x t < 3421*t := by
  have hc := period_budget (Integral.far hx) he
  rw [total_identity,Signed.return_identity hx he] at hc
  have hd := (Signed.return_restriction hx ht he).2.1
  by_contra! h
  have h1 : 3421*doubles x t ≤ 2375*downCount x t := by unfold doubles; omega
  have h2 : 0 < doubles x t := by unfold doubles; omega
  have h1' : 3421*(doubles x t:ℝ) ≤ 2375*(downCount x t:ℝ) := by exact_mod_cast h1
  have h2' : 0 < (doubles x t:ℝ) := by exact_mod_cast h2
  have ha := mul_lt_mul_of_pos_right gap_upper h2'
  have hb := mul_le_mul_of_nonneg_right h1' (log_pos one_lt_goldenRatio).le
  linarith only [ha,hb,hc]

theorem return_window_final {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (he : step^[t] x = x) :
    1511*t < 2560*downCount x t ∧
    (if x%5 = 0 then 2089*downCount x t < 1233*t ∧ 4649 ≤ t
      else 5796*downCount x t < 3421*t ∧ 8356 ≤ t) := by
  obtain ⟨hl,ho⟩ := Integral.window hx ht he
  refine ⟨hl,?_⟩
  split
  · rename_i hm; rwa [if_pos hm] at ho
  · rename_i hm
    have hu := upper_return hx ht he
    have ht4 := outer_period hm he
    have ha : 1511*t+4 ≤ 2560*downCount x t := by omega
    have hb : 5796*downCount x t+4 ≤ 3421*t := by omega
    exact ⟨hu,by omega⟩

theorem final_period {x a t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (hr : ∀ i, S x (i+a) ↔ S x (i+(a+t))) :
    4649 ≤ t ∧ (x%5 ≠ 0 → 8356 ≤ t) := by
  have he : step^[t] (step^[a] x) = step^[a+t] x := by
    rw [←Function.iterate_add_apply,Nat.add_comm]
  have hh := (return_window_final (Check.survives hx a) ht
    (he.trans (periodic_operations hr).symm)).2
  rw [if_congr (iterate_basin a x) rfl rfl] at hh
  split at hh <;> omega

end
end A399721.Credit

end

-- A399721.MatchedTarget
section

/-!
# A stronger test on both arms
For the outer arm, the boundary allowance in the signed carry estimate
can be absorbed using the earlier height bound at short prefix lengths.
-/

namespace A399721.Credit
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset
noncomputable section

lemma strict_gap :
    2375 * (1609600000*log 2+740) + 5796 < 3421 * (1609600000*log φ) := by
  let r : ℝ := 2000000923/1000000000
  have hr : 0 < r := by norm_num [r]
  have ht : r^2375 < (1618033988/1000000000:ℝ)^3421 := by
    unfold r
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (2000000923:ℕ)^2375 * 1000000000^3421 <
      1618033988^3421 * 1000000000^2375 by decide +kernel)
  have hpow := ht.trans_le (pow_le_pow_left₀ (by norm_num) Deep.phi_precision.1.le _)
  have ha := log_lt_log (by positivity) hpow
  rw [log_pow,log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 2/r)
  rw [log_div (by norm_num) hr.ne'] at hl
  simp only [r] at hl
  linarith only [ha,hl]

lemma prefix_cap {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (h : height x ≤ height (step^[t] x)) : 5796*downCount x t < 3421*t := by
  have hshort : 1618*downCount x t < 955*t := by
    by_contra! hf; exact (Integral.outer_drop hx ht hf).not_ge h
  by_contra! hc
  have ht' : 1540 < t := by omega
  have htR : (1540:ℝ) < t := by exact_mod_cast ht'
  have hh : Reweighted.Far x := Integral.far hx
  have h0 : 1800000 < x := hh 0
  have hb : total x t ≤ 1540 := by linarith only [budget_upper hh t,(cap h0).2]
  rw [total_identity] at hb
  have hh' := lift_exact hx t
  rw [log_identity hx t,turn] at hh'
  have hp : 0 < height x := by linarith only [Reweighted.height_floor h0]
  have hg := log_le_log hp h
  have hu : downCount x t ≤ t := Nat.count_le _
  unfold doubles at hb
  rw [Nat.cast_sub hu] at hb
  have hc' : 3421*(t:ℝ) ≤ 5796*(downCount x t:ℝ) := by exact_mod_cast hc
  have hcoef : 0 < 1609600000*(log 2+log φ)+740 := by linarith only [turn_pos,show turn = log 2+log φ from rfl]
  have h1 := mul_le_mul_of_nonneg_right hc' hcoef.le
  have h2 := mul_lt_mul_of_pos_right strict_gap (by linarith only [htR] : (0:ℝ)<t)
  linarith only [hb,hg,hh',h1,h2,htR]

def MatchedTarget : Prop := ∀ n : ℕ, StaysHigh n → ¬ Down n →
  ∃ k : ℕ, S n k ∧ (if n%5=0 then 377*(k+1)+2089*dd n k ≤ 2089*ss n k
    else 523*(k+1)+2898*dd n k ≤ 2898*ss n k)

theorem h2_iff_matched : H2 ↔ MatchedTarget := by
  constructor
  · intro h n hn hd
    obtain ⟨k,hk,hf⟩ := h2_iff_fold_pairs.mp h n hn hd
    exact ⟨k,hk,by split <;> omega⟩
  · intro h n _ hn
    obtain ⟨j,hj⟩ := minimum_height n
    let x := step^[j] n
    have hh : StaysHigh x := Check.survives hn j
    have hlo (i : ℕ) : height x ≤ height (step^[i] x) := by
      unfold x; rw [←Function.iterate_add_apply]; exact hj _
    exfalso
    by_cases hd : Down x
    · have hs : S x 0 := hd
      have h1 : downCount x 1 = 1 := by
        simp only [downCount,Nat.count_succ,if_pos hs,Nat.count_zero,zero_add]
      exact (Integral.outer_drop hh (by decide : 0<1) (by omega)).not_ge (hlo _)
    obtain ⟨k,hk,hf⟩ := h x hh hd
    have hp := pair_identity hd k
    rw [if_pos hk] at hp
    split at hf
    · rename_i hm
      exact (Integral.inner_drop hh hm (by omega : 0<k+1) (by omega)).not_ge (hlo _)
    · have := prefix_cap hh (by omega : 0<k+1) (hlo _)
      omega

theorem fold_iff_matched : FoldPairs ↔ MatchedTarget :=
  h2_iff_fold_pairs.symm.trans h2_iff_matched

end
end A399721.Credit

end

-- A399721.TierBudget
section

/-!
# A uniform strict cap at nondecreasing endpoints

The worst prefix allowance is 1600. The previous strict cap and
the new rational clock have determinant one, so a potential exception
has length at least 2089. The strict logarithmic gap pays the allowance.
-/
namespace A399721.Order.Gain
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Finset Signed Reweighted Credit
noncomputable section

def outlay (x t : ℕ) := ∑ i ∈ range t, tax (step^[i] x)

lemma outlay_succ (x t : ℕ) : outlay x (t+1) = tax x + outlay (step x) t := by
  unfold outlay
  rw [Nat.add_comm, sum_range_add]
  simp only [sum_range_one,Function.iterate_zero,id_eq,Nat.add_comm 1,
    Function.iterate_succ_apply]

lemma outlay_zero (x : ℕ) : outlay x 0 = 0 := by simp [outlay]

lemma short_plus {x t : ℕ} (hx : StaysHigh x) (hp : PosD x) (ht : t < 4) :
    outlay x t ≤ 1600 + fund x := by
  have hy := tail hx
  have h1 : tax (step x) ≤ 0 := by
    by_cases hs : Down (step x)
    · exact (shift hy hs).1.le
    linarith only [(minus hy (plus_immediate hp hs)).1,(mass_bounds hy).1]
  have hu : -211 ≤ fund x := by rw [(plus hx hp).2]; exact (tier_bounds _).1
  interval_cases t <;> simp only [outlay_succ,outlay_zero] <;>
    linarith only [h1,hu,tax_bound hx,tax_bound (tail hy)]

theorem budget (h : SpacedBound) {x : ℕ} (hx : StaysHigh x) (t : ℕ) :
    outlay x t ≤ 1600 + fund x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hy := tail hx
    have hz := tail hy
    have hv := tail hz
    have hw := tail hv
    cases t with
    | zero => rw [outlay_zero]; linarith only [(cap_fund hx).1]
    | succ t =>
      by_cases hd : Down x
      · rw [outlay_succ,(shift hx hd).1]
        linarith only [ih t (by omega) hy,(shift hx hd).2]
      rcases double_range hd with hn|hp
      · rw [outlay_succ]
        linarith only [ih t (by omega) hy,minus hx hn.2,nonpos hy]
      have hp' : PosD x := hp.1
      by_cases hshort : t+1 < 4
      · exact short_plus hx hp' hshort
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, t=k+3 := ⟨t-3,by omega⟩
      rw [outlay_succ]
      by_cases hs : Down (step x)
      · rw [outlay_succ,(shift hy hs).1]
        by_cases ht : Down (step (step x))
        · rw [outlay_succ,(shift hz ht).1]
          by_cases hu : Down (step (step (step x)))
          · rw [outlay_succ,(shift hv hu).1]
            linarith only [ih k (by omega) hw,three hx hp' hs ht hu]
          · have he := opposes hx hp' hv (plus_two hp' hs ht hu)
              ((grow hy hs).trans (grow hz ht))
            linarith only [ih (k+1) (by omega) hv,he]
        · linarith only [ih (k+2) (by omega) hz,one_shift h hx hp' hs ht]
      · have he := opposes hx hp' hy (plus_immediate hp' hs) le_rfl
        linarith only [he,ih (k+3) (by omega) hy]

lemma outlay_eq (x t : ℕ) :
    outlay x t = 1609600000 * (∑ i ∈ range t, corr (step^[i] x)) -
      361*(doubles x t:ℝ) := by
  induction t with
  | zero => simp [outlay,doubles,downCount]
  | succ t ih =>
    have hc : downCount x (t+1) = downCount x t + if S x t then 1 else 0 := Nat.count_succ _ _
    have hle : downCount x t ≤ t := Nat.count_le _
    have hu : outlay x (t+1) = outlay x t + tax (step^[t] x) := sum_range_succ _ t
    rw [hu,ih,sum_range_succ,tax]
    by_cases hs : S x t
    · have hd : doubles x (t+1) = doubles x t := by unfold doubles; rw [hc,if_pos hs]; omega
      rw [hd,if_pos hs]
      ring
    · have hd : doubles x (t+1) = doubles x t + 1 := by unfold doubles; rw [hc,if_neg hs]; omega
      rw [hd,if_neg hs,Nat.cast_add,Nat.cast_one]
      ring

lemma clock_gap :
    856 * (1609600000*log 2+361) + 1600 < 1233 * (1609600000*log φ) := by
  let r : ℝ := 2000000451/1000000000
  have hr : 0 < r := by norm_num [r]
  have ht : r^856 < (1618033988/1000000000:ℝ)^1233 := by
    unfold r
    rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (2000000451:ℕ)^856 * 1000000000^1233 <
      1618033988^1233 * 1000000000^856 by decide +kernel)
  have hpow := ht.trans_le (pow_le_pow_left₀ (by norm_num) Deep.phi_precision.1.le _)
  have ha := log_lt_log (by positivity) hpow
  rw [log_pow,log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 2/r)
  rw [log_div (by norm_num) hr.ne'] at hl
  simp only [r] at hl
  linarith only [ha,hl]

theorem cap_of_spaced (h : SpacedBound) {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (hh : height x ≤ height (step^[t] x)) : 2089*downCount x t < 1233*t := by
  have hshort := Credit.prefix_cap hx ht hh
  by_contra! hc
  have ht' : 2089 ≤ t := by omega
  have htR : (2089:ℝ) ≤ t := by exact_mod_cast ht'
  have hb : outlay x t ≤ 1600 := by linarith only [budget h hx t,nonpos hx]
  rw [outlay_eq] at hb
  have hh' := lift_exact hx t
  rw [log_identity hx t,turn] at hh'
  have hg := log_le_log (mass_pos hx) hh
  have hu : downCount x t ≤ t := Nat.count_le _
  unfold doubles at hb
  rw [Nat.cast_sub hu] at hb
  have hc' : 1233*(t:ℝ) ≤ 2089*(downCount x t:ℝ) := by exact_mod_cast hc
  have hcoef : 0 < 1609600000*(log 2+log φ)+361 := by
    linarith only [turn_pos,show turn = log 2+log φ from rfl]
  have h1 := mul_le_mul_of_nonneg_right hc' hcoef.le
  have h2 := mul_lt_mul_of_pos_right clock_gap (by linarith only [htR] : (0:ℝ)<t)
  linarith only [hb,hg,hh',h1,h2,htR]

end
end A399721.Order.Gain

end

-- A399721.TimedTarget
section

/-!
# From chronological carry estimates to the new return window

The same threshold works on all five rosette labels. All scan inputs
have been discharged by checked Boolean computations.
-/
namespace A399721.Order
open OMA.S_oeis_a399721 LucasR2 Real goldenRatio Signed Check
noncomputable section

namespace PSP
theorem spaced_floor {x : ℕ} (hx : StaysHigh x) (ha : PosD x)
    (hb : Down (step x)) (hc : PosD (step (step x))) : 3600000 < x := by

  exact lt_trans (by decide : 3600000 < 8000000) (Check.strong_floor hx)
theorem bound : Gain.SpacedBound := by
  intro x hx ha hb hc
  have ht : (3600000:ℝ) < x := by exact_mod_cast spaced_floor hx ha hb hc
  have hp : (2236066:ℝ)/1000000 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have hh := mul_le_mul hp.le ht.le (by norm_num) (Real.sqrt_nonneg _)
  unfold Gain.mass Credit.size
  rw [←mul_div_assoc,div_le_iff₀ (Gain.mass_pos hx),height_eq]
  linarith only [hh,(err_range x).2,phi_tight.1]

end PSP

theorem uniform_cap {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (hh : height x ≤ height (step^[t] x)) : 2089*downCount x t < 1233*t :=
  Gain.cap_of_spaced PSP.bound hx ht hh

theorem timed_return {x t : ℕ} (hx : StaysHigh x) (ht : 0 < t)
    (he : step^[t] x = x) :
    2089*downCount x t < 1233*t ∧
      (if x%5 = 0 then 2744*t < 4649*downCount x t ∧ 6738 ≤ t
       else 1511*t < 2560*downCount x t ∧ 10916 ≤ t ∧ t%4=0) := by
  have hu := uniform_cap hx ht (by rw [he])
  refine ⟨hu,?_⟩
  split
  · rename_i hm
    have hl := Loss.lower_return40 (x:=x) ⟨hx,hm⟩ ht he
    exact ⟨hl,by omega⟩
  · rename_i hm
    have hl := Reweighted.lower_return9 (Integral.far hx) ht he
    have hm4 := outer_period hm he
    have h1 : 1511*t+4 ≤ 2560*downCount x t := by omega
    exact ⟨hl,by omega,hm4⟩

end
end A399721.Order

end
theorem OMA.solution : OMA.R_oeis_a399721_R2_H2_R1.H1 := by
  intro x p high hp ret
  exact A399721.Order.timed_return high hp ret
