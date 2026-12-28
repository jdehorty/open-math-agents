import OMAStatements.S_mo_185683
import Mathlib

-- Reduction mo-185683.R1
-- Credit: @jdehorty
-- Source: https://mathoverflow.net/questions/185683 (Seva)
-- Formal statement: @petepp2
/-!
Number Rosettes (Justin Dehorty, https://doi.org/10.5281/zenodo.24490947)
suggest looking for a single odd prime marking every return time.
Lucia's MathOverflow comment motivates testing a factor of p-1.
Here, whenever that test fails at q, we can switch to (p-1)/q,
because their product is -1 and the mark is odd.

H1 is an elementary sieve and reciprocal-degree bound. H2 counts distinct
prime ideals above one rational prime by transporting the two root sets
separately. H3 asks for a uniform upper bound on degree-one prime ideals.
Only the all-primes density question is addressed.
-/
namespace OMA.R_mo_185683_R1
open Filter Finset NumberField Polynomial OMA.S_mo_185683
open scoped Classical Topology

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ (I : Finset ℕ) (Y : ℕ),
    (∀ l ∈ I, Nat.Prime l ∧ 2 < l ∧
      ∀ t ∈ Icc 2 Y, t < 2^l ∧ (l^2*t*(Nat.log 2 N+1)^3)^2 ≤ N) ∧
    (((Nat.primesLE N).filter (fun p => ¬ ∃ l ∈ I, l ∣ p-1)).card:ℝ) / N.primeCounting +
    (((Nat.primesLE N).filter (fun p => ∃ q : ℕ, q.Prime ∧ q ∣ p-1 ∧ Y < q ∧ q*Y ≤ N)).card:ℝ) /
        N.primeCounting +
    (∑ l ∈ I, ∑ t ∈ Icc 2 Y, (N:ℝ)/((l*(Nat.lcm l t).totient:ℕ):ℝ)) / N.primeCounting < ε

def H2 : Prop :=
  ∀ l t p : ℕ, l.Prime → Odd l → 1 < t → t < 2^l → p.Prime →
    Nat.lcm l t ∣ p-1 → (∃ a : ZMod p, a^l = t) →
    let K := (cyclotomic (Nat.lcm l t) ℚ * (Polynomial.X^l - C (t:ℚ))).SplittingField
    let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    l * (Nat.lcm l t).totient ≤
      Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}

def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ l t : ℕ, l.Prime → Odd l → 1 < t → t < 2^l →
    (l^2*t*(Nat.log 2 N+1)^3)^2 ≤ N →
    let K := (cyclotomic (Nat.lcm l t) ℚ * (Polynomial.X^l - C (t:ℚ))).SplittingField
    let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    (∑ p ∈ Nat.primesLE N,
      Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}) ≤ N

/-- If q*k = p-1 and q is an l-th power, then k is one too, for odd l. -/
theorem companion {p q k l : ℕ} (hp : p.Prime) (h : p-1 = q*k) (hl : Odd l)
    {u : ZMod p} (hu : u^l = q) : ∃ v : ZMod p, v^l = k := by
  let : Fact p.Prime := ⟨hp⟩
  have e : (q : ZMod p)*(k : ZMod p) = -1 := by
    rw [← Nat.cast_mul, ← h, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hq : (q : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at e
    exact neg_ne_zero.mpr one_ne_zero e.symm
  refine ⟨-u⁻¹, ?_⟩
  rw [hl.neg_pow, inv_pow, hu]
  apply mul_left_cancel₀ hq
  rw [mul_neg, mul_inv_cancel₀ hq, e]

theorem local_cover {p X Y l : ℕ} {I : Finset ℕ}
    (hp : p.Prime) (hb : p ≤ X) (hl : l.Prime) (ho : 2 < l)
    (hi : l ∈ I) (hd : l ∣ p-1) (hF : ¬ l ∣ F p) :
    (∃ q : ℕ, q.Prime ∧ q ∣ p-1 ∧ Y < q ∧ q*Y ≤ X) ∨
    (∃ l ∈ I, ∃ t : ℕ, 1 < t ∧ t ≤ Y ∧ Nat.lcm l t ∣ p-1 ∧
      ∃ a : ZMod p, a^l = (t : ZMod p)) := by
  unfold F at hF
  rw [Finset.dvd_gcd_iff] at hF
  push Not at hF
  obtain ⟨q, hq, hn⟩ := hF
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
  have hc := hl.coprime_iff_not_dvd.mpr hn
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime hc
  have hu : ((q : ZMod p)^j)^l = q := by rw [pow_right_comm]; exact hj
  by_cases hsmall : q ≤ Y
  · exact .inr ⟨l, hi, q, hprime.one_lt, hsmall, Nat.lcm_dvd hd hdiv, _, hu⟩
  obtain ⟨k, he⟩ := hdiv
  by_cases hk : k ≤ Y
  · have hpos := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hd
    have hkp : 1 < k := by
      by_contra! h
      interval_cases k
      · simp only [mul_zero] at he
        omega
      · simp only [mul_one] at he
        have a := (hp.odd_of_ne_two (by omega))
        have b := hprime.odd_of_ne_two (by omega)
        obtain ⟨i,hi'⟩ := a
        obtain ⟨j,hj'⟩ := b
        omega
    have hd' : k ∣ p-1 := he.symm ▸ dvd_mul_left k q
    exact .inr ⟨l, hi, k, hkp, hk, Nat.lcm_dvd hd hd',
      companion hp he (hl.odd_of_ne_two (by omega)) hu⟩
  · have hy := Nat.mul_le_mul_left q (Nat.le_of_not_ge hk)
    exact .inl ⟨q,hprime,⟨k,he⟩,by omega,by omega⟩

set_option maxHeartbeats 800000 in
lemma cover_price (algebraic : H2) {N l t : ℕ}
    (count : ∀ i j : ℕ, i.Prime → Odd i → 1 < j → j < 2^i →
      (i^2*j*(Nat.log 2 N+1)^3)^2 ≤ N →
      let K := (cyclotomic (Nat.lcm i j) ℚ * (Polynomial.X^i - C (j:ℚ))).SplittingField
      let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
      (∑ p ∈ Nat.primesLE N,
          Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}) ≤ N)
    (hl : l.Prime) (ho : Odd l) (ht : 1 < t) (hb : t < 2^l)
    (room : (l^2*t*(Nat.log 2 N+1)^3)^2 ≤ N) :
    (((Nat.primesLE N).filter fun p => Nat.lcm l t ∣ p-1 ∧
       ∃ a : ZMod p, a^l = t).card:ℝ) ≤ (N:ℝ)/((l*(Nat.lcm l t).totient:ℕ):ℝ) := by
  let K := (cyclotomic (Nat.lcm l t) ℚ * (Polynomial.X^l - C (t:ℚ))).SplittingField
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let g (p : ℕ) := Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}
  let T := (Nat.primesLE N).filter fun p => Nat.lcm l t ∣ p-1 ∧ ∃ a : ZMod p, a^l = t
  let D := l*(Nat.lcm l t).totient
  have hD : 0 < D := Nat.mul_pos hl.pos (Nat.totient_pos.mpr (Nat.lcm_pos hl.pos (by omega)))
  have he : T.card * D ≤ N := by
    calc
      _ = ∑ _ ∈ T, D := by simp
      _ ≤ ∑ p ∈ T, g p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,hd,hp⟩ := mem_filter.mp hp
        exact algebraic l t p hl ho ht hb (Nat.mem_primesLE.mp h).2 hd hp
      _ ≤ ∑ p ∈ Nat.primesLE N, g p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ N := count l t hl ho ht hb room
  exact (le_div_iff₀ (by exact_mod_cast hD : 0 < (D:ℝ))).mpr (by exact_mod_cast he)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_185683.main := by
  intro sieve algebraic analytic
  unfold H3 at analytic
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [sieve ε he,analytic] with N hw hc
  obtain ⟨I,Y,hi,small⟩ := hw
  let S := Nat.primesLE N
  let A := S.filter (fun p => ¬ ∃ l ∈ I, l ∣ p-1)
  let B := S.filter (fun p => ∃ q : ℕ, q.Prime ∧ q ∣ p-1 ∧ Y < q ∧ q*Y ≤ N)
  let T (l t : ℕ) := S.filter fun p => Nat.lcm l t ∣ p-1 ∧ ∃ a : ZMod p, a^l = t
  let U := I.biUnion fun l => (Icc 2 Y).biUnion (T l)
  let G := S.filter fun p => F p = 1
  have sub : G ⊆ A ∪ B ∪ U := by
    intro p hp
    obtain ⟨hs,hf⟩ := mem_filter.mp hp
    obtain ⟨hb,pp⟩ := Nat.mem_primesLE.mp hs
    by_cases hn : ∃ l ∈ I, l ∣ p-1
    · obtain ⟨l,hl,hd⟩ := hn
      obtain ⟨pl,ho,_⟩ := hi l hl
      have hF : ¬ l ∣ F p := by rw [hf];exact pl.not_dvd_one
      rcases local_cover (Y:=Y) pp hb pl ho hl hd hF with h|h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))
      obtain ⟨i,hii,t,ht,ty,dv,hr⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hii,mem_biUnion.mpr
        ⟨t,mem_Icc.mpr ⟨ht,ty⟩,mem_filter.mpr ⟨hs,dv,hr⟩⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs,hn⟩))
  have htot : (U.card:ℝ) ≤ ∑ l ∈ I, ∑ t ∈ Icc 2 Y, (N:ℝ)/((l*(Nat.lcm l t).totient:ℕ):ℝ) := by
    have card : U.card ≤ ∑ l ∈ I, ∑ t ∈ Icc 2 Y, (T l t).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    refine le_trans (by exact_mod_cast card :
      (U.card:ℝ) ≤ ∑ l ∈ I, ∑ t ∈ Icc 2 Y, ((T l t).card:ℝ)) ?_
    apply sum_le_sum
    intro l hl
    obtain ⟨pl,ho,hd⟩ := hi l hl
    apply sum_le_sum
    intro t ht
    exact cover_price algebraic hc pl (pl.odd_of_ne_two ho.ne') (mem_Icc.mp ht).1
      (hd t ht).1 (hd t ht).2
  have eq : {p : ℕ | p ≤ N ∧ p.Prime ∧ F p = 1} = (G : Set ℕ) := by
    ext p
    simp [G,S,Nat.mem_primesLE,and_assoc]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),eq,Set.ncard_coe_finset]
  refine lt_of_le_of_lt ?_ small
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (add_le_add le_rfl htot)
  change (G.card:ℝ) ≤ (A.card:ℝ) + B.card + U.card
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end OMA.R_mo_185683_R1
