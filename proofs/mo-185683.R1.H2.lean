import OMAReductions.R_mo_185683_R1
import Mathlib

-- Credit: @jdehorty
-- Source: https://mathoverflow.net/questions/185683 (Seva)
-- Formal statement: @petepp2
/-!
Number Rosettes, Justin Dehorty, https://doi.org/10.5281/zenodo.24490947
The mark is an odd prime sought in all return lengths. Switching a
failed base to its complementary factor keeps the lesser base small.
Degree of the cyclotomic and radical splitting field and the exact
contribution of each marked prime to the count of degree-one ideals.
Uses Justin Dehorty’s A322906 and A261580 projects. The reduction on
each root set is injective by the two-variable geometric sum identity.
-/

namespace CommonOrder
open Finset
open scoped Classical
noncomputable section

def fieldDegree (l t : ℕ) := l*(Nat.lcm l t).totient

end
end CommonOrder

/-! Odd prime radicals cannot enter an abelian extension of the rationals
unless they already have a rational root. The degree argument is independent
of the prime-counting inputs. -/
namespace CommonOrder
open Polynomial
noncomputable section

variable {l t : ℕ}

theorem not_pow_rat (ht : 1 < t) (hl : t < 2^l) (q : ℚ) :
    q^l ≠ (t:ℚ) := by
  intro he
  have ht' := congrArg (fun r : ℚ => r.num.natAbs) he
  simp only [Rat.num_pow,Rat.num_natCast,Int.natAbs_pow,Int.natAbs_natCast] at ht'
  by_cases h : q.num.natAbs ≤ 1
  · have hy := Nat.pow_le_pow_left h l
    rw [ht',one_pow] at hy
    omega
  · have hy := Nat.pow_le_pow_left (by omega : 2 ≤ q.num.natAbs) l
    rw [ht'] at hy
    omega

theorem irreducible_rat (hp : l.Prime) (ht : 1 < t) (hl : t < 2^l) :
    Irreducible (X^l-C (t:ℚ)) :=
  X_pow_sub_C_irreducible_of_prime hp (not_pow_rat ht hl)

theorem not_pow_abelian {K : Type*} [Field K] [Algebra ℚ K] [IsAbelianGalois ℚ K]
    (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) (x : K) :
    x^l ≠ (t:K) := by
  intro h
  let f := X^l-C (t:ℚ)
  have hi : Irreducible f := irreducible_rat hp ht hl
  let : Fact (Irreducible f) := ⟨hi⟩
  let A := AdjoinRoot f
  let liftK : A →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) x (by
      unfold f
      rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,h,sub_self])
  let : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom liftK
  let y : ℝ := (t:ℝ)^((l:ℝ)⁻¹)
  have hy : y^l=(t:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hp.ne_zero
  let liftR : A →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℝ) y (by
      unfold f
      rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,hy,sub_self])
  have hr : (AdjoinRoot.root f)^l=(t:A) := by
    have hh := AdjoinRoot.eval₂_root f
    change (X^l-C (t:ℚ)).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 at hh
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,sub_eq_zero] at hh
    exact hh
  have uniq (u v : A →ₐ[ℚ] A) : u = v := by
    apply AdjoinRoot.algHom_ext
    apply liftR.injective
    apply ho.pow_injective
    change (liftR (u (AdjoinRoot.root f)))^l=(liftR (v (AdjoinRoot.root f)))^l
    have eu : (u (AdjoinRoot.root f))^l = (t:A) := by rw [←map_pow u,hr,map_natCast]
    have ev : (v (AdjoinRoot.root f))^l = (t:A) := by rw [←map_pow v,hr,map_natCast]
    rw [←map_pow liftR,←map_pow liftR,eu,ev]
  have aut : Subsingleton (A ≃ₐ[ℚ] A) := by
    constructor
    intro u v
    ext z
    exact DFunLike.congr_fun (uniq u.toAlgHom v.toAlgHom) z
  let : FiniteDimensional ℚ A := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have en : Module.finrank ℚ A = l := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hi.ne_zero),
      AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  rw [←IsGalois.card_aut_eq_finrank,Nat.card_unique] at en
  exact hp.ne_one en.symm

theorem irreducible_abelian (K : Type*) [Field K] [Algebra ℚ K] [IsAbelianGalois ℚ K]
    (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) :
    Irreducible (X^l-C (t:K)) :=
  X_pow_sub_C_irreducible_of_prime hp (not_pow_abelian hp ho ht hl)

end
end CommonOrder

/-!
The polynomial encoding the joint test in MO 185683. The primitive-root
argument is adapted from Justin Dehorty's A322906/Defs.lean and the
cyclotomic test from A322906/Layer.lean in the 3-Fibonacci project.
-/
namespace CommonOrder
open Polynomial
open scoped Classical
noncomputable section

def markedPoly (R : Type*) [CommRing R] (l t : ℕ) : R[X] :=
  cyclotomic (Nat.lcm l t) R * (X^l-C (t:R))

theorem map_marked {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (l t : ℕ) :
    (markedPoly R l t).map f = markedPoly S l t := by
  rw [markedPoly,markedPoly,Polynomial.map_mul,Polynomial.map_cyclotomic,
    Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_natCast]

theorem marked_monic (R : Type*) [CommRing R] [IsDomain R] {l : ℕ} (t : ℕ)
    (hl : 0 < l) : (markedPoly R l t).Monic :=
  (cyclotomic.monic _ _).mul (monic_X_pow_sub_C _ hl.ne')

lemma primitive_of_dvd {p n : ℕ} (hp : p.Prime) (hn : n ∣ p - 1) :
    ∃ z : ZMod p, IsPrimitiveRoot z n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
  have hd : n ∣ orderOf u := hu ▸ hn
  refine ⟨((u ^ (orderOf u / n) : (ZMod p)ˣ) : ZMod p), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div (orderOf_pos u).ne' hd)

theorem split_of_mark {p l t : ℕ} (hp : p.Prime) (hl : 0 < l) (ht : 0 < t)
    (hm : Nat.lcm l t ∣ p-1) (hr : ∃ a : ZMod p, a^l=(t:ZMod p)) :
    (markedPoly (ZMod p) l t).Splits := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ,hζ⟩ := primitive_of_dvd hp hm
  obtain ⟨η,hη⟩ := primitive_of_dvd hp ((Nat.dvd_lcm_left l t).trans hm)
  obtain ⟨a,ha⟩ := hr
  apply Splits.mul
  · exact (X_pow_sub_one_splits hζ).of_dvd
      (X_pow_sub_C_ne_zero (Nat.lcm_pos hl ht) 1) (cyclotomic.dvd_X_pow_sub_one _ _)
  · exact X_pow_sub_C_splits_of_isPrimitiveRoot hη ha

theorem mark_of_split {p l t : ℕ} (hp : p.Prime) (hl : 0 < l) (ht : 0 < t)
    (hn : ¬p ∣ Nat.lcm l t) (h : (markedPoly (ZMod p) l t).Splits) :
    Nat.lcm l t ∣ p-1 ∧ ∃ a : ZMod p, a^l=(t:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero ((Nat.lcm l t : ℕ) : ZMod p) :=
    ⟨fun hz => hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  rw [markedPoly,splits_mul (cyclotomic_ne_zero _ _) (monic_X_pow_sub_C _ hl.ne').ne_zero] at h
  obtain ⟨z,hz⟩ := h.1.exists_eval_eq_zero (degree_cyclotomic_pos _ _ (Nat.lcm_pos hl ht)).ne'
  have hu : IsPrimitiveRoot z (Nat.lcm l t) := isRoot_cyclotomic_iff.mp hz
  obtain ⟨a,ha⟩ := h.2.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C hl]
    exact_mod_cast hl.ne')
  refine ⟨?_,a,?_⟩
  · rw [hu.eq_orderOf]
    exact orderOf_dvd_of_pow_eq_one
      (ZMod.pow_card_sub_one_eq_one (hu.ne_zero (Nat.lcm_pos hl ht).ne'))
  · rwa [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at ha

end
end CommonOrder

/-!
The degree of the full splitting field of the marked polynomial.
The compositum argument follows the strategy of Justin Dehorty's
A322906/Layer.lean. The radical now varies over all admissible integers.
-/
namespace CommonOrder
open Polynomial
open scoped Classical
noncomputable section

variable {l t : ℕ}

theorem map_radical {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S) (n v : ℕ) :
    (X^n-C (v:R)).map a = X^n-C (v:S) := by
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_natCast]

theorem splitting_degree (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) :
    Module.finrank ℚ (markedPoly ℚ l t).SplittingField = fieldDegree l t := by
  let m := Nat.lcm l t
  have hm : 0 < m := Nat.lcm_pos hp.pos (by omega)
  let K := CyclotomicField m ℚ
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (m:ℚ) := ⟨by positivity⟩
  let : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  let : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {m} ℚ K
  let f := cyclotomic m ℚ
  let g := X^l-C (t:ℚ)
  let : IsSplittingField ℚ K f := IsCyclotomicExtension.splitting_field_cyclotomic m ℚ K
  let ζ := IsCyclotomicExtension.zeta m ℚ K
  have hz : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ K
  obtain ⟨j,hj⟩ := (Nat.dvd_lcm_left l t : l ∣ m)
  have z : IsPrimitiveRoot (ζ^j) l := hz.pow hm (hj.trans (mul_comm _ _))
  let h := X^l-C (t:K)
  have hi : Irreducible h := irreducible_abelian K hp ho ht hl
  let : Fact (Irreducible h) := ⟨hi⟩
  let A := AdjoinRoot h
  let α : A := AdjoinRoot.root h
  have hα : aeval α h = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hr : α^l=(t:A) := by
    unfold h at hα
    rwa [aeval_def,eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,sub_eq_zero] at hα
  have hmap : g.map (algebraMap ℚ K) = h := by
    unfold g h
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_natCast]
  let : IsSplittingField K A (g.map (algebraMap ℚ K)) := by
    constructor
    · rw [hmap]
      unfold h
      rw [map_radical]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (z.map_of_injective (algebraMap K A).injective) hr
    · have he : α ∈ (g.map (algebraMap ℚ K)).rootSet A := by
        rw [hmap,mem_rootSet_of_ne hi.ne_zero]
        exact hα
      rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := h)]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr he)
  let : IsSplittingField ℚ A (markedPoly ℚ l t) :=
    IsSplittingField.mul (K:=K) A f g (cyclotomic_ne_zero _ _) (X_pow_sub_C_ne_zero hp.pos _)
  have hdim : Module.finrank K A = l := by
    change Module.finrank K (K[X] ⧸ Ideal.span {h}) = _
    rw [finrank_quotient_span_eq_natDegree]
    exact natDegree_X_pow_sub_C
  have base : Module.finrank ℚ K = m.totient :=
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hm)
  rw [← (IsSplittingField.algEquiv A (markedPoly ℚ l t)).toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank ℚ K A,hdim,base,mul_comm]
  rfl

end
end CommonOrder

namespace CommonOrder.Grid
open scoped Classical
noncomputable section

def accepts (l t p : ℕ) : Prop :=
  ¬p ∣ Nat.lcm l t ∧ (markedPoly (ZMod p) l t).Splits

end
end CommonOrder.Grid

/-! The split polynomial test contributes one degree's worth of ideals
of norm p, with no unspecified exceptional primes. We separate the two
factors of the polynomial to allow common roots after reduction.
The ring of integers setup follows the A261580 splitting-density project. -/
namespace CommonOrder.Grid
open Finset Ideal NumberField Polynomial
open scoped Classical
noncomputable section

lemma power_lift {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (ρ : R →+* L) {n t : ℕ} (hn : 0 < n) (hn' : (n : L) ≠ 0)
    (ht' : (t : L) ≠ 0) {x y : R} (hx : x^n = (t:R)) (hy : y^n = (t:R))
    (he : ρ x = ρ y) : x = y := by
  have hy' : ρ y ≠ 0 := by
    intro h
    have v := congrArg ρ hy
    rw [map_pow,h,zero_pow hn.ne',map_natCast] at v
    exact ht' v.symm
  have hsum : (∑ i ∈ range n, x ^ i * y ^ (n-1-i)) ≠ 0 := by
    intro h
    have u := congrArg ρ h
    rw [RingHom.map_geom_sum₂,he,geom_sum₂_self,map_zero] at u
    exact mul_ne_zero hn' (pow_ne_zero _ hy') u
  have w := geom_sum₂_mul x y n
  rw [hx,hy,sub_self] at w
  exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left hsum)

lemma kernel_fixed {R L : Type*} [CommRing R] [Field L] {p : ℕ} [NeZero p]
    (i : ZMod p →+* L) (f g : R →+* L) (hk : RingHom.ker f = RingHom.ker g)
    (x : R) (h : f x ∈ i.range) : f x = g x := by
  obtain ⟨a,ha⟩ := h
  have ae : f x = (a.val:L) := by
    rw [←ha,←map_natCast i a.val,ZMod.natCast_zmod_val]
  have hh : x - (a.val:R) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ae,sub_self]
  rw [hk,RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at hh
  exact ae.trans hh.symm

variable {p l t : ℕ} {K : Type*} [Field K] [NumberField K]

lemma root_power (hl : 0 < l) (ht : 0 < t) (x : 𝓞 K)
    (hx : (markedPoly (𝓞 K) l t).IsRoot x) :
    x^(Nat.lcm l t) = 1 ∨ x^l = (t:𝓞 K) := by
  have hn : 0 < Nat.lcm l t := Nat.lcm_pos hl ht
  let : NeZero ((Nat.lcm l t:ℕ) : 𝓞 K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  rw [markedPoly,IsRoot.def,eval_mul,eval_sub,eval_pow,eval_X,eval_C,
    mul_eq_zero,sub_eq_zero] at hx
  exact hx.imp_left fun h => (isRoot_cyclotomic_iff.mp h).pow_eq_one

lemma separate {L : Type*} [Field L] [CharP L p] (hp : p.Prime)
    (hl : 0 < l) (ht : 0 < t) (hs : accepts l t p)
    (ρ : 𝓞 K →+* L) (σ τ : 𝓞 K →+* 𝓞 K)
    (hk : RingHom.ker (ρ.comp σ) = RingHom.ker (ρ.comp τ))
    (x : 𝓞 K) (hx : (markedPoly (𝓞 K) l t).IsRoot x) :
    σ x = τ x := by
  let : Fact p.Prime := ⟨hp⟩
  let i : ZMod p →+* L := ZMod.castHom (dvd_refl _) L
  have h : ρ (σ x) = ρ (τ x) := by
    apply kernel_fixed i _ _ hk x
    apply hs.2.mem_range_of_isRoot (marked_monic _ _ hl).ne_zero
    rw [map_marked,←map_marked (ρ.comp σ)]
    exact hx.map
  have nz (m : ℕ) (hd : m ∣ Nat.lcm l t) : (m : L) ≠ 0 :=
    fun hz => hs.1 (((CharP.cast_eq_zero_iff L p m).mp hz).trans hd)
  rcases root_power hl ht x hx with he | he
  · exact power_lift ρ (t:=1) (Nat.lcm_pos hl ht) (nz _ (dvd_refl _)) (by simp)
      (by rw [←map_pow,he,map_one,Nat.cast_one])
      (by rw [←map_pow,he,map_one,Nat.cast_one]) h
  · exact power_lift ρ hl (nz _ (Nat.dvd_lcm_left _ _)) (nz _ (Nat.dvd_lcm_right _ _))
      (by rw [←map_pow,he,map_natCast]) (by rw [←map_pow,he,map_natCast]) h

def restrictAut (σ : Gal(K/ℚ)) : 𝓞 K →+* 𝓞 K :=
  RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom

theorem distinguish [IsSplittingField ℚ K (markedPoly ℚ l t)]
    {L : Type*} [Field L] [CharP L p] (hp : p.Prime)
    (hl : 0 < l) (ht : 0 < t) (hs : accepts l t p)
    (ρ : 𝓞 K →+* L) (σ τ : Gal(K/ℚ))
    (hk : RingHom.ker (ρ.comp (restrictAut σ)) = RingHom.ker (ρ.comp (restrictAut τ))) :
    σ = τ := by
  have he : σ.toAlgHom = τ.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K (markedPoly ℚ l t))
    intro x hx
    have hh : (markedPoly K l t).IsRoot x := by
      rw [← map_marked (algebraMap ℚ K),IsRoot.def,eval_map]
      exact (mem_rootSet'.mp hx).2
    have hy : aeval x (markedPoly ℤ l t) = 0 := by
      rw [aeval_def,←eval_map,map_marked];exact hh
    let y : 𝓞 K := ⟨x,markedPoly ℤ l t,marked_monic ℤ t hl,hy⟩
    have hroot : (markedPoly (𝓞 K) l t).IsRoot y := by
      rw [←map_marked (algebraMap ℤ (𝓞 K)),IsRoot.def,eval_map]
      exact (aeval_algebraMap_eq_zero_iff K y (markedPoly ℤ l t)).mp hy
    have u := separate hp hl ht hs ρ (restrictAut σ) (restrictAut τ) hk y hroot
    exact congrArg (fun a : 𝓞 K => (a:K)) u
  exact AlgEquiv.ext fun a => DFunLike.congr_fun he a

end
end CommonOrder.Grid

namespace CommonOrder.Grid
open Finset NumberField Ideal Polynomial Filter
open scoped Classical
noncomputable section

/-- Prime ideals lying above p with absolute norm exactly p. -/
def degreeOne (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}

variable {p l t X : ℕ} (K : Type*) [Field K] [NumberField K]

lemma all_linear (hp : p.Prime)
    (h : Module.finrank ℚ K ≤ Nat.card ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K))) :
    Module.finrank ℚ K ≤ degreeOne K p := by
  let : Fact p.Prime := ⟨hp⟩
  let T := (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)
  let : Fintype T := inferInstanceAs (Fintype ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)))
  have ht := sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank] at ht
  let w : T → ℕ := fun P => P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ
  have hw (P : T) (_ : P ∈ univ) : 1 ≤ w P :=
    Nat.mul_pos (Ideal.ramificationIdx_pos P.val ℤ) (Ideal.inertiaDeg_pos P.val ℤ)
  have hc : ∑ _ : T, (1:ℕ) = ∑ P : T, w P := by
    refine le_antisymm (sum_le_sum hw) ?_
    rw [show ∑ P : T, w P = Module.finrank ℚ K from ht]
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card,T] using h
  have hf (P : T) : P.val.absNorm = p := by
    have u := (sum_eq_sum_iff_of_le hw).mp hc P (mem_univ _)
    have h1 : P.val.inertiaDeg ℤ = 1 := Nat.eq_one_of_dvd_one
      (by rw [u];exact dvd_mul_left _ _)
    rw [←Ideal.pow_inertiaDeg p P.val,h1,pow_one]
  let g : T → {P : T // P.val.absNorm = p} := fun P => ⟨P,hf P⟩
  exact h.trans (Nat.card_le_card_of_injective g (fun _ _ e => congrArg Subtype.val e))

lemma prime_lift [IsSplittingField ℚ K (markedPoly ℚ l t)]
    (hp : p.Prime) (hl : 0 < l) (ht : 0 < t) (hs : accepts l t p) :
    Module.finrank ℚ K ≤ degreeOne K p := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField (markedPoly ℚ l t) }
  let T := (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)
  have nz : T.ncard ≠ 0 :=
    IsDedekindDomain.primesOver_ncard_ne_zero (Ideal.span {(p:ℤ)}) (𝓞 K)
  obtain ⟨P,hP⟩ := (Set.ncard_pos (s:=T)).mp (Nat.pos_of_ne_zero nz)
  let Q : T := ⟨P,hP⟩
  let : Q.val.IsPrime := Q.property.1
  let : Q.val.LiesOver (Ideal.span {(p:ℤ)}) := Q.property.2
  have hQ : Q.val ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp
    ((Ideal.pow_inertiaDeg p Q.val) ▸ pow_ne_zero _ hp.ne_zero)
  let : Q.val.IsMaximal := Q.property.1.isMaximal hQ
  let L := (𝓞 K) ⧸ Q.val
  let : Field L := Ideal.Quotient.field Q.val
  let : CharP L p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot,←Q.property.2.over];simp)
  let ρ : 𝓞 K →+* L := Ideal.Quotient.mk Q.val
  let f (σ : Gal(K/ℚ)) := ρ.comp (restrictAut σ)
  have maps (σ : Gal(K/ℚ)) : RingHom.ker (f σ) ∈ T := by
    refine ⟨RingHom.ker_isPrime (f σ),⟨?_⟩⟩
    rw [Q.property.2.over,Ideal.under_def,Ideal.under_def]
    ext z
    rw [Ideal.mem_comap,Ideal.mem_comap,RingHom.mem_ker,algebraMap_int_eq,
      Int.coe_castRingHom,←Ideal.Quotient.eq_zero_iff_mem,map_intCast]
    simp only [map_intCast]
  let g : Gal(K/ℚ) → T := fun σ => ⟨RingHom.ker (f σ),maps σ⟩
  apply all_linear K hp
  rw [← IsGalois.card_aut_eq_finrank]
  apply Nat.card_le_card_of_injective g
  intro σ τ he
  exact distinguish hp hl ht hs ρ σ τ (congrArg Subtype.val he)

end
end CommonOrder.Grid

open CommonOrder CommonOrder.Grid NumberField Polynomial
open scoped Classical

theorem OMA.solution : OMA.R_mo_185683_R1.H2 := by
  intro l t p hl ho ht hb hp hd hr
  have ta : 0 < t := by omega
  let K := (markedPoly ℚ l t).SplittingField
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have transfer {a b : Algebra ℚ K} (h : @IsSplittingField ℚ K _ _ a (markedPoly ℚ l t)) :
      @IsSplittingField ℚ K _ _ b (markedPoly ℚ l t) := (Subsingleton.elim a b) ▸ h
  let hspl : @IsSplittingField ℚ K _ _ (DivisionRing.toRatAlgebra) (markedPoly ℚ l t) :=
    transfer (IsSplittingField.splittingField (markedPoly ℚ l t))
  have ha : accepts l t p := by
    refine ⟨?_,split_of_mark hp hl.pos ta hd hr⟩
    intro h
    have b := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le;omega) (h.trans hd)
    exact (Nat.sub_lt hp.pos (by decide : 0 < 1)).not_ge b
  change fieldDegree l t ≤ degreeOne K p
  rw [←splitting_degree hl ho ht hb]
  exact prime_lift K hp hl.pos ta ha
