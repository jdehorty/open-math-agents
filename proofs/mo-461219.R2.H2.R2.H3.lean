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

def block (q e : ℕ) : ℕ := ∑ i ∈ range (e + 1), q ^ i

theorem sigma_blocks {m : ℕ} (hm : 0 < m) :
    sigma m = ∏ q ∈ m.primeFactors, block q (m.factorization q) :=
  Nat.sum_divisors hm.ne'

end MO461219

-- MO461219.Large.Block
namespace MO461219.Large

open Finset

variable {a p q e R x : ℕ}

theorem select (hx : 0 < x) (hp : p.Prime) (h : p ∣ sigma x) :
    ∃ q e R, q.Prime ∧ 0 < e ∧ 0 < R ∧ ¬q ∣ R ∧ R*q^e=x ∧ p ∣ block q e := by
  rw [sigma_blocks hx] at h
  obtain ⟨q,hq,hb⟩ := hp.prime.exists_mem_finset_dvd h
  have hq' := Nat.prime_of_mem_primeFactors hq
  refine ⟨q,x.factorization q,x/q^x.factorization q,hq',
    hq'.factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hq),
    Nat.ordCompl_pos _ hx.ne',Nat.not_dvd_ordCompl hq' hx.ne',?_,hb⟩
  rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self x q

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

-- MO461219.Dual.Bound
namespace MO461219.Dual

variable {a p q B D : ℕ}

theorem separate (hp : 0 < p) (hpq : p ≤ q) (hne : B*D ≠ a^2)
    (h₁ : Within a p q B) (h₂ : Within a q p D) : p ≤ 2*a^2+1 := by
  obtain ⟨h₁,h₁'⟩ := h₁
  obtain ⟨h₂,h₂'⟩ := h₂
  rcases lt_or_gt_of_ne hne with h|h
  · have h₃ : p*q ≤ B*D*(p+q+1) := by
      nlinarith only [Nat.mul_le_mul h₁ h₂,Nat.mul_le_mul_right (p*q) (show B*D+1 ≤ a^2 from h)]
    have h₄ := Nat.mul_le_mul_left (B*D) (show p+q+1 ≤ 2*q+1 by omega)
    have h₅ := Nat.mul_le_mul_right (2*q+1) (show B*D+1 ≤ a^2 from h)
    by_contra! hh
    have h₆ := Nat.mul_le_mul_right q (show 2*a^2+2 ≤ p by omega)
    nlinarith only [h₃,h₄,h₅,h₆,hh,hpq]
  · have h₃ : B*(p-1) ≤ a*q := by rw [Nat.mul_sub_left_distrib,mul_one];omega
    have h₄ : D*(q-1) ≤ a*p := by rw [Nat.mul_sub_left_distrib,mul_one];omega
    have h₅ := Nat.mul_le_mul h₃ h₄
    have h₆ := Nat.mul_le_mul_right ((p-1)*(q-1)) (show a^2+1 ≤ B*D from h)
    have h₇ : (a^2+1)*((p-1)*(q-1)) ≤ a^2*(p*q) := by nlinarith only [h₅,h₆]
    have he : (p-1)*(q-1)+p+q=p*q+1 := by
      nlinarith only [congrArg ((p-1)* ·) (Nat.sub_add_cancel (by omega : 1 ≤ q)),
        congrArg (· * q) (Nat.sub_add_cancel (by omega : 1 ≤ p)),
        Nat.sub_add_cancel (by omega : 1 ≤ p)]
    by_contra! hh
    have h₈ := Nat.mul_le_mul_right q (show 2*(a^2+1) ≤ p by omega)
    have h₉ := Nat.mul_le_mul_left (a^2+1) hpq
    nlinarith only [h₇,h₈,h₉,congrArg ((a^2+1)* ·) he]

theorem plain_bound (hp : p.Prime) (hq : q.Prime) (ho : Odd p) (ho' : Odd q)
    (hpq : p < q) (hc : ¬(2*(a*p*q)-1).Prime) (f : Plain a p q) (g : Plain a q p) :
    p ≤ 2*a^2+1 := by
  by_cases h : a < p
  · obtain ⟨i,j,l⟩ := simple_line hp ho hc f
    have he : a*q*p=a*p*q := by ring
    obtain ⟨k,t,r⟩ := simple_line hq ho' (by rw [he];exact hc) g
    apply separate hp.pos hpq.le _ l.within r.within
    exact fun he => l.no_divisor hp hq hpq.ne h ⟨_,he.symm⟩
  nlinarith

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

theorem Repeated.not_squarefree (h : Repeated n p) :
    ¬ Squarefree (2*n-1) ∨ ¬ Squarefree (2*n+1) := by
  obtain ⟨b,e,R,hb,he,_,_,_,hm⟩ := h
  have hd : b*b ∣ R*b^e := dvd_mul_of_dvd_right (by rw [←sq];exact pow_dvd_pow _ he) _
  rcases hm with h|h
  · left
    intro hs
    exact Nat.squarefree_iff_prime_squarefree.mp hs b hb
      (by rw [←h,Nat.add_sub_cancel];exact hd)
  · right
    intro hs
    exact Nat.squarefree_iff_prime_squarefree.mp hs b hb (by rw [←h];exact hd)

theorem repeated_required (hp : p.Prime) (hq : q.Prime) (ho : Odd p) (ho' : Odd q)
    (hpq : p < q) (hn : 1 < a*p*q) (hc : ¬(2*(a*p*q)-1).Prime)
    (hl : 2*a^2+1 < p) (hd : p*q ∣ sigma (2*(a*p*q)-1)*sigma (2*(a*p*q)+1)) :
    Repeated (a*p*q) p ∨ Repeated (a*p*q) q := by
  rcases select hn hp ((dvd_mul_right _ _).trans hd) with h|h
  · have he : a*q*p=a*p*q := by ring
    have ht := select (by rw [he];exact hn : 1 < a*q*p) hq
      (by rw [he];exact (dvd_mul_left _ _).trans hd)
    rw [he] at ht
    rcases ht with h'|h'
    · exact (hl.not_ge (plain_bound hp hq ho ho' hpq hc h h')).elim
    · exact .inr h'
  · exact .inl h

theorem squarefree (hp : p.Prime) (hq : q.Prime) (ho : Odd p) (ho' : Odd q)
    (hpq : p < q) (hn : 1 < a*p*q) (hl : 2*a^2+1 < p)
    (hs : Squarefree (2*(a*p*q)-1)) (ht : Squarefree (2*(a*p*q)+1))
    (hd : p*q ∣ sigma (2*(a*p*q)-1)*sigma (2*(a*p*q)+1)) :
    (2*(a*p*q)-1).Prime := by
  by_contra hc
  rcases repeated_required hp hq ho ho' hpq hn hc hl hd with h|h <;>
    exact (not_or.mpr ⟨not_not.mpr hs, not_not.mpr ht⟩) h.not_squarefree

end MO461219.Dual

namespace MO461219

theorem two_large_squarefree_original {a p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : 1 < a*p*q) (hl : 2*a^2+1 < p)
    (hs : Squarefree (2*(a*p*q)-1)) (ht : Squarefree (2*(a*p*q)+1))
    (h : Nat.totient (2*(a*p*q)^2) ∣ ∑ d ∈ (4*(a*p*q)^2-1).divisors, d) :
    (2*(a*p*q)-1).Prime := by
  change Nat.totient (2*(a*p*q)^2) ∣ sigma (4*(a*p*q)^2-1) at h
  have ha : 0 < a := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (by omega : 0 < a*p*q))
  have he : 2 < p := by nlinarith
  rw [totient_identity hn,sigma_identity hn] at h
  apply Dual.squarefree hp hq (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega))
    hpq hn hl hs ht
  exact (show p*q ∣ a*p*q by rw [mul_assoc];exact dvd_mul_left _ _).trans
    ((dvd_mul_right _ _).trans h)

end MO461219

theorem OMA.solution : OMA.R_mo_461219_R2_H2_R2.H3 := by
  intro a p q hp hq hpq hn hl hs ht h
  exact MO461219.two_large_squarefree_original hp hq hpq hn hl hs ht h
