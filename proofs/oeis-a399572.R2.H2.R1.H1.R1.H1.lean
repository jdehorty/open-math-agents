import OMAReductions.R_oeis_a399572_R2_H2_R1_H1_R1

/-!
Odd Padovan indices, with the first coordinate at most 300.
Uses @icypeppers' theorem norm_one_orbit in A399572.R2.
The related even projection was treated by @mjkang-estrella.
This certificate uses the same three modular tests for both odd projections.
-/

open OMA.S_oeis_a399572

private def survives (q v : ℕ) : Bool :=
  (List.range q).any (fun j => decide (2 * v % q = j * (j + 1) % q))

private theorem necessary {k v : ℕ} (h : 2 * v = k * (k + 1))
    (q : ℕ) (hq : 0 < q) : survives q v = true := by
  apply List.any_eq_true.mpr
  refine ⟨k % q, List.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
  simp only [decide_eq_true_eq, h]
  rw [Nat.mul_mod k (k + 1) q, Nat.mul_mod (k % q) (k % q + 1) q, Nat.mod_mod,
      Nat.add_mod k 1 q, Nat.add_mod (k % q) 1 q, Nat.mod_mod]

private theorem three_over (n : ℕ) :
    300 < padovan (27 + n) ∧ 300 < padovan (27 + n + 1) ∧
    300 < padovan (27 + n + 2) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change 300 < padovan (27 + n + 1) + padovan (27 + n)
    exact lt_of_lt_of_le ih.1 (Nat.le_add_left _ _)

private def oddValue (i : ℕ) : ℕ :=
  padovan (i+2)^2 + 2 * padovan i * padovan (i+1) + padovan (i+1)^2

private theorem certificate : ∀ i : Fin 27,
    survives 5 (oddValue i) = true → survives 13 (oddValue i) = true →
    survives 17 (oddValue i) = true →
    oddValue i = 0 ∨ oddValue i = 1 ∨ oddValue i = 21 ∨
    oddValue i = 351 ∨ oddValue i = 1081 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a399572_R2_H2_R1_H1_R1.H1 := by
  intro a b c k ha _ _ _ _ _ _ _ hnorm htri
  obtain ⟨j, rfl, rfl, rfl⟩ := OMA.R_oeis_a399572_R2.norm_one_orbit a b c hnorm
  have hj : j < 27 := by
    by_contra! hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (three_over d).1.not_ge ha
  change 2 * oddValue j = k * (k+1) at htri
  change oddValue j ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)
  have h := certificate ⟨j, hj⟩ (necessary htri 5 (by decide))
    (necessary htri 13 (by decide)) (necessary htri 17 (by decide))
  change oddValue j = 0 ∨ oddValue j = 1 ∨ oddValue j = 21 ∨
    oddValue j = 351 ∨ oddValue j = 1081 at h
  rcases h with h|h|h|h|h <;> simp [h]
