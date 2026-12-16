/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DiophantineGraphHamiltonianObstruction

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Sanity Theorems for `DiophantineGraphHamiltonianObstruction` (`Challenge.lean`)

Named theorems only, with zero `sorry` and zero `native_decide`:
1. One canonical hypothesis-satisfiability witness (`∃ b₁, …, ∃ bₙ, True`) for every
   binder-bearing compared theorem in `Challenge.lean` (all 5 binder-bearing theorems;
   `no_hamiltonian_path_17_33_513` has zero outer binders).
2. Affirmative and negative definition tests exercising all 3 public definitions in
   `Challenge.lean` (`DiophEdge`, `IsHamiltonianPath`, `HasHamiltonianPath`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace DiophantineGraphHamiltonianObstruction.Sanity

/-! ## 1. Hypothesis-Satisfiability Witnesses for All 5 Binder-Bearing Compared Theorems -/

theorem diophEdge_mod_four_eight_nonvacuous :
    ∃ a b : ℕ, ∃ _ : DiophEdge a b, True :=
  ⟨1, 3, ⟨by decide, 2, by decide⟩, trivial⟩

theorem neighbors_of_pow_two_succ_succ_nonvacuous :
    ∃ p b : ℕ, ∃ _ : 2 ≤ p, ∃ _ : 1 ≤ b, ∃ _ : b ≤ 2 ^ (p + 2) + 1, True :=
  ⟨2, 3, by decide, by decide, by decide, trivial⟩

theorem odd_neighbors_of_prime_q_nonvacuous :
    ∃ p q b : ℕ, ∃ _ : 2 ≤ p, ∃ _ : Nat.Prime q,
      ∃ _ : q = 2 ^ p - 1 ∨ q = 2 ^ p + 3,
      ∃ _ : 1 ≤ b, ∃ _ : b ≤ 2 ^ (p + 2) + 1, ∃ _ : b % 2 = 1, True :=
  ⟨2, 3, 5, by decide, by norm_num, Or.inl rfl, by decide, by decide, rfl, trivial⟩

theorem no_hamiltonian_path_of_prime_pair_nonvacuous :
    ∃ p : ℕ, ∃ _ : 2 ≤ p, ∃ _ : Nat.Prime (2 ^ p - 1),
      ∃ _ : Nat.Prime (2 ^ p + 3), True :=
  ⟨2, by decide, by norm_num, by norm_num, trivial⟩

theorem exponent_prime_and_mod_twelve_nonvacuous :
    ∃ p : ℕ, ∃ _ : 3 < p, ∃ _ : Nat.Prime (2 ^ p - 1),
      ∃ _ : Nat.Prime (2 ^ p + 3), True :=
  ⟨7, by decide, by norm_num, by norm_num, trivial⟩

/-! ## 2. Affirmative and Negative Definition Tests (All 3 Public Definitions) -/

theorem diophEdge_pos : DiophEdge 1 3 := ⟨by decide, 2, by decide⟩

theorem diophEdge_neg : ¬ DiophEdge 1 2 := by
  rintro ⟨_, r, hr⟩
  have h1 : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

theorem isHamiltonianPath_pos : IsHamiltonianPath 1 (fun _ => 1) := by
  refine ⟨fun i j _ => Subsingleton.elim i j, fun _ => ⟨le_rfl, le_rfl⟩, fun i h => by omega⟩

theorem isHamiltonianPath_neg : ¬ IsHamiltonianPath 2 (fun _ => 1) := by
  rintro ⟨hinj, _, _⟩
  have h := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) rfl
  simp at h

theorem hasHamiltonianPath_pos : HasHamiltonianPath 1 :=
  ⟨fun _ => 1, isHamiltonianPath_pos⟩

theorem hasHamiltonianPath_neg : ¬ HasHamiltonianPath 2 := by
  rintro ⟨v, hinj, hrng, hedge⟩
  have h0 := hrng ⟨0, by decide⟩
  have h1 := hrng ⟨1, by decide⟩
  have hne : v ⟨0, by decide⟩ ≠ v ⟨1, by decide⟩ := fun h => by
    have := hinj h; simp at this
  have hed := hedge 0 (by decide)
  have hcases : (v ⟨0, by decide⟩ = 1 ∧ v ⟨1, by decide⟩ = 2) ∨
      (v ⟨0, by decide⟩ = 2 ∧ v ⟨1, by decide⟩ = 1) := by omega
  rcases hcases with ⟨h0e, h1e⟩ | ⟨h0e, h1e⟩
  · rw [h0e, h1e] at hed; exact diophEdge_neg hed
  · rw [h0e, h1e] at hed
    rcases hed with ⟨_, r, hr⟩
    have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega

end DiophantineGraphHamiltonianObstruction.Sanity
