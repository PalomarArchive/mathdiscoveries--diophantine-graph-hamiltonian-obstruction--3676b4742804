/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Prime.Defs

/-!
# Core Definitions for `DiophantineGraphHamiltonianObstruction`

Matches `Challenge.lean` byte-for-byte. Generated and checked by AI systems.
-/

@[expose] public section

namespace DiophantineGraphHamiltonianObstruction

/-- Adjacency in the Diophantine graph `D_N`: distinct natural numbers `a, b` whose product
plus one is a perfect square. -/
def DiophEdge (a b : ℕ) : Prop :=
  a ≠ b ∧ ∃ r : ℕ, a * b + 1 = r * r

/-- A Hamiltonian path in `D_N`: an injective sequence `v : Fin N → ℕ` taking values in
`{1, ..., N}` (hence visiting each vertex in `{1, ..., N}` exactly once) such that
consecutive vertices are joined in `D_N`. -/
def IsHamiltonianPath (N : ℕ) (v : Fin N → ℕ) : Prop :=
  Function.Injective v ∧
  (∀ i : Fin N, 1 ≤ v i ∧ v i ≤ N) ∧
  (∀ (i : ℕ) (h : i + 1 < N),
    DiophEdge (v ⟨i, Nat.lt_of_succ_lt h⟩) (v ⟨i + 1, h⟩))

/-- Existence of a Hamiltonian path in the Diophantine graph `D_N`. -/
def HasHamiltonianPath (N : ℕ) : Prop :=
  ∃ v : Fin N → ℕ, IsHamiltonianPath N v

end DiophantineGraphHamiltonianObstruction
