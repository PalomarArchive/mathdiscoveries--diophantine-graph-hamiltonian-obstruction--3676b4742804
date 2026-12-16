/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DiophantineGraphHamiltonianObstruction.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Main Pure-Kernel Proofs for `DiophantineGraphHamiltonianObstruction`

Proves all 6 compared theorems of `Challenge.lean` via:
1. Elementary modular obstructions mod 4 and mod 8 (`diophEdge_mod_four_eight`);
2. Complete neighbor characterization of `x = 2^(p+2)` (`neighbors_of_pow_two_succ_succ`);
3. Complete odd-neighbor characterization of primes `q ∈ {2^p - 1, 2^p + 3}` (`odd_neighbors_of_prime_q`);
4. Doubled-cycle algebraic cut obstruction (`|L| = 2u`, `|H| = 2u - 2`, `2(|L| - |H|) = 4 > 3`)
   proving `no_hamiltonian_path_of_prime_pair`;
5. Companion exponent primality and mod-12 congruence (`exponent_prime_and_mod_twelve`);
6. Concrete instances at `p = 2, 3, 7` giving `N = 17, 33, 513` (`no_hamiltonian_path_17_33_513`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace DiophantineGraphHamiltonianObstruction

private lemma sq_mod_four (r : ℕ) : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [Nat.mul_mod, h] <;> decide

private lemma sq_mod_eight (r : ℕ) :
    (r * r) % 8 = 0 ∨ (r * r) % 8 = 1 ∨ (r * r) % 8 = 4 := by
  have hr : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨
      r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> rw [Nat.mul_mod, h] <;> decide

private lemma odd_sq_mod_eight {r : ℕ} (ho : r % 2 = 1) : (r * r) % 8 = 1 := by
  have hr : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  rcases hr with h | h | h | h <;> rw [Nat.mul_mod, h]

private lemma diophEdge_symm {a b : ℕ} (h : DiophEdge a b) : DiophEdge b a := by
  rcases h with ⟨hne, r, hr⟩
  exact ⟨hne.symm, r, by rw [mul_comm]; exact hr⟩

theorem diophEdge_mod_four_eight {a b : ℕ} (h : DiophEdge a b) :
    (a % 4 = 2 → b % 4 = 0) ∧
    (a % 2 = 1 → b % 2 = 0 → 8 ∣ b) ∧
    (a % 2 = 1 → b % 2 = 1 → (a % 4 = 1 ∧ b % 4 = 3) ∨ (a % 4 = 3 ∧ b % 4 = 1)) := by
  rcases h with ⟨_, r, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ha2
    have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hb4 with hb0 | hb1 | hb2 | hb3
    · exact hb0
    · exfalso
      have hmod4 : (a * b + 1) % 4 = 3 := by
        rw [Nat.add_mod, Nat.mul_mod, ha2, hb1]
      rw [hr] at hmod4
      have := sq_mod_four r
      omega
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l, b = 4 * l + 2 := ⟨b / 4, by omega⟩
      have hmod8 : ((4 * k + 2) * (4 * l + 2) + 1) % 8 = 5 := by
        have : (4 * k + 2) * (4 * l + 2) + 1 = 8 * (2 * k * l + k + l) + 5 := by ring
        rw [this]; omega
      rw [hr] at hmod8
      have := sq_mod_eight r
      omega
    · exfalso
      have hmod4 : (a * b + 1) % 4 = 3 := by
        rw [Nat.add_mod, Nat.mul_mod, ha2, hb3]
      rw [hr] at hmod4
      have := sq_mod_four r
      omega
  · intro haodd hbeven
    have hr_odd : r % 2 = 1 := by
      have hab : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hbeven]; simp
      have hrr : (r * r) % 2 = 1 := by rw [← hr]; omega
      by_contra hne
      have hre : r % 2 = 0 := by omega
      rw [Nat.mul_mod, hre] at hrr
      omega
    have hrr8 : (r * r) % 8 = 1 := odd_sq_mod_eight hr_odd
    have hab8 : (a * b) % 8 = 0 := by omega
    have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hb8 : b % 8 = 0 := by
      rw [Nat.mul_mod] at hab8
      rcases ha8 with h | h | h | h <;> rw [h] at hab8 <;> omega
    exact Nat.dvd_of_mod_eq_zero hb8
  · intro haodd hbodd
    have hr_even : r % 2 = 0 := by
      have hab : (a * b) % 2 = 1 := by rw [Nat.mul_mod, haodd, hbodd]
      have hrr : (r * r) % 2 = 0 := by rw [← hr]; omega
      by_contra hne
      have hro : r % 2 = 1 := by omega
      rw [Nat.mul_mod, hro] at hrr
      omega
    have hrr4 : (r * r) % 4 = 0 := by
      obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
      have : (2 * t) * (2 * t) = 4 * (t * t) := by ring
      rw [this]; omega
    have hab4 : (a * b) % 4 = 3 := by omega
    rw [Nat.mul_mod] at hab4
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
    · rw [ha1, hb1] at hab4; omega
    · exact Or.inl ⟨ha1, hb3⟩
    · exact Or.inr ⟨ha3, hb1⟩
    · rw [ha3, hb3] at hab4; omega

theorem neighbors_of_pow_two_succ_succ {p b : ℕ} (hp : 2 ≤ p)
    (hb1 : 1 ≤ b) (hbN : b ≤ 2 ^ (p + 2) + 1) :
    DiophEdge (2 ^ (p + 2)) b ↔
      b = 2 ^ p - 1 ∨ b = 2 ^ p + 1 ∨ b = 2 ^ (p + 2) - 2 := by
  set u := 2 ^ p with hu_def
  have hu4 : 4 ≤ u := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hx_eq : 2 ^ (p + 2) = 4 * u := by
    rw [hu_def, pow_add]; ring
  rw [hx_eq] at hbN ⊢
  constructor
  · rintro ⟨hne, r, hr⟩
    have hr_gt1 : 1 < r := by
      by_contra hle
      have : r * r ≤ 1 := by nlinarith
      nlinarith
    have hr_lt : r < 4 * u + 1 := by
      by_contra hge
      have : (4 * u + 1) * (4 * u + 1) ≤ r * r := by nlinarith
      nlinarith
    have hr_odd : r % 2 = 1 := by
      have hrr : (r * r) % 2 = 1 := by
        rw [← hr, show 4 * u * b + 1 = 2 * (2 * u * b) + 1 by ring]
        omega
      by_contra hne2
      have hre : r % 2 = 0 := by omega
      rw [Nat.mul_mod, hre] at hrr
      omega
    obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    have ht_pos : 1 ≤ t := by omega
    have ht_lt : t < 2 * u := by omega
    have hprod : u * b = t * (t + 1) := by
      have : 4 * (u * b) + 1 = 4 * (t * (t + 1)) + 1 := by linarith
      omega
    have hpow_dvd : u ∣ t ∨ u ∣ (t + 1) := by
      have hdvd : u ∣ t * (t + 1) := ⟨b, hprod.symm⟩
      by_cases ht_even : t % 2 = 0
      · left
        have hcop : Nat.Coprime u (t + 1) := by
          rw [hu_def]
          apply Nat.Coprime.pow_left
          exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
        exact hcop.dvd_of_dvd_mul_right hdvd
      · right
        have hcop : Nat.Coprime u t := by
          rw [hu_def]
          apply Nat.Coprime.pow_left
          exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
        exact hcop.dvd_of_dvd_mul_left hdvd
    rcases hpow_dvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : k = 1 := by nlinarith
      subst hk1
      have htu : t = u := by omega
      subst htu
      have hbu : b = u + 1 := by
        have : u * b = u * (u + 1) := hprod
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) this
      exact Or.inr (Or.inl hbu)
    · have hk_ge1 : 1 ≤ k := by nlinarith
      have hk_le2 : k ≤ 2 := by nlinarith
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · have htu : t = u - 1 := by omega
        have hbu : b = u - 1 := by
          have : u * b = u * (u - 1) := by
            rw [hprod, htu, Nat.sub_add_cancel (by omega : 1 ≤ u)]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) this
        exact Or.inl hbu
      · have htu : t = 2 * u - 1 := by omega
        have hbu : b = 4 * u - 2 := by
          have : u * b = u * (4 * u - 2) := by
            rw [hprod, htu, Nat.sub_add_cancel (by omega : 1 ≤ 2 * u)]
            have h1 : (2 * u - 1) * (2 * u) = u * (2 * (2 * u - 1)) := by ring
            rw [h1]
            congr 1; omega
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) this
        exact Or.inr (Or.inr hbu)
  · rintro (rfl | rfl | rfl)
    · refine ⟨by omega, 2 * u - 1, ?_⟩
      zify [show 1 ≤ u by omega, show 1 ≤ 2 * u by omega]
      ring
    · refine ⟨by omega, 2 * u + 1, ?_⟩
      ring
    · refine ⟨by omega, 4 * u - 1, ?_⟩
      zify [show 2 ≤ 4 * u by omega, show 1 ≤ 4 * u by omega]
      ring

theorem odd_neighbors_of_prime_q {p q b : ℕ} (hp : 2 ≤ p)
    (hq : Nat.Prime q) (hqv : q = 2 ^ p - 1 ∨ q = 2 ^ p + 3)
    (hb1 : 1 ≤ b) (hbN : b ≤ 2 ^ (p + 2) + 1) (hbodd : b % 2 = 1) :
    DiophEdge q b ↔ b = q - 2 ∨ b = q + 2 := by
  set u := 2 ^ p with hu_def
  have hu4 : 4 ≤ u := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hx_eq : 2 ^ (p + 2) = 4 * u := by rw [hu_def, pow_add]; ring
  rw [hx_eq] at hbN
  have hq3 : 3 ≤ q := by rcases hqv with rfl | rfl <;> omega
  have hq_lo : u - 1 ≤ q := by rcases hqv with rfl | rfl <;> omega
  have hq_odd : q % 2 = 1 := by
    have hu_even : u % 2 = 0 := by
      have : p = (p - 1) + 1 := by omega
      rw [hu_def, this, pow_succ]; omega
    rcases hqv with rfl | rfl <;> omega
  constructor
  · rintro ⟨hne, r, hr⟩
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have : r = 0 := by omega
      subst this; nlinarith
    have hr_even : r % 2 = 0 := by
      have hqb : (q * b) % 2 = 1 := by rw [Nat.mul_mod, hq_odd, hbodd]
      have hrr : (r * r) % 2 = 0 := by rw [← hr]; omega
      by_contra hne2
      have hro : r % 2 = 1 := by omega
      rw [Nat.mul_mod, hro] at hrr
      omega
    have hfac : q * b = (r - 1) * (r + 1) := by
      zify [hr_pos]
      have hrz : (q : ℤ) * (b : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
      linarith
    have hqdvd : q ∣ (r - 1) ∨ q ∣ (r + 1) := hq.dvd_mul.mp ⟨b, hfac.symm⟩
    rcases hqdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_odd : k % 2 = 1 := by
        have h1 : (r - 1) % 2 = 1 := by omega
        rw [hk, Nat.mul_mod, hq_odd] at h1
        omega
      have hk1 : k = 1 := by
        by_contra hne1
        have hk3 : 3 ≤ k := by omega
        have hr_sub : 3 * q ≤ r - 1 := by nlinarith
        have hr_ge : 3 * q + 1 ≤ r := by omega
        have hqb_ge : q * (9 * q + 6) ≤ q * b := by
          have : (3 * q + 1) * (3 * q + 1) ≤ r * r := by nlinarith
          nlinarith
        have hb_ge : 9 * q + 6 ≤ b := Nat.le_of_mul_le_mul_left hqb_ge (by omega)
        omega
      subst hk1
      have hr_eq : r = q + 1 := by omega
      have hb_eq : b = q + 2 := by
        have : q * b = q * (q + 2) := by rw [hfac, hr_eq, Nat.add_sub_cancel]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this
      exact Or.inr hb_eq
    · have hk_odd : k % 2 = 1 := by
        have h1 : (r + 1) % 2 = 1 := by omega
        rw [hk, Nat.mul_mod, hq_odd] at h1
        omega
      have hk1 : k = 1 := by
        by_contra hne1
        have hk3 : 3 ≤ k := by omega
        have hqk : 3 * q ≤ q * k := by nlinarith
        have hr_ge : 3 * q - 1 ≤ r := by omega
        have hqb_ge : q * (9 * q - 6) ≤ q * b := by
          have h1 : (3 * q - 1) * (3 * q - 1) ≤ r * r := Nat.mul_le_mul hr_ge hr_ge
          zify [show 1 ≤ 3 * q by omega, show 6 ≤ 9 * q by omega] at h1 ⊢
          have hrz : (q : ℤ) * (b : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
          nlinarith
        have hb_ge : 9 * q - 6 ≤ b := Nat.le_of_mul_le_mul_left hqb_ge (by omega)
        omega
      subst hk1
      have hr_eq : r = q - 1 := by omega
      have hb_eq : b = q - 2 := by
        have : q * b = q * (q - 2) := by
          zify [show 1 ≤ q by omega, show 2 ≤ q by omega]
          have hrz : (q : ℤ) * (b : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
          have hrq : (r : ℤ) = (q : ℤ) - 1 := by omega
          rw [hrq] at hrz
          linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this
      exact Or.inl hb_eq
  · rintro (rfl | rfl)
    · refine ⟨by omega, q - 1, ?_⟩
      zify [show 1 ≤ q by omega, show 2 ≤ q by omega]
      ring
    · refine ⟨by omega, q + 1, ?_⟩
      ring

private lemma card_filter_mod4 (u r : ℕ) (hr : 1 ≤ r) (hr4 : r ≤ 4) :
    ((Finset.Icc 1 (4 * u)).filter (fun n => n % 4 = r % 4)).card = u := by
  let f : ℕ → ℕ := fun k => 4 * k + r
  have himg : (Finset.range u).image f = (Finset.Icc 1 (4 * u)).filter (fun n => n % 4 = r % 4) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc, f]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨hn1, hn2⟩, hmod⟩
      refine ⟨(n - r) / 4, ?_, ?_⟩ <;> omega
  rw [← himg, Finset.card_image_of_injective]
  · exact Finset.card_range u
  · intro a b hab
    dsimp [f] at hab
    omega

private lemma crossing_edge_mem_allowed {p a b : ℕ} (hp : 2 ≤ p)
    (hp1 : Nat.Prime (2 ^ p - 1)) (hp2 : Nat.Prime (2 ^ p + 3))
    (ha1 : 1 ≤ a) (haN : a ≤ 2 ^ (p + 2) + 1)
    (hb1 : 1 ≤ b) (hbN : b ≤ 2 ^ (p + 2) + 1)
    (haL : (a ≤ 4 * 2 ^ p ∧ a % 4 = 2) ∨ (a ≠ 2 ^ p + 1 ∧ a % 4 = 1))
    (hbnotH : ¬ (b ≤ 4 * 2 ^ p ∧ b % 4 = 0 ∧ b ≠ 4 * 2 ^ p) ∧
              ¬ (b ≤ 4 * 2 ^ p ∧ b % 4 = 3 ∧ b ≠ 2 ^ p - 1 ∧ b ≠ 2 ^ p + 3))
    (hedge : DiophEdge a b) :
    (a = 4 * 2 ^ p - 2 ∧ b = 4 * 2 ^ p) ∨
    (a = 2 ^ p - 1 - 2 ∧ b = 2 ^ p - 1) ∨
    (a = 2 ^ p + 3 + 2 ∧ b = 2 ^ p + 3) := by
  have hu4 : 4 ≤ 2 ^ p :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hp)
  have hu_mod4 : 2 ^ p % 4 = 0 := by
    have : p = (p - 2) + 2 := by omega
    rw [this, pow_add]; omega
  have hpowx : 2 ^ (p + 2) = 4 * 2 ^ p := by rw [pow_add]; ring
  have hmod := diophEdge_mod_four_eight hedge
  rcases haL with ⟨_, ha2⟩ | ⟨ha_neS, ha1m⟩
  · have hb0 : b % 4 = 0 := hmod.1 ha2
    have hbx : b = 4 * 2 ^ p := by
      by_contra hnex
      exact hbnotH.1 ⟨by omega, hb0, hnex⟩
    subst hbx
    have hnbr_x := (neighbors_of_pow_two_succ_succ hp ha1 haN).mp
      (hpowx.symm ▸ diophEdge_symm hedge)
    rw [hpowx] at hnbr_x
    rcases hnbr_x with h1 | h2 | h3
    · omega
    · omega
    · exact Or.inl ⟨h3, rfl⟩
  · have hb_cases : b % 4 = 0 ∨ b % 4 = 3 := by
      by_cases hbe : b % 2 = 0
      · left; have h8 := hmod.2.1 (by omega) hbe; omega
      · right; have hodd := hmod.2.2 (by omega) (by omega); omega
    rcases hb_cases with hb0 | hb3
    · have hbx : b = 4 * 2 ^ p := by
        by_contra hnex
        exact hbnotH.1 ⟨by omega, hb0, hnex⟩
      subst hbx
      have hnbr_x := (neighbors_of_pow_two_succ_succ hp ha1 haN).mp
        (hpowx.symm ▸ diophEdge_symm hedge)
      rw [hpowx] at hnbr_x
      rcases hnbr_x with h1 | h2 | h3 <;> omega
    · have hbq : b = 2 ^ p - 1 ∨ b = 2 ^ p + 3 := by
        by_contra hneither
        exact hbnotH.2 ⟨by omega, hb3, fun h => hneither (Or.inl h), fun h => hneither (Or.inr h)⟩
      rcases hbq with rfl | rfl
      · have hnbr_q1 := (odd_neighbors_of_prime_q hp hp1 (Or.inl rfl) ha1 haN (by omega)).mp
          (diophEdge_symm hedge)
        rcases hnbr_q1 with h1 | h2
        · exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · omega
      · have hnbr_q2 := (odd_neighbors_of_prime_q hp hp2 (Or.inr rfl) ha1 haN (by omega)).mp
          (diophEdge_symm hedge)
        rcases hnbr_q2 with h1 | h2
        · omega
        · exact Or.inr (Or.inr ⟨h2, rfl⟩)

theorem no_hamiltonian_path_of_prime_pair {p : ℕ} (hp : 2 ≤ p)
    (hp1 : Nat.Prime (2 ^ p - 1)) (hp2 : Nat.Prime (2 ^ p + 3)) :
    ¬ HasHamiltonianPath (2 ^ (p + 2) + 1) := by
  rintro ⟨v0, hv0_inj, hv0_rng, hv0_edge⟩
  set u := 2 ^ p with hu_def
  have hu4 : 4 ≤ u := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hu_even : u % 2 = 0 := by
    have : p = (p - 1) + 1 := by omega
    rw [hu_def, this, pow_succ]; omega
  have hu_mod4 : u % 4 = 0 := by
    have : p = (p - 2) + 2 := by omega
    rw [hu_def, this, pow_add]; omega
  set x := 4 * u
  set N := 4 * u + 1
  set S := u + 1
  set q1 := u - 1
  set q2 := u + 3
  have hN_eq : 2 ^ (p + 2) + 1 = N := by
    dsimp [N]; rw [hu_def, pow_add]; ring
  let v : Fin N → ℕ := fun i => v0 ⟨i.val, hN_eq.symm ▸ i.isLt⟩
  have hv_inj : Function.Injective v := by
    intro i j hij
    have h0 := hv0_inj hij
    have hval := congrArg Fin.val h0
    exact Fin.ext hval
  have hv_rng : ∀ i : Fin N, 1 ≤ v i ∧ v i ≤ N := by
    intro i
    have h0 := hv0_rng ⟨i.val, hN_eq.symm ▸ i.isLt⟩
    exact ⟨h0.1, hN_eq ▸ h0.2⟩
  have hv_edge : ∀ i : ℕ, (h : i + 1 < N) →
      DiophEdge (v ⟨i, Nat.lt_of_succ_lt h⟩) (v ⟨i + 1, h⟩) := by
    intro i h
    exact hv0_edge i (hN_eq.symm ▸ h)
  -- Augmented cycle w : Fin (N + 1) → ℕ with w N = 0
  let w : Fin (N + 1) → ℕ := fun i =>
    if h : i.val < N then v ⟨i.val, h⟩ else 0
  have hw_inj : Function.Injective w := by
    intro i j hij
    dsimp [w] at hij
    by_cases hi : i.val < N <;> by_cases hj : j.val < N
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hidx := hv_inj hij
      have hval := congrArg Fin.val hidx
      exact Fin.ext hval
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := (hv_rng ⟨i.val, hi⟩).1
      omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := (hv_rng ⟨j.val, hj⟩).1
      omega
    · exact Fin.ext (by omega)
  have hw_lt : ∀ i : Fin (N + 1), w i < N + 1 := by
    intro i
    dsimp [w]
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceDIte]
      have := (hv_rng ⟨i.val, hi⟩).2
      omega
    · simp only [hi, ↓reduceDIte]; omega
  have hw_surj : ∀ y < N + 1, ∃ i : Fin (N + 1), w i = y := by
    have himg_sub : Finset.univ.image w ⊆ Finset.range (N + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (hw_lt i)
    have himg_card : (Finset.univ.image w).card = (Finset.range (N + 1)).card := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin, Finset.card_range]
    have himg_eq : Finset.univ.image w = Finset.range (N + 1) :=
      Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    intro y hy
    have hmem : y ∈ Finset.univ.image w := by rw [himg_eq]; exact Finset.mem_range.mpr hy
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  -- Neighbor maps on the augmented cycle Fin (N + 1)
  let next : Fin (N + 1) → Fin (N + 1) := fun i =>
    ⟨(i.val + 1) % (N + 1), Nat.mod_lt _ (by omega)⟩
  let prev : Fin (N + 1) → Fin (N + 1) := fun i =>
    ⟨(i.val + N) % (N + 1), Nat.mod_lt _ (by omega)⟩
  have hnext_inj : Function.Injective next := by
    intro i j hij
    have hval : (i.val + 1) % (N + 1) = (j.val + 1) % (N + 1) := congrArg Fin.val hij
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val = N <;> by_cases h2 : j.val = N <;> simp_all
    · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < N + 1)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < N + 1)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < N + 1),
          Nat.mod_eq_of_lt (by omega : j.val + 1 < N + 1)] at hval
      omega
  have hprev_inj : Function.Injective prev := by
    intro i j hij
    have hval : (i.val + N) % (N + 1) = (j.val + N) % (N + 1) := congrArg Fin.val hij
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0
    · omega
    · rw [h1, zero_add, Nat.mod_eq_of_lt (by omega : N < N + 1)] at hval
      have : (j.val + N) % (N + 1) = j.val - 1 := by
        have hsub : j.val + N = (j.val - 1) + (N + 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [h2, zero_add, Nat.mod_eq_of_lt (by omega : N < N + 1)] at hval
      have : (i.val + N) % (N + 1) = i.val - 1 := by
        have hsub : i.val + N = (i.val - 1) + (N + 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1' : (i.val + N) % (N + 1) = i.val - 1 := by
        have hsub : i.val + N = (i.val - 1) + (N + 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2' : (j.val + N) % (N + 1) = j.val - 1 := by
        have hsub : j.val + N = (j.val - 1) + (N + 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hnext_ne_prev : ∀ i : Fin (N + 1), next i ≠ prev i := by
    intro i h
    have hval : (i.val + 1) % (N + 1) = (i.val + N) % (N + 1) := congrArg Fin.val h
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0] at hval; simp only [zero_add] at hval
      rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1), Nat.mod_eq_of_lt (by omega : N < N + 1)] at hval
      omega
    · by_cases hN : i.val = N
      · rw [hN] at hval
        have h1 : (N + 1) % (N + 1) = 0 := Nat.mod_self _
        have h2 : (N + N) % (N + 1) = N - 1 := by
          have : N + N = (N - 1) + (N + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (i.val + 1) % (N + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (i.val + N) % (N + 1) = i.val - 1 := by
          have : i.val + N = (i.val - 1) + (N + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  have hnext_edge : ∀ i : Fin (N + 1), w i ≠ 0 → w (next i) ≠ 0 → DiophEdge (w i) (w (next i)) := by
    intro i hi1 hi2
    have hlt1 : i.val < N := by
      by_contra hge
      have : w i = 0 := by dsimp [w]; simp [hge]
      exact hi1 this
    have hlt2 : i.val + 1 < N := by
      by_contra hge
      have heq : i.val + 1 = N := by omega
      have hnxt : (next i).val = N := by
        dsimp [next]; rw [heq, Nat.mod_eq_of_lt (by omega)]
      have : w (next i) = 0 := by
        dsimp [w]; rw [hnxt]; simp
      exact hi2 this
    have hw1 : w i = v ⟨i.val, hlt1⟩ := by dsimp [w]; simp [hlt1]
    have hnxt_val : (next i).val = i.val + 1 := by
      dsimp [next]; exact Nat.mod_eq_of_lt (by omega)
    have hw2 : w (next i) = v ⟨i.val + 1, hlt2⟩ := by
      dsimp [w]; simp only [hnxt_val, hlt2, ↓reduceDIte]
    rw [hw1, hw2]
    exact hv_edge i.val hlt2
  have hprev_edge : ∀ i : Fin (N + 1), w i ≠ 0 → w (prev i) ≠ 0 → DiophEdge (w i) (w (prev i)) := by
    intro i hi1 hi2
    have hlt1 : i.val < N := by
      by_contra hge
      have : w i = 0 := by dsimp [w]; simp [hge]
      exact hi1 this
    have hpos1 : 0 < i.val := by
      by_contra h0
      have hi0 : i.val = 0 := by omega
      have hpr : (prev i).val = N := by
        dsimp [prev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have : w (prev i) = 0 := by
        dsimp [w]; rw [hpr]; simp
      exact hi2 this
    have hpr_val : (prev i).val = i.val - 1 := by
      dsimp [prev]
      have : i.val + N = (i.val - 1) + (N + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt_pr : i.val - 1 < N := by omega
    have hw1 : w i = v ⟨i.val, hlt1⟩ := by dsimp [w]; simp [hlt1]
    have hw2 : w (prev i) = v ⟨i.val - 1, hlt_pr⟩ := by
      dsimp [w]; simp only [hpr_val, hlt_pr, ↓reduceDIte]
    rw [hw1, hw2]
    have hstep : (i.val - 1) + 1 < N := by omega
    have hed := hv_edge (i.val - 1) hstep
    have hfi : (⟨(i.val - 1) + 1, hstep⟩ : Fin N) = ⟨i.val, hlt1⟩ := Fin.ext (by dsimp; omega)
    rw [hfi] at hed
    exact diophEdge_symm hed
  -- Define cut sets L and H inside {0, ..., N}
  let Tset : Finset ℕ := (Finset.Icc 1 (4 * u)).filter (fun n => n % 4 = 2)
  let Aset : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n % 4 = 1)
  let Zset : Finset ℕ := (Finset.Icc 1 (4 * u)).filter (fun n => n % 4 = 0)
  let Bset : Finset ℕ := (Finset.Icc 1 (4 * u)).filter (fun n => n % 4 = 3)
  let L : Finset ℕ := Tset ∪ Aset.erase S
  let H : Finset ℕ := insert 0 (Zset.erase x ∪ (Bset.erase q1).erase q2)
  have hT_card : Tset.card = u := card_filter_mod4 u 2 (by decide) (by decide)
  have hZ_card : Zset.card = u := card_filter_mod4 u 4 (by decide) (by decide)
  have hB_card : Bset.card = u := card_filter_mod4 u 3 (by decide) (by decide)
  have hA_eq : Aset = insert N ((Finset.Icc 1 (4 * u)).filter (fun n => n % 4 = 1)) := by
    ext n
    simp only [Aset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    omega
  have hA_card : Aset.card = u + 1 := by
    rw [hA_eq, Finset.card_insert_of_notMem]
    · rw [card_filter_mod4 u 1 (by decide) (by decide)]
    · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hS_mem : S ∈ Aset := by
    simp only [Aset, Finset.mem_filter, Finset.mem_Icc, S, N]; omega
  have hx_mem : x ∈ Zset := by
    simp only [Zset, Finset.mem_filter, Finset.mem_Icc, x]; omega
  have hq1_mem : q1 ∈ Bset := by
    simp only [Bset, Finset.mem_filter, Finset.mem_Icc, q1]; omega
  have hq2_mem : q2 ∈ Bset.erase q1 := by
    simp only [Finset.mem_erase, Bset, Finset.mem_filter, Finset.mem_Icc, q1, q2]; omega
  have hL_card : L.card = 2 * u := by
    have hdisj : Disjoint Tset (Aset.erase S) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Tset, Aset, Finset.mem_filter, Finset.mem_erase] at h1 h2
      omega
    rw [Finset.card_union_of_disjoint hdisj, hT_card, Finset.card_erase_of_mem hS_mem, hA_card]
    omega
  have hH_card : H.card = 2 * u - 2 := by
    have hdisjZB : Disjoint (Zset.erase x) ((Bset.erase q1).erase q2) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Zset, Bset, Finset.mem_filter, Finset.mem_erase] at h1 h2
      omega
    have h0_not : (0 : ℕ) ∉ Zset.erase x ∪ (Bset.erase q1).erase q2 := by
      simp only [Finset.mem_union, Finset.mem_erase, Zset, Bset, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisjZB,
      Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem hq2_mem,
      Finset.card_erase_of_mem hq1_mem, hZ_card, hB_card]
    omega
  -- Pull back L and H to Fin (N + 1) via bijective w
  let Lidx : Finset (Fin (N + 1)) := Finset.univ.filter (fun i => w i ∈ L)
  let Hidx : Finset (Fin (N + 1)) := Finset.univ.filter (fun i => w i ∈ H)
  have hL_sub : L ⊆ Finset.range (N + 1) := by
    intro n hn
    simp only [L, Tset, Aset, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_range, N] at hn ⊢
    omega
  have hH_sub : H ⊆ Finset.range (N + 1) := by
    intro n hn
    simp only [H, Zset, Bset, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, N] at hn ⊢
    omega
  have hLidx_card : Lidx.card = L.card := by
    have himg : Lidx.image w = L := by
      ext y
      simp only [Finset.mem_image, Lidx, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        obtain ⟨i, hi⟩ := hw_surj y (Finset.mem_range.mp (hL_sub hy))
        exact ⟨i, by rwa [hi], hi⟩
    rw [← himg, Finset.card_image_of_injective _ hw_inj]
  have hHidx_card : Hidx.card = H.card := by
    have himg : Hidx.image w = H := by
      ext y
      simp only [Finset.mem_image, Hidx, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        obtain ⟨i, hi⟩ := hw_surj y (Finset.mem_range.mp (hH_sub hy))
        exact ⟨i, by rwa [hi], hi⟩
    rw [← himg, Finset.card_image_of_injective _ hw_inj]
  -- Count directed cycle arcs out of Lidx
  let nbr : Bool → Fin (N + 1) → Fin (N + 1) := fun b i => if b then next i else prev i
  let Eout : Finset (Fin (N + 1) × Bool) := Lidx ×ˢ (Finset.univ : Finset Bool)
  let EinH : Finset (Fin (N + 1) × Bool) := Eout.filter (fun p => w (nbr p.2 p.1) ∈ H)
  let Ecross : Finset (Fin (N + 1) × Bool) := Eout.filter (fun p => w (nbr p.2 p.1) ∉ H)
  have hEout_card : Eout.card = 4 * u := by
    rw [Finset.card_product, hLidx_card, hL_card]
    simp; ring
  have hEout_split : Eout.card = EinH.card + Ecross.card := by
    have hdisj : Disjoint EinH Ecross := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [EinH, Ecross, Finset.mem_filter] at hp1 hp2
      exact hp2.2 hp1.2
    have hunion : EinH ∪ Ecross = Eout := by
      ext p
      simp only [Finset.mem_union, EinH, Ecross, Finset.mem_filter]
      by_cases h : w (nbr p.2 p.1) ∈ H <;> simp [h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hEinH_le : EinH.card ≤ 4 * u - 4 := by
    have hmap_le : EinH.card ≤ (Hidx ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (nbr p.2 p.1, p.2))
      · intro p hp
        simp only [Finset.mem_coe, EinH, Finset.mem_filter] at hp
        simp only [Finset.mem_coe, Finset.mem_product, Hidx, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        exact hp.2
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hnbr, hdir⟩
        have h1 : p1.2 = p2.2 := hdir
        rw [h1] at hnbr
        have hi : p1.1 = p2.1 := by
          cases hd : p2.2 <;> simp only [nbr, hd, ↓reduceIte] at hnbr
          · exact hprev_inj hnbr
          · exact hnext_inj hnbr
        exact Prod.ext hi h1
    rw [Finset.card_product, hHidx_card, hH_card] at hmap_le
    simp at hmap_le
    omega
  -- Every crossing arc (i, b) ∈ Ecross maps injectively into {(x-2, x), (q1-2, q1), (q2+2, q2)}
  let allowed : Finset (ℕ × ℕ) := {(x - 2, x), (q1 - 2, q1), (q2 + 2, q2)}
  have hEcross_le : Ecross.card ≤ 3 := by
    have hsub : Ecross.card ≤ allowed.card := by
      apply Finset.card_le_card_of_injOn (fun e => (w e.1, w (nbr e.2 e.1)))
      · intro e he
        dsimp only
        simp only [Finset.mem_coe, Ecross, Eout, Lidx, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, and_true] at he
        rcases he with ⟨haL, hbnotH⟩
        have ha_ne0 : w e.1 ≠ 0 := by
          simp only [L, Tset, Aset, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_Icc] at haL
          omega
        have hb_ne0 : w (nbr e.2 e.1) ≠ 0 := by
          intro hb0
          apply hbnotH
          rw [hb0]
          exact Finset.mem_insert_self 0 _
        have hedge : DiophEdge (w e.1) (w (nbr e.2 e.1)) := by
          cases hd : e.2 with
          | false =>
              simp only [nbr, hd, Bool.false_eq_true, ↓reduceIte] at hb_ne0 ⊢
              exact hprev_edge e.1 ha_ne0 hb_ne0
          | true =>
              simp only [nbr, hd, ↓reduceIte] at hb_ne0 ⊢
              exact hnext_edge e.1 ha_ne0 hb_ne0
        have ha_lt := hw_lt e.1
        have hb_lt := hw_lt (nbr e.2 e.1)
        have haL' : (w e.1 ≤ 4 * 2 ^ p ∧ w e.1 % 4 = 2) ∨
            (w e.1 ≠ 2 ^ p + 1 ∧ w e.1 % 4 = 1) := by
          simp only [L, Tset, Aset, S, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_Icc] at haL
          rcases haL with ⟨⟨_, hle⟩, h2⟩ | ⟨hne, _, h1⟩
          · exact Or.inl ⟨by rw [← hu_def]; exact hle, h2⟩
          · exact Or.inr ⟨by rw [← hu_def]; exact hne, h1⟩
        have hbnotH' :
            ¬ (w (nbr e.2 e.1) ≤ 4 * 2 ^ p ∧ w (nbr e.2 e.1) % 4 = 0 ∧ w (nbr e.2 e.1) ≠ 4 * 2 ^ p) ∧
            ¬ (w (nbr e.2 e.1) ≤ 4 * 2 ^ p ∧ w (nbr e.2 e.1) % 4 = 3 ∧
                w (nbr e.2 e.1) ≠ 2 ^ p - 1 ∧ w (nbr e.2 e.1) ≠ 2 ^ p + 3) := by
          constructor
          · rintro ⟨hle, h0, hne⟩
            apply hbnotH
            simp only [H, Zset, x, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
              Finset.mem_filter, Finset.mem_Icc]
            right; left
            exact ⟨by rw [hu_def]; exact hne, ⟨by omega, by rw [hu_def]; exact hle⟩, h0⟩
          · rintro ⟨hle, h3, hne1, hne2⟩
            apply hbnotH
            simp only [H, Bset, q1, q2, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
              Finset.mem_filter, Finset.mem_Icc]
            right; right
            exact ⟨by rw [hu_def]; exact hne2, by rw [hu_def]; exact hne1,
              ⟨by omega, by rw [hu_def]; exact hle⟩, h3⟩
        have hres := crossing_edge_mem_allowed hp hp1 hp2
          (by omega) (by rw [hN_eq]; omega) (by omega) (by rw [hN_eq]; omega)
          haL' hbnotH' hedge
        simp only [Finset.mem_coe, allowed, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          x, q1, q2, hu_def]
        exact hres
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        have hi : p1.1 = p2.1 := hw_inj heq.1
        have hnbr : nbr p1.2 p1.1 = nbr p2.2 p2.1 := hw_inj heq.2
        rw [hi] at hnbr
        have hdir : p1.2 = p2.2 := by
          cases hd1 : p1.2 <;> cases hd2 : p2.2
          · rfl
          · simp only [nbr, hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hnbr
            exact absurd hnbr.symm (hnext_ne_prev p2.1)
          · simp only [nbr, hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hnbr
            exact absurd hnbr (hnext_ne_prev p2.1)
          · rfl
        exact Prod.ext hi hdir
    have hall : allowed.card ≤ 3 := by
      dsimp [allowed]
      calc ({(x - 2, x), (q1 - 2, q1), (q2 + 2, q2)} : Finset (ℕ × ℕ)).card
          ≤ ({(q1 - 2, q1), (q2 + 2, q2)} : Finset (ℕ × ℕ)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({(q2 + 2, q2)} : Finset (ℕ × ℕ)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact le_trans hsub hall
  omega

private lemma pow_two_sub_one_dvd_mul (d k : ℕ) : (2 ^ d - 1) ∣ (2 ^ (d * k) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have h2 : 1 ≤ 2 ^ (d * k) := Nat.one_le_pow (d * k) 2 (by decide)
      have hsplit : 2 ^ (d * (k + 1)) - 1 =
          2 ^ d * (2 ^ (d * k) - 1) + (2 ^ d - 1) := by
        rw [Nat.mul_add, mul_one, pow_add, mul_comm (2 ^ (d * k)) (2 ^ d)]
        have h12 : 1 ≤ 2 ^ d * 2 ^ (d * k) := Nat.mul_pos h1 h2
        zify [h1, h2, h12]
        ring
      rw [hsplit]
      exact Nat.dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl

private lemma pow_two_mod_five (k : ℕ) : 2 ^ (4 * k + 1) % 5 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
      rw [this, pow_add, Nat.mul_mod, ih]
      decide

private lemma pow_two_mod_seven (k : ℕ) : 2 ^ (3 * k + 2) % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have : 3 * (k + 1) + 2 = (3 * k + 2) + 3 := by omega
      rw [this, pow_add, Nat.mul_mod, ih]
      decide

theorem exponent_prime_and_mod_twelve {p : ℕ} (hp : 3 < p)
    (hp1 : Nat.Prime (2 ^ p - 1)) (hp2 : Nat.Prime (2 ^ p + 3)) :
    Nat.Prime p ∧ p % 12 = 7 := by
  have hp_prime : Nat.Prime p := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun d hd2 hdlt hdvd => ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    have hsub_dvd : (2 ^ d - 1) ∣ (2 ^ p - 1) := by
      rw [hk]; exact pow_two_sub_one_dvd_mul d k
    have hgt1 : 1 < 2 ^ d - 1 := by
      have : 4 ≤ 2 ^ d := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
      omega
    have hlt : 2 ^ d - 1 < 2 ^ p - 1 := by
      have : 2 ^ d < 2 ^ p := Nat.pow_lt_pow_right (by decide) hdlt
      omega
    rcases hp1.eq_one_or_self_of_dvd _ hsub_dvd with h1 | h2 <;> omega
  have h2p_ge16 : 16 ≤ 2 ^ p := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  have hnot2 : p % 2 ≠ 0 := by
    intro h2
    rcases hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
  have hnot3 : p % 3 ≠ 0 := by
    intro h3
    rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
  have hmod4 : p % 4 = 3 := by
    by_contra hne
    have h1 : p % 4 = 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    have h5 : (2 ^ (4 * k + 1) + 3) % 5 = 0 := by
      rw [Nat.add_mod, pow_two_mod_five k]
    rcases hp2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5) with h | h <;> omega
  have hmod3 : p % 3 = 1 := by
    by_contra hne
    have h2 : p % 3 = 2 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
    have h7 : (2 ^ (3 * k + 2) + 3) % 7 = 0 := by
      rw [Nat.add_mod, pow_two_mod_seven k]
    rcases hp2.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h7) with h | h <;> omega
  exact ⟨hp_prime, by omega⟩

theorem no_hamiltonian_path_17_33_513 :
    ¬ HasHamiltonianPath 17 ∧ ¬ HasHamiltonianPath 33 ∧ ¬ HasHamiltonianPath 513 := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_hamiltonian_path_of_prime_pair (p := 2) (by decide) (by norm_num) (by norm_num)
  · exact no_hamiltonian_path_of_prime_pair (p := 3) (by decide) (by norm_num) (by norm_num)
  · exact no_hamiltonian_path_of_prime_pair (p := 7) (by decide) (by norm_num) (by norm_num)

end DiophantineGraphHamiltonianObstruction
