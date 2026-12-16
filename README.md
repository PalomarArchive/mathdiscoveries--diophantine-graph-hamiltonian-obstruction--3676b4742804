# No Hamiltonian Path in the Diophantine Graph `D_N` at `N = 2^(p+2) + 1` When `2^p - 1` and `2^p + 3` Are Both Prime

Lean 4.35 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/diophantine-graph-hamiltonian-obstruction
- **License:** Apache-2.0

## Scope and Coverage

This repository packages the `DiophantineGraphHamiltonianObstruction` Lean 4.35 + Mathlib library (`6` of `6` claims proved in pure-kernel Lean 4, `100.0%` coverage; `0` external barriers; zero `sorry` in `Solution.lean` and the audited proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the `6` Palomar Comparator `sorry` placeholders):

1. `diophEdge_mod_four_eight`: Modular obstructions modulo 4 and 8 on edges of `D_N`.
2. `neighbors_of_pow_two_succ_succ`: Complete neighbor list `{2^p - 1, 2^p + 1, 2^(p+2) - 2}` of `x = 2^(p+2)` in `D_{2^(p+2)+1}`.
3. `odd_neighbors_of_prime_q`: Complete odd neighbor list `{q - 2, q + 2}` of prime `q ∈ {2^p - 1, 2^p + 3}` in `D_{2^(p+2)+1}`.
4. `no_hamiltonian_path_of_prime_pair`: Main obstruction theorem proving `¬ HasHamiltonianPath (2^(p+2) + 1)` whenever `p ≥ 2` and both `2^p - 1` and `2^p + 3` are prime (proved via the doubled-cycle algebraic cut `|L| = 2u`, `|H| = 2u - 2`, `2(|L| - |H|) = 4 > 3`).
5. `exponent_prime_and_mod_twelve`: Companion theorem proving every `p > 3` with `2^p - 1` and `2^p + 3` prime satisfies `Nat.Prime p ∧ p % 12 = 7`.
6. `no_hamiltonian_path_17_33_513`: Concrete instances at `p = 2, 3, 7` giving `¬ HasHamiltonianPath 17 ∧ ¬ HasHamiltonianPath 33 ∧ ¬ HasHamiltonianPath 513`.

Theorem 4 is conditional on the prime pair. Whether infinitely many `p` satisfy that hypothesis is open and not claimed, and the converse is not claimed. Reading notes on the doubled-cycle cut conventions (`8Z` means the vertices divisible by `8` inside `Z`; the parity-switch count refers to edges of the path, not every edge of `D_N`) are documented in the remark following Theorem 4 of the companion preprint archived at https://mathdiscoveries.org/results/diophantine-graph-hamiltonian-obstruction.

## Prior Work and Antecedents

- **Batta, Hajdu, and Pongrácz**, *"On Diophantine graphs"* (`https://arxiv.org/abs/2410.20120`; open-access `arXiv:2410.20120v1` read in full; journal version J. Lond. Math. Soc. (2025), doi:10.1112/jlms.70163, not consulted). Section 6 exhibits explicit Hamiltonian paths for `N = 16 k^2`, states without a written proof that `D_17`, `D_32` and `D_33` have no Hamiltonian path, and poses Problem 6.1 on a threshold `N_0`. The `D_17` and `D_33` cases of `no_hamiltonian_path_17_33_513` are therefore their stated instances, here given a kernel-checked proof. The obstruction at `N = 2^(p+2) + 1` and `D_513` were not found in the searches logged.
- **Mathematics Stack Exchange Question 5090086** (`https://math.stackexchange.com/q/5090086`, *"Which $n$ admit a square-product necklace on $\{1,\dots,n\}$?"*, 2025; question and answer read, comments unread due to API robots restrictions): independently poses the same Hamiltonian-path question without citing `arXiv:2410.20120`; its answer gives explicit paths for `n = m^2 - 1 = 4j(j+1)` (odd `m = 2j+1`), and does not contain our obstruction at `N = 2^(p+2) + 1` or `D_513`.
- **A. Baker and H. Davenport** (1969), *"The equations $3x^2 - 2 = y^2$ and $8x^2 - 7 = z^2$"*, *Q. J. Math.* 20(1), 129–137; **A. Dujella** (2004), *"There are only finitely many Diophantine quintuples"*, *J. Reine Angew. Math.* 566, 183–214; **A. Dujella** (2008), *"On the number of Diophantine $m$-tuples"*, *Ramanujan J.* 15, 37–46; and **B. He, A. Togbé, and V. Ziegler** (2019), *"There is no Diophantine quintuple"*, *Trans. Amer. Math. Soc.* 371(9), 6665–6709: classical Diophantine $m$-tuple foundations underlying Diophantine graphs.
- **OEIS A221211** (Brad Clardy; `https://oeis.org/A221211`, cousin primes straddling a power of two; lists `3, 7, 13, 127`, conjectured finite) and **OEIS A000043** (OEIS Foundation Inc.; `https://oeis.org/A000043`, Mersenne exponents): arithmetic context for the qualifying prime pairs `(2^p - 1, 2^p + 3)`.

## Build and Check

```bash
lake build
lake env lean DiophantineGraphHamiltonianObstruction/Verify.lean
lake env lean DiophantineGraphHamiltonianObstruction/Sanity.lean
lake env leanchecker --fresh DiophantineGraphHamiltonianObstruction
# Palomar Comparator check (comparator.json binds Challenge.lean to Solution.lean):
# run the Palomar Comparator against comparator.json after building Solution.lean.
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
