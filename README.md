# Schinzel's Hypothesis H implies Erdős Problems #396 and #389 (Lean 4)

A Lean 4 / Mathlib formalization of the following **conditional** results.

Let `SchinzelHypothesisH` be the Schinzel–Sierpiński Hypothesis H (defined in
`Erdos389396/Erdos389Obstructions.lean`):

```lean
def SchinzelHypothesisH : Prop :=
  ∀ (fs : List (Polynomial ℤ)),
    (∀ P ∈ fs, Irreducible P ∧ 0 < P.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ ((p : ℤ) ∣ (fs.map (fun P => P.eval z)).prod)) →
    ∀ Z₀ : ℕ, ∃ z ≥ Z₀, ∀ P ∈ fs, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime
```

**This is not a proof of either problem.** Hypothesis H is itself an open conjecture. Both
Erdős problems remain open.

Hypothesis H is the conjecture of A. Schinzel and W. Sierpiński, *Sur certaines
hypothèses concernant les nombres premiers*, Acta Arithmetica 4 (1958), 185–208,
[doi:10.4064/aa-4-3-185-208](https://doi.org/10.4064/aa-4-3-185-208).

Priority of the implication “Hypothesis H ⇒ #396 and #389” is unknown; it is not
claimed as a first presentation. A literature search on 28 November 2026 covered
the discussion threads at [erdosproblems.com/389](https://www.erdosproblems.com/389)
and [erdosproblems.com/396](https://www.erdosproblems.com/396), Ulas (*Int. J. Number
Theory*, 2013, including the Schinzel appendix), the Plasma Erdős wiki at
[erdosproblems.ai](https://erdosproblems.ai), Balog–Wooley (1998), and web and arXiv
searches. No prior statement of that implication was found.

## Main theorems (namespace `Erdos389Proofs`)

| Theorem | File | Statement |
|---|---|---|
| `erdos_396_of_schinzel_H` | `Erdos396.lean` | `SchinzelHypothesisH → ∀ k N₀, ∃ n ≥ max N₀ (k+1), Nat.descFactorial n (k+1) ∣ Nat.centralBinom n` (infinitely many `n` for each `k`) |
| `erdos_396_of_schinzel_H_statement` | `Erdos396.lean` | `SchinzelHypothesisH → ∀ k : ℕ, ∃ n : ℕ, Nat.descFactorial n (k+1) ∣ Nat.centralBinom n`, i.e. exactly the statement of `Erdos396.erdos_396` |
| `erdos_389_of_schinzel_H` | `Erdos389Aurifeuillian.lean` | `SchinzelHypothesisH → ∀ n ≥ 1, ∀ k₀, ∃ k ≥ max k₀ 1, ∏ i ∈ range k, (n+i) ∣ ∏ i ∈ range k, (n+k+i)` (infinitely many `k` for each `n`) |
| `erdos_389_of_schinzel_H_statement` | `Erdos389Aurifeuillian.lean` | exactly the statement of `Erdos389.erdos_389`, under `SchinzelHypothesisH` |

Unconditional results proved along the way:

* `erdos_396_zero_through_two`: #396 has infinitely many solutions `n` for `k = 0, 1, 2`.
* `erdos_389_one_through_seven_infinitely_many`: #389 has infinitely many solutions `k` for each `1 ≤ n ≤ 7` (plus kernel-checked witnesses for `n ≤ 21`, see the paper). This range is far behind what has been computed elsewhere (see the discussion at erdosproblems.com/389); it is only here for completeness.
* `Erdos396.Witnesses.erdos_396_le_nine` (`Erdos396Witnesses.lean`): the exact statement of `Erdos396.erdos_396` for every `k ≤ 9`, by kernel-checked certificates (`decide +kernel`, no `native_decide`). The witnesses `n` for `k = 1..9` are the smallest ones and agree with `a(1)` through `a(9)` of [OEIS A375077](https://oeis.org/A375077), checked on 28 November 2026: `2, 2480, 8178, 45153, 3648841, 7979090, 101130029, 339949252, 1019547844`. The `k = 0` case uses the trivial witness `n = 2`, which is not an A375077 term (the sequence is indexed from 1). These values were already known computationally; the new part is only the Lean check. No witness for `k = 10` was found in this formalization's search up to 3·10⁹ (OEIS later records `a(10) = 17609764994`).
* `erdos_396_large_prime_barrier`: any solution `(k, n)` of #396 has `p² ≤ 2n` for every prime `p > 2k` dividing some `n - i`.

The reduction #396 ⇒ #389 is due to Terence Tao (see the discussion at
<https://www.erdosproblems.com/396>); here both are derived from one construction of long runs of
consecutive integers in the Pomerance–Ford–Konyagin set `{N : N ∣ C(2N, N)}` with prescribed
carry behaviour, built from Hypothesis H applied to a non-cyclotomic family of Aurifeuillian-type
polynomials (using exponents in the style of Balog–Wooley). The written proof is in
[`PAPER_389_396.md`](PAPER_389_396.md).

## Axioms

`CheckAxioms.lean` prints the axioms of every theorem above, and checks that the two `_statement`
theorems have exactly the types of the open statements in formal-conjectures. Output
(`axioms_output.txt`):

```
'Erdos389Proofs.erdos_396_of_schinzel_H' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos389Proofs.erdos_396_of_schinzel_H_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos389Proofs.erdos_389_of_schinzel_H' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos389Proofs.erdos_389_of_schinzel_H_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos389Proofs.erdos_396_zero_through_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos389Proofs.erdos_396_large_prime_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos389Proofs.erdos_389_one_through_seven_infinitely_many' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `native_decide`, no extra axioms.

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean toolchain (`leanprover/lean4:v4.35.0`)
and Mathlib (`v4.35.0`) are pinned by `lean-toolchain` and `lake-manifest.json`.

```
lake exe cache get      # optional: prebuilt Mathlib
lake build              # builds the 10 modules in Erdos389396/ (about 6 minutes on 2 threads after Mathlib)
lake env lean CheckAxioms.lean
```

The problem statements `Erdos389.erdos_389` and `Erdos396.erdos_396` are vendored from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Apache-2.0) under `FormalConjectures/`. Palomar requires Lean 4.35 or later, while that
package is still on Lean 4.33.1, so it is not a Lake dependency here. Last verified with a
clean `lake build` on Lean 4.35.0 and Mathlib v4.35.0.

## Layout

```
Erdos389396/Erdos389.lean               partial results and structural theory for #389
Erdos389396/Erdos389Pairs.lean          consecutive pairs in the set A; infinitely many solutions for n = 4, 5
Erdos389396/Erdos389Triples.lean        consecutive triples in A; infinitely many solutions for n = 6, 7
Erdos389396/Erdos389General.lean        general-n reductions, necessity of smooth runs
Erdos389396/Erdos389Obstructions.lean   SchinzelHypothesisH; obstructions to naive polynomial shapes
Erdos389396/Erdos389Schinzel.lean       Balog-Wooley cyclotomic families and Hypothesis H
Erdos389396/Erdos389Aurifeuillian.lean  non-cyclotomic Aurifeuillian family; Theorem A; #389 from H
Erdos389396/Erdos396Transfer.lean       small primes at the top of an Aurifeuillian run (transfer lemmas)
Erdos389396/Erdos396.lean               #396 from H; k = 0,1,2; large-prime barrier
Erdos389396/Erdos396Witnesses.lean      #396 for k <= 9 via kernel-checked certificates
```

## Provenance and license

Developed with substantial assistance from AI tools; every statement and proof here is checked by
the Lean kernel, but the prose in `PAPER_389_396.md` has not been refereed. Corrections welcome as
issues.

Apache License 2.0 (see `LICENSE`, `NOTICE`). The Lean files keep the license header of the
formal-conjectures project they were written against.


## Palomar submission layout

The repository root also contains the Palomar Challenge/Solution pair:

- `Challenge.lean` — the auditable statements (Hypothesis H is assumed; the Erdős problems are not claimed solved)
- `Solution.lean` — proofs of those statements, reducing to the modules above
- `comparator.json` — declarations compared by Palomar
- `formalization.yaml` — project metadata, including AI-assistance disclosure
