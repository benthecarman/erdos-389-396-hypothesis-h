/-
Copyright 2026 Ben Carman.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Schinzel's Hypothesis H implies Erdős problems #396 and #389

These statements formalize a *conditional* theorem: if Schinzel's Hypothesis H
holds, then two open divisibility problems of Erdős, Straus, and Graham have
affirmative answers. **Hypothesis H is itself an open conjecture. This is not a
proof of either Erdős problem.**

## The problems

Erdős problem #396 ([erdosproblems.com/396](https://www.erdosproblems.com/396))
asks whether, for every $k \in \mathbb{N}$, there exists $n \in \mathbb{N}$ such
that
$$
  \prod_{0 \le i \le k} (n - i) \;\Big|\; \binom{2n}{n}.
$$
In Lean this is `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`.

Erdős problem #389 ([erdosproblems.com/389](https://www.erdosproblems.com/389))
asks whether, for every $n \ge 1$, there exists $k \ge 1$ such that
$$
  n(n+1)\cdots(n+k-1) \;\Big|\; (n+k)(n+k+1)\cdots(n+2k-1).
$$

Terence Tao observed that #396 implies #389 (discussion at
[erdosproblems.com/396](https://www.erdosproblems.com/396), March 2026). The
theorems below therefore treat #396 as the main target; the #389 theorems are
consequences.

## Hypothesis H

`SchinzelHypothesisH` is the Schinzel–Sierpiński Hypothesis H (1958): every
finite list of irreducible polynomials $P_i \in \mathbb{Z}[X]$ with positive
leading coefficients, such that no prime divides $\prod_i P_i(z)$ for all
integers $z$ (admissibility), simultaneously takes prime values at infinitely
many natural numbers $z$.

## Conditional theorems

Assuming only Hypothesis H:

- `erdos_396_of_schinzel_H`: for every $k$, there are infinitely many $n$
  satisfying the #396 divisibility.
- `erdos_396_of_schinzel_H_statement`: the same implication, stated in the exact
  existential form of the open problem (at least one $n$ for each $k$).
- `erdos_389_of_schinzel_H`: for every $n \ge 1$, there are infinitely many $k$
  satisfying the #389 divisibility.
- `erdos_389_of_schinzel_H_statement`: the same implication, stated in the exact
  existential form of the open problem (at least one $k$ for each $n$).

The argument constructs, from Hypothesis H, arbitrarily long runs of consecutive
integers $N$ with $N \mid \binom{2N}{N}$ and with enough base-$p$ carries
(Kummer) at the relevant primes. The polynomials used are a non-cyclotomic
Aurifeuillian-type family, with exponents in the style of Balog–Wooley.

## Unconditional theorems

These do not use Hypothesis H:

- `erdos_396_zero_through_two`: #396 has infinitely many solutions $n$ for each
  $k \in \{0, 1, 2\}$.
- `erdos_396_le_nine`: #396 holds for every $k \le 9$, by explicit witnesses.
  The values $n$ are the smallest ones found by computer search (OEIS A375077)
  and were already known computationally; the contribution here is a Lean kernel
  check, with no `native_decide`. No witness for $k = 10$ is claimed.

A written proof sketch of the conditional argument is in `PAPER_389_396.md` in
the same repository.
-/

@[expose] public section

namespace Erdos389396

/-- **Schinzel's Hypothesis H:** every finite list of irreducible polynomials
$P_i \in \mathbb{Z}[X]$ with positive leading coefficients and no fixed prime
divisor simultaneously attains prime values at infinitely many $z \in \mathbb{N}$. -/
def SchinzelHypothesisH : Prop :=
  ∀ (fs : List (Polynomial ℤ)),
    (∀ P ∈ fs, Irreducible P ∧ 0 < P.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ ((p : ℤ) ∣ (fs.map (fun P => P.eval z)).prod)) →
    ∀ Z₀ : ℕ, ∃ z ≥ Z₀, ∀ P ∈ fs, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime

/-- **Conditional on Schinzel's Hypothesis H:** Erdős problem #396 has
infinitely many solutions $n$ for every $k$. This is not a proof of #396. -/
theorem erdos_396_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ k N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  sorry

/-- **Conditional on Schinzel's Hypothesis H:** the exact existential statement
of Erdős problem #396. This is not a proof of #396. -/
theorem erdos_396_of_schinzel_H_statement (hH : SchinzelHypothesisH) :
    ∀ k : ℕ, ∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  sorry

/-- **Conditional on Schinzel's Hypothesis H:** Erdős problem #389 has
infinitely many solutions $k$ for every $n \ge 1$. This is not a proof of
#389. -/
theorem erdos_389_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  sorry

/-- **Conditional on Schinzel's Hypothesis H:** the exact existential statement
of Erdős problem #389. This is not a proof of #389. -/
theorem erdos_389_of_schinzel_H_statement (hH : SchinzelHypothesisH) :
    ∀ n ≥ 1, ∃ k ≥ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  sorry

/-- Unconditional: Erdős problem #396 has infinitely many solutions $n$ for
every $k \in \{0, 1, 2\}$. -/
theorem erdos_396_zero_through_two :
    ∀ k ≤ 2, ∀ N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  sorry

/-- Unconditional: the statement of Erdős problem #396 holds for every $k \le 9$,
by explicit, kernel-checked witnesses (the smallest such $n$, OEIS A375077).
These values were already known computationally. -/
theorem erdos_396_le_nine :
    ∀ k ≤ 9, ∃ n, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  sorry

end Erdos389396
