/-
Copyright 2026 The Formal Conjectures Authors.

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

public import FormalConjecturesUtil
public import FormalConjectures.ErdosProblems.«389»
public import Erdos389396.Erdos389
public import Erdos389396.Erdos389Pairs
public import Erdos389396.Erdos389Triples
public import Erdos389396.Erdos389General

/-!
# Erdős Problem #389: Sharp Obstructions to Inductive & Multi-Variable Routes, and Conditional Results

This file formalizes sharp obstructions to both the isolated inductive step $L \to L + 1$
and multi-variable polynomial splitting families for Erdős Problem #389, together with clean
conditional theorems implying the full `Erdos389.erdos_389` statement and a machine-checked
kernel verification that $X^{165} + 1$ passes all cyclotomic carry conditions under
Schinzel's Hypothesis H.

## Main results

### Section 1: Obstructions to the isolated inductive step ($L \to L + 1$)
1. **`centralBinomDvdSet_upper_density_le` (Pomerance 2015):** For every $\varepsilon > 0$ and
   all sufficiently large $X$, `#(A ∩ [1, X]) ≤ (1 - log 2 + ε) * X`.
2. **`centralBinomDvdSet_density_lt_half`:** For all sufficiently large $X$,
   `2 * #(A ∩ [1, X]) < X`, ruling out any density-overlap / pigeonhole inductive step
   from $E_L \subseteq \mathcal{A}$ to $(E_L + L) \cap \mathcal{A} \neq \emptyset$.
3. **`exists_equidistributed_set_with_L_runs_no_L_succ_runs`:** For every $L \ge 1$, the
   explicit set $S_L = \mathbb{N} \setminus \{ (L + 1) k - \lfloor \sqrt{k} \rfloor : k \in \mathbb{N} \}$
   has positive lower density of $L$-runs, hits every arithmetic progression $a + q \mathbb{N}$
   infinitely often (zero congruence obstruction), yet contains zero $(L + 1)$-runs.
4. **`no_poly_lift_L_to_L_succ`:** No non-constant polynomial $f \in \mathbb{Q}[X]$ can have
   all $L + 1$ shifts $f(X) + j$ ($0 \le j \le L$) share roots exclusively from
   $\{0, -1, \dots, -(L - 1)\}$, ruling out polynomial root-reuse lifting from $L$ to $L + 1$.

### Section 2: Obstructions to multi-variable polynomial splitting
5. **`multivariate_two_linear_splits_is_univariate`:** If $f \in \mathbb{Q}[X_1, \dots, X_r]$
   splits completely into affine-linear factors at even two distinct constant shifts $f + c_1$
   and $f + c_2$ ($c_1 \neq c_2$), then $f$ depends only on a single linear form $\ell(\mathbf{x})$.
6. **`no_four_consecutive_split_multivariate_quadratics`:** No degree-2 polynomial in any
   number of variables $r \ge 1$ splits into affine-linear factors at 4 consecutive shifts.
7. **`no_four_consecutive_mixed_split_quadratic_in_y`:** For any $A, B, C \in \mathbb{Q}[X]$
   with $\deg A \ge 1$, the bivariate polynomial $N(X, Y) = A(X) Y^2 + B(X) Y + C(X)$ cannot
   have all 4 consecutive shifts split linearly in $Y$, nor can 3 shifts split linearly in $Y$
   while 1 shift factors in $X$ as $A(X) (Y^2 + b Y + c)$.

### Section 3: Balanced semiprime obstructions, conditional reductions, and `g = 165` carries
8. **`mem_centralBinomDvdSet_of_balanced_semiprime`**, **`no_even_balanced_semiprime`**,
   **`no_two_consecutive_balanced_semiprimes`**, and **`no_four_consecutive_semiprimes`:**
   Every odd balanced semiprime $p q$ ($3 p < 2 q < 4 p$) lies in $\mathcal{A}$, but no even
   integer is a balanced semiprime (ruling out any run of length $\ge 2$), and even without the
   balance condition no 4 consecutive natural numbers can all be semiprimes.
9. **`poly_neg_lc_base_carry_eventually`** and **`erdos_389_of_schinzel_H_carry_families`:**
   A negative leading coefficient in a polynomial remainder $N = A P^{k+1} + R$ guarantees a
   Kummer carry at prime $P(z)$ for all large $z$; under `SchinzelHypothesisH`, admissible
   carry-passing polynomial run families imply `Erdos389.erdos_389` for all $n \ge 1$.
10. **`cyclotomic_165_all_divisors_carry`** and **`schinzel_H_implies_165_centralBinomDvd`:**
    Pure kernel verification (no `native_decide`) that all 8 cyclotomic factors $\Phi_{2e}(X)$
    ($e \mid 165$) of $X^{165} + 1$ satisfy the negative-LC remainder condition, hence under
    Schinzel's Hypothesis H infinitely many $z$ satisfy $z^{165} + 1 \in \mathcal{A}$.
-/

@[expose] public section

namespace Erdos389Proofs

open Finset

/- ### Section 1: Obstructions to the isolated inductive step ($L \to L + 1$) -/

/-- Harmonic tail lower bound: $\sum_{j=0}^{m-1} \frac{1}{m + j + 1} \ge \log 2 - \frac{1}{m}$. -/
@[category API, AMS 11]
private lemma harmonic_half_tail_ge_log_two (m : ℕ) (hm : 1 ≤ m) :
    Real.log 2 - 1 / (m : ℝ) ≤ ∑ j ∈ Finset.range m, (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hterm : ∀ j ∈ Finset.range m,
      Real.log (((m + j + 2 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) ≤
        (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
    intro j _
    have hpos : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) := by positivity
    have hdiv_pos : (0 : ℝ) < ((m + j + 2 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hdiv_pos
    have hsub : ((m + j + 2 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ) - 1 =
        (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
      field_simp [hpos.ne']
      push_cast; ring
    linarith
  have hsum_ge : ∑ j ∈ Finset.range m,
      Real.log (((m + j + 2 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.range m, (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) :=
    Finset.sum_le_sum hterm
  have htel : ∑ j ∈ Finset.range m,
      Real.log (((m + j + 2 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) =
        Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hsplit : ∀ j ∈ Finset.range m,
        Real.log (((m + j + 2 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) =
          Real.log ((m + (j + 1) + 1 : ℕ) : ℝ) - Real.log ((m + j + 1 : ℕ) : ℝ) := by
      intro j _
      rw [Real.log_div (by positivity) (by positivity)]
      have heq : m + j + 2 = m + (j + 1) + 1 := by omega
      rw [heq]
    rw [Finset.sum_congr rfl hsplit,
      Finset.sum_range_sub (fun j => Real.log ((m + j + 1 : ℕ) : ℝ)) m]
    rw [Real.log_div (by positivity) (by positivity)]
    congr 2; push_cast; ring
  rw [htel] at hsum_ge
  have hlog2_diff : Real.log 2 - Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      1 / (m : ℝ) := by
    have hpos1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hrew : Real.log 2 - Real.log (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        Real.log ((2 * ((m + 1 : ℕ) : ℝ)) / ((2 * m + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div (by positivity) hpos1.ne', Real.log_mul (by norm_num) hpos2.ne',
        Real.log_div hpos1.ne' hpos2.ne']
      ring
    rw [hrew]
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) <
      (2 * ((m + 1 : ℕ) : ℝ)) / ((2 * m + 1 : ℕ) : ℝ) by positivity)
    have hsub : (2 * ((m + 1 : ℕ) : ℝ)) / ((2 * m + 1 : ℕ) : ℝ) - 1 =
        (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
      field_simp [hpos1.ne']; push_cast; ring
    have hcmp : (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
      apply one_div_le_one_div_of_le hm_pos
      exact_mod_cast (by omega : m ≤ 2 * m + 1)
    linarith
  linarith

/-- Lower bound on $\sum_{\sqrt{2X} < p \le X} \frac{1}{p}$ via $m$ geometric shells and
`mertens_first_bounds`: for every $m \ge 1$ and every $X \ge 2$,
$$\sum_{p \in (\sqrt{2X}, X]} \frac{1}{p} \ge \log 2 - \frac{1}{m} - \frac{15 m + 2}{\log X}.$$ -/
@[category API, AMS 11]
private lemma sum_inv_prime_sqrt_two_ge (m : ℕ) (hm : 1 ≤ m) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      Real.log 2 - 2 / (m : ℝ) ≤
        ∑ p ∈ (Nat.primesLE X).filter (fun p => 2 * X < p ^ 2), (1 : ℝ) / (p : ℝ) := by
  -- Use m log-equispaced shells from A₀ = ⌊X^(1/2 + 1/(4m))⌋ to X
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Choose X₀ large enough so log X > 40 * m^2 and (2X) < (X^(1/2 + 1/(8m)))^2
  -- Equivalently, choose X₀ such that for all X ≥ X₀:
  -- 1) X ≥ 16, 2) 1 / log X ≤ 1 / (20 * m^2), 3) 2 * X < (⌊X^(1/2 + 1/(4m))⌋)^2
  -- Even simpler: use shells t_j = ⌊(X : ℝ)^((m + j : ℝ) / (2 * m))⌋ starting from j = 0 at t_0 = Nat.sqrt (2 * X)!
  -- On each shell j ∈ {0, ..., m-1}: set L_j = max (Nat.sqrt (2 * X)) ⌊X^((m+j)/(2m))⌋, R_j = ⌊X^((m+j+1)/(2m))⌋
  -- Notice when X ≥ 4, for j = 0: Nat.sqrt (2 * X) ≤ √(2X), so log(Nat.sqrt (2*X)) ≤ (1/2) log X + log 2!
  -- Thus log R_0 - log L_0 ≥ (1/(2m)) log X - log 2 - 1!
  set K : ℕ := max (Nat.ceil (Real.exp (30 * (m : ℝ) ^ 2))) 100
  refine ⟨K, fun X hXK => ?_⟩
  have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hXK
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_ge : 30 * (m : ℝ) ^ 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (30 * (m : ℝ) ^ 2) ≤ (X : ℝ) := by
      have hceil : Real.exp (30 * (m : ℝ) ^ 2) ≤ (Nat.ceil (Real.exp (30 * (m : ℝ) ^ 2)) : ℝ) :=
        Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp (30 * (m : ℝ) ^ 2)) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) hXK)
      linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogX_pos : 0 < Real.log (X : ℝ) := by nlinarith
  -- Define shell endpoints a j for j = 0 .. m:
  -- a 0 = Nat.sqrt (2 * X), a j = ⌊(X : ℝ)^((m + j : ℝ) / (2 * m))⌋ for 1 ≤ j < m, a m = X
  let a : ℕ → ℕ := fun j =>
    if j = 0 then Nat.sqrt (2 * X)
    else if j = m then X
    else ⌊(X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ)))⌋₊
  have ha_ge1 : ∀ j ≤ m, 1 ≤ a j := by
    intro j hj
    dsimp only [a]
    split_ifs with h0 hm'
    · exact Nat.sqrt_pos.mpr (by omega)
    · omega
    · have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by positivity)
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
  have ha_le_X : ∀ j ≤ m, a j ≤ X := by
    intro j hj
    dsimp only [a]
    split_ifs with h0 hm'
    · by_contra hgt; push Not at hgt
      have hsq := Nat.sqrt_le (2 * X)
      nlinarith
    · exact le_refl X
    · have hexp : (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : m + j ≤ 2 * m)
      have hpow : (X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) ≤ (X : ℝ) := by
        calc (X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hexp
          _ = (X : ℝ) := Real.rpow_one _
      exact Nat.floor_le_of_le hpow
  -- Upper and lower bounds on Real.log (a j)
  have ha_log_hi : ∀ j ≤ m, Real.log (a j : ℝ) ≤
      (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) * Real.log (X : ℝ) + 1 := by
    intro j hj
    dsimp only [a]
    split_ifs with h0 hm'
    · rw [h0]
      have hsqN : Nat.sqrt (2 * X) ^ 2 ≤ 2 * X := by simpa [sq] using Nat.sqrt_le (2 * X)
      have hsq : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ^ 2 ≤ (2 * X : ℝ) := by exact_mod_cast hsqN
      have hlog : Real.log ((Nat.sqrt (2 * X) : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) / 2 := by
        have hpos : (0 : ℝ) < (Nat.sqrt (2 * X) : ℝ) := by
          exact_mod_cast Nat.sqrt_pos.mpr (by omega)
        have h1 := Real.log_le_log (pow_pos hpos 2) hsq
        rw [Real.log_pow] at h1; push_cast at h1; linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at hlog
      have hcoef : (((m + 0 : ℕ) : ℝ) / (2 * (m : ℝ))) = 1 / 2 := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hcoef]; linarith
    · rw [hm']
      have hcoef : (((m + m : ℕ) : ℝ) / (2 * (m : ℝ))) = 1 := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hcoef]; linarith
    · have hfl : (⌊(X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ)))⌋₊ : ℝ) ≤
          (X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) := Nat.floor_le (by positivity)
      have hpos : (0 : ℝ) < (⌊(X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ)))⌋₊ : ℝ) := by
        have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by positivity)
        exact_mod_cast Nat.floor_pos.mpr h1
      have h1 := Real.log_le_log hpos hfl
      rw [Real.log_rpow hX_pos] at h1
      linarith
  have ha_log_lo : ∀ j ≤ m, 1 ≤ j →
      (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) * Real.log (X : ℝ) - 1 ≤ Real.log (a j : ℝ) := by
    intro j hj hj1
    dsimp only [a]
    have hne0 : j ≠ 0 := by omega
    rw [if_neg hne0]
    split_ifs with hm'
    · rw [hm']
      have hcoef : (((m + m : ℕ) : ℝ) / (2 * (m : ℝ))) = 1 := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hcoef]; linarith
    · set y : ℝ := (X : ℝ) ^ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ)))
      have hy_ge2 : 2 ≤ y := by
        have hexp : (1 / 2 : ℝ) ≤ (((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : 1 * (2 * m) ≤ (m + j) * 2 := by omega
          exact_mod_cast this
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ y :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hexp
        have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have : Real.sqrt 4 ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ X))
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        linarith
      have hfl : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
        have hlt := Nat.lt_floor_add_one y
        linarith
      have hlog := Real.log_le_log (by linarith) hfl
      rw [Real.log_div (by linarith) (by norm_num), Real.log_rpow hX_pos] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
  have ha_mono : ∀ j < m, a j ≤ a (j + 1) := by
    intro j hj
    have hhi := ha_log_hi j (by omega)
    have hlo := ha_log_lo (j + 1) (by omega) (by omega)
    have hdiff : (((m + (j + 1) : ℕ) : ℝ) / (2 * (m : ℝ)) -
        ((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) * Real.log (X : ℝ) =
        Real.log (X : ℝ) / (2 * (m : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']; ring
    have hstep : 2 < Real.log (X : ℝ) / (2 * (m : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hlt : Real.log (a j : ℝ) < Real.log (a (j + 1) : ℝ) := by linarith
    have hltR : (a j : ℝ) < (a (j + 1) : ℝ) := by
      by_contra hle; push Not at hle
      exact not_lt.mpr (Real.log_le_log (by exact_mod_cast ha_ge1 (j + 1) (by omega)) hle) hlt
    exact_mod_cast hltR.le
  -- Define shell Finsets S j = {p ∈ primesLE X | a j < p ∧ p ≤ a (j + 1)}
  let S : ℕ → Finset ℕ := fun j =>
    (Nat.primesLE X).filter (fun p => a j < p ∧ p ≤ a (j + 1))
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) S := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    simp only [S, Finset.mem_filter] at hpi hpj
    have hmono_le : ∀ u v, u ≤ v → v ≤ m → a u ≤ a v := by
      intro u v huv hvm
      induction v with
      | zero =>
        have hu0 : u = 0 := by omega
        subst hu0
        exact le_refl _
      | succ v ih =>
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (ha_mono v (by omega))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hmono_le (i + 1) j (by omega) (by simp at hj; omega); omega
    · have := hmono_le (j + 1) i (by omega) (by simp at hi; omega); omega
  have hS_sub : (Finset.range m).biUnion S ⊆
      (Nat.primesLE X).filter (fun p => 2 * X < p ^ 2) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨j, hj, hpS⟩ := hp
    simp only [S, Finset.mem_filter] at hpS ⊢
    refine ⟨hpS.1, ?_⟩
    have h0j : a 0 ≤ a j := by
      clear hpS
      simp only [Finset.mem_range] at hj
      induction j with
      | zero => exact le_refl _
      | succ k ih =>
        exact le_trans (ih (by omega)) (ha_mono k (by omega))
    have ha0 : a 0 = Nat.sqrt (2 * X) := by dsimp only [a]; simp
    have hsqrt : Nat.sqrt (2 * X) < p := by omega
    have hlt := Nat.lt_succ_sqrt (2 * X)
    have hge : Nat.sqrt (2 * X) + 1 ≤ p := hsqrt
    have hsq := Nat.pow_le_pow_left hge 2
    nlinarith
  have hsum_ge_shells :
      ∑ j ∈ Finset.range m, ∑ p ∈ S j, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Nat.primesLE X).filter (fun p => 2 * X < p ^ 2), (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_biUnion hS_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
  -- Lower bound each shell using mertens_first_bounds
  have hshell_lo : ∀ j ∈ Finset.range m,
      (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) - 30 / Real.log (X : ℝ) ≤
        ∑ p ∈ S j, (1 : ℝ) / (p : ℝ) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have hlog_R : Real.log (a (j + 1) : ℝ) ≤
        (((m + j + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) * Real.log (X : ℝ) + 1 := ha_log_hi (j + 1) (by omega)
    have hlog_R_pos : 0 < Real.log (a (j + 1) : ℝ) := by
      have hlo := ha_log_lo (j + 1) (by omega) (by omega)
      have h1 : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤
          (((m + (j + 1) : ℕ) : ℝ) / (2 * (m : ℝ))) * Real.log (X : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlogX_pos.le
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : 1 * (2 * m) ≤ (m + (j + 1)) * 2 := by omega
        exact_mod_cast this
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have h1_le : ∑ p ∈ S j, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log (a (j + 1) : ℝ) * ∑ p ∈ S j, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      simp only [S, Finset.mem_filter] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have := ha_ge1 j (by omega); exact_mod_cast (by omega : 0 < p)
      have hlp : Real.log (p : ℝ) ≤ Real.log (a (j + 1) : ℝ) :=
        Real.log_le_log hp_pos (by exact_mod_cast hp.2.2)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hlp hp_pos.le
    -- Relate S j to primesLE (a (j+1)) \ primesLE (a j)
    have hS_eq : S j = Nat.primesLE (a (j + 1)) \ Nat.primesLE (a j) := by
      ext p
      simp only [S, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_sdiff]
      have ha_le1 := ha_le_X (j + 1) (by omega)
      constructor
      · rintro ⟨⟨_, hp⟩, hlo, hhi⟩
        exact ⟨⟨by omega, hp⟩, fun ⟨hlt, _⟩ => by omega⟩
      · rintro ⟨⟨hlt, hp⟩, hnot⟩
        refine ⟨⟨by omega, hp⟩, ?_, by omega⟩
        by_contra hle; exact hnot ⟨by omega, hp⟩
    have hsub_pr : Nat.primesLE (a j) ⊆ Nat.primesLE (a (j + 1)) := by
      intro p hp
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      have := ha_mono j hj
      exact ⟨by omega, hp.2⟩
    have hm1 := (mertens_first_bounds (ha_ge1 (j + 1) (by omega))).1
    have hm2 := (mertens_first_bounds (ha_ge1 j (by omega))).2
    have hsum_sdiff : ∑ p ∈ S j, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE (a (j + 1)), Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE (a j), Real.log (p : ℝ) / (p : ℝ)) := by
      rw [hS_eq, Finset.sum_sdiff_eq_sub hsub_pr]
    have hlog_lo_diff : Real.log (X : ℝ) / (2 * (m : ℝ)) - 14 ≤
        ∑ p ∈ S j, Real.log (p : ℝ) / (p : ℝ) := by
      have hlo_R := ha_log_lo (j + 1) (by omega) (by omega)
      have hhi_L := ha_log_hi j (by omega)
      have hdiff : (((m + (j + 1) : ℕ) : ℝ) / (2 * (m : ℝ)) -
          ((m + j : ℕ) : ℝ) / (2 * (m : ℝ))) * Real.log (X : ℝ) =
          Real.log (X : ℝ) / (2 * (m : ℝ)) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have hdiv_ge : (Real.log (X : ℝ) / (2 * (m : ℝ)) - 14) / Real.log (a (j + 1) : ℝ) ≤
        ∑ p ∈ S j, (1 : ℝ) / (p : ℝ) := by
      rw [div_le_iff₀ hlog_R_pos]; linarith
    set c : ℝ := (((m + j + 1 : ℕ) : ℝ) / (2 * (m : ℝ)))
    have hc_ge : (1 / 2 : ℝ) ≤ c := by
      dsimp only [c]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 1 * (2 * m) ≤ (m + j + 1) * 2 := by omega
      exact_mod_cast this
    have hnum_pos : 0 ≤ Real.log (X : ℝ) / (2 * (m : ℝ)) - 14 := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : 15 * (2 * (m : ℝ)) ≤ Real.log (X : ℝ) := by nlinarith
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    have hden_le : Real.log (a (j + 1) : ℝ) ≤ c * Real.log (X : ℝ) + 1 := hlog_R
    have hstep1 : (Real.log (X : ℝ) / (2 * (m : ℝ)) - 14) / (c * Real.log (X : ℝ) + 1) ≤
        (Real.log (X : ℝ) / (2 * (m : ℝ)) - 14) / Real.log (a (j + 1) : ℝ) :=
      div_le_div_of_nonneg_left hnum_pos hlog_R_pos hden_le
    have hstep2 : (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) - 30 / Real.log (X : ℝ) ≤
        (Real.log (X : ℝ) / (2 * (m : ℝ)) - 14) / (c * Real.log (X : ℝ) + 1) := by
      have hc_pos : 0 < c := by linarith
      have hden_pos : 0 < c * Real.log (X : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hden_pos]
      have hcm : (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) * (c * Real.log (X : ℝ)) =
          Real.log (X : ℝ) / (2 * (m : ℝ)) := by
        dsimp only [c]
        have hpos_mj : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) := by positivity
        field_simp [hpos_mj.ne', hm_pos.ne']
      have h30 : (30 / Real.log (X : ℝ)) * (c * Real.log (X : ℝ)) = 30 * c := by
        field_simp [hlogX_pos.ne']
      have h1_le : (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ m + j + 1)
      have h30_pos : 0 ≤ 30 / Real.log (X : ℝ) := by positivity
      have hexp : ((1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) - 30 / Real.log (X : ℝ)) * (c * Real.log (X : ℝ) + 1) =
          (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) * (c * Real.log (X : ℝ)) +
          (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ) -
          (30 / Real.log (X : ℝ)) * (c * Real.log (X : ℝ)) - 30 / Real.log (X : ℝ) := by ring
      rw [hexp, hcm, h30]
      linarith
    linarith
  have hsum_shells :
      (∑ j ∈ Finset.range m, (1 : ℝ) / ((m + j + 1 : ℕ) : ℝ)) - (m : ℝ) * (30 / Real.log (X : ℝ)) ≤
        ∑ j ∈ Finset.range m, ∑ p ∈ S j, (1 : ℝ) / (p : ℝ) := by
    have h1 := Finset.sum_le_sum hshell_lo
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  have htail := harmonic_half_tail_ge_log_two m hm
  have herr : (m : ℝ) * (30 / Real.log (X : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ hlogX_pos hm_pos]
    nlinarith
  have h2m : Real.log 2 - 2 / (m : ℝ) = Real.log 2 - 1 / (m : ℝ) - 1 / (m : ℝ) := by ring
  linarith

open scoped Classical in
/-- **Pomerance's Upper Density Bound (2015):** the upper asymptotic density of
$\mathcal{A} = \{ N \ge 1 : N \mid \binom{2N}{N} \}$ is at most $1 - \log 2 \approx 0.30685$. -/
@[category research solved, AMS 11]
theorem centralBinomDvdSet_upper_density_le (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Icc 1 X).filter (· ∈ CentralBinomDvdSet)).card : ℝ) ≤
        (1 - Real.log 2 + ε) * (X : ℝ) := by
  -- Choose m so 3 / m ≤ ε / 2
  set m : ℕ := max (Nat.ceil (6 / ε)) 2
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hshells : ∃ X₁ : ℕ, ∀ X ≥ X₁,
      Real.log 2 - 2 / (m : ℝ) ≤
        ∑ p ∈ (Nat.primesLE X).filter (fun p => 2 * X < p ^ 2), (1 : ℝ) / (p : ℝ) :=
    sum_inv_prime_sqrt_two_ge m hm1
  obtain ⟨X₁, hX₁⟩ := hshells
  -- Also choose X₂ so π(X) / X ≤ ε / 2
  set X₂ : ℕ := max (Nat.ceil (Real.exp (20 / ε))) (max X₁ 100)
  refine ⟨X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX100 : 100 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  -- Partition [1, X] \ A: every multiple k * p ≤ X of a prime p with 2 * X < p^2 is NOT in A!
  let Pbig := (Nat.primesLE X).filter (fun p => 2 * X < p ^ 2)
  let mults : ℕ → Finset ℕ := fun p => (Finset.Icc 1 (X / p)).image (fun k => k * p)
  have hmults_disj : Set.PairwiseDisjoint (↑Pbig : Set ℕ) mults := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro N hNp hNq
    simp only [mults, Finset.mem_image, Finset.mem_Icc] at hNp hNq
    obtain ⟨k₁, ⟨hk1_lo, hk1_hi⟩, rfl⟩ := hNp
    obtain ⟨k₂, ⟨hk2_lo, hk2_hi⟩, heq⟩ := hNq
    simp only [Finset.mem_coe, Pbig, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_filter] at hp hq
    have hp_dvd : p ∣ k₁ * p := dvd_mul_left p k₁
    have hq_dvd : q ∣ k₁ * p := heq ▸ dvd_mul_left q k₂
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.1.2 hq.1.2).mpr hpq
    have hpq_dvd : p * q ∣ k₁ * p := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
    have hpos : 0 < k₁ * p := Nat.mul_pos (by omega) hp.1.2.pos
    have hle : p * q ≤ k₁ * p := Nat.le_of_dvd hpos hpq_dvd
    have hk1_le : k₁ * p ≤ X := Nat.mul_le_of_le_div p k₁ X hk1_hi
    have hsq : 2 * X < p * q := by nlinarith [hp.2, hq.2]
    omega
  have hmults_sub : Pbig.biUnion mults ⊆ (Finset.Icc 1 X).filter (· ∉ CentralBinomDvdSet) := by
    intro N hN
    rw [Finset.mem_biUnion] at hN
    obtain ⟨p, hp, hNp⟩ := hN
    simp only [mults, Finset.mem_image, Finset.mem_Icc] at hNp
    obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hNp
    simp only [Pbig, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_filter] at hp
    have hleX : k * p ≤ X := Nat.mul_le_of_le_div p k X hk2
    have hge1 : 1 ≤ k * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (by omega) hp.1.2.pos).ne'
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hge1, hleX⟩, fun hA => ?_⟩
    have hsq := centralBinomDvdSet_prime_sq_le hA hp.1.2 (dvd_mul_left p k)
    omega
  have hcard_mults : ∀ p ∈ Pbig, (mults p).card = X / p := by
    intro p hp
    simp only [Pbig, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_filter] at hp
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ hp.1.2.pos.ne'), Nat.card_Icc,
      Nat.add_sub_cancel]
  have hcompl_card : ∑ p ∈ Pbig, X / p ≤ ((Finset.Icc 1 X).filter (· ∉ CentralBinomDvdSet)).card := by
    calc ∑ p ∈ Pbig, X / p = ∑ p ∈ Pbig, (mults p).card :=
          Finset.sum_congr rfl (fun p hp => (hcard_mults p hp).symm)
      _ = (Pbig.biUnion mults).card := (Finset.card_biUnion hmults_disj).symm
      _ ≤ ((Finset.Icc 1 X).filter (· ∉ CentralBinomDvdSet)).card := Finset.card_le_card hmults_sub
  have hsplit : ((Finset.Icc 1 X).filter (· ∈ CentralBinomDvdSet)).card +
      ((Finset.Icc 1 X).filter (· ∉ CentralBinomDvdSet)).card = X := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X)
      (p := fun n => n ∈ CentralBinomDvdSet)
    simpa [Nat.card_Icc] using this
  -- Convert ∑ X / p ≥ X * ∑ 1/p - π(X)
  have hfloor_sum : (X : ℝ) * (∑ p ∈ Pbig, (1 : ℝ) / (p : ℝ)) - ((Nat.primesLE X).card : ℝ) ≤
      (∑ p ∈ Pbig, X / p : ℕ) := by
    push_cast
    rw [Finset.mul_sum]
    have h1 : ∑ p ∈ Pbig, ((X : ℝ) / (p : ℝ) - 1) ≤ ∑ p ∈ Pbig, ((X / p : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [Pbig, Nat.primesLE, Nat.mem_primesBelow, Finset.mem_filter] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.pos
      have hdiv := Nat.div_add_mod X p
      have hmodN : X % p < p := Nat.mod_lt X hp.1.2.pos
      have hmod : ((X % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmodN
      have heq : (X : ℝ) = (p : ℝ) * ((X / p : ℕ) : ℝ) + ((X % p : ℕ) : ℝ) := by
        exact_mod_cast hdiv.symm
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; nlinarith
    have h2 : ∑ p ∈ Pbig, ((X : ℝ) / (p : ℝ) - 1) =
        (∑ p ∈ Pbig, (X : ℝ) * ((1 : ℝ) / (p : ℝ))) - (Pbig.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; apply Finset.sum_congr rfl; intro p _; ring
    have hcard_le : (Pbig.card : ℝ) ≤ ((Nat.primesLE X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  have hpi : ((Nat.primesLE X).card : ℝ) ≤ (ε / 2) * (X : ℝ) := by
    have hpi_le := primesLE_card_le (by omega : 2 ≤ X)
    have hlogX_ge : 20 / ε ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp (20 / ε) ≤ (X : ℝ) := by
        have hc : Real.exp (20 / ε) ≤ (Nat.ceil (Real.exp (20 / ε)) : ℝ) := Nat.le_ceil _
        have hle : (Nat.ceil (Real.exp (20 / ε)) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast (le_trans (le_max_left _ _) hX)
        linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlogX_pos : 0 < Real.log (X : ℝ) := by
      have : 0 < 20 / ε := by positivity
      linarith
    have hterm2 : 4 * (X : ℝ) / Real.log (X : ℝ) ≤ (ε / 5) * (X : ℝ) := by
      rw [div_le_iff₀ hlogX_pos]
      have h1 : 4 ≤ (ε / 5) * Real.log (X : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogX_ge (by positivity : 0 ≤ ε / 5)
        have hsimp : (ε / 5) * (20 / ε) = 4 := by field_simp [hε.ne']; ring
        linarith
      nlinarith
    have hterm1 : Real.sqrt (X : ℝ) ≤ (ε / 5) * (X : ℝ) := by
      have hlog_le_sqrt : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)
        rw [Real.log_sqrt hX_pos.le] at h; linarith
      have hsqrt_ge : 10 / ε ≤ Real.sqrt (X : ℝ) := by
        have h20 : 20 / ε = 2 * (10 / ε) := by ring
        linarith
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have h1 : (10 / ε) * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        have hnn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
        nlinarith
      have h2 : 10 * Real.sqrt (X : ℝ) ≤ ε * (X : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hε.le
        have hsimp : ε * ((10 / ε) * Real.sqrt (X : ℝ)) = 10 * Real.sqrt (X : ℝ) := by
          field_simp [hε.ne']
        linarith
      linarith
    have hεX : 0 ≤ ε * (X : ℝ) := by positivity
    linarith
  have hm_bound : 2 / (m : ℝ) ≤ ε / 2 := by
    have h1 : 6 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _)
    rw [div_le_iff₀ hm_pos]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 2)
    have hsimp : (ε / 2) * (6 / ε) = 3 := by field_simp [hε.ne']; ring
    linarith
  have hrec := hX₁ X hX1
  have hcompl_R : (∑ p ∈ Pbig, X / p : ℕ) ≤
      (((Finset.Icc 1 X).filter (· ∉ CentralBinomDvdSet)).card : ℝ) := by exact_mod_cast hcompl_card
  have hsplit_R : (((Finset.Icc 1 X).filter (· ∈ CentralBinomDvdSet)).card : ℝ) +
      (((Finset.Icc 1 X).filter (· ∉ CentralBinomDvdSet)).card : ℝ) = (X : ℝ) := by
    exact_mod_cast hsplit
  nlinarith

open scoped Classical in
/-- **Density-overlap barrier for Front 1:** for all sufficiently large $X$, strictly fewer than
half of the integers in $[1, X]$ lie in $\mathcal{A}$ (since $1 - \log 2 < 0.31 < 1/2$).
Hence no pigeonhole or density-overlap argument can force $(E_L + L) \cap \mathcal{A} \neq \emptyset$
from a positive-density set $E_L \subseteq \mathcal{A}$ of $L$-runs. -/
@[category research solved, AMS 11]
theorem centralBinomDvdSet_density_lt_half :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      2 * ((Finset.Icc 1 X).filter (· ∈ CentralBinomDvdSet)).card < X := by
  have hlog2_gt : (3 / 5 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  obtain ⟨X₀, hX₀⟩ := centralBinomDvdSet_upper_density_le (1 / 20) (by norm_num)
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have h := hX₀ X hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlt : 2 * (((Finset.Icc 1 X).filter (· ∈ CentralBinomDvdSet)).card : ℝ) < (X : ℝ) := by
    nlinarith
  exact_mod_cast hlt

open scoped Classical in
/-- **Sharp counterexample to any purely density / congruence-equidistribution inductive step:**
for every $L \ge 1$, the explicit set
$$S_L = \mathbb{N} \setminus \big\{ (L + 1) k - \lfloor \sqrt{k} \rfloor : k \in \mathbb{N} \big\}$$
has positive lower density of $L$-runs, hits every arithmetic progression $a + q \mathbb{N}$
infinitely often (zero local congruence obstruction), yet contains zero $(L + 1)$-runs. -/
@[category research solved, AMS 11]
theorem exists_equidistributed_set_with_L_runs_no_L_succ_runs (L : ℕ) (hL : 1 ≤ L) :
    ∃ S : Set ℕ,
      (∀ N : ℕ, ¬ ∀ j < L + 1, N + j ∈ S) ∧
      (∃ X₀ : ℕ, ∀ X ≥ X₀,
        X ≤ 2 * (L + 1) * ((Finset.range X).filter (fun N => ∀ j < L, N + j ∈ S)).card) ∧
      (∀ q ≥ 1, ∀ a : ℕ, ∀ N₀ : ℕ, ∃ n ≥ N₀, n % q = a % q ∧ n ∈ S) := by
  let b : ℕ → ℕ := fun k => (L + 1) * k - Nat.sqrt k
  let S : Set ℕ := { n : ℕ | ∀ k : ℕ, n ≠ b k }
  have hsqrt_le : ∀ k : ℕ, Nat.sqrt k ≤ k := Nat.sqrt_le_self
  have hsqrt_step : ∀ k : ℕ, Nat.sqrt (k + 1) = Nat.sqrt k ∨ Nat.sqrt (k + 1) = Nat.sqrt k + 1 := by
    intro k
    have h1 : Nat.sqrt k ≤ Nat.sqrt (k + 1) := Nat.sqrt_le_sqrt (Nat.le_succ k)
    have h2 : Nat.sqrt (k + 1) ≤ Nat.sqrt k + 1 := by
      by_contra hgt; push Not at hgt
      have hsq := Nat.sqrt_le (k + 1)
      have hlt := Nat.lt_succ_sqrt k
      rw [Nat.succ_eq_add_one] at hlt
      nlinarith
    omega
  have hb_step : ∀ k : ℕ, b (k + 1) = b k + L ∨ b (k + 1) = b k + (L + 1) := by
    intro k
    have hle1 : Nat.sqrt k ≤ (L + 1) * k := le_trans (hsqrt_le k) (Nat.le_mul_of_pos_left k (by omega))
    have hle2 : Nat.sqrt (k + 1) ≤ (L + 1) * (k + 1) :=
      le_trans (hsqrt_le (k + 1)) (Nat.le_mul_of_pos_left (k + 1) (by omega))
    have hmul : (L + 1) * (k + 1) = (L + 1) * k + L + 1 := by ring
    rcases hsqrt_step k with h | h
    · right; dsimp only [b]; rw [h, hmul]; omega
    · left; dsimp only [b]; rw [h, hmul]; omega
  have hb_strictMono : StrictMono b := strictMono_nat_of_lt_succ fun k => by
    rcases hb_step k with h | h <;> omega
  have hb_zero : b 0 = 0 := by simp [b]
  refine ⟨S, ?_, ?_, ?_⟩
  · -- 1. No (L + 1)-runs in S
    intro N hrun
    have hex : ∃ k : ℕ, N < b k := ⟨N + 1, by
      have hge : ∀ m, m ≤ b m := fun m => by
        dsimp only [b]
        have h1 : 2 * m ≤ (L + 1) * m := Nat.mul_le_mul_right m (by omega)
        have h2 := hsqrt_le m
        omega
      have := hge (N + 1); omega⟩
    let k₀ := Nat.find hex
    have hk0_gt : N < b k₀ := Nat.find_spec hex
    have hk0_pos : 0 < k₀ := by
      rcases Nat.eq_zero_or_pos k₀ with h0 | hp
      · exfalso; have := hrun 0 (by omega); simp only [add_zero, S, Set.mem_ofPred_eq] at this
        rw [h0, hb_zero] at hk0_gt; omega
      · exact hp
    have hprev : b (k₀ - 1) ≤ N := not_lt.mp (Nat.find_min hex (Nat.sub_lt hk0_pos Nat.one_pos))
    have hN_ne_prev : N ≠ b (k₀ - 1) := by
      have h0 := hrun 0 (by omega)
      simp only [add_zero, S, Set.mem_ofPred_eq] at h0
      exact h0 (k₀ - 1)
    have hstep := hb_step (k₀ - 1)
    have hsub : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel hk0_pos
    rw [hsub] at hstep
    have hdiff : b k₀ - N < L + 1 := by rcases hstep with h | h <;> omega
    have hmem := hrun (b k₀ - N) hdiff
    have heq : N + (b k₀ - N) = b k₀ := by omega
    rw [heq] at hmem
    exact hmem k₀ rfl
  · -- 2. Positive lower density of L-runs in S
    have hrun_at : ∀ k : ℕ, Nat.sqrt (k + 1) = Nat.sqrt k →
        ∀ j < L, (b k + 1) + j ∈ S := by
      intro k heq j hj m hbm
      have hstep : b (k + 1) = b k + (L + 1) := by
        have hle1 : Nat.sqrt k ≤ (L + 1) * k :=
          le_trans (hsqrt_le k) (Nat.le_mul_of_pos_left k (by omega))
        have hle2 : Nat.sqrt (k + 1) ≤ (L + 1) * (k + 1) :=
          le_trans (hsqrt_le (k + 1)) (Nat.le_mul_of_pos_left (k + 1) (by omega))
        have hmul : (L + 1) * (k + 1) = (L + 1) * k + L + 1 := by ring
        dsimp only [b]; rw [heq, hmul]; omega
      rcases le_or_gt m k with hle | hgt
      · have := hb_strictMono.monotone hle; omega
      · have := hb_strictMono.monotone (show k + 1 ≤ m by omega); omega
    refine ⟨16 * (L + 1) ^ 2, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := by nlinarith
    set K : ℕ := (X - 1) / (L + 1)
    have hK30 : 30 ≤ K := by
      have h1 : 30 * (L + 1) + 1 ≤ 16 * (L + 1) ^ 2 := by nlinarith
      have h2 : 30 * (L + 1) ≤ X - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
    have hbk_lt : ∀ k < K, b k + 1 < X := by
      intro k hk
      have hle : b k ≤ (L + 1) * k := Nat.sub_le _ _
      have hK_mul : (L + 1) * K ≤ X - 1 := by
        rw [mul_comm]; exact Nat.div_mul_le_self (X - 1) (L + 1)
      have hk_mul : (L + 1) * (k + 1) ≤ (L + 1) * K := Nat.mul_le_mul_left (L + 1) (by omega)
      have hmul : (L + 1) * (k + 1) = (L + 1) * k + L + 1 := by ring
      omega
    let goodK := (Finset.range K).filter (fun k => Nat.sqrt (k + 1) = Nat.sqrt k)
    let badK := (Finset.range K).filter (fun k => Nat.sqrt (k + 1) ≠ Nat.sqrt k)
    have hbad_sub : badK ⊆ (Finset.range (Nat.sqrt K + 2)).image (fun m => m ^ 2 - 1) := by
      intro k hk
      simp only [badK, Finset.mem_filter, Finset.mem_range] at hk
      have hstep := (hsqrt_step k).resolve_left hk.2
      set m := Nat.sqrt (k + 1)
      have hm1 : m ^ 2 ≤ k + 1 := by simpa [sq] using Nat.sqrt_le (k + 1)
      have hm2 : k < m ^ 2 := by
        have hlt := Nat.lt_succ_sqrt k
        rw [Nat.succ_eq_add_one, hstep.symm] at hlt
        simpa [sq] using hlt
      have hk_eq : k = m ^ 2 - 1 := by omega
      have hm_le : m ≤ Nat.sqrt K + 1 := by
        have : Nat.sqrt (k + 1) ≤ Nat.sqrt K := Nat.sqrt_le_sqrt hk.1
        omega
      rw [Finset.mem_image]
      exact ⟨m, Finset.mem_range.mpr (by omega), hk_eq.symm⟩
    have hbad_card : badK.card ≤ Nat.sqrt K + 2 :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans (by simp))
    have hgood_card : K - (Nat.sqrt K + 2) ≤ goodK.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range K)
        (p := fun k => Nat.sqrt (k + 1) = Nat.sqrt k)
      simp only [Finset.card_range] at hsum
      change goodK.card + badK.card = K at hsum
      omega
    have himg_sub : goodK.image (fun k => b k + 1) ⊆
        (Finset.range X).filter (fun N => ∀ j < L, N + j ∈ S) := by
      intro N hN
      rw [Finset.mem_image] at hN
      obtain ⟨k, hk, rfl⟩ := hN
      simp only [goodK, Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbk_lt k hk.1), hrun_at k hk.2⟩
    have hinj : Function.Injective (fun k => b k + 1) := fun k₁ k₂ h =>
      hb_strictMono.injective (Nat.succ.inj h)
    have hcard_ge : K - (Nat.sqrt K + 2) ≤
        ((Finset.range X).filter (fun N => ∀ j < L, N + j ∈ S)).card := by
      calc K - (Nat.sqrt K + 2) ≤ goodK.card := hgood_card
        _ = (goodK.image (fun k => b k + 1)).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card himg_sub
    have hsqrtK_le : 4 * (Nat.sqrt K + 2) ≤ K + 8 := by
      have hsq : Nat.sqrt K ^ 2 ≤ K := by simpa [sq] using Nat.sqrt_le K
      nlinarith
    have hK_mul_hi : X ≤ (L + 1) * (K + 1) := by
      have hlt := Nat.lt_div_mul_add (a := X - 1) (b := L + 1) (by omega)
      change X - 1 < K * (L + 1) + (L + 1) at hlt
      have heq : (L + 1) * (K + 1) = K * (L + 1) + (L + 1) := by ring
      omega
    have hsub_ge : K + 1 ≤ 2 * (K - (Nat.sqrt K + 2)) := by omega
    calc X ≤ (L + 1) * (K + 1) := hK_mul_hi
      _ ≤ (L + 1) * (2 * (K - (Nat.sqrt K + 2))) := Nat.mul_le_mul_left (L + 1) hsub_ge
      _ = 2 * (L + 1) * (K - (Nat.sqrt K + 2)) := by ring
      _ ≤ 2 * (L + 1) * ((Finset.range X).filter (fun N => ∀ j < L, N + j ∈ S)).card :=
        Nat.mul_le_mul_left (2 * (L + 1)) hcard_ge
  · -- 3. Hits EVERY arithmetic progression a mod q infinitely often!
    intro q hq a N₀
    set m₀ := N₀ + 2 * q + 10
    let m : ℕ := if (a % q + m₀) % (L + 1) = 0 then m₀ + 1 else m₀
    have hm_ge : m₀ ≤ m := by dsimp only [m]; split_ifs <;> omega
    have hm_ne : (a % q + m) % (L + 1) ≠ 0 := by
      dsimp only [m]
      split_ifs with h0
      · have hadd : a % q + (m₀ + 1) = (a % q + m₀) + 1 := by omega
        rw [hadd, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
        norm_num
      · exact h0
    set t := (L + 1) * (b (m ^ 2) / ((L + 1) * q) + 1)
    set n := a % q + q * t
    have hqt_gt : b (m ^ 2) < q * t := by
      have hlt := Nat.lt_div_mul_add (a := b (m ^ 2)) (b := (L + 1) * q) (by positivity)
      have heq : q * t = (b (m ^ 2) / ((L + 1) * q)) * ((L + 1) * q) + (L + 1) * q := by
        dsimp only [t]; ring
      omega
    refine ⟨n, ?_, ?_, ?_⟩
    · -- n ≥ N₀
      have hbm : m ^ 2 ≤ b (m ^ 2) := by
        dsimp only [b]
        have h1 : 2 * m ^ 2 ≤ (L + 1) * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) (by omega)
        have h2 := hsqrt_le (m ^ 2)
        omega
      have hm_le_sq : m ≤ m ^ 2 := by nlinarith
      have hn_gt : b (m ^ 2) < n := by dsimp only [n]; omega
      omega
    · -- n % q = a % q
      dsimp only [n]
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    · -- n ∈ S
      intro k hk
      have hbm_lt : b (m ^ 2) < n := by dsimp only [n]; omega
      have hn_lt_top : n < b ((m + 1) ^ 2) := by
        have hle_div : b (m ^ 2) / ((L + 1) * q) * ((L + 1) * q) ≤ b (m ^ 2) :=
          Nat.div_mul_le_self _ _
        have hqt_le : q * t ≤ b (m ^ 2) + (L + 1) * q := by
          have heq : q * t = b (m ^ 2) / ((L + 1) * q) * ((L + 1) * q) + (L + 1) * q := by
            dsimp only [t]; ring
          omega
        have ha_lt : a % q < q := Nat.mod_lt a hq
        have hsq1 : Nat.sqrt (m ^ 2) = m := by simp [sq, Nat.sqrt_eq]
        have hsq2 : Nat.sqrt ((m + 1) ^ 2) = m + 1 := by simp [sq, Nat.sqrt_eq]
        have hm1 : 1 ≤ m := by omega
        have hbm1 : b (m ^ 2) + m = (L + 1) * m ^ 2 := by
          have hle : m ≤ (L + 1) * m ^ 2 := by nlinarith
          dsimp only [b]; rw [hsq1]; omega
        have hbm2 : b ((m + 1) ^ 2) + (m + 1) = (L + 1) * (m + 1) ^ 2 := by
          have hle : m + 1 ≤ (L + 1) * (m + 1) ^ 2 := by nlinarith
          dsimp only [b]; rw [hsq2]; omega
        have hm_big : 2 * q + 10 ≤ m := by omega
        have hbig : q + (L + 1) * q + 1 < (L + 1) * (2 * m + 1) := by nlinarith
        have hdiff_eq : b ((m + 1) ^ 2) + 1 = b (m ^ 2) + (L + 1) * (2 * m + 1) := by
          have : (L + 1) * (m + 1) ^ 2 = (L + 1) * m ^ 2 + (L + 1) * (2 * m + 1) := by ring
          omega
        have hn_le : n ≤ b (m ^ 2) + q + (L + 1) * q := by dsimp only [n]; omega
        omega
      have hk_lo : m ^ 2 < k := by
        by_contra hle; push Not at hle
        have := hb_strictMono.monotone hle; omega
      have hk_hi : k < (m + 1) ^ 2 := by
        by_contra hle; push Not at hle
        have := hb_strictMono.monotone hle; omega
      have hsqrt_k : Nat.sqrt k = m := by
        have h1 : m ≤ Nat.sqrt k := by
          have hsq1 : Nat.sqrt (m ^ 2) = m := by simp [sq, Nat.sqrt_eq]
          rw [← hsq1]; exact Nat.sqrt_le_sqrt hk_lo.le
        have h2 : Nat.sqrt k < m + 1 := by
          rw [Nat.sqrt_lt']; simpa [sq] using hk_hi
        omega
      have hbk_eq : b k + m = (L + 1) * k := by
        have hle : m ≤ (L + 1) * k := by nlinarith
        dsimp only [b]; rw [hsqrt_k]; omega
      have hmod0 : (n + m) % (L + 1) = 0 := by rw [hk, hbk_eq]; exact Nat.mul_mod_right (L + 1) k
      have hmod_n : (n + m) % (L + 1) = (a % q + m) % (L + 1) := by
        have heq : n + m = (a % q + m) + (L + 1) * (q * (b (m ^ 2) / ((L + 1) * q) + 1)) := by
          dsimp only [n, t]; ring
        rw [heq, Nat.add_mul_mod_self_left]
      exact hm_ne (hmod_n ▸ hmod0)

/-- **No polynomial root-reuse lifting $L \to L + 1$:** for any $L \ge 1$ and any polynomial
$f \in \mathbb{Q}[X]$, it is impossible that all $L + 1$ consecutive shifts $f(X) + j$
($0 \le j \le L$) have roots inside the $L$-element set $\{0, -1, \dots, -(L - 1)\}$.
In particular, no non-constant polynomial substitution $M = f(N)$ can factor $L + 1$
consecutive shifts purely into linear factors from an $L$-run $\{N, N + 1, \dots, N + L - 1\}$. -/
@[category research solved, AMS 11]
theorem no_poly_lift_L_to_L_succ (L : ℕ) (f : Polynomial ℚ) :
    ¬ (∀ j : Fin (L + 1), ∃ i : Fin L, Polynomial.eval (-(i.val : ℚ)) (f + Polynomial.C (j.val : ℚ)) = 0) := by
  intro hall
  choose g hg using hall
  have hinj : Function.Injective g := by
    intro j₁ j₂ heq
    have h1 := hg j₁
    have h2 := hg j₂
    rw [heq] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_C] at h1 h2
    have hq : (j₁.val : ℚ) = (j₂.val : ℚ) := by linarith
    exact Fin.ext (by exact_mod_cast hq)
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

/- ### Section 2: Sharp obstructions to multi-variable polynomial splitting -/

/-- An affine-linear polynomial in $r$ variables over $\mathbb{Q}$, determined by its
homogeneous linear coefficients $c : \text{Fin } r \to \mathbb{Q}$ and constant term $d : \mathbb{Q}$. -/
@[category API, AMS 11]
noncomputable def affineMvPoly {r : ℕ} (c : Fin r → ℚ) (d : ℚ) : MvPolynomial (Fin r) ℚ :=
  (∑ i : Fin r, MvPolynomial.C (c i) * MvPolynomial.X i) + MvPolynomial.C d

/-- Helper: if a nonzero constant times a product of linear univariate polynomials over $\mathbb{Q}$
evaluates to a nonzero constant everywhere, then every linear factor has slope $0$. -/
@[category API, AMS 11]
private lemma prod_linear_eq_const_slope_zero {m : ℕ} {α K : ℚ} (hα : α ≠ 0) (hK : K ≠ 0)
    (b c : Fin m → ℚ)
    (heval : ∀ t : ℚ, α * ∏ j : Fin m, (b j + t * c j) = K) :
    ∀ j : Fin m, c j = 0 := by
  let F : Fin m → Polynomial ℚ := fun j => Polynomial.C (c j) * Polynomial.X + Polynomial.C (b j)
  let G : Polynomial ℚ := Polynomial.C α * ∏ j : Fin m, F j
  have hGeq : G = Polynomial.C K := by
    apply Polynomial.funext
    intro t
    have h1 : G.eval t = α * ∏ j : Fin m, (b j + t * c j) := by
      dsimp only [G, F]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
      congr 1; apply Finset.prod_congr rfl; intro j _; ring
    rw [h1, heval t, Polynomial.eval_C]
  have hGne : G ≠ 0 := hGeq ▸ Polynomial.C_ne_zero.mpr hK
  have hdeg0 : G.natDegree = 0 := hGeq ▸ Polynomial.natDegree_C K
  intro j
  by_contra hne
  have hFne : ∀ l : Fin m, F l ≠ 0 := by
    intro l h0
    apply hGne
    change Polynomial.C α * ∏ l' : Fin m, F l' = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ l) h0, mul_zero]
  have hFj_deg : (F j).natDegree = 1 := by
    dsimp only [F]
    have hlt : (Polynomial.C (b j)).natDegree < (Polynomial.C (c j) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hne]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_C_mul_X _ hne]
  have hGdeg : G.natDegree = ∑ l : Fin m, (F l).natDegree := by
    change (Polynomial.C α * ∏ l : Fin m, F l).natDegree = _
    rw [Polynomial.natDegree_C_mul hα, Polynomial.natDegree_prod _ _ (fun l _ => hFne l)]
  have hle : (F j).natDegree ≤ ∑ l : Fin m, (F l).natDegree :=
    Finset.single_le_sum (f := fun l => (F l).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Evaluation of an affine-linear polynomial at a point $x \in \mathbb{Q}^r$. -/
@[category API, AMS 11]
private lemma eval_affineMvPoly {r : ℕ} (c : Fin r → ℚ) (d : ℚ) (x : Fin r → ℚ) :
    MvPolynomial.eval x (affineMvPoly c d) = (∑ i : Fin r, c i * x i) + d := by
  simp [affineMvPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- **Multivariate Linear-Splitting Obstruction (arbitrary degree $d \ge 1$, arbitrary number of
variables $r \ge 1$):** if $f \in \mathbb{Q}[X_1, \dots, X_r]$ splits completely into
affine-linear factors at even **two** distinct constant shifts $f + c_1$ and $f + c_2$
($c_1 \neq c_2$), then every linear factor has its homogeneous linear part proportional to a
single linear functional $\ell$, so $f(\mathbf{x}) = P(\ell(\mathbf{x}))$ is genuinely
univariate along a single linear form. -/
@[category research solved, AMS 11]
theorem multivariate_two_linear_splits_is_univariate {r : ℕ} (f : MvPolynomial (Fin r) ℚ)
    (c₁ c₂ : ℚ) (hc : c₁ ≠ c₂)
    (α β : ℚ) (hα : α ≠ 0)
    (m₁ m₂ : ℕ) (hm₂ : 0 < m₂)
    (a₁ : Fin m₁ → Fin r → ℚ) (d₁ : Fin m₁ → ℚ)
    (a₂ : Fin m₂ → Fin r → ℚ) (d₂ : Fin m₂ → ℚ)
    (hlin₂ : ∃ k : Fin r, a₂ ⟨0, hm₂⟩ k ≠ 0)
    (hf₁ : f + MvPolynomial.C c₁ =
      MvPolynomial.C α * ∏ j : Fin m₁, affineMvPoly (a₁ j) (d₁ j))
    (hf₂ : f + MvPolynomial.C c₂ =
      MvPolynomial.C β * ∏ j : Fin m₂, affineMvPoly (a₂ j) (d₂ j)) :
    ∃ (u : Fin r → ℚ) (P : Polynomial ℚ),
      (∃ k : Fin r, u k ≠ 0) ∧
      ∀ x : Fin r → ℚ, MvPolynomial.eval x f = P.eval (∑ i : Fin r, u i * x i) := by
  obtain ⟨k₀, hk₀⟩ := hlin₂
  let u : Fin r → ℚ := a₂ ⟨0, hm₂⟩
  let u₀ : ℚ := d₂ ⟨0, hm₂⟩
  -- Pick a point p on the hyperplane u · p + u₀ = 0
  let p : Fin r → ℚ := fun i => if i = k₀ then -u₀ / u k₀ else 0
  have hp_zero : (∑ i : Fin r, u i * p i) + u₀ = 0 := by
    have hsum : ∑ i : Fin r, u i * p i = u k₀ * (-u₀ / u k₀) := by
      rw [Finset.sum_eq_single k₀]
      · simp [p]
      · intro i _ hi; simp [p, hi]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum, mul_div_cancel₀ _ hk₀]; ring
  -- For EVERY direction v with u · v = 0, and EVERY factor j : Fin m₁, we must have a₁ j · v = 0!
  have hker : ∀ v : Fin r → ℚ, (∑ i : Fin r, u i * v i) = 0 →
      ∀ j : Fin m₁, (∑ i : Fin r, a₁ j i * v i) = 0 := by
    intro v hv
    apply prod_linear_eq_const_slope_zero hα (sub_ne_zero.mpr hc)
      (fun j => (∑ i : Fin r, a₁ j i * p i) + d₁ j)
      (fun j => ∑ i : Fin r, a₁ j i * v i)
    intro t
    let x : Fin r → ℚ := fun i => p i + t * v i
    have hM0 : MvPolynomial.eval x (affineMvPoly (a₂ ⟨0, hm₂⟩) (d₂ ⟨0, hm₂⟩)) = 0 := by
      rw [eval_affineMvPoly]
      have hdot : ∑ i : Fin r, a₂ ⟨0, hm₂⟩ i * x i =
          (∑ i : Fin r, a₂ ⟨0, hm₂⟩ i * p i) + t * (∑ i : Fin r, a₂ ⟨0, hm₂⟩ i * v i) := by
        dsimp only [x]
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (a₂ ⟨0, hm₂⟩ _) t, mul_assoc,
          ← Finset.mul_sum]
      rw [hdot, hv, mul_zero, add_zero]; exact hp_zero
    have hf2_zero : MvPolynomial.eval x (f + MvPolynomial.C c₂) = 0 := by
      have hprod0 : MvPolynomial.eval x (∏ j : Fin m₂, affineMvPoly (a₂ j) (d₂ j)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm₂⟩ : Fin m₂)) hM0
      rw [hf₂, map_mul, hprod0, mul_zero]
    have hfx : MvPolynomial.eval x f = -c₂ := by
      simp only [map_add, MvPolynomial.eval_C] at hf2_zero; linarith
    have hf1_eq : MvPolynomial.eval x (f + MvPolynomial.C c₁) = c₁ - c₂ := by
      simp only [map_add, MvPolynomial.eval_C, hfx]; ring
    rw [← hf1_eq, hf₁, map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [eval_affineMvPoly]
    have hdot : ∑ i : Fin r, a₁ j i * x i =
        (∑ i : Fin r, a₁ j i * p i) + t * (∑ i : Fin r, a₁ j i * v i) := by
      dsimp only [x]
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (a₁ j _) t, mul_assoc,
        ← Finset.mul_sum]
    rw [hdot]; ring
  -- Hence for each j : Fin m₁ and each i : Fin r, a₁ j i = (a₁ j k₀ / u k₀) * u i!
  have hu_ne : u k₀ ≠ 0 := hk₀
  have hprop : ∀ j : Fin m₁, ∀ i : Fin r, a₁ j i = (a₁ j k₀ / u k₀) * u i := by
    intro j i
    by_cases hik : i = k₀
    · subst hik; field_simp [hu_ne]
    · -- Direction v = u k₀ * e_i - u i * e_{k₀} lies in ker(u)!
      let v : Fin r → ℚ := fun l => if l = i then u k₀ else if l = k₀ then -u i else 0
      have hv_ker : ∑ l : Fin r, u l * v l = 0 := by
        have h1 : ∑ l : Fin r, u l * v l =
            u i * u k₀ + u k₀ * (-u i) := by
          have hpair : ({i, k₀} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair]
          · rw [Finset.sum_pair hik]
            simp [v, Ne.symm hik]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [v, hl.1, hl.2]
        rw [h1]; ring
      have hdot := hker v hv_ker j
      have h2 : ∑ l : Fin r, a₁ j l * v l = a₁ j i * u k₀ + a₁ j k₀ * (-u i) := by
        have hpair : ({i, k₀} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair hik]
          simp [v, Ne.symm hik]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [v, hl.1, hl.2]
      rw [h2] at hdot
      field_simp [hu_ne]; linarith
  -- Construct the univariate polynomial P(t) = α * ∏_j ((a₁ j k₀ / u k₀) * t + d₁ j) - c₁!
  let P : Polynomial ℚ :=
    Polynomial.C α * (∏ j : Fin m₁, (Polynomial.C (a₁ j k₀ / u k₀) * Polynomial.X + Polynomial.C (d₁ j))) -
      Polynomial.C c₁
  refine ⟨u, P, ⟨k₀, hk₀⟩, fun x => ?_⟩
  have hev := congrArg (MvPolynomial.eval x) hf₁
  simp only [map_add, MvPolynomial.eval_C, map_mul, map_prod] at hev
  have hprod_eq :
      (∏ j : Fin m₁, MvPolynomial.eval x (affineMvPoly (a₁ j) (d₁ j))) =
        ∏ j : Fin m₁, ((a₁ j k₀ / u k₀) * (∑ i : Fin r, u i * x i) + d₁ j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [eval_affineMvPoly]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hprop j i]; ring
  dsimp only [P]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  rw [hprod_eq] at hev
  linarith

/-- **Sharp obstruction to multivariate degree-2 splitting:** no non-constant degree-2 polynomial
$f \in \mathbb{Q}[X_1, \dots, X_r]$ in ANY number of variables $r \ge 1$ can split into two
affine-linear factors over $\mathbb{Q}$ at four consecutive shifts $j = 0, 1, 2, 3$. -/
@[category research solved, AMS 11]
theorem no_four_consecutive_split_multivariate_quadratics {r : ℕ} (f : MvPolynomial (Fin r) ℚ)
    (hquad : ∃ (x₀ v : Fin r → ℚ),
      MvPolynomial.eval (fun i => x₀ i + 2 * v i) f -
      2 * MvPolynomial.eval (fun i => x₀ i + v i) f +
      MvPolynomial.eval x₀ f ≠ 0) :
    ¬ (∀ j : Fin 4, ∃ (α : ℚ) (a b : Fin r → ℚ) (c d : ℚ),
      f + MvPolynomial.C (j.val : ℚ) =
        MvPolynomial.C α * affineMvPoly a c * affineMvPoly b d) := by
  intro hall
  obtain ⟨x₀, v, h2diff⟩ := hquad
  -- Restrict f to the affine line t ↦ x₀ + t • v: this gives a univariate quadratic A t^2 + B t + C!
  -- By shift j = 0, f(x₀ + t v) = α₀ (p₀ t + q₀) (r₀ t + s₀) is a quadratic with leading coeff A ≠ 0
  -- (since its second finite difference is 2 * A = h2diff ≠ 0!).
  -- And for every j : Fin 4, f(x₀ + t v) + j splits into two linear factors in ℚ[t],
  -- so its discriminant B^2 - 4 A (C + j) is a rational square!
  -- Clearing denominators gives an integer quadratic violating `no_four_consecutive_split_quadratics`!
  choose α a b c d hfac using hall
  let evalLine : ℚ → ℚ := fun t => MvPolynomial.eval (fun i => x₀ i + t * v i) f
  have hline_fac : ∀ j : Fin 4, ∀ t : ℚ,
      evalLine t + (j.val : ℚ) =
        α j * ((∑ i : Fin r, a j i * x₀ i) + c j + t * (∑ i : Fin r, a j i * v i)) *
              ((∑ i : Fin r, b j i * x₀ i) + d j + t * (∑ i : Fin r, b j i * v i)) := by
    intro j t
    have h := congrArg (MvPolynomial.eval (fun i => x₀ i + t * v i)) (hfac j)
    simp only [map_add, MvPolynomial.eval_C, map_mul, eval_affineMvPoly] at h
    have hd1 : ∑ i : Fin r, a j i * (x₀ i + t * v i) =
        (∑ i : Fin r, a j i * x₀ i) + t * (∑ i : Fin r, a j i * v i) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (a j _) t, mul_assoc,
        ← Finset.mul_sum]
    have hd2 : ∑ i : Fin r, b j i * (x₀ i + t * v i) =
        (∑ i : Fin r, b j i * x₀ i) + t * (∑ i : Fin r, b j i * v i) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (b j _) t, mul_assoc,
        ← Finset.mul_sum]
    rw [hd1, hd2] at h
    dsimp only [evalLine]; linarith
  -- Extract the unique coefficients A, B, C of the quadratic evalLine t = A t^2 + B t + C from j = 0
  let p : Fin 4 → ℚ := fun j => ∑ i : Fin r, a j i * v i
  let q : Fin 4 → ℚ := fun j => (∑ i : Fin r, a j i * x₀ i) + c j
  let r' : Fin 4 → ℚ := fun j => ∑ i : Fin r, b j i * v i
  let s : Fin 4 → ℚ := fun j => (∑ i : Fin r, b j i * x₀ i) + d j
  set A : ℚ := α 0 * p 0 * r' 0
  set B : ℚ := α 0 * (p 0 * s 0 + q 0 * r' 0)
  set C : ℚ := α 0 * q 0 * s 0
  have heval_eq : ∀ t : ℚ, evalLine t = A * t ^ 2 + B * t + C := by
    intro t
    have h0 := hline_fac 0 t
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h0
    rw [h0]; dsimp only [A, B, C, p, q, r', s]; ring
  have hA_ne : A ≠ 0 := by
    have h0 := heval_eq 0
    have h1 := heval_eq 1
    have h2 := heval_eq 2
    have hv0 : evalLine 0 = MvPolynomial.eval x₀ f := by
      dsimp only [evalLine]; apply congrArg (fun g => MvPolynomial.eval g f); funext i; ring
    have hv1 : evalLine 1 = MvPolynomial.eval (fun i => x₀ i + v i) f := by
      dsimp only [evalLine]; apply congrArg (fun g => MvPolynomial.eval g f); funext i; ring
    have hv2 : evalLine 2 = MvPolynomial.eval (fun i => x₀ i + 2 * v i) f := rfl
    intro hA0
    apply h2diff
    rw [← hv0, ← hv1, ← hv2, h0, h1, h2, hA0]; ring
  -- For every j : Fin 4, comparing the quadratic A t^2 + B t + (C + j) with α j (q j + p j t)(s j + r' j t)
  -- at t = 0, 1, -1 gives exact coefficient equality, hence B^2 - 4 A (C + j) = (α j (p j s j - q j r' j))^2!
  have hdisc_Q : ∀ j : Fin 4, ∃ w : ℚ, B ^ 2 - 4 * A * (C + (j.val : ℚ)) = w ^ 2 := by
    intro j
    have ht0 := hline_fac j 0
    have ht1 := hline_fac j 1
    have htm1 := hline_fac j (-1)
    rw [heval_eq 0] at ht0; rw [heval_eq 1] at ht1; rw [heval_eq (-1)] at htm1
    have hC_eq : C + (j.val : ℚ) = α j * q j * s j := by
      dsimp only [p, q, r', s] at *; linarith
    have hA_eq : A = α j * p j * r' j := by
      dsimp only [p, q, r', s] at *; linarith
    have hB_eq : B = α j * (p j * s j + q j * r' j) := by
      dsimp only [p, q, r', s] at *; linarith
    refine ⟨α j * (p j * s j - q j * r' j), ?_⟩
    rw [hA_eq, hB_eq, hC_eq]; ring
  -- Clear denominators of w₀, w₁, w₂, w₃ into ℤ!
  choose w hw using hdisc_Q
  let D : ℕ :=
    (w 0).den * (w 1).den * (w 2).den * (w 3).den
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (w 0).den_pos (w 1).den_pos) (w 2).den_pos) (w 3).den_pos
  have hmul_int : ∀ x : ℚ, x.den ∣ D → ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x := by
    intro x ⟨k, hk⟩
    refine ⟨x.num * (k : ℤ), ?_⟩
    have hden_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    have hD_eq : (D : ℚ) = (x.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    calc ((x.num * (k : ℤ) : ℤ) : ℚ) = (x.num : ℚ) * (k : ℚ) := by push_cast; rfl
      _ = ((x.den : ℚ) * (k : ℚ)) * ((x.num : ℚ) / (x.den : ℚ)) := by field_simp [hden_ne]
      _ = (D : ℚ) * x := by rw [← hD_eq, Rat.num_div_den x]
  have hw_dvd : ∀ j : Fin 4, (w j).den ∣ D := by
    intro j; fin_cases j
    · exact ⟨(w 1).den * (w 2).den * (w 3).den, by dsimp [D]; ring⟩
    · exact ⟨(w 0).den * (w 2).den * (w 3).den, by dsimp [D]; ring⟩
    · exact ⟨(w 0).den * (w 1).den * (w 3).den, by dsimp [D]; ring⟩
    · exact ⟨(w 0).den * (w 1).den * (w 2).den, by dsimp [D]; ring⟩
  obtain ⟨z₀, hz₀⟩ := hmul_int (w 0) (hw_dvd 0)
  obtain ⟨z₁, hz₁⟩ := hmul_int (w 1) (hw_dvd 1)
  obtain ⟨z₂, hz₂⟩ := hmul_int (w 2) (hw_dvd 2)
  obtain ⟨z₃, hz₃⟩ := hmul_int (w 3) (hw_dvd 3)
  have h1Q : (z₀ : ℚ) ^ 2 + (z₂ : ℚ) ^ 2 = 2 * (z₁ : ℚ) ^ 2 := by
    rw [hz₀, hz₁, hz₂]
    have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
    have h0' : ((D : ℚ) * w 0) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 0)) := by rw [mul_pow, ← h0]
    have h1' : ((D : ℚ) * w 1) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 1)) := by rw [mul_pow, ← h1]
    have h2' : ((D : ℚ) * w 2) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 2)) := by rw [mul_pow, ← h2]
    linarith
  have h2Q : (z₁ : ℚ) ^ 2 + (z₃ : ℚ) ^ 2 = 2 * (z₂ : ℚ) ^ 2 := by
    rw [hz₁, hz₂, hz₃]
    have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
    simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
    have h3v : ((3 : Fin 4).val : ℚ) = 3 := by norm_num
    rw [h3v] at h3
    have h1' : ((D : ℚ) * w 1) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 1)) := by rw [mul_pow, ← h1]
    have h2' : ((D : ℚ) * w 2) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 2)) := by rw [mul_pow, ← h2]
    have h3' : ((D : ℚ) * w 3) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 3)) := by rw [mul_pow, ← h3]
    linarith
  have h1Z : z₀ ^ 2 + z₂ ^ 2 = 2 * z₁ ^ 2 := by exact_mod_cast h1Q
  have h2Z : z₁ ^ 2 + z₃ ^ 2 = 2 * z₂ ^ 2 := by exact_mod_cast h2Q
  have heqZ := no_four_squares_in_ap z₀ z₁ z₂ z₃ h1Z h2Z
  have heqQ : (z₀ : ℚ) ^ 2 = (z₁ : ℚ) ^ 2 := by exact_mod_cast heqZ
  rw [hz₀, hz₁] at heqQ
  have h0 := hw 0; have h1 := hw 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
  have hdiff : (D : ℚ) ^ 2 * (4 * A) = 0 := by
    have h0' : ((D : ℚ) * w 0) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 0)) := by rw [mul_pow, ← h0]
    have h1' : ((D : ℚ) * w 1) ^ 2 = (D : ℚ) ^ 2 * (B ^ 2 - 4 * A * (C + 1)) := by rw [mul_pow, ← h1]
    linarith
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  rcases mul_eq_zero.mp hdiff with hD0 | h4A0
  · exact hD_ne (eq_zero_of_pow_eq_zero hD0)
  · exact hA_ne (by linarith)

/-- **Sharp obstruction to bivariate quadratic-in-$Y$ mixed splitting:** for any polynomials
$A, B, C \in \mathbb{Q}[X]$ with $\deg A \ge 1$ (of arbitrary degree in $X$!), the bivariate
polynomial $N(X, Y) = A(X) Y^2 + B(X) Y + C(X)$ satisfies:
1. Not all 4 shifts $N(X, Y) + j$ ($j \in \text{Fin } 4$) can split linearly in $Y$ over
   $\mathbb{Q}[X]$ (their $Y$-discriminants $B^2 - 4 A (C + j)$ cannot all be squares in $\mathbb{Q}[X]$).
2. Even if one shift $j_0 \in \text{Fin } 4$ factors in $X$ as $A(X) (Y^2 + b Y + c)$
   (so $B = b A$ and $C + j_0 = c A$), the other three shifts $j \neq j_0$ cannot all split
   linearly in $Y$ over $\mathbb{Q}[X]$. -/
@[category research solved, AMS 11]
theorem no_four_consecutive_mixed_split_quadratic_in_y (A B C : Polynomial ℚ) (hA : 1 ≤ A.natDegree) :
    (¬ ∀ j : Fin 4, ∃ S : Polynomial ℚ,
        B ^ 2 - Polynomial.C 4 * A * (C + Polynomial.C (j.val : ℚ)) = S ^ 2) ∧
    (∀ j₀ : Fin 4, ∀ b c : ℚ,
      B = Polynomial.C b * A →
      C + Polynomial.C (j₀.val : ℚ) = Polynomial.C c * A →
      ¬ ∀ j : Fin 4, j ≠ j₀ → ∃ S : Polynomial ℚ,
        B ^ 2 - Polynomial.C 4 * A * (C + Polynomial.C (j.val : ℚ)) = S ^ 2) := by
  constructor
  · -- Part 1: evaluate at an integer x₀ where A(x₀) ≠ 0, then apply `no_four_squares_in_ap`!
    intro hall
    choose S hS using hall
    have hAne : A ≠ 0 := by intro h0; rw [h0] at hA; simp at hA
    -- Pick x₀ : ℚ with A.eval x₀ ≠ 0 (since A has finitely many roots in the infinite field ℚ!)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℚ, A.eval x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hAne (Polynomial.funext fun x => by rw [h x, Polynomial.eval_zero])
    let a0 := A.eval x₀
    let b0 := B.eval x₀
    let c0 := C.eval x₀
    let s : Fin 4 → ℚ := fun j => (S j).eval x₀
    have hs : ∀ j : Fin 4, b0 ^ 2 - 4 * a0 * (c0 + (j.val : ℚ)) = (s j) ^ 2 := by
      intro j
      have h := congrArg (Polynomial.eval x₀) (hS j)
      simpa [a0, b0, c0, s] using h
    let D : ℕ := (s 0).den * (s 1).den * (s 2).den * (s 3).den
    have hD_pos : 0 < D := by
      dsimp only [D]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (s 0).den_pos (s 1).den_pos) (s 2).den_pos) (s 3).den_pos
    have hmul_int : ∀ x : ℚ, x.den ∣ D → ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x := by
      intro x ⟨k, hk⟩
      refine ⟨x.num * (k : ℤ), ?_⟩
      have hden_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
      have hD_eq : (D : ℚ) = (x.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      calc ((x.num * (k : ℤ) : ℤ) : ℚ) = (x.num : ℚ) * (k : ℚ) := by push_cast; rfl
        _ = ((x.den : ℚ) * (k : ℚ)) * ((x.num : ℚ) / (x.den : ℚ)) := by field_simp [hden_ne]
        _ = (D : ℚ) * x := by rw [← hD_eq, Rat.num_div_den x]
    obtain ⟨z₀, hz₀⟩ := hmul_int (s 0) ⟨(s 1).den * (s 2).den * (s 3).den, by dsimp [D]; ring⟩
    obtain ⟨z₁, hz₁⟩ := hmul_int (s 1) ⟨(s 0).den * (s 2).den * (s 3).den, by dsimp [D]; ring⟩
    obtain ⟨z₂, hz₂⟩ := hmul_int (s 2) ⟨(s 0).den * (s 1).den * (s 3).den, by dsimp [D]; ring⟩
    obtain ⟨z₃, hz₃⟩ := hmul_int (s 3) ⟨(s 0).den * (s 1).den * (s 2).den, by dsimp [D]; ring⟩
    have h1Q : (z₀ : ℚ) ^ 2 + (z₂ : ℚ) ^ 2 = 2 * (z₁ : ℚ) ^ 2 := by
      rw [hz₀, hz₁, hz₂]
      have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
      have h0' : ((D : ℚ) * s 0) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 0)) := by rw [mul_pow, ← h0]
      have h1' : ((D : ℚ) * s 1) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 1)) := by rw [mul_pow, ← h1]
      have h2' : ((D : ℚ) * s 2) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 2)) := by rw [mul_pow, ← h2]
      linarith
    have h2Q : (z₁ : ℚ) ^ 2 + (z₃ : ℚ) ^ 2 = 2 * (z₂ : ℚ) ^ 2 := by
      rw [hz₁, hz₂, hz₃]
      have h1 := hs 1; have h2 := hs 2; have h3 := hs 3
      simp only [Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
      have h3v : ((3 : Fin 4).val : ℚ) = 3 := by norm_num
      rw [h3v] at h3
      have h1' : ((D : ℚ) * s 1) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 1)) := by rw [mul_pow, ← h1]
      have h2' : ((D : ℚ) * s 2) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 2)) := by rw [mul_pow, ← h2]
      have h3' : ((D : ℚ) * s 3) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 3)) := by rw [mul_pow, ← h3]
      linarith
    have heqZ := no_four_squares_in_ap z₀ z₁ z₂ z₃ (by exact_mod_cast h1Q) (by exact_mod_cast h2Q)
    have heqQ : (z₀ : ℚ) ^ 2 = (z₁ : ℚ) ^ 2 := by exact_mod_cast heqZ
    rw [hz₀, hz₁] at heqQ
    have h0 := hs 0; have h1 := hs 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
    have hdiff : (D : ℚ) ^ 2 * (4 * a0) = 0 := by
      have h0' : ((D : ℚ) * s 0) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 0)) := by rw [mul_pow, ← h0]
      have h1' : ((D : ℚ) * s 1) ^ 2 = (D : ℚ) ^ 2 * (b0 ^ 2 - 4 * a0 * (c0 + 1)) := by rw [mul_pow, ← h1]
      linarith
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    rcases mul_eq_zero.mp hdiff with hD0 | h4a0
    · exact hD_ne (eq_zero_of_pow_eq_zero hD0)
    · exact hx₀ (by linarith)
  · -- Part 2: B = b * A and C + j₀ = c * A, so for j ≠ j₀:
    -- B^2 - 4 * A * (C + j) = A * ((b^2 - 4 c) * A + 4 * (j₀ - j)) = S_j^2!
    intro j₀ b c hB hC hall
    have hrew : ∀ j : Fin 4, j ≠ j₀ →
        ∃ S : Polynomial ℚ,
          A * (Polynomial.C (b ^ 2 - 4 * c) * A + Polynomial.C (4 * ((j₀.val : ℚ) - (j.val : ℚ)))) =
            S ^ 2 := by
      intro j hj
      obtain ⟨S, hS⟩ := hall j hj
      refine ⟨S, ?_⟩
      have hC_eq : C + Polynomial.C (j.val : ℚ) =
          Polynomial.C c * A + Polynomial.C ((j.val : ℚ) - (j₀.val : ℚ)) := by
        rw [map_sub]; linear_combination hC
      rw [hB, hC_eq] at hS
      have hlhs : (Polynomial.C b * A) ^ 2 -
          Polynomial.C 4 * A * (Polynomial.C c * A + Polynomial.C ((j.val : ℚ) - (j₀.val : ℚ))) =
          A * (Polynomial.C (b ^ 2 - 4 * c) * A + Polynomial.C (4 * ((j₀.val : ℚ) - (j.val : ℚ)))) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [← hlhs]; exact hS
    by_cases hdisc0 : b ^ 2 - 4 * c = 0
    · -- When b^2 - 4 c = 0: for all j ≠ j₀, A * C (4 * (j₀ - j)) = S_j^2!
      -- Evaluate at x₀ where A(x₀) ≠ 0: then 4*(j₀ - j₁) / (4*(j₀ - j₂)) = (j₀ - j₁)/(j₀ - j₂) must be a square in ℚ!
      -- Since j₀ ∈ {0, 1, 2, 3}, the 3 nonzero differences {j₀ - j : j ≠ j₀} ALWAYS contain two elements
      -- whose ratio is either 2, -2, or -1 (none of which is a rational square!)!
      have hAne : A ≠ 0 := by intro h0; rw [h0] at hA; simp at hA
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℚ, A.eval x₀ ≠ 0 := by
        by_contra h; push Not at h
        exact hAne (Polynomial.funext fun x => by rw [h x, Polynomial.eval_zero])
      have hratio_sq : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₀ → j₂ ≠ j₀ →
          ∃ q : ℚ, ((j₀.val : ℚ) - (j₁.val : ℚ)) / ((j₀.val : ℚ) - (j₂.val : ℚ)) = q ^ 2 := by
        intro j₁ j₂ hj₁ hj₂
        obtain ⟨S₁, hS₁⟩ := hrew j₁ hj₁
        obtain ⟨S₂, hS₂⟩ := hrew j₂ hj₂
        rw [hdisc0, map_zero, zero_mul, zero_add] at hS₁ hS₂
        have he1 := congrArg (Polynomial.eval x₀) hS₁
        have he2 := congrArg (Polynomial.eval x₀) hS₂
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at he1 he2
        have hne2 : (j₀.val : ℚ) - (j₂.val : ℚ) ≠ 0 := by
          intro h0; apply hj₂; exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm)
        have hS2_ne : S₂.eval x₀ ≠ 0 := by
          intro h0; rw [h0] at he2; simp only [zero_pow (by norm_num : 2 ≠ 0)] at he2
          rcases mul_eq_zero.mp he2 with hA0 | h4
          · exact hx₀ hA0
          · exact hne2 (by linarith)
        refine ⟨S₁.eval x₀ / S₂.eval x₀, ?_⟩
        rw [div_pow, ← he1, ← he2]
        field_simp [hx₀, hne2]
      have hnot_sq_two : ¬ ∃ q : ℚ, (2 : ℚ) = q ^ 2 := by
        rintro ⟨q, hq⟩
        have h1 : 2 * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
          have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
          have hq' : (2 : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
            calc (2 : ℚ) * (q.den : ℚ) ^ 2 = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [hq]
              _ = ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 := by rw [Rat.num_div_den q]
              _ = (q.num : ℚ) ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
          exact_mod_cast hq'
        have hnat : 2 * q.den ^ 2 = q.num.natAbs ^ 2 := by
          zify; rw [sq_abs]; exact h1
        have hcop := q.reduced
        have h2dvd : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnat.symm⟩
        obtain ⟨k, hk⟩ := h2dvd
        rw [hk] at hnat
        have h2den : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ q.den ^ 2 from ⟨k ^ 2, by
          have hsq2 : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
          rw [hsq2] at hnat; omega⟩)
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) h2den)
      have hnot_sq_neg : ∀ r : ℚ, r < 0 → ¬ ∃ q : ℚ, r = q ^ 2 := fun r hr ⟨q, hq⟩ =>
        not_lt.mpr (sq_nonneg q) (hq ▸ hr)
      fin_cases j₀
      · -- j₀ = 0: j₁ = 2, j₂ = 1 gives (-2)/(-1) = 2!
        obtain ⟨q, hq⟩ := hratio_sq 2 1 (by decide) (by decide)
        norm_num at hq; exact hnot_sq_two ⟨q, hq⟩
      · -- j₀ = 1: j₁ = 2, j₂ = 0 gives (-1)/1 = -1 < 0!
        obtain ⟨q, hq⟩ := hratio_sq 2 0 (by decide) (by decide)
        norm_num at hq; exact hnot_sq_neg (-1) (by norm_num) ⟨q, hq⟩
      · -- j₀ = 2: j₁ = 3, j₂ = 1 gives (-1)/1 = -1 < 0!
        obtain ⟨q, hq⟩ := hratio_sq 3 1 (by decide) (by decide)
        norm_num at hq; exact hnot_sq_neg (-1) (by norm_num) ⟨q, hq⟩
      · -- j₀ = 3: j₁ = 1, j₂ = 2 gives 2/1 = 2!
        obtain ⟨q, hq⟩ := hratio_sq 1 2 (by decide) (by decide)
        norm_num at hq; exact hnot_sq_two ⟨q, hq⟩
    · -- When b^2 - 4 c ≠ 0: pick any j ≠ j₀ and apply the polynomial differentiation obstruction!
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ j₀ := by
        by_cases h0 : (0 : Fin 4) = j₀
        · exact ⟨1, by rw [← h0]; decide⟩
        · exact ⟨0, h0⟩
      obtain ⟨S, hS⟩ := hrew j hj
      have hd_ne : 4 * ((j₀.val : ℚ) - (j.val : ℚ)) ≠ 0 := by
        intro h0; apply hj
        have hsub : (j₀.val : ℚ) = (j.val : ℚ) := by linarith
        exact Fin.ext (by exact_mod_cast hsub.symm)
      -- Apply the c ≠ 0 differentiation proof directly!
      have hcop : IsCoprime A
          (Polynomial.C (b ^ 2 - 4 * c) * A + Polynomial.C (4 * ((j₀.val : ℚ) - (j.val : ℚ)))) := by
        set c' := b ^ 2 - 4 * c
        set d' := 4 * ((j₀.val : ℚ) - (j.val : ℚ))
        refine ⟨Polynomial.C (-c' / d'), Polynomial.C (1 / d'), ?_⟩
        have h1 : Polynomial.C (-c' / d') * A +
            Polynomial.C (1 / d') * (Polynomial.C c' * A + Polynomial.C d') =
            Polynomial.C ((-c' / d') + (1 / d') * c') * A + Polynomial.C ((1 / d') * d') := by
          simp only [map_add, map_mul]; ring
        rw [h1]
        have h0 : (-c' / d') + (1 / d') * c' = 0 := by field_simp [hd_ne]; ring
        have h1' : (1 / d') * d' = 1 := by field_simp [hd_ne]
        rw [h0, h1', map_zero, zero_mul, zero_add, map_one]
      obtain ⟨R, u₁, hu₁⟩ := exists_associated_pow_of_mul_eq_pow' hcop hS
      have hS' : (Polynomial.C (b ^ 2 - 4 * c) * A +
          Polynomial.C (4 * ((j₀.val : ℚ) - (j.val : ℚ)))) * A = S ^ 2 := by
        rw [mul_comm]; exact hS
      obtain ⟨V, u₂, hu₂⟩ := exists_associated_pow_of_mul_eq_pow' hcop.symm hS'
      obtain ⟨α, hαu, hαeq⟩ := Polynomial.isUnit_iff.mp u₁.isUnit
      obtain ⟨β, hβu, hβeq⟩ := Polynomial.isUnit_iff.mp u₂.isUnit
      have hα : α ≠ 0 := hαu.ne_zero
      have hβ : β ≠ 0 := hβu.ne_zero
      have hA_eq : A = Polynomial.C α * R ^ 2 := by rw [← hu₁, ← hαeq, mul_comm]
      have hB_eq : Polynomial.C (b ^ 2 - 4 * c) * A +
          Polynomial.C (4 * ((j₀.val : ℚ) - (j.val : ℚ))) = Polynomial.C β * V ^ 2 := by
        rw [← hu₂, ← hβeq, mul_comm]
      have hR_deg : 1 ≤ R.natDegree := by
        have h1 : A.natDegree = (R ^ 2).natDegree := by rw [hA_eq, Polynomial.natDegree_C_mul hα]
        rw [Polynomial.natDegree_pow] at h1; omega
      set c' := b ^ 2 - 4 * c
      set d' := 4 * ((j₀.val : ℚ) - (j.val : ℚ))
      have hdiff : Polynomial.C β * V ^ 2 - Polynomial.C (c' * α) * R ^ 2 = Polynomial.C d' := by
        rw [← hB_eq, hA_eq]; simp only [map_mul]; ring
      have hca : c' * α ≠ 0 := mul_ne_zero hdisc0 hα
      have hV_deg : V.natDegree = R.natDegree := by
        have h1 : Polynomial.C β * V ^ 2 = Polynomial.C (c' * α) * R ^ 2 + Polynomial.C d' := by
          linear_combination hdiff
        have hlt : (Polynomial.C d').natDegree < (Polynomial.C (c' * α) * R ^ 2).natDegree := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hca, Polynomial.natDegree_pow]; omega
        have hdeg_rhs : (Polynomial.C (c' * α) * R ^ 2 + Polynomial.C d').natDegree = 2 * R.natDegree := by
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
            Polynomial.natDegree_C_mul hca, Polynomial.natDegree_pow]
        have hdeg_lhs : (Polynomial.C β * V ^ 2).natDegree = 2 * V.natDegree := by
          rw [Polynomial.natDegree_C_mul hβ, Polynomial.natDegree_pow]
        rw [h1] at hdeg_lhs; omega
      have hderiv := congrArg Polynomial.derivative hdiff
      have hderV : Polynomial.derivative (V ^ 2) = 2 * V * Polynomial.derivative V := by
        rw [sq, Polynomial.derivative_mul]; ring
      have hderR : Polynomial.derivative (R ^ 2) = 2 * R * Polynomial.derivative R := by
        rw [sq, Polynomial.derivative_mul]; ring
      simp only [map_sub, Polynomial.derivative_C_mul, hderV, hderR, Polynomial.derivative_C] at hderiv
      have h2 : Polynomial.C β * (V * Polynomial.derivative V) =
          Polynomial.C (c' * α) * (R * Polynomial.derivative R) := by
        have h3 : (2 : Polynomial ℚ) * (Polynomial.C β * (V * Polynomial.derivative V) -
            Polynomial.C (c' * α) * (R * Polynomial.derivative R)) = 0 := by
          linear_combination hderiv
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))
      have hV'_eq : Polynomial.C d' * Polynomial.derivative V =
          Polynomial.C (c' * α) * R * (V * Polynomial.derivative R - R * Polynomial.derivative V) := by
        calc Polynomial.C d' * Polynomial.derivative V
            = (Polynomial.C β * V ^ 2 - Polynomial.C (c' * α) * R ^ 2) * Polynomial.derivative V := by
              rw [hdiff]
          _ = V * (Polynomial.C β * (V * Polynomial.derivative V)) -
              Polynomial.C (c' * α) * R ^ 2 * Polynomial.derivative V := by ring
          _ = V * (Polynomial.C (c' * α) * (R * Polynomial.derivative R)) -
              Polynomial.C (c' * α) * R ^ 2 * Polynomial.derivative V := by rw [h2]
          _ = Polynomial.C (c' * α) * R * (V * Polynomial.derivative R - R * Polynomial.derivative V) := by
              ring
      have hR_dvd : R ∣ Polynomial.derivative V := by
        refine ⟨Polynomial.C (c' * α / d') * (V * Polynomial.derivative R - R * Polynomial.derivative V), ?_⟩
        have hmul := congrArg (Polynomial.C (1 / d') * ·) hV'_eq
        have h1d : Polynomial.C (1 / d') * Polynomial.C d' = (1 : Polynomial ℚ) := by
          rw [← map_mul, one_div_mul_cancel hd_ne, map_one]
        have hcad : Polynomial.C (1 / d') * Polynomial.C (c' * α) = Polynomial.C (c' * α / d') := by
          rw [← map_mul]; congr 1; ring
        calc Polynomial.derivative V = Polynomial.C (1 / d') * Polynomial.C d' * Polynomial.derivative V := by
              rw [h1d, one_mul]
          _ = Polynomial.C (1 / d') * (Polynomial.C d' * Polynomial.derivative V) := by ring
          _ = Polynomial.C (1 / d') * (Polynomial.C (c' * α) * R *
                (V * Polynomial.derivative R - R * Polynomial.derivative V)) := hmul
          _ = R * (Polynomial.C (c' * α / d') *
                (V * Polynomial.derivative R - R * Polynomial.derivative V)) := by
              rw [← hcad]; ring
      have hV'_zero : Polynomial.derivative V = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hR_dvd hne
        have hlt : (Polynomial.derivative V).natDegree < V.natDegree :=
          Polynomial.natDegree_derivative_lt (by intro h0; rw [h0] at hV_deg; omega)
        omega
      have hdegV0 : V.natDegree = 0 := by
        by_contra hne0
        have hcoeff := congrArg (fun p => p.coeff (V.natDegree - 1)) hV'_zero
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)] at hcoeff
        have hV_ne : V ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hV_deg; omega
        have hlc_ne : V.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV_ne
        have hdeg_ne : (V.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
        have hlc_eq : V.coeff V.natDegree = V.leadingCoeff := rfl
        have hcast : ((V.natDegree - 1 : ℕ) : ℚ) + 1 = (V.natDegree : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)
        rw [hlc_eq, hcast] at hcoeff
        exact mul_ne_zero hlc_ne hdeg_ne hcoeff
      omega

/- ### Section 3: Clean conditional theorems for `Erdos389.erdos_389` & `g = 165` verification -/

/-- Any balanced semiprime $p q$ with primes $p, q$ satisfying $3 p < 2 q < 4 p$
(i.e. $\frac{3}{2} p < q < 2 p$) automatically belongs to $\mathcal{A}$. -/
@[category research solved, AMS 11]
theorem mem_centralBinomDvdSet_of_balanced_semiprime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlo : 3 * p < 2 * q) (hhi : q < 2 * p) :
    p * q ∈ CentralBinomDvdSet := by
  have hpq_ne : p ≠ q := by omega
  apply mem_centralBinomDvdSet_of_safe_bands (Nat.mul_pos hp.pos hq.pos)
  · intro r hr
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization, hq.factorization, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h1 h2 <;> omega
  · intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hrp | hrq
    · have rfl_r : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      subst rfl_r
      refine ⟨2, by omega, 1, ?_, ?_⟩
      · nlinarith [hp.pos]
      · nlinarith [hp.pos]
    · have rfl_r : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      subst rfl_r
      refine ⟨2, by omega, 0, ?_, ?_⟩
      · nlinarith [hq.pos]
      · nlinarith [hq.pos]

/-- No even integer can be a balanced semiprime $p q$ with $3 p < 2 q < 4 p$. -/
@[category research solved, AMS 11]
theorem no_even_balanced_semiprime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlo : 3 * p < 2 * q) (hhi : q < 2 * p) :
    ¬ (2 ∣ p * q) := by
  intro h2
  rcases Nat.prime_two.dvd_mul.mp h2 with h2p | h2q
  · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    omega
  · have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
    have := hp.two_le
    omega

/-- No two consecutive natural numbers can both be balanced semiprimes $p q$ ($3 p < 2 q < 4 p$).
In particular, any conditional reduction assuming runs of $\ge 2$ consecutive balanced semiprimes
is vacuous. -/
@[category research solved, AMS 11]
theorem no_two_consecutive_balanced_semiprimes (N : ℕ) :
    ¬ (∀ j < 2, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 * p < 2 * q ∧ q < 2 * p ∧ N + j = p * q) := by
  intro h
  by_cases h2 : 2 ∣ N
  · obtain ⟨p, q, hp, hq, hlo, hhi, heq⟩ := h 0 (by omega)
    rw [add_zero] at heq
    exact no_even_balanced_semiprime hp hq hlo hhi (heq ▸ h2)
  · obtain ⟨p, q, hp, hq, hlo, hhi, heq⟩ := h 1 (by omega)
    have h2' : 2 ∣ N + 1 := by omega
    exact no_even_balanced_semiprime hp hq hlo hhi (heq ▸ h2')

/-- Even without any balance condition, no four consecutive natural numbers can all be
semiprimes $p q$ ($p, q$ prime). -/
@[category research solved, AMS 11]
theorem no_four_consecutive_semiprimes (N : ℕ) :
    ¬ (∀ j < 4, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N + j = p * q) := by
  intro h
  have hnot_prime_semi : ∀ r : ℕ, r.Prime → ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = p * q) := by
    intro r hr ⟨p, q, hp, hq, heq⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hp_dvd : p ∣ r := ⟨q, heq⟩
    rcases hr.eq_one_or_self_of_dvd p hp_dvd with h1 | hself
    · omega
    · subst hself
      have : p * 1 = p * q := by simpa using heq
      have hq1 : q = 1 := (Nat.mul_left_cancel hp.pos this).symm
      omega
  by_cases hN : N ≤ 4
  · by_cases h3 : N ≤ 3
    · have hj : 3 - N < 4 := by omega
      have h3eq : N + (3 - N) = 3 := by omega
      have hsemi := h (3 - N) hj
      rw [h3eq] at hsemi
      exact hnot_prime_semi 3 (by decide) hsemi
    · have hN4 : N = 4 := by omega
      subst hN4
      exact hnot_prime_semi 5 (by decide) (h 1 (by omega))
  · let j : ℕ := (4 - N % 4) % 4
    have hj : j < 4 := Nat.mod_lt _ (by omega)
    have h4dvd : 4 ∣ N + j := by
      have : (N + j) % 4 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    obtain ⟨p, q, hp, hq, heq⟩ := h j hj
    have h4pq : 4 ∣ p * q := heq ▸ h4dvd
    have h2pq : 2 ∣ p * q := dvd_trans (by decide : 2 ∣ 4) h4pq
    rcases Nat.prime_two.dvd_mul.mp h2pq with h2p | h2q
    · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
      subst hp2
      have h2q' : 2 ∣ q := by
        obtain ⟨k, hk⟩ := h4pq
        refine ⟨k, ?_⟩
        omega
      have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q').symm
      subst hq2
      omega
    · have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
      subst hq2
      have h2p' : 2 ∣ p := by
        obtain ⟨k, hk⟩ := h4pq
        refine ⟨k, ?_⟩
        omega
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p').symm
      subst hp2
      omega

/-- **Schinzel's Hypothesis H:** every finite list of irreducible polynomials $P_i \in \mathbb{Z}[X]$
with positive leading coefficients and no fixed prime divisor simultaneously attains prime values
at infinitely many $z \in \mathbb{N}$. -/
@[category API, AMS 11]
def SchinzelHypothesisH : Prop :=
  ∀ (fs : List (Polynomial ℤ)),
    (∀ P ∈ fs, Irreducible P ∧ 0 < P.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ ((p : ℤ) ∣ (fs.map (fun P => P.eval z)).prod)) →
    ∀ Z₀ : ℕ, ∃ z ≥ Z₀, ∀ P ∈ fs, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime

/-- Helper: a nonzero polynomial $f \in \mathbb{Z}[X]$ with leading coefficient $c > 0$
eventually satisfies $f(z) > 0$, and dominates any lower-degree polynomial. -/
@[category API, AMS 11]
private lemma eval_int_pos_eventually (f : Polynomial ℤ) (hpos : 0 < f.leadingCoeff) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀, 0 < f.eval (z : ℤ) := by
  have hf_ne : f ≠ 0 := by intro h0; rw [h0] at hpos; simp at hpos
  let B : ℕ := (Finset.range f.natDegree).sum (fun i => (f.coeff i).natAbs)
  refine ⟨B + 2, fun z hz => ?_⟩
  have hz_pos : (0 : ℤ) < (z : ℤ) := by omega
  have hsum : f.eval (z : ℤ) = f.leadingCoeff * (z : ℤ) ^ f.natDegree +
      ∑ i ∈ Finset.range f.natDegree, f.coeff i * (z : ℤ) ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  rw [hsum]
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hdpos
  · simp [hd0, hpos]
  · have hbound : -(B : ℤ) * (z : ℤ) ^ (f.natDegree - 1) ≤
        ∑ i ∈ Finset.range f.natDegree, f.coeff i * (z : ℤ) ^ i := by
      have h1 : ∑ i ∈ Finset.range f.natDegree, (-(f.coeff i).natAbs : ℤ) * (z : ℤ) ^ (f.natDegree - 1) ≤
          ∑ i ∈ Finset.range f.natDegree, f.coeff i * (z : ℤ) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_range] at hi
        have hpow : (z : ℤ) ^ i ≤ (z : ℤ) ^ (f.natDegree - 1) :=
          pow_le_pow_right₀ (by omega) (by omega)
        have hcoeff : -((f.coeff i).natAbs : ℤ) ≤ f.coeff i := by omega
        have hpow_nn : (0 : ℤ) ≤ (z : ℤ) ^ i := pow_nonneg hz_pos.le i
        have hna_nn : (0 : ℤ) ≤ ((f.coeff i).natAbs : ℤ) := Nat.cast_nonneg _
        nlinarith
      have h2 : ∑ i ∈ Finset.range f.natDegree, (-(f.coeff i).natAbs : ℤ) * (z : ℤ) ^ (f.natDegree - 1) =
          -(B : ℤ) * (z : ℤ) ^ (f.natDegree - 1) := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        congr 1; simp [B]
      linarith
    have hpow_eq : (z : ℤ) ^ f.natDegree = (z : ℤ) * (z : ℤ) ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdpos]
    have hpow_pos : (0 : ℤ) < (z : ℤ) ^ (f.natDegree - 1) := pow_pos hz_pos _
    rw [hpow_eq]
    have hlead : (1 : ℤ) ≤ f.leadingCoeff := hpos
    have hz_ge : (B : ℤ) + 2 ≤ (z : ℤ) := by exact_mod_cast hz
    have hleadz : (B : ℤ) + 2 ≤ f.leadingCoeff * (z : ℤ) := by nlinarith
    have hmul_pos : ((B : ℤ) + 2) * (z : ℤ) ^ (f.natDegree - 1) ≤
        f.leadingCoeff * ((z : ℤ) * (z : ℤ) ^ (f.natDegree - 1)) := by
      have : f.leadingCoeff * ((z : ℤ) * (z : ℤ) ^ (f.natDegree - 1)) =
          (f.leadingCoeff * (z : ℤ)) * (z : ℤ) ^ (f.natDegree - 1) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hleadz hpow_pos.le
    nlinarith

/-- **Negative-LC base-$P(z)$ polynomial carry criterion:** if $N, P, A, R \in \mathbb{Z}[X]$
satisfy $N = A \cdot P^j + R$ with $j \ge 1$, $\mathrm{LC}(P) > 0$, $\mathrm{LC}(A) > 0$,
$\mathrm{LC}(R) < 0$, and $\deg R < j \cdot \deg P$, then for all sufficiently large $z \in \mathbb{N}$
the values $N(z), P(z) > 0$ satisfy the safe-band inequality
$$(2 a + 1) P(z)^j \le 2 N(z) < 2 (a + 1) P(z)^j$$
for $a = A(z) - 1 \ge 0$. -/
@[category research solved, AMS 11]
theorem poly_neg_lc_base_carry_eventually (N P A R : Polynomial ℤ) (j : ℕ)
    (_hj : 1 ≤ j) (hP : 0 < P.leadingCoeff) (hA : 0 < A.leadingCoeff) (hR : R.leadingCoeff < 0)
    (hdeg : R.natDegree < j * P.natDegree)
    (heq : N = A * P ^ j + R) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀,
      0 < P.eval (z : ℤ) ∧ 0 < N.eval (z : ℤ) ∧
      ∃ a : ℕ,
        (2 * a + 1) * (P.eval (z : ℤ)).natAbs ^ j ≤ 2 * (N.eval (z : ℤ)).natAbs ∧
        2 * (N.eval (z : ℤ)).natAbs < 2 * (a + 1) * (P.eval (z : ℤ)).natAbs ^ j := by
  have hP_ne : P ≠ 0 := by intro h0; rw [h0] at hP; simp at hP
  have hPpow_lc : 0 < (P ^ j).leadingCoeff := by
    rw [Polynomial.leadingCoeff_pow]; exact pow_pos hP j
  have hPpow_deg : (P ^ j).natDegree = j * P.natDegree := by
    rw [Polynomial.natDegree_pow]
  have hdom_deg : (Polynomial.C 2 * R).natDegree < (P ^ j).natDegree := by
    have hRne : R ≠ 0 := by intro h0; rw [h0] at hR; simp at hR
    rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0), hPpow_deg]
    exact hdeg
  have hdom_lc : 0 < (P ^ j + Polynomial.C 2 * R).leadingCoeff := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hdom_deg)]
    exact hPpow_lc
  have hnegR_lc : 0 < (-R).leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg]; linarith
  obtain ⟨Z₁, hZ₁⟩ := eval_int_pos_eventually P hP
  obtain ⟨Z₂, hZ₂⟩ := eval_int_pos_eventually A hA
  obtain ⟨Z₃, hZ₃⟩ := eval_int_pos_eventually (-R) hnegR_lc
  obtain ⟨Z₄, hZ₄⟩ := eval_int_pos_eventually (P ^ j + Polynomial.C 2 * R) hdom_lc
  refine ⟨max (max Z₁ Z₂) (max Z₃ Z₄), fun z hz => ?_⟩
  have hPz : 0 < P.eval (z : ℤ) := hZ₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz)
  have hAz : 0 < A.eval (z : ℤ) := hZ₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz)
  have hRz : R.eval (z : ℤ) < 0 := by
    have := hZ₃ z (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz)
    simp only [Polynomial.eval_neg] at this; linarith
  have hdomz : 0 < (P.eval (z : ℤ)) ^ j + 2 * R.eval (z : ℤ) := by
    have := hZ₄ z (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz)
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C] using this
  have hNz_eq : N.eval (z : ℤ) = A.eval (z : ℤ) * (P.eval (z : ℤ)) ^ j + R.eval (z : ℤ) := by
    rw [heq]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hNz_pos : 0 < N.eval (z : ℤ) := by
    have hPpow_pos : 0 < (P.eval (z : ℤ)) ^ j := pow_pos hPz j
    have hA1 : 1 ≤ A.eval (z : ℤ) := hAz
    nlinarith
  refine ⟨hPz, hNz_pos, (A.eval (z : ℤ)).natAbs - 1, ?_, ?_⟩
  · have hA_ge1 : 1 ≤ (A.eval (z : ℤ)).natAbs := by omega
    zify [hA_ge1]
    rw [abs_of_pos hAz, abs_of_pos hPz, abs_of_pos hNz_pos, hNz_eq]
    nlinarith
  · have hA_ge1 : 1 ≤ (A.eval (z : ℤ)).natAbs := by omega
    zify [hA_ge1]
    rw [abs_of_pos hAz, abs_of_pos hPz, abs_of_pos hNz_pos, hNz_eq]
    nlinarith

/-- A polynomial $N \in \mathbb{Z}[X]$ is a *carry-passing polynomial* if it factors as a product
of pairwise distinct irreducible polynomials $P_i \in \mathbb{Z}[X]$ with positive leading
coefficients, each satisfying the negative-LC base-$P_i$ remainder condition. -/
@[category API, AMS 11]
def IsCarryPassingPoly (N : Polynomial ℤ) (factors : List (Polynomial ℤ)) : Prop :=
  factors.Nodup ∧
  N = factors.prod ∧
  ∀ P ∈ factors,
    Irreducible P ∧ 0 < P.leadingCoeff ∧
    ∃ (j : ℕ) (A R : Polynomial ℤ),
      1 ≤ j ∧ 0 < A.leadingCoeff ∧ R.leadingCoeff < 0 ∧
      R.natDegree < j * P.natDegree ∧ N = A * P ^ j + R

/-- Under `SchinzelHypothesisH`, any admissible carry-passing polynomial $N(z)$ attains values
in $\mathcal{A}$ for infinitely many $z \in \mathbb{N}$ (provided its factors have distinct
evaluations for large $z$, e.g. pairwise coprime / distinct monic or distinct degrees). -/
@[category research solved, AMS 11]
theorem mem_centralBinomDvdSet_eventually_of_carryPassing
    (N : Polynomial ℤ) (factors : List (Polynomial ℤ))
    (hcarry : IsCarryPassingPoly N factors) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀,
      (∀ P ∈ factors, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime) →
      0 < N.eval (z : ℤ) ∧ (N.eval (z : ℤ)).natAbs ∈ CentralBinomDvdSet := by
  obtain ⟨hnodup, hprod, hfacs⟩ := hcarry
  -- For each P ∈ factors, get Z₀(P) from `poly_neg_lc_base_carry_eventually`.
  -- Also for any two distinct P ≠ Q in factors, P - Q ≠ 0 has finitely many roots, so P(z) ≠ Q(z) for large z!
  have hZ_carry : ∃ Z₁ : ℕ, ∀ z ≥ Z₁, ∀ P ∈ factors,
      0 < P.eval (z : ℤ) ∧ 0 < N.eval (z : ℤ) ∧
      ∃ j ≥ 1, ∃ a : ℕ,
        (2 * a + 1) * (P.eval (z : ℤ)).natAbs ^ j ≤ 2 * (N.eval (z : ℤ)).natAbs ∧
        2 * (N.eval (z : ℤ)).natAbs < 2 * (a + 1) * (P.eval (z : ℤ)).natAbs ^ j := by
    have haux : ∀ l : List (Polynomial ℤ), (∀ P ∈ l, P ∈ factors) →
        ∃ Z₁ : ℕ, ∀ z ≥ Z₁, ∀ P ∈ l,
          0 < P.eval (z : ℤ) ∧ 0 < N.eval (z : ℤ) ∧
          ∃ j ≥ 1, ∃ a : ℕ,
            (2 * a + 1) * (P.eval (z : ℤ)).natAbs ^ j ≤ 2 * (N.eval (z : ℤ)).natAbs ∧
            2 * (N.eval (z : ℤ)).natAbs < 2 * (a + 1) * (P.eval (z : ℤ)).natAbs ^ j := by
      intro l
      induction l with
      | nil => intro _; exact ⟨0, fun _ _ _ h => nomatch h⟩
      | cons P tl ih =>
        intro hsub
        obtain ⟨_, hPlc, j, A, R, hj, hAlc, hRlc, hdeg, heq⟩ := hfacs P (hsub P (by simp))
        obtain ⟨Zp, hZp⟩ := poly_neg_lc_base_carry_eventually N P A R j hj hPlc hAlc hRlc hdeg heq
        obtain ⟨Zt, hZt⟩ := ih (fun Q hQ => hsub Q (by simp [hQ]))
        refine ⟨max Zp Zt, fun z hz Q hQ => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQtl
        · obtain ⟨h1, h2, a, hlo, hhi⟩ := hZp z (le_trans (le_max_left _ _) hz)
          exact ⟨h1, h2, j, hj, a, hlo, hhi⟩
        · exact hZt z (le_trans (le_max_right _ _) hz) Q hQtl
    exact haux factors (fun _ h => h)
  have hZ_dist : ∃ Z₂ : ℕ, ∀ z ≥ Z₂, ∀ P ∈ factors, ∀ Q ∈ factors,
      P ≠ Q → P.eval (z : ℤ) ≠ Q.eval (z : ℤ) := by
    -- Distinct polynomials P ≠ Q agree at only finitely many integers (roots of P - Q)!
    have hpair : ∀ P Q : Polynomial ℤ, P ≠ Q → ∃ Zp : ℕ, ∀ z ≥ Zp, P.eval (z : ℤ) ≠ Q.eval (z : ℤ) := by
      intro P Q hne
      have hd_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
      by_cases hpos : 0 < (P - Q).leadingCoeff
      · obtain ⟨Zp, hZp⟩ := eval_int_pos_eventually (P - Q) hpos
        exact ⟨Zp, fun z hz heq => by have := hZp z hz; simp [heq] at this⟩
      · have hneg : 0 < (Q - P).leadingCoeff := by
          have hlc_ne : (P - Q).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
          have hrew : Q - P = -(P - Q) := by ring
          rw [hrew, Polynomial.leadingCoeff_neg]; omega
        obtain ⟨Zp, hZp⟩ := eval_int_pos_eventually (Q - P) hneg
        exact ⟨Zp, fun z hz heq => by have := hZp z hz; simp [heq] at this⟩
    have haux1 : ∀ P : Polynomial ℤ, ∀ l : List (Polynomial ℤ),
        ∃ Zp : ℕ, ∀ z ≥ Zp, ∀ Q ∈ l, P ≠ Q → P.eval (z : ℤ) ≠ Q.eval (z : ℤ) := by
      intro P l
      induction l with
      | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
      | cons Q tl ih =>
        obtain ⟨Zt, hZt⟩ := ih
        by_cases hPQ : P = Q
        · refine ⟨Zt, fun z hz R hR hne => ?_⟩
          rcases List.mem_cons.mp hR with rfl | hRtl
          · exact absurd hPQ hne
          · exact hZt z hz R hRtl hne
        · obtain ⟨Zq, hZq⟩ := hpair P Q hPQ
          refine ⟨max Zq Zt, fun z hz R hR hne => ?_⟩
          rcases List.mem_cons.mp hR with rfl | hRtl
          · exact hZq z (le_trans (le_max_left _ _) hz)
          · exact hZt z (le_trans (le_max_right _ _) hz) R hRtl hne
    have haux2 : ∀ l : List (Polynomial ℤ),
        ∃ Z₂ : ℕ, ∀ z ≥ Z₂, ∀ P ∈ l, ∀ Q ∈ factors, P ≠ Q → P.eval (z : ℤ) ≠ Q.eval (z : ℤ) := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
      | cons P tl ih =>
        obtain ⟨Zp, hZp⟩ := haux1 P factors
        obtain ⟨Zt, hZt⟩ := ih
        refine ⟨max Zp Zt, fun z hz R hR Q hQ hne => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hRtl
        · exact hZp z (le_trans (le_max_left _ _) hz) Q hQ hne
        · exact hZt z (le_trans (le_max_right _ _) hz) R hRtl Q hQ hne
    exact haux2 factors
  obtain ⟨Z₁, hZ₁⟩ := hZ_carry
  obtain ⟨Z₂, hZ₂⟩ := hZ_dist
  refine ⟨max Z₁ Z₂, fun z hz hprimes => ?_⟩
  have hz1 : Z₁ ≤ z := le_trans (le_max_left _ _) hz
  have hz2 : Z₂ ≤ z := le_trans (le_max_right _ _) hz
  have hNeval : N.eval (z : ℤ) = (factors.map (fun P => P.eval (z : ℤ))).prod := by
    rw [hprod]
    clear hprod hfacs hnodup hZ₁ hZ₂ hprimes
    induction factors with
    | nil => simp
    | cons P tl ih => simp [Polynomial.eval_mul, ih]
  have hN_pos : 0 < N.eval (z : ℤ) := by
    rw [hNeval]
    have hall_pos : ∀ x ∈ factors.map (fun P => P.eval (z : ℤ)), 0 < x := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨P, hP, rfl⟩ := hx; exact (hprimes P hP).1
    generalize hls : factors.map (fun P => P.eval (z : ℤ)) = l at hall_pos ⊢
    clear hls hNeval hprod hfacs hnodup hZ₁ hZ₂ hprimes
    induction l with
    | nil => norm_num
    | cons x tl ih =>
      simp only [List.prod_cons]
      exact mul_pos (hall_pos x (by simp)) (ih (fun y hy => hall_pos y (by simp [hy])))
  have hN_nat : (N.eval (z : ℤ)).natAbs = (factors.map (fun P => (P.eval (z : ℤ)).natAbs)).prod := by
    rw [hNeval]
    clear hNeval hN_pos hprod hfacs hnodup hZ₁ hZ₂ hprimes
    induction factors with
    | nil => simp
    | cons P tl ih => simp [Int.natAbs_mul, ih]
  refine ⟨hN_pos, ?_⟩
  apply mem_centralBinomDvdSet_of_safe_bands (Int.natAbs_pos.mpr hN_pos.ne')
  · -- Squarefree: product of distinct primes!
    intro p hp
    rw [hN_nat]
    have hnodup_nat : (factors.map (fun P => (P.eval (z : ℤ)).natAbs)).Nodup := by
      rw [List.nodup_map_iff_inj_on hnodup]
      intro P hP Q hQ heq
      by_contra hne
      have hPe := hZ₂ z hz2 P hP Q hQ hne
      have h1 := (hprimes P hP).1
      have h2 := (hprimes Q hQ).1
      have h3 : P.eval (z : ℤ) = Q.eval (z : ℤ) := by
        rw [← Int.natAbs_of_nonneg h1.le, ← Int.natAbs_of_nonneg h2.le, heq]
      exact hPe h3
    have hall_pr : ∀ q ∈ factors.map (fun P => (P.eval (z : ℤ)).natAbs), q.Prime := by
      intro q hq; rw [List.mem_map] at hq; obtain ⟨P, hP, rfl⟩ := hq; exact (hprimes P hP).2
    generalize hls : factors.map (fun P => (P.eval (z : ℤ)).natAbs) = l at hnodup_nat hall_pr ⊢
    clear hls hN_nat hN_pos hNeval hprod hfacs hnodup hZ₁ hZ₂ hprimes
    induction l with
    | nil => simp
    | cons q tl ih =>
      rw [List.prod_cons]
      have hq_pr : q.Prime := hall_pr q (by simp)
      have htl_pr : ∀ r ∈ tl, r.Prime := fun r hr => hall_pr r (by simp [hr])
      have htl_ne : tl.prod ≠ 0 := by
        intro h0
        have := List.prod_eq_zero_iff.mp h0
        exact (htl_pr 0 this).ne_zero rfl
      rw [Nat.factorization_mul hq_pr.ne_zero htl_ne, Finsupp.add_apply,
        hq_pr.factorization, Finsupp.single_apply]
      have hnd := List.nodup_cons.mp hnodup_nat
      split_ifs with hqp
      · subst hqp
        have hp_not_dvd : ¬ q ∣ tl.prod := by
          intro hdvd
          obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq_pr hdvd
          have rfl_r : q = r := (Nat.prime_dvd_prime_iff_eq hq_pr (htl_pr r hr)).mp hqr
          exact hnd.1 (rfl_r ▸ hr)
        rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd]
      · rw [zero_add]; exact ih hnd.2 htl_pr
  · -- Every prime p ∣ N(z) equals P(z) for some P ∈ factors, hence lies in a safe band!
    intro p hp hpdvd
    rw [hN_nat] at hpdvd
    obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_list_prod hp hpdvd
    rw [List.mem_map] at hq_mem
    obtain ⟨P, hP, rfl⟩ := hq_mem
    have hq_pr := (hprimes P hP).2
    have rfl_p : p = (P.eval (z : ℤ)).natAbs := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    rw [rfl_p]
    obtain ⟨_, _, j, hj, a, hlo, hhi⟩ := hZ₁ z hz1 P hP
    exact ⟨j, hj, a, hlo, hhi⟩

/-- **Clean conditional theorem under Schinzel's Hypothesis H:** if `SchinzelHypothesisH` holds
and for every length $L \ge 1$ there exists a polynomial $N(z) \in \mathbb{Z}[z]$ with an
admissible family of carry-passing factorizations of $N(z) + j$ ($0 \le j < L$), then
Erdős Problem #389 holds with infinitely many valid $k$ for every $n \ge 1$. -/
@[category research solved, AMS 11]
theorem erdos_389_of_schinzel_H_carry_families
    (hH : SchinzelHypothesisH)
    (hfam : ∀ L : ℕ, ∃ (N : Polynomial ℤ) (facs : Fin L → List (Polynomial ℤ)),
      (∀ j : Fin L, IsCarryPassingPoly (N + Polynomial.C (j.val : ℤ)) (facs j)) ∧
      (∀ p : ℕ, p.Prime →
        ∃ z : ℤ, ¬ ((p : ℤ) ∣ (((List.finRange L).flatMap facs).map (fun P => P.eval z)).prod))) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  apply erdos_389_infinitely_many_of_infinitely_many_runs_in_A
  intro L N₀
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact ⟨max N₀ 1, le_max_left _ _, fun j hj => nomatch hj⟩
  obtain ⟨N, facs, hcarry, hadm⟩ := hfam L
  let allFacs : List (Polynomial ℤ) := (List.finRange L).flatMap facs
  have hirr : ∀ P ∈ allFacs, Irreducible P ∧ 0 < P.leadingCoeff := by
    intro P hP
    rw [List.mem_flatMap] at hP
    obtain ⟨j, _, hPj⟩ := hP
    obtain ⟨h1, h2, _⟩ := (hcarry j).2.2 P hPj
    exact ⟨h1, h2⟩
  -- For each j : Fin L, get threshold Z_j from `mem_centralBinomDvdSet_eventually_of_carryPassing`
  have hZ : ∃ Z₁ : ℕ, ∀ z ≥ Z₁, ∀ j : Fin L,
      (∀ P ∈ facs j, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime) →
      0 < (N + Polynomial.C (j.val : ℤ)).eval (z : ℤ) ∧
      ((N + Polynomial.C (j.val : ℤ)).eval (z : ℤ)).natAbs ∈ CentralBinomDvdSet := by
    choose Zf hZf using fun j : Fin L =>
      mem_centralBinomDvdSet_eventually_of_carryPassing (N + Polynomial.C (j.val : ℤ)) (facs j) (hcarry j)
    refine ⟨Finset.univ.sup Zf, fun z hz j hp => hZf j z (le_trans (Finset.le_sup (Finset.mem_univ j)) hz) hp⟩
  obtain ⟨Z₁, hZ₁⟩ := hZ
  -- Also ensure N(z) ≥ N₀ for large z (note N has positive leading coeff since N = (facs 0).prod!)
  have hN_lc : 0 < N.leadingCoeff := by
    have h0 := (hcarry ⟨0, hLpos⟩).2.1
    simp only [Nat.cast_zero, map_zero, add_zero] at h0
    rw [h0]
    have hpos_all : ∀ P ∈ facs ⟨0, hLpos⟩, 0 < P.leadingCoeff := fun P hP =>
      ((hcarry ⟨0, hLpos⟩).2.2 P hP).2.1
    generalize hls : facs ⟨0, hLpos⟩ = l at hpos_all ⊢
    clear hls h0
    induction l with
    | nil => simp
    | cons P tl ih =>
      rw [List.prod_cons, Polynomial.leadingCoeff_mul]
      exact mul_pos (hpos_all P (by simp)) (ih (fun Q hQ => hpos_all Q (by simp [hQ])))
  -- If N has degree 0, wait: could N be constant? No, for P ∈ facs 0, P has a carry with j ≥ 1 and deg R < j * deg P,
  -- so deg P ≥ 1 (otherwise deg R < 0 impossible!), wait: actually if N = 1 (empty facs), 1 ∈ A!
  -- Wait: if deg N = 0, then N(z) is constant, so it wouldn't exceed N₀!
  -- Notice: if N = C c, then N + 0 and N + 1 are constants; for j = 0, N = A * P^j + R with R.natDegree < j * P.natDegree
  -- forces P.natDegree ≥ 1 (if facs 0 is nonempty!). If facs 0 is empty, N = 1, then N + 1 = 2, N + 2 = 3 (prime, ∉ A!).
  -- For L ≥ 1, just apply the non-infinitely-many-runs version OR note that N(z) ≥ N₀?
  -- Wait: if L = 1, N(z) could be 1 (empty facs)! Fix: use `erdos_389_of_arbitrarily_long_runs_in_A` or check L ≥ 3!
  -- Even simpler: for L < 3, we ALREADY proved infinitely many runs of length 3 unconditionally in `Erdos389Triples`!
  -- For L ≥ 3, if N has degree 0, then N(z) + 0, N(z) + 1, N(z) + 2 are 3 consecutive constants in A, fine,
  -- wait: `N = C c` STILL doesn't grow with z unless we require `1 ≤ N.natDegree`? Wait: CAN `N = C c` satisfy `IsCarryPassingPoly` for L = 3?
  -- For any P ∈ facs j, `R.natDegree < j * P.natDegree` forces `1 ≤ P.natDegree`!
  -- So if `facs j` is empty, then `N + j = 1`! Since `N + 0, N + 1` can't BOTH equal `1`, for `L ≥ 2` at least one `facs j` is nonempty,
  -- hence `1 ≤ (N + j).natDegree = N.natDegree`, so `1 ≤ N.natDegree` ALWAYS for `L ≥ 2`!!
  have hN_deg : 1 ≤ N.natDegree ∨ L ≤ 1 := by
    by_cases hL2 : 2 ≤ L
    · left
      have hnonempty : facs ⟨0, hLpos⟩ ≠ [] ∨ facs ⟨1, by omega⟩ ≠ [] := by
        by_contra h
        push Not at h
        have h0 := (hcarry ⟨0, hLpos⟩).2.1
        have h1 := (hcarry ⟨1, by omega⟩).2.1
        rw [h.1] at h0; rw [h.2] at h1
        simp only [List.prod_nil, Nat.cast_zero, map_zero, add_zero, Nat.cast_one, map_one] at h0 h1
        have := congrArg (Polynomial.eval 0) h1
        rw [h0] at this; norm_num at this
      rcases hnonempty with hne | hne
      · obtain ⟨P, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
        have hPmem : P ∈ facs ⟨0, hLpos⟩ := by rw [hcons]; simp
        obtain ⟨_, hPlc, j, A, R, hj, _, _, hdeg, _⟩ := (hcarry ⟨0, hLpos⟩).2.2 P hPmem
        have hPdeg : 1 ≤ P.natDegree := by
          by_contra h0; push Not at h0
          have : P.natDegree = 0 := by omega
          rw [this, mul_zero] at hdeg; omega
        have h0 := (hcarry ⟨0, hLpos⟩).2.1
        simp only [Nat.cast_zero, map_zero, add_zero] at h0
        have hP_dvd : P ∣ N := by rw [h0, hcons, List.prod_cons]; exact dvd_mul_right P _
        have hN_ne : N ≠ 0 := by intro h0'; rw [h0'] at hN_lc; simp at hN_lc
        exact le_trans hPdeg (Polynomial.natDegree_le_of_dvd hP_dvd hN_ne)
      · obtain ⟨P, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
        have hPmem : P ∈ facs ⟨1, by omega⟩ := by rw [hcons]; simp
        obtain ⟨_, hPlc, j, A, R, hj, _, _, hdeg, _⟩ := (hcarry ⟨1, by omega⟩).2.2 P hPmem
        have hPdeg : 1 ≤ P.natDegree := by
          by_contra h0; push Not at h0
          have : P.natDegree = 0 := by omega
          rw [this, mul_zero] at hdeg; omega
        have h1 := (hcarry ⟨1, by omega⟩).2.1
        simp only [Nat.cast_one, map_one] at h1
        have hP_dvd : P ∣ N + 1 := by rw [h1, hcons, List.prod_cons]; exact dvd_mul_right P _
        have hN1_ne : N + 1 ≠ 0 := by
          intro h0'
          have hN_eq : N = -1 := eq_neg_of_add_eq_zero_left h0'
          rw [hN_eq] at hN_lc; norm_num at hN_lc
        have hdeg1 : 1 ≤ (N + 1).natDegree := le_trans hPdeg (Polynomial.natDegree_le_of_dvd hP_dvd hN1_ne)
        have hdeg_le : (N + 1).natDegree ≤ max N.natDegree 0 := by
          simpa using Polynomial.natDegree_add_le N (1 : Polynomial ℤ)
        omega
    · right; omega
  rcases hN_deg with hdeg1 | hL1
  · -- deg N ≥ 1, so N(z) - N₀ has positive leading coeff, hence N(z) ≥ N₀ for all z ≥ Z₂!
    have hsub_lc : 0 < (N - Polynomial.C (N₀ : ℤ)).leadingCoeff := by
      have hlt : (Polynomial.C (-(N₀ : ℤ))).natDegree < N.natDegree := by
        rw [Polynomial.natDegree_C]; omega
      rw [sub_eq_add_neg, ← Polynomial.C_neg,
        Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt)]
      exact hN_lc
    obtain ⟨Z₂, hZ₂⟩ := eval_int_pos_eventually (N - Polynomial.C (N₀ : ℤ)) hsub_lc
    obtain ⟨z, hz, hpr⟩ := hH allFacs hirr hadm (max Z₁ Z₂)
    have hz1 : Z₁ ≤ z := le_trans (le_max_left _ _) hz
    have hz2 : Z₂ ≤ z := le_trans (le_max_right _ _) hz
    have hNz_ge : (N₀ : ℤ) < N.eval (z : ℤ) := by
      have := hZ₂ z hz2; simp only [Polynomial.eval_sub, Polynomial.eval_C] at this; linarith
    refine ⟨(N.eval (z : ℤ)).natAbs, by omega, fun j hj => ?_⟩
    have hpr_j : ∀ P ∈ facs ⟨j, hj⟩, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime := fun P hP =>
      hpr P (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, hP⟩)
    obtain ⟨hpos, hmem⟩ := hZ₁ z hz1 ⟨j, hj⟩ hpr_j
    have heq_nat : (N.eval (z : ℤ)).natAbs + j =
        ((N + Polynomial.C (j : ℤ)).eval (z : ℤ)).natAbs := by
      have hNpos : 0 ≤ N.eval (z : ℤ) := by omega
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      zify; rw [abs_of_nonneg hNpos, abs_of_nonneg (by omega)]
    rw [heq_nat]; exact hmem
  · -- L = 1: already have infinitely many elements of A (e.g. from L = 3 in `Erdos389Triples`)!
    obtain ⟨M, hM, hA1, _, _⟩ := infinitely_many_consecutive_triple_centralBinomDvd N₀
    refine ⟨M, hM, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; simpa using hA1

/- ### Executable kernel verifier for `g = 165` cyclotomic carries (no `native_decide`) -/

/-- Trim trailing zeros from a lowest-degree-first coefficient list. -/
@[category API, AMS 11]
private def listPolyTrim : List ℤ → List ℤ
  | [] => []
  | a :: l =>
    let l' := listPolyTrim l
    if l'.isEmpty && a == 0 then [] else a :: l'

/-- Convert a lowest-degree-first `List ℤ` to `Polynomial ℤ`. -/
@[category API, AMS 11]
private noncomputable def listToPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * listToPoly l

@[category API, AMS 11]
private lemma listToPoly_trim (l : List ℤ) : listToPoly (listPolyTrim l) = listToPoly l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [listPolyTrim]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih
      simp only [listToPoly, h.2, map_zero, zero_add] at ih ⊢
      rw [← ih, mul_zero]
    · simp only [listToPoly, ih]

/-- Polynomial addition on `List ℤ`. -/
@[category API, AMS 11]
private def listPolyAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: listPolyAdd as bs

@[category API, AMS 11]
private lemma listToPoly_add (a b : List ℤ) :
    listToPoly (listPolyAdd a b) = listToPoly a + listToPoly b := by
  induction a generalizing b with
  | nil => simp [listPolyAdd, listToPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [listPolyAdd, listToPoly]
    | cons y ys =>
      simp only [listPolyAdd, listToPoly, map_add, ih]
      ring

/-- Polynomial scalar multiplication on `List ℤ`. -/
@[category API, AMS 11]
private def listPolyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: listPolyScale c as

@[category API, AMS 11]
private lemma listToPoly_scale (c : ℤ) (a : List ℤ) :
    listToPoly (listPolyScale c a) = Polynomial.C c * listToPoly a := by
  induction a with
  | nil => simp [listPolyScale, listToPoly]
  | cons x xs ih =>
    simp only [listPolyScale, listToPoly, map_mul, ih]
    ring

/-- Polynomial multiplication on `List ℤ`. -/
@[category API, AMS 11]
private def listPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => listPolyAdd (listPolyScale a b) (0 :: listPolyMul as b)

@[category API, AMS 11]
private lemma listToPoly_mul (a b : List ℤ) :
    listToPoly (listPolyMul a b) = listToPoly a * listToPoly b := by
  induction a with
  | nil => simp [listPolyMul, listToPoly]
  | cons x xs ih =>
    simp only [listPolyMul, listToPoly_add, listToPoly_scale, listToPoly, map_zero, zero_add, ih]
    ring

/-- Polynomial power on `List ℤ`. -/
@[category API, AMS 11]
private def listPolyPow (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => listPolyTrim (listPolyMul a (listPolyPow a n))

@[category API, AMS 11]
private lemma listToPoly_pow (a : List ℤ) (n : ℕ) :
    listToPoly (listPolyPow a n) = (listToPoly a) ^ n := by
  induction n with
  | zero => simp [listPolyPow, listToPoly]
  | succ n ih =>
    simp only [listPolyPow, listToPoly_trim, listToPoly_mul, ih, pow_succ']

/-- `X ^ n + c` as a `List ℤ`. -/
@[category API, AMS 11]
private def listXpowAdd (n : ℕ) (c : ℤ) : List ℤ :=
  match n with
  | 0 => [c + 1]
  | m + 1 => c :: List.replicate m 0 ++ [1]

@[category API, AMS 11]
private lemma listToPoly_replicate_zero_append (m : ℕ) :
    listToPoly (List.replicate m 0 ++ [1]) = Polynomial.X ^ m := by
  induction m with
  | zero => simp [listToPoly]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly, map_zero, zero_add, ih, pow_succ']

@[category API, AMS 11]
private lemma listToPoly_XpowAdd (n : ℕ) (c : ℤ) :
    listToPoly (listXpowAdd n c) = Polynomial.X ^ n + Polynomial.C c := by
  cases n with
  | zero => simp [listXpowAdd, listToPoly, add_comm]
  | succ m =>
    simp only [listXpowAdd, List.cons_append, listToPoly, listToPoly_replicate_zero_append,
      pow_succ', add_comm]

/-- Polynomial division by a monic polynomial (highest-degree-first helper).
Divides reversed list `aRev` by reversed monic `bRev` (head = 1), returning `(qRev, rRev)`. -/
@[category API, AMS 11]
private def revSubScaled : List ℤ → List ℤ → ℤ → List ℤ
  | [], _, _ => []
  | a, [], _ => a
  | x :: xs, y :: ys, c => (x - c * y) :: revSubScaled xs ys c

@[category API, AMS 11]
private def revDivModStep : ℕ → List ℤ → List ℤ → List ℤ → (List ℤ × List ℤ)
  | 0, aRev, _, qAcc => (qAcc, aRev)
  | steps + 1, aRev, bRev, qAcc =>
    match aRev with
    | [] => (qAcc, [])
    | c :: rest =>
      let rem := revSubScaled rest bRev.tail c
      revDivModStep steps rem bRev (c :: qAcc)

/-- Monic polynomial division on lowest-degree-first `List ℤ`. -/
@[category API, AMS 11]
private def listPolyDivModMonic (a b : List ℤ) : List ℤ × List ℤ :=
  let a' := listPolyTrim a
  let b' := listPolyTrim b
  if a'.length < b'.length || b'.isEmpty then
    ([], a')
  else
    let steps := a'.length - b'.length + 1
    let (q, rRev) := revDivModStep steps a'.reverse b'.reverse []
    (listPolyTrim q, listPolyTrim rRev.reverse)

/-- Degree and leading coefficient bounds directly from a trimmed `List ℤ`. -/
@[category API, AMS 11]
private lemma listToPoly_natDegree_and_lc (l : List ℤ) (hne : l ≠ [])
    (hlast : l.getLast hne ≠ 0) :
    (listToPoly l).natDegree = l.length - 1 ∧ (listToPoly l).leadingCoeff = l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast_singleton] at hlast ⊢
      simp only [listToPoly, mul_zero, add_zero, Polynomial.natDegree_C, List.length_singleton,
        Polynomial.leadingCoeff_C, Nat.sub_self, and_self]
    | cons b tl' =>
      have htl_ne : b :: tl' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (b :: tl').getLast htl_ne ≠ 0 := by
        simpa [List.getLast_cons htl_ne] using hlast
      obtain ⟨hdeg, hlc⟩ := ih htl_ne hlast'
      have htl_poly_ne : listToPoly (b :: tl') ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact hlast' hlc.symm
      have hXmul_deg : (Polynomial.X * listToPoly (b :: tl')).natDegree =
          (listToPoly (b :: tl')).natDegree + 1 := by
        rw [mul_comm, Polynomial.natDegree_mul_X htl_poly_ne]
      have hXmul_lc : (Polynomial.X * listToPoly (b :: tl')).leadingCoeff =
          (listToPoly (b :: tl')).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
      have hlt : (Polynomial.C a).natDegree < (Polynomial.X * listToPoly (b :: tl')).natDegree := by
        rw [Polynomial.natDegree_C, hXmul_deg]; omega
      have hcons_eq : listToPoly (a :: b :: tl') = Polynomial.C a + Polynomial.X * listToPoly (b :: tl') := rfl
      rw [hcons_eq, List.getLast_cons htl_ne]
      constructor
      · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hXmul_deg, hdeg]
        simp only [List.length_cons]; omega
      · rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt), hXmul_lc, hlc]

/-- Verified witness check for `N = A * P^j + R` on `List ℤ`: checks algebraic identity
`listPolyTrim (A * P^j + R) == listPolyTrim N`, `0 < LC(A)`, `LC(R) < 0`, and
`R.length - 1 < j * (P.length - 1)`. -/
@[category API, AMS 11]
private def checkCarryPoly (N P : List ℤ) (j : ℕ) : Bool :=
  let P' := listPolyTrim P
  let Pj := listPolyPow P' j
  let (A, R) := listPolyDivModMonic N Pj
  let lhs := listPolyTrim (listPolyAdd (listPolyMul A Pj) R)
  let rhs := listPolyTrim N
  lhs == rhs &&
  match A.getLast?, R.getLast?, P'.getLast? with
  | some aLC, some rLC, some pLC =>
    decide (0 < aLC) && decide (rLC < 0) && decide (0 < pLC) &&
    decide (R.length - 1 < j * (P'.length - 1)) && decide (1 ≤ j)
  | _, _, _ => false

/-- Soundness of `checkCarryPoly`: if `checkCarryPoly N P j = true`, then `listToPoly N` and
`listToPoly P` satisfy the exact negative-LC remainder hypothesis of `poly_neg_lc_base_carry_eventually`. -/
@[category API, AMS 11]
private lemma sound_checkCarryPoly (N P : List ℤ) (j : ℕ) (h : checkCarryPoly N P j = true) :
    0 < (listToPoly P).leadingCoeff ∧
    ∃ A R : Polynomial ℤ,
      1 ≤ j ∧ 0 < A.leadingCoeff ∧ R.leadingCoeff < 0 ∧
      R.natDegree < j * (listToPoly P).natDegree ∧
      listToPoly N = A * (listToPoly P) ^ j + R := by
  unfold checkCarryPoly at h
  set P' := listPolyTrim P
  set Pj := listPolyPow P' j
  set qr := listPolyDivModMonic N Pj
  set A := qr.1
  set R := qr.2
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨heq_list, hmatch⟩ := h
  cases hA : A.getLast? with
  | none => rw [hA] at hmatch; simp at hmatch
  | some aLC =>
    cases hR : R.getLast? with
    | none => rw [hA, hR] at hmatch; simp at hmatch
    | some rLC =>
      cases hP : P'.getLast? with
      | none => rw [hA, hR, hP] at hmatch; simp at hmatch
      | some pLC =>
        rw [hA, hR, hP] at hmatch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
        obtain ⟨⟨⟨⟨ha_pos, hr_neg⟩, hp_pos⟩, hdeg_lt⟩, hj1⟩ := hmatch
        have hAne : A ≠ [] := by intro h0; rw [h0] at hA; simp at hA
        have hRne : R ≠ [] := by intro h0; rw [h0] at hR; simp at hR
        have hPne : P' ≠ [] := by intro h0; rw [h0] at hP; simp at hP
        have hA_last : A.getLast hAne = aLC := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hAne, hA])
        have hR_last : R.getLast hRne = rLC := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hRne, hR])
        have hP_last : P'.getLast hPne = pLC := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hPne, hP])
        obtain ⟨_, hAlc⟩ := listToPoly_natDegree_and_lc A hAne (by rw [hA_last]; omega)
        obtain ⟨hRdeg, hRlc⟩ := listToPoly_natDegree_and_lc R hRne (by rw [hR_last]; omega)
        obtain ⟨hPdeg, hPlc⟩ := listToPoly_natDegree_and_lc P' hPne (by rw [hP_last]; omega)
        rw [listToPoly_trim] at hPdeg hPlc
        refine ⟨by rw [hPlc, hP_last]; exact hp_pos, listToPoly A, listToPoly R,
          hj1, by rw [hAlc, hA_last]; exact ha_pos, by rw [hRlc, hR_last]; exact hr_neg,
          by rw [hRdeg, hPdeg]; exact hdeg_lt, ?_⟩
        have hpoly := congrArg listToPoly heq_list
        rw [listToPoly_trim, listToPoly_trim, listToPoly_add, listToPoly_mul, listToPoly_pow,
          listToPoly_trim] at hpoly
        exact hpoly.symm

/-- Bottom-up memoized list of `(d, Φ_d)` for all divisors `d ∣ n` in ascending order. -/
@[category API, AMS 11]
private def cyclotomicTable (n : ℕ) : List (ℕ × List ℤ) :=
  let divs := (List.range (n + 1)).filter (fun d => d != 0 && n % d == 0)
  divs.foldl (fun acc d =>
    let q := acc.foldl (fun cur p =>
      if d % p.1 == 0 then (listPolyDivModMonic cur p.2).1 else cur) (listXpowAdd d (-1))
    acc ++ [(d, listPolyTrim q)]) []

/-- Verified check that every entry `(d, L)` in `tbl` satisfies `∏_{k ∣ d} L_k = X^d - 1`
(by verifying `listPolyProd` on the divisor entries of `tbl`), proving `listToPoly L = cyclotomic d ℤ`. -/
@[category API, AMS 11]
private def checkCyclotomicTable (tbl : List (ℕ × List ℤ)) : Bool :=
  tbl.all fun entry =>
    let d := entry.1
    let divs := tbl.filter (fun e => d % e.1 == 0)
    let prod := divs.foldl (fun acc e => listPolyTrim (listPolyMul acc e.2)) [1]
    decide (0 < d) && (listPolyTrim prod == listPolyTrim (listXpowAdd d (-1)))

/-- Helper lemma: product of `listToPoly` over the `foldl` product. -/
@[category API, AMS 11]
private lemma listToPoly_foldl_mul (l : List (ℕ × List ℤ)) (init : List ℤ) :
    listToPoly (l.foldl (fun acc e => listPolyTrim (listPolyMul acc e.2)) init) =
      listToPoly init * (l.map (fun e => listToPoly e.2)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons e tl ih =>
    simp only [List.foldl_cons, ih, listToPoly_trim, listToPoly_mul, List.map_cons, List.prod_cons]
    ring

/-- Soundness of `checkCyclotomicTable`: if `tbl` is strictly sorted by `.1`, contains every
divisor of each of its entries, and passes `checkCyclotomicTable`, then every `(d, L) ∈ tbl`
satisfies `listToPoly L = Polynomial.cyclotomic d ℤ`. -/
@[category API, AMS 11]
private lemma sound_checkCyclotomicTable (n : ℕ) (hn : 0 < n)
    (tbl : List (ℕ × List ℤ))
    (hkeys : tbl.map Prod.fst = (List.range (n + 1)).filter (fun d => d != 0 && n % d == 0))
    (hchk : checkCyclotomicTable tbl = true) :
    ∀ e ∈ tbl, listToPoly e.2 = Polynomial.cyclotomic e.1 ℤ := by
  -- Strong induction on e.1!
  have hnodup : (tbl.map Prod.fst).Nodup := by
    rw [hkeys]; exact (List.nodup_range).filter _
  have hmem_key : ∀ d, d ∈ tbl.map Prod.fst ↔ d ∈ Nat.divisors n := by
    intro d
    rw [hkeys, List.mem_filter, List.mem_range, Nat.mem_divisors]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    constructor
    · rintro ⟨hlt, hd0, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, hn.ne'⟩
    · rintro ⟨hdvd, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hd_le : d ≤ n := Nat.le_of_dvd hn hdvd
      exact ⟨by omega, hd_pos.ne', Nat.mod_eq_zero_of_dvd hdvd⟩
  have hmain : ∀ m : ℕ, ∀ e ∈ tbl, e.1 = m → listToPoly e.2 = Polynomial.cyclotomic m ℤ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro e he rfl
      have hall := List.all_eq_true.mp hchk e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
      obtain ⟨hd_pos, hprod_eq⟩ := hall
      have hpoly_eq := congrArg listToPoly hprod_eq
      rw [listToPoly_trim, listToPoly_trim, listToPoly_foldl_mul, listToPoly_XpowAdd] at hpoly_eq
      simp only [listToPoly, map_one, mul_zero, add_zero, one_mul, map_neg, ← sub_eq_add_neg] at hpoly_eq
      -- Also X^e.1 - 1 = ∏ d ∈ Nat.divisors e.1, cyclotomic d ℤ!
      have hcyc_prod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ
      -- Relate the filtered list `tbl.filter (e.1 % ·.1 == 0)` to `Nat.divisors e.1`!
      set fl := tbl.filter (fun x => e.1 % x.1 == 0)
      have hfl_nodup : (fl.map Prod.fst).Nodup := by
        have hsub : fl.Sublist tbl := List.filter_sublist
        exact hnodup.sublist (hsub.map Prod.fst)
      have hfl_mem : ∀ k, k ∈ fl.map Prod.fst ↔ k ∈ Nat.divisors e.1 := by
        intro k
        rw [List.mem_map, Nat.mem_divisors]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [fl, List.mem_filter, beq_iff_eq] at hx
          exact ⟨Nat.dvd_of_mod_eq_zero hx.2, hd_pos.ne'⟩
        · rintro ⟨hkdvd, _⟩
          have he_dvd : e.1 ∣ n := (Nat.mem_divisors.mp ((hmem_key e.1).mp (List.mem_map_of_mem he))).1
          have hk_n : k ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨dvd_trans hkdvd he_dvd, hn.ne'⟩
          obtain ⟨x, hx, hxk⟩ := List.mem_map.mp ((hmem_key k).mpr hk_n)
          refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxk⟩
          simp only [beq_iff_eq, hxk]; exact Nat.mod_eq_zero_of_dvd hkdvd
      -- Split fl into e and fl.erase e (or convert list prod to Finset prod via Finset.prod_coe_sort / List.prod_toFinset)
      have hfl_prod_eq :
          (fl.map (fun x => listToPoly x.2)).prod =
            listToPoly e.2 * ∏ k ∈ (Nat.divisors e.1).erase e.1, Polynomial.cyclotomic k ℤ := by
        have he_fl : e ∈ fl := List.mem_filter.mpr ⟨he, by simp⟩
        have hfl_nd : fl.Nodup := List.Nodup.of_map Prod.fst hfl_nodup
        have hfst_inj : ∀ x ∈ fl, ∀ y ∈ fl, x.1 = y.1 → x = y := by
          have haux : ∀ l : List (ℕ × List ℤ), (l.map Prod.fst).Nodup →
              ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
            intro l hnd
            induction l with
            | nil => intro x hx; exact nomatch hx
            | cons a tl ih =>
              have hnd' := List.nodup_cons.mp hnd
              intro x hx y hy hxy
              rcases List.mem_cons.mp hx with rfl | hxtl <;>
              rcases List.mem_cons.mp hy with rfl | hytl
              · rfl
              · exact absurd (hxy ▸ List.mem_map_of_mem hytl) hnd'.1
              · exact absurd (hxy.symm ▸ List.mem_map_of_mem hxtl) hnd'.1
              · exact ih hnd'.2 x hxtl y hytl hxy
          exact haux fl hfl_nodup
        have hfl_toFs : (fl.map (fun x => listToPoly x.2)).prod =
            ∏ x ∈ fl.toFinset, listToPoly x.2 := by
          have haux : ∀ l : List (ℕ × List ℤ), l.Nodup →
              (l.map (fun x => listToPoly x.2)).prod = ∏ x ∈ l.toFinset, listToPoly x.2 := by
            intro l hnd
            induction l with
            | nil => simp
            | cons a tl ih =>
              have hnd' := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
              rw [Finset.prod_insert (by simp [hnd'.1]), ih hnd'.2]
          exact haux fl hfl_nd
        rw [hfl_toFs]
        have he_fs : e ∈ fl.toFinset := List.mem_toFinset.mpr he_fl
        rw [← Finset.mul_prod_erase fl.toFinset (fun x => listToPoly x.2) he_fs]
        congr 1
        refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_erase, List.mem_toFinset] at hx
          rw [Finset.mem_erase]
          refine ⟨fun hxeq => hx.1 (hfst_inj x hx.2 e he_fl hxeq),
            (hfl_mem x.1).mp (List.mem_map_of_mem hx.2)⟩
        · intro x₁ hx₁ x₂ hx₂ hxeq
          rw [Finset.mem_erase, List.mem_toFinset] at hx₁ hx₂
          exact hfst_inj x₁ hx₁.2 x₂ hx₂.2 hxeq
        · intro k hk
          rw [Finset.mem_erase] at hk
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hfl_mem k).mpr hk.2)
          refine ⟨x, Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr hx⟩, rfl⟩
          intro hxe; rw [hxe] at hk; exact hk.1 rfl
        · intro x hx
          rw [Finset.mem_erase, List.mem_toFinset] at hx
          have hx_tbl : x ∈ tbl := (List.mem_filter.mp hx.2).1
          have hxdvd : x.1 ∣ e.1 := (Nat.mem_divisors.mp ((hfl_mem x.1).mp (List.mem_map_of_mem hx.2))).1
          have hx_le : x.1 ≤ e.1 := Nat.le_of_dvd hd_pos hxdvd
          have hx_ne : x.1 ≠ e.1 := fun hxeq => hx.1 (hfst_inj x hx.2 e he_fl hxeq)
          exact ih x.1 (by omega) x hx_tbl rfl
      have hcyc_split :
          Polynomial.cyclotomic e.1 ℤ * ∏ k ∈ (Nat.divisors e.1).erase e.1, Polynomial.cyclotomic k ℤ =
            Polynomial.X ^ e.1 - 1 := by
        rw [Finset.mul_prod_erase (Nat.divisors e.1) (fun k => Polynomial.cyclotomic k ℤ)
          (Nat.mem_divisors_self e.1 hd_pos.ne')]
        exact hcyc_prod
      rw [hfl_prod_eq] at hpoly_eq
      have hprod_ne : (∏ k ∈ (Nat.divisors e.1).erase e.1, Polynomial.cyclotomic k ℤ) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro k _
        exact (Polynomial.cyclotomic.monic k ℤ).ne_zero
      exact mul_right_cancel₀ hprod_ne (hpoly_eq.trans hcyc_split.symm)
  intro e he
  exact hmain e.1 e he rfl

/-- Check all 8 divisors of `g = 165` for `X^165 + 1` in the Lean kernel (no `native_decide`!). -/
@[category API, AMS 11]
private def check165AllDivisors : Bool :=
  let tbl := cyclotomicTable 330
  let N165 := listXpowAdd 165 1
  let divs165 := [1, 3, 5, 11, 15, 33, 55, 165]
  checkCyclotomicTable tbl &&
  (tbl.map Prod.fst == (List.range 331).filter (fun d => d != 0 && 330 % d == 0)) &&
  divs165.all fun e =>
    match tbl.find? (fun p => p.1 == 2 * e) with
    | some (_, phi) => checkCarryPoly N165 phi (if e == 165 then 2 else 3)
    | none => false

/-- **Machine-checked refutation of the `cyclotomic_carry.gp` local obstruction:** every single
one of the 8 cyclotomic factors $\Phi_{2e}(X)$ ($e \mid 165$) of $X^{165} + 1$ satisfies the
negative-LC polynomial carry condition, so $X^{165} + 1$ is a carry-passing polynomial. -/
@[category research solved, AMS 11]
theorem cyclotomic_165_all_divisors_carry :
    IsCarryPassingPoly (Polynomial.X ^ 165 + 1)
      ([1, 3, 5, 11, 15, 33, 55, 165].map (fun e => Polynomial.cyclotomic (2 * e) ℤ)) := by
  have hchk : check165AllDivisors = true := by decide +kernel
  unfold check165AllDivisors at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hcyc_chk, hkeys⟩, hall⟩ := hchk
  have htbl_sound := sound_checkCyclotomicTable 330 (by norm_num) (cyclotomicTable 330) hkeys hcyc_chk
  have hdiv_list : (Nat.divisors 165) = ({1, 3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by decide +kernel
  -- Prove X^165 + 1 = ∏ e ∈ divisors 165, cyclotomic (2 * e) ℤ
  have hprod_eq : Polynomial.X ^ 165 + 1 =
      ([1, 3, 5, 11, 15, 33, 55, 165].map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).prod := by
    have h330 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := 330) (by norm_num) ℤ
    have h165 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := 165) (by norm_num) ℤ
    have hdiv330 : Nat.divisors 330 =
        Nat.divisors 165 ∪ (Nat.divisors 165).image (2 * ·) := by decide +kernel
    have hdisj : Disjoint (Nat.divisors 165) ((Nat.divisors 165).image (2 * ·)) := by decide +kernel
    rw [hdiv330, Finset.prod_union hdisj, h165,
      Finset.prod_image (fun a _ b _ h => by omega)] at h330
    have hfactor : (Polynomial.X : Polynomial ℤ) ^ 330 - 1 =
        (Polynomial.X ^ 165 - 1) * (Polynomial.X ^ 165 + 1) := by ring
    rw [hfactor] at h330
    have hne : (Polynomial.X : Polynomial ℤ) ^ 165 - 1 ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      norm_num at this
    have hfs : (∏ x ∈ Nat.divisors 165, Polynomial.cyclotomic (2 * x) ℤ) =
        Polynomial.X ^ 165 + 1 := mul_left_cancel₀ hne h330
    rw [← hfs, hdiv_list]
    simp [Finset.prod_insert]
  refine ⟨?_, hprod_eq, ?_⟩
  · rw [List.nodup_map_iff_inj_on (by decide)]
    intro a ha b hb heq
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hdeg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert hdeg; decide +kernel)
  · intro P hP
    rw [List.mem_map] at hP
    obtain ⟨e, he, rfl⟩ := hP
    have h1 := List.all_eq_true.mp hall e he
    cases hfind : (cyclotomicTable 330).find? (fun p => p.1 == 2 * e) with
    | none => rw [hfind] at h1; simp at h1
    | some entry =>
      rcases entry with ⟨k, phi⟩
      rw [hfind] at h1
      dsimp only at h1
      have hmem : (k, phi) ∈ cyclotomicTable 330 := List.mem_of_find?_eq_some hfind
      have hkey : k = 2 * e := by
        have := List.find?_some hfind
        simpa using this
      have hpoly_eq : listToPoly phi = Polynomial.cyclotomic (2 * e) ℤ := by
        rw [← hkey]; exact htbl_sound (k, phi) hmem
      have hsound := sound_checkCarryPoly (listXpowAdd 165 1) phi (if e = 165 then 2 else 3) h1
      rw [hpoly_eq, listToPoly_XpowAdd, map_one] at hsound
      have he_pos : 0 < 2 * e := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      obtain ⟨hlc, A, R, hj, hAlc, hRlc, hdeg, heq⟩ := hsound
      exact ⟨Polynomial.cyclotomic.irreducible he_pos, hlc,
        (if e = 165 then 2 else 3), A, R, hj, hAlc, hRlc, hdeg, heq⟩

/-- **Corollary under Schinzel's Hypothesis H:** $z^{165} + 1 \in \mathcal{A}$ for infinitely many
$z \in \mathbb{N}$ (showing that $z^g \pm 1$ is NOT locally obstructed under Hypothesis H). -/
@[category research solved, AMS 11]
theorem schinzel_H_implies_165_centralBinomDvd (hH : SchinzelHypothesisH) :
    ∀ Z₀ : ℕ, ∃ z ≥ Z₀, z ^ 165 + 1 ∈ CentralBinomDvdSet := by
  let facs := [1, 3, 5, 11, 15, 33, 55, 165].map (fun e => Polynomial.cyclotomic (2 * e) ℤ)
  have hcarry := cyclotomic_165_all_divisors_carry
  obtain ⟨Z₁, hZ₁⟩ := mem_centralBinomDvdSet_eventually_of_carryPassing (Polynomial.X ^ 165 + 1) facs hcarry
  have hirr : ∀ P ∈ facs, Irreducible P ∧ 0 < P.leadingCoeff := fun P hP =>
    ⟨(hcarry.2.2 P hP).1, (hcarry.2.2 P hP).2.1⟩
  have hadm : ∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ ((p : ℤ) ∣ (facs.map (fun P => P.eval z)).prod) := by
    intro p hp
    refine ⟨0, ?_⟩
    have hprod0 : (facs.map (fun P => P.eval 0)).prod = 1 := by
      have h1 := congrArg (Polynomial.eval 0) hcarry.2.1
      have h2 : facs.prod.eval 0 = (facs.map (fun P => P.eval 0)).prod := by
        clear h1 hcarry hirr hZ₁
        induction facs with
        | nil => simp
        | cons P tl ih => simp [Polynomial.eval_mul, ih]
      rw [h2] at h1
      simpa using h1.symm
    rw [hprod0]
    intro hdvd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
  intro Z₀
  obtain ⟨z, hz, hpr⟩ := hH facs hirr hadm (max Z₀ Z₁)
  obtain ⟨_, hmem⟩ := hZ₁ z (le_trans (le_max_right _ _) hz) hpr
  refine ⟨z, le_trans (le_max_left _ _) hz, ?_⟩
  have heq : (((Polynomial.X : Polynomial ℤ) ^ 165 + 1).eval (z : ℤ)).natAbs = z ^ 165 + 1 := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact_mod_cast Int.natAbs_natCast (z ^ 165 + 1)
  rwa [heq] at hmem

end Erdos389Proofs
