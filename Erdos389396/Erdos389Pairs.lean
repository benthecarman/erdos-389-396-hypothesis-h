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
public import Erdos389396.Erdos389

/-!
# Infinitely Many Consecutive Pairs in $\mathcal{A}$ and Infinitely Many Solutions for $n = 4, 5$

*Reference:* [erdosproblems.com/389](https://www.erdosproblems.com/389)

This file proves unconditionally that there exist infinitely many integers $N \ge 1$ such that
both $N \mid \binom{2N}{N}$ and $(N + 1) \mid \binom{2(N + 1)}{N + 1}$, i.e., infinitely many
consecutive pairs in the Pomerance–Ford–Konyagin set $\mathcal{A} = \{N \ge 1 \mid N \mid \binom{2N}{N}\}$.

By specializing to the algebraic identity
$$N(x) = (2x - 1)(3x + 1), \qquad M(x) = N(x) + 1 = x(6x - 1)$$
along an arithmetic progression $x \equiv r_0 \pmod{Q_0}$ with $r_0 \equiv 7 \pmod{72}$, we show
that $72 \mid (M(x) + 1)$ and that a positive proportion of $x$ yield $N(x), M(x) \in \mathcal{A}$.
Consequently, Erdős Problem 389 has infinitely many valid $k \ge 1$ for both $n = 4$ and $n = 5$.

The proof is completely self-contained and elementary, combining:
1. Mertens' first and second theorem (upper bound) derived from Stirling's formula and Chebyshev's
   $\theta(x) \le (\log 4) x$.
2. A Hensel bijection for $F(k) = A p k^2 + B k + C_0 \pmod{p^D}$ handling small primes $p \le T^{1/5}$.
3. A one-step Weyl differencing bound for exponential sums $\sum_k e(H F(k) / p^{r+1})$ and an
   elementary Fejér-kernel trigonometric majorant of $\mathbf{1}_{[0, 1/2]}$ handling medium primes
   $p \in (T^{1/5}, X^{2/3}/(\log X)^4]$.
4. An exact large-prime auto-pass phenomenon: three of the four linear factors ($x$, $2x - 1$,
   $3x + 1$) automatically pass the Kummer carry condition at all primes $p > \sqrt{30 x + 10}$,
   leaving only $(6x - 1)$ on $(X^{2/3}, 12 X]$ with total failure budget $< 0.90 < 1$.
-/

@[expose] public section

namespace Erdos389Proofs

open scoped BigOperators
open Finset

/-! ### Section 1: Elementary Mertens Upper Bound and Prime Counting Bound -/

/-- For every `k ≥ 2`, `1 / (k * √k) ≤ 2 / √(k - 1) - 2 / √k`. -/
@[category API, AMS 11]
private lemma inv_mul_sqrt_le_two_sub {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    positivity
  have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hsqk1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
  have hle : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
    linarith
  have hdiff : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
    nlinarith [Real.mul_self_sqrt hk0.le, Real.mul_self_sqrt hk1.le]
  have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
  have hrhs : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) =
      2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
    field_simp
    nlinarith
  rw [hrhs]
  have hden1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
      2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      nlinarith [Real.mul_self_sqrt hk0.le]
    have h2 : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      linarith
    nlinarith
  have hden_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  linarith

/-- Telescoping bound: `∑_{k=2}^n 1 / (k * √k) ≤ 2`. -/
@[category API, AMS 11]
private lemma sum_inv_mul_sqrt_le_two (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : m = 0 := by omega
      subst this; simp
    · have hm1 : 1 ≤ m := by omega
      have htel : ∑ k ∈ Finset.Icc 2 (m + 1),
          (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
          2 / Real.sqrt (1 : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        clear ih
        induction m with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr
            simp
          · have hr1 : ¬ r < 1 := by omega
            have hr2 : 1 ≤ r := by omega
            rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 1 + 1)]
            rw [ihr hr1 hr2]
            have hsub : r + 1 + 1 - 1 = r + 1 := by omega
            rw [hsub]
            ring
      calc ∑ k ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc 2 (m + 1),
              (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) :=
            Finset.sum_le_sum fun k hk => inv_mul_sqrt_le_two_sub (Finset.mem_Icc.mp hk).1
        _ = 2 / Real.sqrt (1 : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := htel
        _ ≤ 2 := by
            rw [Real.sqrt_one, div_one]
            have : (0 : ℝ) ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
            linarith

/-- Elementary bound `∑_{p ≤ n} log p / (p * (p - 1)) ≤ 8`. -/
@[category API, AMS 11]
private lemma sum_primesLE_log_div_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  calc ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro k hk _
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h2 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        exact div_nonneg (Real.log_nonneg h1) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc 2 n, 4 * ((1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
          have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos hsq_pos
          rw [Real.log_sqrt hk_pos.le] at h1
          linarith
        have hksub : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have hden_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith
        have hmul : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
            (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) / 2)) := by
          apply div_le_div₀ (by positivity) hlog (by positivity)
          exact mul_le_mul_of_nonneg_left hksub hk_pos.le
        have heq : (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) / 2)) =
            4 * ((1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
            Real.mul_self_sqrt hk_pos.le
          field_simp
          nlinarith
        linarith
    _ = 4 * ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * 2 := by
        linarith [sum_inv_mul_sqrt_le_two n]
    _ = 8 := by norm_num

/-- Legendre identity for `log (n!)` as a sum over `Nat.primesLE n`. -/
@[category API, AMS 11]
private lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (Nat.factorial n : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((Nat.factorial n).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (∏ p ∈ (Nat.factorial n).factorization.support,
      p ^ ((Nat.factorial n).factorization p)) = Nat.factorial n :=
    Nat.prod_factorization_pow_eq_self hfac_ne
  have hsup : (Nat.factorial n).factorization.support ⊆ Nat.primesLE n := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simp only [Nat.primesLE, Nat.mem_primesBelow]
    refine ⟨?_, hp.1⟩
    have hle : p ≤ n := (hp.1.dvd_factorial).mp hp.2.1
    omega
  have hprod2 : (∏ p ∈ Nat.primesLE n, p ^ ((Nat.factorial n).factorization p)) =
      Nat.factorial n := by
    have h1 : (∏ p ∈ (Nat.factorial n).factorization.support,
        p ^ ((Nat.factorial n).factorization p)) =
        ∏ p ∈ Nat.primesLE n, p ^ ((Nat.factorial n).factorization p) := by
      apply Finset.prod_subset hsup
      intro p _ hpnot
      have h0 : (Nat.factorial n).factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
      simp [h0]
    exact h1.symm.trans hprod
  have hcast : ((Nat.factorial n : ℕ) : ℝ) =
      ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ ((Nat.factorial n).factorization p)) := by
    conv_lhs => rw [← hprod2]
    push_cast
    rfl
  rw [hcast, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.2.ne_zero
    exact pow_ne_zero _ hp0

/-- For any prime `p` and `n : ℕ`, `⌊n / p⌋ ≤ v_p(n!) ≤ n / p + n / (p * (p - 1))`. -/
@[category API, AMS 11]
private lemma factorial_factorization_bounds {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((n / p : ℕ) : ℝ) ≤ ((Nat.factorial n).factorization p : ℝ) ∧
      ((Nat.factorial n).factorization p : ℝ) ≤
        (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  set b := Nat.log p n + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hleg := padicValNat_factorial (p := p) (n := n) (b := b) (by omega)
  rw [hleg]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  constructor
  · by_cases h1b : 1 < b
    · have h1mem : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_refl 1, h1b⟩
      have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 b, n / p ^ i :=
        Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
      simpa using (Nat.cast_le (α := ℝ)).mpr hle
    · have hlog0 : Nat.log p n = 0 := by omega
      have hdiv0 : n / p = 0 := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · have hp2' := hp.two_le
          have hlt : n < p := (Nat.log_eq_zero_iff).mp hlog0 |>.resolve_right (by omega)
          exact Nat.div_eq_of_lt hlt
      rw [hdiv0, Nat.cast_zero]
      exact Nat.cast_nonneg (α := ℝ) _
  · have hsum_le : ((∑ i ∈ Finset.Ico 1 b, n / p ^ i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 b, (n : ℝ) / ((p : ℝ) ^ i) := by
      push_cast
      apply Finset.sum_le_sum
      intro i _
      have := Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ)
      simpa using this
    refine hsum_le.trans ?_
    have hgeom : ∑ i ∈ Finset.Ico 1 b, (n : ℝ) / ((p : ℝ) ^ i) =
        (n : ℝ) * ∑ i ∈ Finset.Ico 1 b, ((1 / (p : ℝ)) ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hgeom]
    have hgeo_bound : ∑ i ∈ Finset.Ico 1 b, ((1 / (p : ℝ)) ^ i) ≤
        1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hshift : ∑ i ∈ Finset.Ico 1 b, (1 / (p : ℝ)) ^ i =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range (b - 1), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        symm
        apply Finset.sum_nbij (fun j => j + 1)
        · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro j₁ _ j₂ _ h; exact Nat.succ.inj h
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Ico] at hk
          exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro j _; rw [pow_succ']
      rw [hshift, geom_sum_eq (by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
        linarith)]
      have hnonneg : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (b - 1) := by positivity
      have hden_pos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
        linarith
      have hrew : ((1 / (p : ℝ)) ^ (b - 1) - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ (b - 1)) / (1 - 1 / (p : ℝ)) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [hrew]
      have h1 : (1 - (1 / (p : ℝ)) ^ (b - 1)) / (1 - 1 / (p : ℝ)) ≤
          1 / (1 - 1 / (p : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      have h2 : (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) = 1 / ((p : ℝ) - 1) := by
        have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
        have hp1ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
        field_simp
      have h3 : 1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
        have hp1ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
        field_simp
        ring
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgeo_bound (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [show (n : ℝ) * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) by ring]

/-- Mertens' first theorem (effective form): for all `n ≥ 1`,
`log n - 9 ≤ ∑_{p ≤ n} log p / p ≤ log n + 3`. -/
@[category API, AMS 11]
theorem mertens_first_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ∧
      ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Stirling bounds on log(n!)
  have hst_lo : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (Nat.factorial n : ℝ) := by
    have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith
  have hst_hi : Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 + 1 := by
    have hant := Stirling.log_stirlingSeq'_antitone (a := 0) (b := n - 1) (Nat.zero_le _)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hant
    have hnsucc : n - 1 + 1 = n := by omega
    rw [hnsucc] at hant
    have h1 := Stirling.log_stirlingSeq_formula n
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at h1
    have h1' : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
      rw [Stirling.stirlingSeq_one, Real.log_div (by positivity) (by positivity), Real.log_exp,
        Real.log_sqrt (by norm_num)]
    have h2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
      Real.log_mul (by norm_num) hn_pos.ne'
    rw [h1, h1', h2n] at hant
    linarith
  have hleg := log_factorial_eq_sum_primesLE n
  constructor
  · -- Lower bound on ∑ log p / p
    have hup : Real.log (Nat.factorial n : ℝ) ≤
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) +
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [hleg, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      have hbd := (factorial_factorization_bounds hp.2 n).2
      have hmul := mul_le_mul_of_nonneg_right hbd hlogp
      have hr : ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ) +
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      linarith
    have h8 := sum_primesLE_log_div_mul_sub_one_le n
    have h8' : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        8 * (n : ℝ) := by nlinarith
    have hcomb : (n : ℝ) * (Real.log (n : ℝ) - 9) ≤
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hcomb hn_pos
  · -- Upper bound on ∑ log p / p
    have hlo : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
        Chebyshev.theta (n : ℝ) ≤ Real.log (Nat.factorial n : ℝ) := by
      rw [hleg, Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hlt : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
          have : n < (n / p + 1) * p := by
            have := Nat.div_add_mod n p
            have := Nat.mod_lt n hp.2.pos
            nlinarith
          exact_mod_cast this
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      have hbd := (factorial_factorization_bounds hp.2 n).1
      have hmul := mul_le_mul_of_nonneg_right (hdiv.trans hbd) hlogp
      have hl : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
          ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      linarith
    have htheta : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x hn_pos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have := Real.log_le_log (by norm_num) h4
      rwa [Real.log_exp] at this
    have hlogn_le : Real.log (n : ℝ) / 2 + 1 ≤ 2 * (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hn_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcomb : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ) + 3) := by
      nlinarith
    exact le_of_mul_le_mul_left hcomb hn_pos

/-- Elementary Abel-summation upper bound (Mertens' second theorem, upper bound):
for all `2 ≤ a ≤ b`,
`∑_{p ∈ (a, b]} 1 / p ≤ log (log b / log a) + 15 / log a`. -/
@[category API, AMS 11]
theorem mertens_second_upper {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ) := by
  set S : ℕ → ℝ := fun k => ∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / (p : ℝ)
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hloga : 0 < Real.log (a : ℝ) := hlog_pos a ha
  have hlogb : 0 < Real.log (b : ℝ) := hlog_pos b (by omega)
  by_cases heq : a = b
  · subst heq
    have hempty : (Finset.Ioc a a).filter Nat.Prime = ∅ := by simp
    rw [hempty, Finset.sum_empty, div_self hloga.ne', Real.log_one, zero_add]
    positivity
  have hab_lt : a < b := by omega
  -- Rewrite sum over primes in (a, b] as ∑_{k ∈ Ioc a b} (S k - S (k - 1)) / log k
  have hSdiff : ∀ k : ℕ, 2 ≤ k →
      S k - S (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE k := by
      intro p hp
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hsdiff : Nat.primesLE k \ Nat.primesLE (k - 1) =
        if k.Prime then {k} else ∅ := by
      ext p
      by_cases hkp : k.Prime
      · simp only [Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow, hkp, ↓reduceIte,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          by_contra hne
          exact hnot ⟨by omega, h2⟩
        · rintro rfl
          exact ⟨⟨by omega, hkp⟩, fun ⟨h1, _⟩ => by omega⟩
      · simp only [Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow, hkp, ↓reduceIte,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, hnot⟩
        have hne : p ≠ k := fun h => hkp (h ▸ h2)
        exact hnot ⟨by omega, h2⟩
    have hsum_split : S k = S (k - 1) +
        ∑ p ∈ Nat.primesLE k \ Nat.primesLE (k - 1), Real.log (p : ℝ) / (p : ℝ) := by
      dsimp only [S]
      rw [← Finset.sum_sdiff hsub, add_comm]
    rw [hsum_split, add_sub_cancel_left, hsdiff]
    split_ifs <;> simp
  have hrewrite : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc a b, (S k - S (k - 1)) / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    rw [hSdiff k hk2]
    split_ifs with hkp
    · have hlogk : Real.log (k : ℝ) ≠ 0 := (hlog_pos k hk2).ne'
      field_simp
    · simp
  rw [hrewrite]
  -- Abel summation by parts on Ioc a b
  have habel : ∑ k ∈ Finset.Ioc a b, (S k - S (k - 1)) / Real.log (k : ℝ) =
      S b / Real.log (b : ℝ) - S a / Real.log ((a + 1 : ℕ) : ℝ) +
      ∑ k ∈ Finset.Ioo a b, S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    clear hrewrite hSdiff hlogb hab heq
    induction b, hab_lt using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ioo a (a + 1) = ∅ := by
        ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
      have hsub : a + 1 - 1 = a := by omega
      rw [hsub]
      ring
    | succ m hm ih =>
      have hIoc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIoo : Finset.Ioo a (m + 1) = insert m (Finset.Ioo a m) := by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih, hIoo, Finset.sum_insert (by simp)]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      ring
  rw [habel]
  -- Key concavity inequality: 1 - log k / log (k + 1) ≤ log (log (k + 1)) - log (log k)
  have hconc : ∀ k : ℕ, 2 ≤ k →
      1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
    intro k hk
    have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk
    have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
    rw [Real.log_div hlk.ne' hlk1.ne'] at h1
    linarith
  -- Bound the boundary terms
  have hSb : S b ≤ Real.log (b : ℝ) + 3 := (mertens_first_bounds (by omega : 1 ≤ b)).2
  have hSa : Real.log (a : ℝ) - 9 ≤ S a := (mertens_first_bounds (by omega : 1 ≤ a)).1
  have hloga1 : 0 < Real.log ((a + 1 : ℕ) : ℝ) := hlog_pos (a + 1) (by omega)
  have hloga_le_a1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ a)
  have hloga_le_b : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hab)
  have hbdry : S b / Real.log (b : ℝ) - S a / Real.log ((a + 1 : ℕ) : ℝ) ≤
      (Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ))) +
      12 / Real.log (a : ℝ) := by
    have h1 : S b / Real.log (b : ℝ) ≤ 1 + 3 / Real.log (b : ℝ) := by
      have := div_le_div_of_nonneg_right hSb hlogb.le
      rw [add_div, div_self hlogb.ne'] at this
      exact this
    have h2 : (Real.log (a : ℝ) - 9) / Real.log ((a + 1 : ℕ) : ℝ) ≤
        S a / Real.log ((a + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hSa hloga1.le
    have h3 : 3 / Real.log (b : ℝ) ≤ 3 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hloga hloga_le_b
    have h4 : 9 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 9 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hloga hloga_le_a1
    have h5 := hconc a ha
    have h12 : 3 / Real.log (a : ℝ) + 9 / Real.log (a : ℝ) = 12 / Real.log (a : ℝ) := by ring
    rw [sub_div] at h2
    linarith
  -- Bound the sum over Ioo a b
  have hmid : ∑ k ∈ Finset.Ioo a b,
      S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
      3 / Real.log (a : ℝ) := by
    have hterm : ∀ k ∈ Finset.Ioo a b,
        S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
          3 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hka : a < k := (Finset.mem_Ioo.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk2
      have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hlk hle
        linarith
      have hSk : S k ≤ Real.log (k : ℝ) + 3 := (mertens_first_bounds (by omega : 1 ≤ k)).2
      have hmul := mul_le_mul_of_nonneg_right hSk hdiff_nn
      have hlogmul : Real.log (k : ℝ) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp
      linarith [hconc k hk2]
    calc ∑ k ∈ Finset.Ioo a b,
            S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ioo a b,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
             3 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ioo a b,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          3 * (∑ k ∈ Finset.Ioo a b,
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
          3 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ)) := by
          have htel1 : ∀ m : ℕ, a < m →
              ∑ k ∈ Finset.Ioo a m,
                (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
                Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base =>
              have h0 : Finset.Ioo a (a + 1) = ∅ := by
                ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
              rw [h0, Finset.sum_empty, sub_self]
            | succ r hr ihr =>
              have hIoo : Finset.Ioo a (r + 1) = insert r (Finset.Ioo a r) := by
                ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
              rw [hIoo, Finset.sum_insert (by simp), ihr]
              ring
          have htel2 : ∀ m : ℕ, a < m →
              ∑ k ∈ Finset.Ioo a m,
                (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
                1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base =>
              have h0 : Finset.Ioo a (a + 1) = ∅ := by
                ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
              rw [h0, Finset.sum_empty, sub_self]
            | succ r hr ihr =>
              have hIoo : Finset.Ioo a (r + 1) = insert r (Finset.Ioo a r) := by
                ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
              rw [hIoo, Finset.sum_insert (by simp), ihr]
              ring
          rw [htel1 b hab_lt, htel2 b hab_lt]
      _ ≤ (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) +
          3 / Real.log (a : ℝ) := by
          have h1 : 1 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hloga hloga_le_a1
          have h2 : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
          have h3 : 3 * (1 / Real.log (a : ℝ)) = 3 / Real.log (a : ℝ) := by ring
          linarith
  have h15 : 12 / Real.log (a : ℝ) + 3 / Real.log (a : ℝ) = 15 / Real.log (a : ℝ) := by ring
  rw [Real.log_div hlogb.ne' hloga.ne']
  linarith

/-- Elementary prime counting upper bound from Chebyshev's `θ(n) ≤ log 4 * n`:
for all `n ≥ 2`, `((Nat.primesLE n).card : ℝ) ≤ √n + 4 * n / log n`. -/
@[category API, AMS 11]
theorem primesLE_card_le {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.primesLE n).card : ℝ) ≤ Real.sqrt (n : ℝ) + 4 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set s := Nat.sqrt n
  set S1 := (Nat.primesLE n).filter (fun p => p ≤ s)
  set S2 := (Nat.primesLE n).filter (fun p => ¬ (p ≤ s))
  have hcard : (Nat.primesLE n).card = S1.card + S2.card := by
    exact (Finset.card_filter_add_card_filter_not (s := Nat.primesLE n) (p := fun p => p ≤ s)).symm
  have hS1 : (S1.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsub : S1 ⊆ Finset.Icc 1 s := by
      intro p hp
      simp only [S1, Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow] at hp
      exact Finset.mem_Icc.mpr ⟨hp.1.2.one_le, hp.2⟩
    have hle : S1.card ≤ s := by
      calc S1.card ≤ (Finset.Icc 1 s).card := Finset.card_le_card hsub
        _ = s := by simp
    have hs_le : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) hn_pos.le]
      have : s * s ≤ n := Nat.sqrt_le n
      rw [sq]
      exact_mod_cast this
    exact (Nat.cast_le.mpr hle).trans hs_le
  have hS2 : (S2.card : ℝ) * (Real.log (n : ℝ) / 2) ≤ Real.log 4 * (n : ℝ) := by
    have hsum : (S2.card : ℝ) * (Real.log (n : ℝ) / 2) ≤ ∑ p ∈ S2, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      simp only [S2, Finset.mem_filter, not_le] at hp
      have hsq : Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
        have hlt : n < p * p := by
          have : s + 1 ≤ p := hp.2
          nlinarith [Nat.lt_succ_sqrt n]
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [sq]
        exact_mod_cast hlt.le
      have := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsq
      rwa [Real.log_sqrt hn_pos.le] at this
    have hsub : S2 ⊆ Nat.primesLE n := Finset.filter_subset _ _
    have htheta : ∑ p ∈ S2, Real.log (p : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    exact (hsum.trans htheta).trans (Chebyshev.theta_le_log4_mul_x hn_pos.le)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_le_log (by norm_num) h4
    rwa [Real.log_exp] at this
  have hS2' : (S2.card : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn]
    nlinarith
  rw [hcard, Nat.cast_add]
  linarith

/-! ### Section 2: Hensel Bijection and One-Step Weyl Exponential Sum Bound -/

/-- The `no-carry` condition at base `p` for levels `1 ≤ j ≤ D`:
`2 * (u % p^j) < p^j` for all `j ∈ [1, D]`. -/
def NoCarryUpTo (p D u : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 D, 2 * (u % p ^ j) < p ^ j

instance (p D u : ℕ) : Decidable (NoCarryUpTo p D u) :=
  inferInstanceAs (Decidable (∀ j ∈ Finset.Icc 1 D, 2 * (u % p ^ j) < p ^ j))

/-- Hensel injectivity modulo `p ^ D` for quadratic polynomials `F(k) = A * p * k^2 + B * k + C`
with `¬ (p : ℤ) ∣ B`. -/
@[category API, AMS 11]
theorem hensel_quad_inj {p : ℕ} (hp : p.Prime) {A B C : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (D : ℕ) {k₁ k₂ : ℤ}
    (hdiv : (p : ℤ) ^ D ∣
      (A * (p : ℤ) * k₁ ^ 2 + B * k₁ + C) - (A * (p : ℤ) * k₂ ^ 2 + B * k₂ + C)) :
    (p : ℤ) ^ D ∣ (k₁ - k₂) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction D with
  | zero => simp
  | succ d ih =>
    have hdiv_d : (p : ℤ) ^ d ∣
        (A * (p : ℤ) * k₁ ^ 2 + B * k₁ + C) - (A * (p : ℤ) * k₂ ^ 2 + B * k₂ + C) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ d)) hdiv
    obtain ⟨m, hm⟩ := ih hdiv_d
    have hdiff : (A * (p : ℤ) * k₁ ^ 2 + B * k₁ + C) -
        (A * (p : ℤ) * k₂ ^ 2 + B * k₂ + C) =
        (A * (k₁ + k₂) * m) * (p : ℤ) ^ (d + 1) + B * m * (p : ℤ) ^ d := by
      have hk1 : k₁ = k₂ + (p : ℤ) ^ d * m := by linarith
      rw [hk1]
      ring
    rw [hdiff] at hdiv
    have h1 : (p : ℤ) ^ (d + 1) ∣ B * m * (p : ℤ) ^ d := by
      have hterm : (p : ℤ) ^ (d + 1) ∣ (A * (k₁ + k₂) * m) * (p : ℤ) ^ (d + 1) :=
        dvd_mul_left _ _
      exact (dvd_add_right hterm).mp hdiv
    have hpd_ne : (p : ℤ) ^ d ≠ 0 := pow_ne_zero d (by exact_mod_cast hp.ne_zero)
    have h2 : (p : ℤ) ∣ B * m := by
      rw [pow_succ'] at h1
      obtain ⟨q, hq⟩ := h1
      refine ⟨q, ?_⟩
      have : B * m * (p : ℤ) ^ d = ((p : ℤ) * q) * (p : ℤ) ^ d := by linarith
      exact mul_right_cancel₀ hpd_ne this
    have hpm : (p : ℤ) ∣ m := (hpZ.dvd_or_dvd h2).resolve_left hB
    obtain ⟨r, rfl⟩ := hpm
    refine ⟨r, ?_⟩
    rw [hm, pow_succ]
    ring

/-- Exact count of residues in `0 .. p^D - 1` satisfying `NoCarryUpTo p D`:
for any odd prime `p`, there are exactly `((p + 1) / 2) ^ D` such residues. -/
@[category API, AMS 11]
theorem card_range_noCarryUpTo {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : ℕ) :
    ((Finset.range (p ^ D)).filter (NoCarryUpTo p D)).card = ((p + 1) / 2) ^ D := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hp_pos : 0 < p := hp.pos
  induction D with
  | zero =>
    have h1 : (Finset.range 1).filter (NoCarryUpTo p 0) = {0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, NoCarryUpTo,
        Finset.mem_Icc]
      constructor
      · intro ⟨hu, _⟩; omega
      · rintro rfl; exact ⟨by omega, fun j hj => by omega⟩
    rw [pow_zero, h1, Finset.card_singleton, pow_zero]
  | succ d ih =>
    set S := (Finset.range (p ^ d)).filter (NoCarryUpTo p d)
    set H := Finset.range ((p + 1) / 2)
    have hpd_pos : 0 < p ^ d := pow_pos hp_pos d
    have hbij : (Finset.range (p ^ (d + 1))).filter (NoCarryUpTo p (d + 1)) =
        (H ×ˢ S).image (fun dw => dw.1 * p ^ d + dw.2) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product,
        H, S, Prod.exists]
      constructor
      · intro ⟨hu, hnc⟩
        refine ⟨u / p ^ d, u % p ^ d, ⟨?_, ?_, ?_⟩, ?_⟩
        · have htop := hnc (d + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
          rw [Nat.mod_eq_of_lt hu] at htop
          have hdiv : (u / p ^ d) * p ^ d ≤ u := Nat.div_mul_le_self u (p ^ d)
          have hlt : 2 * (u / p ^ d) * p ^ d < p * p ^ d := by
            calc 2 * (u / p ^ d) * p ^ d = 2 * ((u / p ^ d) * p ^ d) := by ring
              _ ≤ 2 * u := by omega
              _ < p ^ (d + 1) := htop
              _ = p * p ^ d := by rw [pow_succ']
          have h2lt : 2 * (u / p ^ d) < p := Nat.lt_of_mul_lt_mul_right hlt
          omega
        · exact Nat.mod_lt u hpd_pos
        · intro j hj
          have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hmod : (u % p ^ d) % p ^ j = u % p ^ j :=
            Nat.mod_mod_of_dvd u (pow_dvd_pow p hjd)
          rw [hmod]
          exact hnc j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
        · have := Nat.div_add_mod u (p ^ d)
          linarith
      · rintro ⟨q, w, ⟨hq, hw, hncw⟩, rfl⟩
        have hqlt : q < p := by omega
        have hlt_pow : q * p ^ d + w < p ^ (d + 1) := by
          rw [pow_succ']
          have h1 : (q + 1) * p ^ d ≤ p * p ^ d := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        refine ⟨hlt_pow, fun j hj => ?_⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ d + 1 := (Finset.mem_Icc.mp hj).2
        by_cases hjd : j ≤ d
        · have hdv : p ^ j ∣ p ^ d := pow_dvd_pow p hjd
          have hmod : (q * p ^ d + w) % p ^ j = w % p ^ j := by
            obtain ⟨t, ht⟩ := hdv
            rw [ht]
            have : q * (p ^ j * t) + w = w + p ^ j * (q * t) := by ring
            rw [this, Nat.add_mul_mod_self_left]
          rw [hmod]
          exact hncw j (Finset.mem_Icc.mpr ⟨hj1, hjd⟩)
        · have hjeq : j = d + 1 := by omega
          subst hjeq
          rw [Nat.mod_eq_of_lt hlt_pow, pow_succ']
          have h2q : 2 * q ≤ p - 1 := by omega
          have h2w : 2 * w < p ^ d := by
            rcases d with _ | d'
            · simp at hw; omega
            · have := hncw (d' + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
              rwa [Nat.mod_eq_of_lt hw] at this
          have hmul : (2 * q) * p ^ d ≤ (p - 1) * p ^ d := Nat.mul_le_mul_right _ h2q
          have hp1 : (p - 1) * p ^ d + p ^ d = p * p ^ d := by
            have : (p - 1) + 1 = p := by omega
            calc (p - 1) * p ^ d + p ^ d = ((p - 1) + 1) * p ^ d := by ring
              _ = p * p ^ d := by rw [this]
          have h2qw : 2 * (q * p ^ d + w) = (2 * q) * p ^ d + 2 * w := by ring
          linarith
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_range, ih, pow_succ']
    · intro ⟨q₁, w₁⟩ h1 ⟨q₂, w₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        H, S] at h1 h2
      dsimp only at heq
      have hmod := congrArg (· % p ^ d) heq
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1.2.1,
        Nat.mod_eq_of_lt h2.2.1] at hmod
      subst hmod
      have hqmul : q₁ * p ^ d = q₂ * p ^ d := by omega
      have hqeq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right hpd_pos hqmul
      subst hqeq
      rfl

/-- Hensel block-counting bound: for `F : ℕ → ℕ` matching `A * p * k^2 + B * k + C` (with
`¬ p ∣ B`), the number of `k < L` with `NoCarryUpTo p D (F k)` is at most
`(L / p^D + 1) * ((p + 1) / 2)^D`. -/
@[category API, AMS 11]
theorem card_range_quad_noCarry_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A B C : ℤ} (hB : ¬ (p : ℤ) ∣ B) (F : ℕ → ℕ)
    (hF : ∀ k, (F k : ℤ) = A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C)
    (D L : ℕ) :
    ((Finset.range L).filter (fun k => NoCarryUpTo p D (F k))).card ≤
      (L / p ^ D + 1) * ((p + 1) / 2) ^ D := by
  have hpd_pos : 0 < p ^ D := pow_pos hp.pos D
  set m := L / p ^ D + 1
  set Bad := (Finset.range L).filter (fun k => NoCarryUpTo p D (F k))
  have hcover : Bad ⊆ (Finset.range m).biUnion
      (fun b => (Finset.Ico (b * p ^ D) ((b + 1) * p ^ D)).filter (fun k => NoCarryUpTo p D (F k))) := by
    intro k hk
    simp only [Bad, Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨k / p ^ D, ?_, ⟨?_, ?_⟩, hk.2⟩
    · have : k / p ^ D ≤ L / p ^ D := Nat.div_le_div_right hk.1.le
      omega
    · exact Nat.div_mul_le_self k (p ^ D)
    · have := Nat.div_add_mod k (p ^ D)
      have := Nat.mod_lt k hpd_pos
      nlinarith
  calc Bad.card
      ≤ ((Finset.range m).biUnion (fun b =>
          (Finset.Ico (b * p ^ D) ((b + 1) * p ^ D)).filter (fun k => NoCarryUpTo p D (F k)))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ b ∈ Finset.range m,
          ((Finset.Ico (b * p ^ D) ((b + 1) * p ^ D)).filter (fun k => NoCarryUpTo p D (F k))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ Finset.range m, ((p + 1) / 2) ^ D := by
        apply Finset.sum_le_sum
        intro b _
        rw [← card_range_noCarryUpTo hp hp2 D]
        apply Finset.card_le_card_of_injOn (fun k => F k % p ^ D)
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
          refine ⟨Nat.mod_lt _ hpd_pos, fun j hj => ?_⟩
          have hmod : (F k % p ^ D) % p ^ j = F k % p ^ j :=
            Nat.mod_mod_of_dvd (F k) (pow_dvd_pow p (Finset.mem_Icc.mp hj).2)
          rw [hmod]
          exact hk.2 j hj
        · intro k₁ h1 k₂ h2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h1 h2
          have hmodZ : (p : ℤ) ^ D ∣ ((F k₁ : ℤ) - (F k₂ : ℤ)) := by
            have h1' : (F k₁ : ℤ) % ((p : ℤ) ^ D) = (F k₂ : ℤ) % ((p : ℤ) ^ D) := by
              exact_mod_cast heq
            exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1')
          rw [hF k₁, hF k₂] at hmodZ
          have hkdiv : (p : ℤ) ^ D ∣ ((k₁ : ℤ) - (k₂ : ℤ)) :=
            hensel_quad_inj hp hB D hmodZ
          have hlt : |(k₁ : ℤ) - (k₂ : ℤ)| < ((p : ℤ) ^ D) := by
            have h1a : (b : ℤ) * (p : ℤ) ^ D ≤ (k₁ : ℤ) := by exact_mod_cast h1.1.1
            have h1b : (k₁ : ℤ) < ((b : ℤ) + 1) * (p : ℤ) ^ D := by exact_mod_cast h1.1.2
            have h2a : (b : ℤ) * (p : ℤ) ^ D ≤ (k₂ : ℤ) := by exact_mod_cast h2.1.1
            have h2b : (k₂ : ℤ) < ((b : ℤ) + 1) * (p : ℤ) ^ D := by exact_mod_cast h2.1.2
            rw [abs_lt]
            constructor <;> linarith
          obtain ⟨q, hq⟩ := hkdiv
          have hq0 : q = 0 := by
            by_contra hne
            have h1q : 1 ≤ |q| := Int.one_le_abs hne
            have habs : |(k₁ : ℤ) - (k₂ : ℤ)| = (p : ℤ) ^ D * |q| := by
              rw [hq, abs_mul, abs_of_nonneg (by positivity)]
            have : (p : ℤ) ^ D ≤ (p : ℤ) ^ D * |q| := by
              have hpdZ : (0 : ℤ) ≤ (p : ℤ) ^ D := by positivity
              nlinarith
            linarith
          have : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by rw [hq, hq0, mul_zero]
          exact_mod_cast sub_eq_zero.mp this
    _ = m * ((p + 1) / 2) ^ D := by simp

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def eC (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

@[category API, AMS 11]
private lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[category API, AMS 11]
private lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * starRingEnd ℂ (eC y) := by
  unfold eC
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[category API, AMS 11]
private lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

@[category API, AMS 11]
private lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have : (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

@[category API, AMS 11]
private lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + (n : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

@[category API, AMS 11]
private lemma eC_pow (x : ℝ) (k : ℕ) : (eC x) ^ k = eC (x * (k : ℝ)) := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Lower bound `2 * min θ (1 - θ) ≤ sin (π * θ)` for `0 ≤ θ ≤ 1`. -/
@[category API, AMS 11]
private lemma two_mul_min_le_sin_pi {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    2 * min θ (1 - θ) ≤ Real.sin (Real.pi * θ) := by
  by_cases hhalf : θ ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
    linarith
  · rw [min_eq_right (by linarith)]
    have hsin : Real.sin (Real.pi * θ) = Real.sin (Real.pi * (1 - θ)) := by
      have : Real.pi * θ = Real.pi - Real.pi * (1 - θ) := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsin]
    have h := Real.mul_le_sin (x := Real.pi * (1 - θ))
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - θ)) = 2 * (1 - θ) := by
      field_simp [Real.pi_ne_zero]
    linarith

/-- Norm of `e(θ) - 1` equals `2 * sin (π * θ)` for `0 ≤ θ ≤ 1`. -/
@[category API, AMS 11]
private lemma norm_eC_sub_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖eC θ - 1‖ = 2 * Real.sin (Real.pi * θ) := by
  have hfac : eC θ - 1 = eC (θ / 2) * (eC (θ / 2) - eC (-(θ / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have h1' : θ / 2 + θ / 2 = θ := by ring
    have h2' : θ / 2 + -(θ / 2) = 0 := by ring
    rw [h1', h2']
    simp [eC]
  have hdiff : eC (θ / 2) - eC (-(θ / 2)) = (2 * Real.sin (Real.pi * θ) : ℝ) * Complex.I := by
    unfold eC
    have ha : (2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        (Real.pi * θ : ℂ) * Complex.I := by push_cast; ring
    have hb : (2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
        -((Real.pi * θ : ℂ) * Complex.I) := by push_cast; ring
    rw [ha, hb]
    have hsin' : Complex.exp ((Real.pi * θ : ℂ) * Complex.I) -
        Complex.exp (-((Real.pi * θ : ℂ) * Complex.I)) =
        2 * Complex.I * Complex.sin (Real.pi * θ : ℂ) := by
      rw [Complex.sin]
      field_simp
      rw [Complex.I_sq]
      ring
    rw [hsin']
    have hcsin : Complex.sin (Real.pi * θ : ℂ) = (Real.sin (Real.pi * θ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_sin]
    rw [hcsin]
    push_cast
    ring
  rw [hfac, norm_mul, eC_norm, one_mul, hdiff, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  linarith

/-- Geometric series bound for `e(θ * k)` over any interval `Ico a b` when `0 < θ < 1`. -/
@[category API, AMS 11]
theorem norm_sum_eC_Ico_le (a b : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ‖∑ k ∈ Finset.Ico a b, eC (θ * (k : ℝ))‖ ≤ 1 / (2 * min θ (1 - θ)) := by
  have hmin_pos : 0 < min θ (1 - θ) := lt_min h0 (by linarith)
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    lt_of_lt_of_le (by positivity) (two_mul_min_le_sin_pi h0.le h1.le)
  have hne : eC θ ≠ 1 := by
    intro heq
    have h0' : ‖eC θ - 1‖ = 0 := by simp [heq]
    rw [norm_eC_sub_one h0.le h1.le] at h0'
    linarith
  by_cases hab : b ≤ a
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty, norm_zero]
    positivity
  · have hshift : ∑ k ∈ Finset.Ico a b, eC (θ * (k : ℝ)) =
        eC (θ * (a : ℝ)) * ∑ j ∈ Finset.range (b - a), (eC θ) ^ j := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_nbij (fun j => a + j)
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h; exact Nat.add_left_cancel h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - a, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro j _
        rw [eC_pow, ← eC_add]
        congr 1
        push_cast
        ring
    rw [hshift, norm_mul, eC_norm, one_mul, geom_sum_eq hne, norm_div, norm_eC_sub_one h0.le h1.le]
    have hnum : ‖(eC θ) ^ (b - a) - 1‖ ≤ 2 := by
      calc ‖(eC θ) ^ (b - a) - 1‖ ≤ ‖(eC θ) ^ (b - a)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, eC_norm, one_pow, norm_one]
        _ = 2 := by norm_num
    have hden : 4 * min θ (1 - θ) ≤ 2 * Real.sin (Real.pi * θ) := by
      linarith [two_mul_min_le_sin_pi h0.le h1.le]
    calc ‖(eC θ) ^ (b - a) - 1‖ / (2 * Real.sin (Real.pi * θ))
        ≤ 2 / (2 * Real.sin (Real.pi * θ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 / (4 * min θ (1 - θ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 1 / (2 * min θ (1 - θ)) := by ring

/-- Harmonic sum bound: for all `M ≥ 1`, `∑ j ∈ Icc 1 M, 1 / j ≤ log M + 1`. -/
@[category API, AMS 11]
private lemma sum_inv_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- One-step Weyl differencing bound for quadratic exponential sums
`∑_{k < L} e(H * (A * p * k^2 + B * k + C) / p^(r + 1))`. -/
@[category API, AMS 11]
theorem weyl_quad_bound {p : ℕ} (hp : p.Prime) {r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L)
    {A B C H : ℤ} (hA : ¬ (p : ℤ) ∣ (2 * A)) (hH : ¬ (p : ℤ) ∣ H) :
    ‖∑ k ∈ Finset.range L,
        eC (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C)) : ℤ) /
          ((p ^ (r + 1) : ℕ) : ℝ))‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 / ((p ^ r : ℕ) : ℝ) +
      2 * ((L : ℝ) + ((p ^ r : ℕ) : ℝ)) * (Real.log ((p ^ r : ℕ) : ℝ) + 2) := by
  set Q : ℕ := p ^ r
  have hQ_pos : 0 < Q := pow_pos hp.pos r
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  set F : ℕ → ℤ := fun k => A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C
  set S : ℂ := ∑ k ∈ Finset.range L, eC ((H * F k : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ))
  -- Expand ‖S‖^2 as a double sum over (k₁, k₂) ∈ range L × range L
  have hsq_eq : (‖S‖ ^ 2 : ℝ) =
      (∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
        eC ((H * (F k₂ - F k₁) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ))).re := by
    have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexpand : S * starRingEnd ℂ S =
        ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
          eC ((H * (F k₂ - F k₁) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k₁ _
      apply Finset.sum_congr rfl
      intro k₂ _
      rw [← eC_sub]
      congr 1
      push_cast
      ring
    have hre := congrArg Complex.re (hnormSq.trans hexpand)
    rw [Complex.ofReal_re] at hre
    exact hre
  -- Regroup the double sum by difference m = (k₂ : ℤ) - (k₁ : ℤ) ∈ Ioo (-L) L
  have hre_le : (‖S‖ ^ 2 : ℝ) ≤
      ∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
          eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ := by
    rw [hsq_eq]
    have hgroup : ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
        eC ((H * (F k₂ - F k₁) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          eC ((H * (A * (p : ℤ) * m ^ 2 + B * m) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
            eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ)) := by
      rw [← Finset.sum_product']
      have hbi : ∑ p' ∈ Finset.range L ×ˢ Finset.range L,
          eC ((H * (F p'.2 - F p'.1) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) =
          ∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
            ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
              eC ((H * (F (Int.toNat ((k : ℤ) + m)) - F k) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) := by
        symm
        rw [← Finset.sum_sigma (s := Finset.Ioo (-(L : ℤ)) (L : ℤ))
          (t := fun m => Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)))
          (f := fun x => eC ((H * (F (Int.toNat ((x.2 : ℤ) + x.1)) - F x.2) : ℤ) /
            ((p ^ (r + 1) : ℕ) : ℝ)))]
        apply Finset.sum_nbij (fun x => (x.2, Int.toNat ((x.2 : ℤ) + x.1)))
        · intro ⟨m, k⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico] at hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intro ⟨m₁, k₁⟩ h1 ⟨m₂, k₂⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico] at h1 h2
          simp only [Prod.mk.injEq] at heq
          have hk : k₁ = k₂ := heq.1
          subst hk
          have hm : m₁ = m₂ := by omega
          subst hm
          rfl
        · intro ⟨k₁, k₂⟩ hk
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hk
          refine ⟨⟨(k₂ : ℤ) - (k₁ : ℤ), k₁⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico]
            omega
          · exact Prod.ext rfl (by dsimp only; omega)
        · intro _ _; rfl
      rw [hbi]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hkm_nn : 0 ≤ (k : ℤ) + m := by omega
      have hkm : ((Int.toNat ((k : ℤ) + m) : ℕ) : ℤ) = (k : ℤ) + m :=
        Int.toNat_of_nonneg hkm_nn
      rw [← eC_add]
      congr 1
      have hFdiff : F (Int.toNat ((k : ℤ) + m)) - F k =
          A * (p : ℤ) * (2 * (k : ℤ) * m + m ^ 2) + B * m := by
        dsimp only [F]
        rw [hkm]
        ring
      rw [hFdiff]
      have hp1 : ((p ^ (r + 1) : ℕ) : ℝ) = (Q : ℝ) * (p : ℝ) := by
        dsimp only [Q]
        rw [pow_succ]
        push_cast
        rfl
      rw [hp1]
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hQ_ne : (Q : ℝ) ≠ 0 := hQR_pos.ne'
      push_cast
      field_simp
      ring
    rw [hgroup]
    calc (∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
            eC ((H * (A * (p : ℤ) * m ^ 2 + B * m) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
              eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))).re
        ≤ ‖∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
            eC ((H * (A * (p : ℤ) * m ^ 2 + B * m) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
              eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ := Complex.re_le_norm _
      _ ≤ ∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
            ‖eC ((H * (A * (p : ℤ) * m ^ 2 + B * m) : ℤ) / ((p ^ (r + 1) : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
              eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ m ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
            ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
              eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ := by
          apply Finset.sum_congr rfl
          intro m _
          rw [norm_mul, eC_norm, one_mul]
  -- Split Ioo (-L) L into m with Q ∣ m and m with ¬ Q ∣ m
  set M_all := Finset.Ioo (-(L : ℤ)) (L : ℤ)
  set M_zero := M_all.filter (fun m => (Q : ℤ) ∣ m)
  set M_nz := M_all.filter (fun m => ¬ (Q : ℤ) ∣ m)
  have hsplit : ∑ m ∈ M_all,
      ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
        eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ =
      (∑ m ∈ M_zero,
        ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
          eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖) +
      (∑ m ∈ M_nz,
        ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
          eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖) :=
    (Finset.sum_filter_add_sum_filter_not M_all (fun m => (Q : ℤ) ∣ m) _).symm
  -- Bound the Q ∣ m part: at most (2 * L / Q + 1) terms, each ≤ L
  have hzero_bound : ∑ m ∈ M_zero,
      ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
        eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ ≤
      (2 * (L : ℝ) / (Q : ℝ) + 1) * (L : ℝ) := by
    have heach : ∀ m ∈ M_zero,
        ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
          eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ ≤ (L : ℝ) := by
      intro m _
      calc ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)), _‖
          ≤ ∑ _k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)), (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
            rw [eC_norm]
        _ = ((Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m))).card : ℝ) := by simp
        _ ≤ (L : ℝ) := by
            have : (Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m))).card ≤ L := by
              rw [Nat.card_Ico]; omega
            exact_mod_cast this
    have hcard_zero : (M_zero.card : ℝ) ≤ 2 * (L : ℝ) / (Q : ℝ) + 1 := by
      set q0 : ℤ := (L : ℤ) / (Q : ℤ)
      have hsub : M_zero ⊆ (Finset.Icc (-q0) q0).image (fun t => t * (Q : ℤ)) := by
        intro m hm
        simp only [M_zero, M_all, Finset.mem_filter, Finset.mem_Ioo] at hm
        obtain ⟨t, ht⟩ := hm.2
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨t, ⟨?_, ?_⟩, by linarith⟩
        · have h1 : -((L : ℤ)) < (Q : ℤ) * t := by linarith
          have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
          have h2 : (-t) * (Q : ℤ) ≤ (L : ℤ) := by linarith
          have h3 : -t ≤ (L : ℤ) / (Q : ℤ) := (Int.le_ediv_iff_mul_le hQ0).mpr h2
          linarith
        · have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
          have h2 : t * (Q : ℤ) ≤ (L : ℤ) := by linarith
          exact (Int.le_ediv_iff_mul_le hQ0).mpr h2
      have hcle : M_zero.card ≤ (Finset.Icc (-q0) q0).card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      have hq0_nn : 0 ≤ q0 := Int.ediv_nonneg (Int.natCast_nonneg L) (Int.natCast_nonneg Q)
      have hcard_icc : ((Finset.Icc (-q0) q0).card : ℝ) = 2 * (q0 : ℝ) + 1 := by
        rw [Int.card_Icc]
        have : (q0 + 1 - -q0).toNat = (2 * q0 + 1).toNat := by congr 1; ring
        rw [this]
        have hnn : (0 : ℤ) ≤ 2 * q0 + 1 := by linarith
        have hcast : (((2 * q0 + 1).toNat : ℕ) : ℤ) = 2 * q0 + 1 := Int.toNat_of_nonneg hnn
        have hcastR : (((2 * q0 + 1).toNat : ℕ) : ℝ) = ((2 * q0 + 1 : ℤ) : ℝ) := by
          exact_mod_cast hcast
        rw [hcastR]
        push_cast
        ring
      have hq0_le : (q0 : ℝ) ≤ (L : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ hQR_pos]
        have hmul : q0 * (Q : ℤ) ≤ (L : ℤ) :=
          Int.ediv_mul_le (L : ℤ) (by exact_mod_cast hQ_pos.ne')
        exact_mod_cast hmul
      calc (M_zero.card : ℝ) ≤ ((Finset.Icc (-q0) q0).card : ℝ) := by exact_mod_cast hcle
        _ = 2 * (q0 : ℝ) + 1 := hcard_icc
        _ ≤ 2 * (L : ℝ) / (Q : ℝ) + 1 := by
            linarith [show 2 * (L : ℝ) / (Q : ℝ) = 2 * ((L : ℝ) / (Q : ℝ)) by ring]
    calc ∑ m ∈ M_zero, _ ≤ ∑ _m ∈ M_zero, (L : ℝ) := Finset.sum_le_sum heach
      _ = (M_zero.card : ℝ) * (L : ℝ) := by simp
      _ ≤ (2 * (L : ℝ) / (Q : ℝ) + 1) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_zero (Nat.cast_nonneg L)
  -- Bound the ¬ Q ∣ m part via complete blocks of length Q
  have hnz_bound : ∑ m ∈ M_nz,
      ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
        eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ ≤
      (2 * (L : ℝ) / (Q : ℝ) + 2) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1)) := by
    have hcop : IsCoprime (2 * A * H) (Q : ℤ) := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hndvd : ¬ (p : ℤ) ∣ (2 * A * H) := fun h =>
        (hpZ.dvd_or_dvd h).elim hA hH
      have hcop1 : IsCoprime (2 * A * H) (p : ℤ) :=
        (hpZ.coprime_iff_not_dvd.mpr hndvd).symm
      exact hcop1.pow_right
    -- Bound each m ∈ M_nz by w((2*A*H*m % Q).toNat)
    set w : ℕ → ℝ := fun u => 1 / (2 * min ((u : ℝ) / (Q : ℝ)) (1 - (u : ℝ) / (Q : ℝ)))
    have hterm : ∀ m ∈ M_nz,
        ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
          eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖ ≤
        w (((2 * A * H * m) % (Q : ℤ)).toNat) := by
      intro m hm
      simp only [M_nz, Finset.mem_filter] at hm
      set uZ : ℤ := (2 * A * H * m) % (Q : ℤ)
      set u : ℕ := uZ.toNat
      have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
      have huZ_nn : 0 ≤ uZ := Int.emod_nonneg _ hQ0.ne'
      have huZ_lt : uZ < (Q : ℤ) := Int.emod_lt_of_pos _ hQ0
      have huZ_ne : uZ ≠ 0 := by
        intro h0
        have hdvd : (Q : ℤ) ∣ (2 * A * H) * m := Int.dvd_of_emod_eq_zero h0
        exact hm.2 (hcop.symm.dvd_of_dvd_mul_left hdvd)
      have hu_pos : 0 < u := by omega
      have hu_lt : u < Q := by omega
      have hθ0 : 0 < (u : ℝ) / (Q : ℝ) := div_pos (by exact_mod_cast hu_pos) hQR_pos
      have hθ1 : (u : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQR_pos).mpr (by exact_mod_cast hu_lt)
      have heq_sum : ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
          eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ)) =
          ∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
            eC (((u : ℝ) / (Q : ℝ)) * (k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        have hdiv : 2 * A * H * m = (Q : ℤ) * ((2 * A * H * m) / (Q : ℤ)) + uZ :=
          (Int.mul_ediv_add_emod (2 * A * H * m) (Q : ℤ)).symm
        have hu_eq : (u : ℤ) = uZ := Int.toNat_of_nonneg huZ_nn
        have harg : ((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ) =
            ((u : ℝ) / (Q : ℝ)) * (k : ℝ) +
              ((((2 * A * H * m) / (Q : ℤ)) * (k : ℤ) : ℤ) : ℝ) := by
          have hcast : ((2 * A * H * m : ℤ) : ℝ) =
              (Q : ℝ) * (((2 * A * H * m) / (Q : ℤ) : ℤ) : ℝ) + (u : ℝ) := by
            have : (2 * A * H * m : ℤ) = (Q : ℤ) * ((2 * A * H * m) / (Q : ℤ)) + (u : ℤ) := by
              rw [hu_eq]; exact hdiv
            exact_mod_cast this
          rw [hcast]
          have hQne : (Q : ℝ) ≠ 0 := hQR_pos.ne'
          push_cast
          field_simp
          ring
        rw [harg, eC_add_int]
      rw [heq_sum]
      exact norm_sum_eC_Ico_le _ _ hθ0 hθ1
    -- Cover M_nz by nB = (2 * L) / Q + 2 blocks of length Q starting at -L
    set nB : ℕ := (2 * L) / Q + 2
    have hcover : M_nz ⊆ (Finset.range nB).biUnion (fun b =>
        (Finset.Ico (-(L : ℤ) + (b : ℤ) * (Q : ℤ)) (-(L : ℤ) + ((b : ℤ) + 1) * (Q : ℤ))).filter
          (fun m => ¬ (Q : ℤ) ∣ m)) := by
      intro m hm
      simp only [M_nz, M_all, Finset.mem_filter, Finset.mem_Ioo] at hm
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      set off : ℕ := (m + (L : ℤ)).toNat
      have hoff : (off : ℤ) = m + (L : ℤ) := Int.toNat_of_nonneg (by omega)
      have hoff_lt : off < 2 * L := by omega
      refine ⟨off / Q, ?_, ⟨?_, ?_⟩, hm.2⟩
      · have : off / Q ≤ (2 * L) / Q := Nat.div_le_div_right hoff_lt.le
        omega
      · have : (off / Q) * Q ≤ off := Nat.div_mul_le_self off Q
        have hZ : ((off / Q : ℕ) : ℤ) * (Q : ℤ) ≤ (off : ℤ) := by exact_mod_cast this
        linarith
      · have h1 := Nat.div_add_mod off Q
        have h2 := Nat.mod_lt off hQ_pos
        have hlt : off < (off / Q + 1) * Q := by nlinarith
        have hZ : (off : ℤ) < (((off / Q : ℕ) : ℤ) + 1) * (Q : ℤ) := by exact_mod_cast hlt
        linarith
    -- On each block, the sum of w(...) is ≤ ∑_{u=1}^{Q-1} w(u) ≤ Q * (log Q + 1)
    have hblock_sum : ∀ b : ℕ,
        ∑ m ∈ (Finset.Ico (-(L : ℤ) + (b : ℤ) * (Q : ℤ))
          (-(L : ℤ) + ((b : ℤ) + 1) * (Q : ℤ))).filter (fun m => ¬ (Q : ℤ) ∣ m),
          w (((2 * A * H * m) % (Q : ℤ)).toNat) ≤
        ∑ u ∈ Finset.Ico 1 Q, w u := by
      intro b
      set Bset := (Finset.Ico (-(L : ℤ) + (b : ℤ) * (Q : ℤ))
        (-(L : ℤ) + ((b : ℤ) + 1) * (Q : ℤ))).filter (fun m => ¬ (Q : ℤ) ∣ m)
      have hinj : Set.InjOn (fun m => ((2 * A * H * m) % (Q : ℤ)).toNat) (Bset : Set ℤ) := by
        intro m₁ h1 m₂ h2 heq
        simp only [Bset, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h1 h2
        have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
        have h1nn := Int.emod_nonneg (2 * A * H * m₁) hQ0.ne'
        have h2nn := Int.emod_nonneg (2 * A * H * m₂) hQ0.ne'
        have hmod : (2 * A * H * m₁) % (Q : ℤ) = (2 * A * H * m₂) % (Q : ℤ) := by
          have := congrArg (Int.ofNat) heq
          rwa [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
            Int.toNat_of_nonneg h1nn, Int.toNat_of_nonneg h2nn] at this
        have hdvd : (Q : ℤ) ∣ (2 * A * H) * (m₁ - m₂) := by
          have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
          rwa [show 2 * A * H * m₁ - 2 * A * H * m₂ = (2 * A * H) * (m₁ - m₂) by ring] at this
        have hmdvd : (Q : ℤ) ∣ (m₁ - m₂) := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hlt : |m₁ - m₂| < (Q : ℤ) := by
          rw [abs_lt]; constructor <;> linarith
        obtain ⟨t, ht⟩ := hmdvd
        have ht0 : t = 0 := by
          by_contra hne
          have h1t : 1 ≤ |t| := Int.one_le_abs hne
          have habs : |m₁ - m₂| = (Q : ℤ) * |t| := by
            rw [ht, abs_mul, abs_of_nonneg (by positivity)]
          nlinarith
        rw [ht0, mul_zero] at ht
        linarith
      have hmaps : Set.MapsTo (fun m => ((2 * A * H * m) % (Q : ℤ)).toNat)
          (Bset : Set ℤ) (Finset.Ico 1 Q : Set ℕ) := by
        intro m hm
        simp only [Bset, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
        have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
        have hnn := Int.emod_nonneg (2 * A * H * m) hQ0.ne'
        have hlt := Int.emod_lt_of_pos (2 * A * H * m) hQ0
        have hne : (2 * A * H * m) % (Q : ℤ) ≠ 0 := by
          intro h0
          exact hm.2 (hcop.symm.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h0))
        omega
      rw [← Finset.sum_image (f := w) (g := fun m => ((2 * A * H * m) % (Q : ℤ)).toNat) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        exact hmaps hm
      · intro u hu _
        simp only [Finset.mem_Ico] at hu
        have h1 : 0 < (u : ℝ) / (Q : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < u)) hQR_pos
        have h2 : (u : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQR_pos).mpr (by exact_mod_cast hu.2)
        have : 0 < min ((u : ℝ) / (Q : ℝ)) (1 - (u : ℝ) / (Q : ℝ)) := lt_min h1 (by linarith)
        dsimp only [w]
        positivity
    -- Bound ∑_{u=1}^{Q-1} w(u) ≤ Q * (log Q + 1)
    have hsum_w : ∑ u ∈ Finset.Ico 1 Q, w u ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
      have hw_le : ∀ u ∈ Finset.Ico 1 Q,
          w u ≤ (Q : ℝ) / (2 * (u : ℝ)) + (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ)) := by
        intro u hu
        simp only [Finset.mem_Ico] at hu
        have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hqu_pos : (0 : ℝ) < ((Q - u : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - u)
        have hsub : 1 - (u : ℝ) / (Q : ℝ) = ((Q - u : ℕ) : ℝ) / (Q : ℝ) := by
          have : ((Q - u : ℕ) : ℝ) = (Q : ℝ) - (u : ℝ) := Nat.cast_sub hu.2.le
          rw [this]; field_simp [hQR_pos.ne']
        dsimp only [w]
        rw [hsub]
        by_cases hle : (u : ℝ) / (Q : ℝ) ≤ ((Q - u : ℕ) : ℝ) / (Q : ℝ)
        · rw [min_eq_left hle]
          have heq : 1 / (2 * ((u : ℝ) / (Q : ℝ))) = (Q : ℝ) / (2 * (u : ℝ)) := by
            field_simp [hQR_pos.ne', hu_pos.ne']
          have hnn : (0 : ℝ) ≤ (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ)) := by positivity
          linarith
        · rw [min_eq_right (le_of_not_ge hle)]
          have heq : 1 / (2 * (((Q - u : ℕ) : ℝ) / (Q : ℝ))) =
              (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ)) := by
            field_simp [hQR_pos.ne', hqu_pos.ne']
          have hnn : (0 : ℝ) ≤ (Q : ℝ) / (2 * (u : ℝ)) := by positivity
          linarith
      have hsym : ∑ u ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ)) =
          ∑ u ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * (u : ℝ)) := by
        apply Finset.sum_nbij (fun u => Q - u)
        · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
        · intro u₁ h1 u₂ h2 heq
          simp only [Finset.mem_coe, Finset.mem_Ico] at h1 h2
          dsimp only at heq
          omega
        · intro v hv
          simp only [Finset.mem_coe, Finset.mem_Ico] at hv
          exact ⟨Q - v, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
      have hharm : ∑ u ∈ Finset.Ico 1 Q, (1 : ℝ) / (u : ℝ) ≤ Real.log (Q : ℝ) + 1 := by
        have hsub : Finset.Ico 1 Q ⊆ Finset.Icc 1 Q := Finset.Ico_subset_Icc_self
        calc ∑ u ∈ Finset.Ico 1 Q, (1 : ℝ) / (u : ℝ)
            ≤ ∑ u ∈ Finset.Icc 1 Q, (1 : ℝ) / (u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ Real.log (Q : ℝ) + 1 := sum_inv_Icc_le (by omega)
      calc ∑ u ∈ Finset.Ico 1 Q, w u
          ≤ ∑ u ∈ Finset.Ico 1 Q,
              ((Q : ℝ) / (2 * (u : ℝ)) + (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ))) :=
            Finset.sum_le_sum hw_le
        _ = (∑ u ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * (u : ℝ))) +
            (∑ u ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * ((Q - u : ℕ) : ℝ))) :=
            Finset.sum_add_distrib
        _ = 2 * ∑ u ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * (u : ℝ)) := by rw [hsym]; ring
        _ = (Q : ℝ) * ∑ u ∈ Finset.Ico 1 Q, (1 : ℝ) / (u : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            ring
        _ ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hharm hQR_pos.le
    -- Combine blocks
    have hnB_le : (nB : ℝ) ≤ 2 * (L : ℝ) / (Q : ℝ) + 2 := by
      dsimp only [nB]
      have h1 : (((2 * L) / Q : ℕ) : ℝ) ≤ (2 * (L : ℝ)) / (Q : ℝ) := by
        have := Nat.cast_div_le (m := 2 * L) (n := Q) (α := ℝ)
        simpa using this
      push_cast
      linarith
    have hpos_rhs : 0 ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
      have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
      positivity
    calc ∑ m ∈ M_nz,
            ‖∑ k ∈ Finset.Ico (Int.toNat (-m)) (Int.toNat ((L : ℤ) - max 0 m)),
              eC (((2 * A * H * m : ℤ) : ℝ) / (Q : ℝ) * (k : ℝ))‖
        ≤ ∑ m ∈ M_nz, w (((2 * A * H * m) % (Q : ℤ)).toNat) := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ (Finset.range nB).biUnion (fun b =>
            (Finset.Ico (-(L : ℤ) + (b : ℤ) * (Q : ℤ))
              (-(L : ℤ) + ((b : ℤ) + 1) * (Q : ℤ))).filter (fun m => ¬ (Q : ℤ) ∣ m)),
            w (((2 * A * H * m) % (Q : ℤ)).toNat) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hcover
          intro m hm _
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hm
          obtain ⟨_, _, _, hndvd⟩ := hm
          have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
          have hnn := Int.emod_nonneg (2 * A * H * m) hQ0.ne'
          have hlt := Int.emod_lt_of_pos (2 * A * H * m) hQ0
          have hne : (2 * A * H * m) % (Q : ℤ) ≠ 0 := fun h0 =>
            hndvd (hcop.symm.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero h0))
          set u := ((2 * A * H * m) % (Q : ℤ)).toNat
          have h1 : 0 < (u : ℝ) / (Q : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < u)) hQR_pos
          have h2 : (u : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQR_pos).mpr (by exact_mod_cast (by omega : u < Q))
          have : 0 < min ((u : ℝ) / (Q : ℝ)) (1 - (u : ℝ) / (Q : ℝ)) := lt_min h1 (by linarith)
          dsimp only [w]
          positivity
      _ = ∑ b ∈ Finset.range nB,
            ∑ m ∈ (Finset.Ico (-(L : ℤ) + (b : ℤ) * (Q : ℤ))
              (-(L : ℤ) + ((b : ℤ) + 1) * (Q : ℤ))).filter (fun m => ¬ (Q : ℤ) ∣ m),
              w (((2 * A * H * m) % (Q : ℤ)).toNat) := by
          rw [Finset.sum_biUnion]
          intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro m h1 h2
          simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2
          have hQ0 : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((b₁ : ℤ) + 1) * (Q : ℤ) ≤ (b₂ : ℤ) * (Q : ℤ) := by
              have : (b₁ : ℤ) + 1 ≤ (b₂ : ℤ) := by exact_mod_cast hlt
              nlinarith
            linarith
          · have : ((b₂ : ℤ) + 1) * (Q : ℤ) ≤ (b₁ : ℤ) * (Q : ℤ) := by
              have : (b₂ : ℤ) + 1 ≤ (b₁ : ℤ) := by exact_mod_cast hgt
              nlinarith
            linarith
      _ ≤ ∑ _b ∈ Finset.range nB, (Q : ℝ) * (Real.log (Q : ℝ) + 1) :=
          Finset.sum_le_sum fun b _ => (hblock_sum b).trans hsum_w
      _ = (nB : ℝ) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1)) := by simp
      _ ≤ (2 * (L : ℝ) / (Q : ℝ) + 2) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hnB_le hpos_rhs
  -- Combine M_zero and M_nz bounds
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
  have halg : (2 * (L : ℝ) / (Q : ℝ) + 1) * (L : ℝ) +
      (2 * (L : ℝ) / (Q : ℝ) + 2) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1)) ≤
      2 * (L : ℝ) ^ 2 / (Q : ℝ) + 2 * ((L : ℝ) + (Q : ℝ)) * (Real.log (Q : ℝ) + 2) := by
    have hmul : (2 * (L : ℝ) / (Q : ℝ) + 2) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1)) =
        2 * ((L : ℝ) + (Q : ℝ)) * (Real.log (Q : ℝ) + 1) := by
      field_simp [hQR_pos.ne']
    rw [hmul]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have : (2 * (L : ℝ) / (Q : ℝ) + 1) * (L : ℝ) = 2 * (L : ℝ) ^ 2 / (Q : ℝ) + (L : ℝ) := by ring
    rw [this]
    nlinarith
  calc ‖S‖ ^ 2 ≤ _ := hre_le
    _ = _ := hsplit
    _ ≤ (2 * (L : ℝ) / (Q : ℝ) + 1) * (L : ℝ) +
        (2 * (L : ℝ) / (Q : ℝ) + 2) * ((Q : ℝ) * (Real.log (Q : ℝ) + 1)) :=
      add_le_add hzero_bound hnz_bound
    _ ≤ 2 * (L : ℝ) ^ 2 / (Q : ℝ) + 2 * ((L : ℝ) + (Q : ℝ)) * (Real.log (Q : ℝ) + 2) := halg

/-! ### Section 3: Fejér Trigonometric Majorant and Multi-Digit Avoidance Bound -/

/-- The Fejér kernel `K_N(t) = (1 / N) * ‖∑_{j < N} e(t * j)‖^2`. -/
noncomputable def fejerK (N : ℕ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, eC (t * (j : ℝ))‖ ^ 2

@[category API, AMS 11]
private lemma fejerK_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerK N t := by
  unfold fejerK
  positivity

@[category API, AMS 11]
private lemma fejerK_periodic (N : ℕ) (t : ℝ) (n : ℤ) : fejerK N (t + (n : ℝ)) = fejerK N t := by
  unfold fejerK
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  have : (t + (n : ℝ)) * (j : ℝ) = t * (j : ℝ) + ((n * (j : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [this, eC_add_int]

/-- Fourier expansion of the Fejér kernel:
`(fejerK N t : ℂ) = ∑_{h ∈ Ioo (-N) N} (1 - |h| / N) * e(h * t)`. -/
@[category API, AMS 11]
private lemma fejerK_eq_sum {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ((fejerK N t : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((1 - |(h : ℝ)| / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold fejerK
  set S : ℂ := ∑ j ∈ Finset.range N, eC (t * (j : ℝ))
  have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcast : (((1 / (N : ℝ)) * ‖S‖ ^ 2 : ℝ) : ℂ) =
      ((1 / (N : ℝ) : ℝ) : ℂ) * (S * starRingEnd ℂ S) := by
    rw [← hnormSq]; push_cast; rfl
  rw [hcast]
  have hexpand : S * starRingEnd ℂ S =
      ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N, eC (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) * t) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₁ _
    apply Finset.sum_congr rfl
    intro j₂ _
    rw [← eC_sub]
    congr 1
    push_cast
    ring
  rw [hexpand, ← Finset.sum_product']
  have hregroup : ∑ p' ∈ Finset.range N ×ˢ Finset.range N,
      eC (((p'.2 : ℤ) - (p'.1 : ℤ) : ℤ) * t) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((Finset.Ico (Int.toNat (-h)) (Int.toNat ((N : ℤ) - max 0 h))).card : ℂ) *
          eC ((h : ℝ) * t) := by
    symm
    have hconst : ∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((Finset.Ico (Int.toNat (-h)) (Int.toNat ((N : ℤ) - max 0 h))).card : ℂ) *
          eC ((h : ℝ) * t) =
        ∑ _j ∈ Finset.Ico (Int.toNat (-h)) (Int.toNat ((N : ℤ) - max 0 h)),
          eC ((h : ℝ) * t) := by
      intro h _; simp
    rw [Finset.sum_congr rfl hconst]
    rw [← Finset.sum_sigma (s := Finset.Ioo (-(N : ℤ)) (N : ℤ))
      (t := fun h => Finset.Ico (Int.toNat (-h)) (Int.toNat ((N : ℤ) - max 0 h)))
      (f := fun x => eC ((x.1 : ℝ) * t))]
    apply Finset.sum_nbij (fun x => (x.2, Int.toNat ((x.2 : ℤ) + x.1)))
    · intro ⟨h, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico] at hx
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨h₁, j₁⟩ h1 ⟨h₂, j₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico] at h1 h2
      simp only [Prod.mk.injEq] at heq
      have hj : j₁ = j₂ := heq.1
      subst hj
      have hh : h₁ = h₂ := by omega
      subst hh
      rfl
    · intro ⟨j₁, j₂⟩ hj
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hj
      refine ⟨⟨(j₂ : ℤ) - (j₁ : ℤ), j₁⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico]
        omega
      · exact Prod.ext rfl (by dsimp only; omega)
    · intro ⟨h, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico] at hx
      congr 1
      have h1 : ((Int.toNat ((j : ℤ) + h) : ℕ) : ℤ) = (j : ℤ) + h := Int.toNat_of_nonneg (by omega)
      have h2 : (((Int.toNat ((j : ℤ) + h) : ℕ) : ℤ) - (j : ℤ)) = h := by linarith
      rw [h2]
  rw [hregroup, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  simp only [Finset.mem_Ioo] at hh
  rw [Nat.card_Ico]
  have hcard : (((Int.toNat ((N : ℤ) - max 0 h) - Int.toNat (-h) : ℕ) : ℝ)) =
      (N : ℝ) - |(h : ℝ)| := by
    have hZ : ((Int.toNat ((N : ℤ) - max 0 h) - Int.toNat (-h) : ℕ) : ℤ) = (N : ℤ) - |h| := by
      rcases le_or_gt 0 h with hge | hlt
      · rw [abs_of_nonneg hge, max_eq_right hge]
        have h1 : Int.toNat (-h) = 0 := by omega
        rw [h1, Nat.sub_zero]
        exact Int.toNat_of_nonneg (by omega)
      · rw [abs_of_neg hlt, max_eq_left hlt.le, sub_zero]
        have h1 : Int.toNat (N : ℤ) = N := Int.toNat_natCast N
        have h2 : ((Int.toNat (-h) : ℕ) : ℤ) = -h := Int.toNat_of_nonneg (by omega)
        have hle : Int.toNat (-h) ≤ N := by omega
        rw [h1, Nat.cast_sub hle, h2]
    have hR : (((Int.toNat ((N : ℤ) - max 0 h) - Int.toNat (-h) : ℕ) : ℝ)) =
        (((N : ℤ) - |h| : ℤ) : ℝ) := by exact_mod_cast hZ
    rw [hR]
    push_cast
    rfl
  rw [← mul_assoc]
  congr 1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hmul : (1 / (N : ℝ)) * (((Int.toNat ((N : ℤ) - max 0 h) - Int.toNat (-h) : ℕ) : ℝ)) =
      1 - |(h : ℝ)| / (N : ℝ) := by
    rw [hcard]
    field_simp
  exact_mod_cast hmul

/-- Away from `0` mod `1`, `fejerK N t ≤ 1 / (4 * N * δ^2)` for `t ∈ [δ, 1 - δ]`. -/
@[category API, AMS 11]
private lemma fejerK_le_away {N : ℕ} (hN : 1 ≤ N) {δ t : ℝ}
    (hδ : 0 < δ) (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    fejerK N t ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by
  have h0 : 0 < t := by linarith
  have h1 : t < 1 := by linarith
  have hmin : δ ≤ min t (1 - t) := le_min ht1 (by linarith)
  have hnorm : ‖∑ j ∈ Finset.range N, eC (t * (j : ℝ))‖ ≤ 1 / (2 * δ) := by
    have hr : Finset.range N = Finset.Ico 0 N := (Nat.Ico_zero_eq_range (a := N)).symm
    rw [hr]
    calc ‖∑ j ∈ Finset.Ico 0 N, eC (t * (j : ℝ))‖
        ≤ 1 / (2 * min t (1 - t)) := norm_sum_eC_Ico_le 0 N h0 h1
      _ ≤ 1 / (2 * δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hsq : ‖∑ j ∈ Finset.range N, eC (t * (j : ℝ))‖ ^ 2 ≤ (1 / (2 * δ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  unfold fejerK
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, eC (t * (j : ℝ))‖ ^ 2
      ≤ (1 / (N : ℝ)) * (1 / (2 * δ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (N : ℝ) * δ ^ 2) := by ring

/-- Integral of `e(h * u)` over `[0, 1]` is `1` if `h = 0` and `0` if `h ≠ 0`. -/
@[category API, AMS 11]
private lemma intervalIntegral_eC_unit (h : ℤ) :
    ∫ u in (0 : ℝ)..1, eC ((h : ℝ) * u) = if h = 0 then (1 : ℂ) else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp [eC]
  · simp only [hh, ↓reduceIte]
    have hcoeff : (2 * Real.pi * Complex.I * (h : ℂ)) ≠ 0 := by
      have h1 : (2 : ℂ) ≠ 0 := by norm_num
      have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h3 : Complex.I ≠ 0 := Complex.I_ne_zero
      have h4 : (h : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    set F : ℝ → ℂ := fun u => eC ((h : ℝ) * u) / (2 * Real.pi * Complex.I * (h : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eC ((h : ℝ) * u)) u := by
      intro u _
      have hinner : HasDerivAt (fun x : ℝ => (2 * Real.pi * Complex.I * (h : ℂ)) * (x : ℂ))
          (2 * Real.pi * Complex.I * (h : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
          (2 * Real.pi * Complex.I * (h : ℂ))
      have hexp : HasDerivAt (fun x : ℝ => eC ((h : ℝ) * x))
          (eC ((h : ℝ) * u) * (2 * Real.pi * Complex.I * (h : ℂ))) u := by
        have hfun : (fun x : ℝ => eC ((h : ℝ) * x)) =
            fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (h : ℂ)) * (x : ℂ)) := by
          ext x; unfold eC; congr 1; push_cast; ring
        rw [hfun]
        convert hinner.cexp using 1
        unfold eC
        congr 2
        push_cast
        ring
      have hdiv := hexp.div_const (2 * Real.pi * Complex.I * (h : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hcoeff] using hdiv
    have hint : IntervalIntegrable (fun u : ℝ => eC ((h : ℝ) * u)) MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable
      unfold eC
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have h1 : eC ((h : ℝ) * 1) = 1 := by simpa using eC_int h
    have h0 : eC ((h : ℝ) * 0) = 1 := by simp [eC]
    rw [h1, h0, sub_self]

/-- The Fejér kernel integrates to `1` over `[0, 1]`. -/
@[category API, AMS 11]
private lemma intervalIntegral_fejerK_unit {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in (0 : ℝ)..1, fejerK N u = 1 := by
  have hcast : ((∫ u in (0 : ℝ)..1, fejerK N u : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..1, ((fejerK N u : ℝ) : ℂ) :=
    (intervalIntegral.integral_ofReal (f := fejerK N)).symm
  have hC : ∫ u in (0 : ℝ)..1, ((fejerK N u : ℝ) : ℂ) = 1 := by
    have hcongr : ∀ u : ℝ, ((fejerK N u : ℝ) : ℂ) =
        ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((1 - |(h : ℝ)| / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * u) :=
      fejerK_eq_sum hN
    simp_rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (∫ u in (0 : ℝ)..1, ((1 - |(h : ℝ)| / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * u)) =
            if h = 0 then (1 : ℂ) else 0 := by
        intro h _
        rw [intervalIntegral.integral_const_mul, intervalIntegral_eC_unit]
        split_ifs with hh
        · subst hh; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Ioo]; omega
      simp [h0mem]
    · intro h _
      apply Continuous.intervalIntegrable
      unfold eC
      fun_prop
  have := hcast.trans hC
  exact_mod_cast this

/-- Continuity of `fejerK N`. -/
@[category API, AMS 11]
private lemma continuous_fejerK (N : ℕ) : Continuous (fejerK N) := by
  unfold fejerK
  apply Continuous.mul continuous_const
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro j _
  unfold eC
  fun_prop

/-- Parameterized Fejér trigonometric majorant for any `N ≥ 2000000`. -/
@[category API, AMS 11]
private lemma fejer_trig_majorant_of_ge (N : ℕ) (hN_big : 2000000 ≤ N) :
    ∃ (c : ℤ → ℂ),
      c 0 = ((102 / 199 : ℝ) : ℂ) ∧
      (∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖c h‖ ≤ 2) ∧
      (∀ t : ℝ, (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          c h * eC ((h : ℝ) * t)).im = 0) ∧
      (∀ t : ℝ, 0 ≤ (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          c h * eC ((h : ℝ) * t)).re) ∧
      (∀ t : ℝ, Int.fract t ≤ 1 / 2 →
        1 ≤ (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          c h * eC ((h : ℝ) * t)).re) := by
  set δ : ℝ := 1 / 200
  set scale : ℝ := 200 / 199
  set c : ℤ → ℂ := fun h =>
    ((scale * (1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) *
      ∫ u in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * u)
  have hN1 : 1 ≤ N := by omega
  have hNR_big : (2000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hscale_pos : 0 < scale := by norm_num [scale]
  -- Integral identity: ∑ c h * e(h * t) = scale * ∫_{-δ}^{1/2+δ} fejerK N (t - u) du
  have hval : ∀ t : ℝ,
      (∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), c h * eC ((h : ℝ) * t)) =
      ((scale * ∫ u in (-δ)..(1 / 2 + δ), fejerK N (t - u) : ℝ) : ℂ) := by
    intro t
    have hcast : ((scale * ∫ u in (-δ)..(1 / 2 + δ), fejerK N (t - u) : ℝ) : ℂ) =
        (scale : ℂ) * ∫ u in (-δ)..(1 / 2 + δ), ((fejerK N (t - u) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    rw [hcast]
    have hcongr : ∀ u : ℝ, ((fejerK N (t - u) : ℝ) : ℂ) =
        ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (((1 - |(h : ℝ)| / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t)) * eC (-(h : ℝ) * u) := by
      intro u
      rw [fejerK_eq_sum hN1 (t - u)]
      apply Finset.sum_congr rfl
      intro h _
      have harg : (h : ℝ) * (t - u) = (h : ℝ) * t + (-(h : ℝ) * u) := by ring
      rw [harg, eC_add, mul_assoc]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [intervalIntegral.integral_const_mul]
      dsimp only [c]
      push_cast
      ring
    · intro h _
      apply Continuous.intervalIntegrable
      unfold eC
      fun_prop
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · -- c 0 = 102 / 199
    dsimp only [c]
    have h0 : ∫ u in (-δ)..(1 / 2 + δ), eC (-(0 : ℝ) * u) = ((1 / 2 + 2 * δ : ℝ) : ℂ) := by
      have hfun : (fun u : ℝ => eC (-(0 : ℝ) * u)) = fun _ => (1 : ℂ) := by
        ext u; simp [eC]
      rw [hfun, intervalIntegral.integral_const, Complex.real_smul, mul_one]
      have : (1 / 2 + δ) - (-δ) = 1 / 2 + 2 * δ := by ring
      rw [this]
    simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, mul_one, h0]
    norm_num [scale, δ]
  · -- ‖c h‖ ≤ 2
    intro h hh
    simp only [Finset.mem_Ioo] at hh
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 ≤ 1 - |(h : ℝ)| / (N : ℝ) := by
      have habs : |(h : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        constructor
        · exact_mod_cast (by omega : -(N : ℤ) ≤ h)
        · exact_mod_cast (by omega : h ≤ (N : ℤ))
      have : |(h : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < (N : ℝ))).mpr habs
      linarith
    have h2 : 1 - |(h : ℝ)| / (N : ℝ) ≤ 1 := by
      have : 0 ≤ |(h : ℝ)| / (N : ℝ) := by positivity
      linarith
    have h3 : |scale * (1 - |(h : ℝ)| / (N : ℝ))| ≤ scale := by
      rw [abs_of_nonneg (mul_nonneg hscale_pos.le h1)]
      nlinarith
    have h4 : ‖∫ u in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * u)‖ ≤ 1 / 2 + 2 * δ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := 1 / 2 + δ)
        (f := fun u : ℝ => eC (-(h : ℝ) * u)) (C := 1) (fun u _ => (eC_norm _).le)
      have habs : |(1 / 2 + δ) - (-δ)| = 1 / 2 + 2 * δ := by norm_num [δ]
      rw [habs, one_mul] at hbd
      exact hbd
    calc |scale * (1 - |(h : ℝ)| / (N : ℝ))| * ‖∫ u in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * u)‖
        ≤ scale * (1 / 2 + 2 * δ) :=
          mul_le_mul h3 h4 (norm_nonneg _) hscale_pos.le
      _ ≤ 2 := by norm_num [scale, δ]
  · -- Imaginary part is zero
    intro t
    rw [hval t, Complex.ofReal_im]
  · -- Nonnegativity everywhere
    intro t
    rw [hval t, Complex.ofReal_re]
    apply mul_nonneg hscale_pos.le
    apply intervalIntegral.integral_nonneg (by norm_num [δ])
    intro u _
    exact fejerK_nonneg N (t - u)
  · -- Lower bound 1 when Int.fract t ≤ 1 / 2
    intro t hfrac
    rw [hval t, Complex.ofReal_re]
    set s := Int.fract t
    have hs0 : 0 ≤ s := Int.fract_nonneg t
    have hs1 : s ≤ 1 / 2 := hfrac
    have hper : ∀ u : ℝ, fejerK N (t - u) = fejerK N (s - u) := by
      intro u
      have ht : t - u = (s - u) + ((⌊t⌋ : ℤ) : ℝ) := by
        dsimp only [s, Int.fract]; ring
      rw [ht, fejerK_periodic]
    simp_rw [hper]
    have hcont : Continuous (fun u : ℝ => fejerK N (s - u)) :=
      (continuous_fejerK N).comp (continuous_const.sub continuous_id)
    have hsub1 : ∫ u in (s - δ)..(s + δ), fejerK N (s - u) ≤
        ∫ u in (-δ)..(1 / 2 + δ), fejerK N (s - u) := by
      have ha : -δ ≤ s - δ := by linarith
      have hb : s + δ ≤ 1 / 2 + δ := by linarith
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) (s - δ))
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (s - δ) (1 / 2 + δ))).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (s - δ) (s + δ))
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (s + δ) (1 / 2 + δ))).symm
      have hnn1 : 0 ≤ ∫ u in (-δ)..(s - δ), fejerK N (s - u) :=
        intervalIntegral.integral_nonneg ha (fun u _ => fejerK_nonneg N _)
      have hnn2 : 0 ≤ ∫ u in (s + δ)..(1 / 2 + δ), fejerK N (s - u) :=
        intervalIntegral.integral_nonneg hb (fun u _ => fejerK_nonneg N _)
      linarith
    have hchg : ∫ u in (s - δ)..(s + δ), fejerK N (s - u) =
        ∫ v in (-δ)..δ, fejerK N v := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun v => fejerK N v) s (a := s - δ) (b := s + δ)
      have ha' : s - (s + δ) = -δ := by ring
      have hb' : s - (s - δ) = δ := by ring
      rw [ha', hb'] at h1
      exact h1
    have hcomp : ∫ v in (-δ)..δ, fejerK N v =
        1 - ∫ v in δ..(1 - δ), fejerK N v := by
      have hcontK : Continuous (fejerK N) := continuous_fejerK N
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcontK.intervalIntegrable (μ := MeasureTheory.volume) (-δ) 0)
        (hcontK.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)).symm
      have hshift : ∫ v in (-δ)..0, fejerK N v = ∫ v in (1 - δ)..1, fejerK N v := by
        have hcomp1 := intervalIntegral.integral_comp_add_right (fun v => fejerK N v) (1 : ℝ)
          (a := -δ) (b := 0)
        have hper1 : (fun v : ℝ => fejerK N (v + 1)) = fejerK N := by
          ext v; simpa using fejerK_periodic N v 1
        rw [hper1] at hcomp1
        have ha1 : -δ + 1 = 1 - δ := by ring
        have hb1 : (0 : ℝ) + 1 = 1 := by ring
        rw [ha1, hb1] at hcomp1
        exact hcomp1
      have hunit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcontK.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)
        (hcontK.intervalIntegrable (μ := MeasureTheory.volume) δ 1)).symm
      have hunit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcontK.intervalIntegrable (μ := MeasureTheory.volume) δ (1 - δ))
        (hcontK.intervalIntegrable (μ := MeasureTheory.volume) (1 - δ) 1)).symm
      have hunit := intervalIntegral_fejerK_unit hN1
      linarith
    have htail : ∫ v in δ..(1 - δ), fejerK N v ≤ 1 / 200 := by
      have hle : ∀ v ∈ Set.uIcc δ (1 - δ), fejerK N v ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by
        intro v hv
        rw [Set.uIcc_of_le (by norm_num [δ])] at hv
        exact fejerK_le_away hN1 hδ_pos hv.1 hv.2
      have h1 := intervalIntegral.integral_mono_on (by norm_num [δ])
        ((continuous_fejerK N).intervalIntegrable (μ := MeasureTheory.volume) δ (1 - δ))
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) δ (1 - δ))
        (fun v hv => hle v (by rw [Set.uIcc_of_le (by norm_num [δ])]; exact hv))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hden : 200 ≤ 4 * (N : ℝ) * δ ^ 2 := by
        have : δ ^ 2 = 1 / 40000 := by norm_num [δ]
        rw [this]
        linarith
      have hinv : 1 / (4 * (N : ℝ) * δ ^ 2) ≤ 1 / 200 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      have hlen : (1 - δ) - δ ≤ 1 := by norm_num [δ]
      have hlen_nn : 0 ≤ (1 - δ) - δ := by norm_num [δ]
      calc ∫ v in δ..(1 - δ), fejerK N v
          ≤ ((1 - δ) - δ) * (1 / (4 * (N : ℝ) * δ ^ 2)) := h1
        _ ≤ 1 * (1 / 200) := mul_le_mul hlen hinv (by positivity) (by norm_num)
        _ = 1 / 200 := one_mul _
    have hge : 199 / 200 ≤ ∫ u in (-δ)..(1 / 2 + δ), fejerK N (s - u) := by
      rw [hchg, hcomp] at hsub1
      linarith
    have hsc : scale * (199 / 200) = 1 := by norm_num [scale]
    nlinarith

/-- Explicit Fejér trigonometric majorant of `1_{[0, 1/2]}` mod `1` with constant term `102/199 < 0.52`. -/
@[category API, AMS 11]
theorem exists_trig_majorant_half :
    ∃ (M : ℕ) (c : ℤ → ℂ),
      1 ≤ M ∧
      c 0 = ((102 / 199 : ℝ) : ℂ) ∧
      (∀ h ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ), ‖c h‖ ≤ 2) ∧
      (∀ t : ℝ, (∑ h ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          c h * eC ((h : ℝ) * t)).im = 0) ∧
      (∀ t : ℝ, 0 ≤ (∑ h ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          c h * eC ((h : ℝ) * t)).re) ∧
      (∀ t : ℝ, Int.fract t ≤ 1 / 2 →
        1 ≤ (∑ h ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          c h * eC ((h : ℝ) * t)).re) := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := fejer_trig_majorant_of_ge 2000000 (le_refl _)
  exact ⟨2000000, c, by omega, h1, h2, h3, h4, h5⟩

/-- Linear geometric sum bound modulo `p`: for a prime `p`, `¬ p ∣ (H * B)`,
`‖∑_{k < L} e(H * (A * p * k^2 + B * k + C) / p)‖ ≤ p / 2`. -/
@[category API, AMS 11]
private lemma linear_quad_sum_le {p : ℕ} (hp : p.Prime) (L : ℕ)
    {A B C H : ℤ} (hB : ¬ (p : ℤ) ∣ B) (hH : ¬ (p : ℤ) ∣ H) :
    ‖∑ k ∈ Finset.range L,
        eC (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C)) : ℤ) / (p : ℝ))‖ ≤
      (p : ℝ) / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hHB : ¬ (p : ℤ) ∣ (H * B) := fun h => (hpZ.dvd_or_dvd h).elim hH hB
  set uZ : ℤ := (H * B) % (p : ℤ)
  set u : ℕ := uZ.toNat
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have huZ_nn : 0 ≤ uZ := Int.emod_nonneg _ hpZ_pos.ne'
  have huZ_lt : uZ < (p : ℤ) := Int.emod_lt_of_pos _ hpZ_pos
  have huZ_ne : uZ ≠ 0 := fun h0 => hHB (Int.dvd_of_emod_eq_zero h0)
  have hu_pos : 0 < u := by omega
  have hu_lt : u < p := by omega
  have hθ0 : 0 < (u : ℝ) / (p : ℝ) := div_pos (by exact_mod_cast hu_pos) hp_pos
  have hθ1 : (u : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hu_lt)
  have hfactor : ∑ k ∈ Finset.range L,
      eC (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C)) : ℤ) / (p : ℝ)) =
      eC (((H * C : ℤ) : ℝ) / (p : ℝ)) *
      ∑ k ∈ Finset.Ico 0 L, eC (((u : ℝ) / (p : ℝ)) * (k : ℝ)) := by
    rw [Finset.mul_sum, Nat.Ico_zero_eq_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [← eC_add]
    have hdiv : H * B = (p : ℤ) * ((H * B) / (p : ℤ)) + (u : ℤ) := by
      have hu_eq : (u : ℤ) = (H * B) % (p : ℤ) := Int.toNat_of_nonneg huZ_nn
      rw [hu_eq]
      exact (Int.mul_ediv_add_emod (H * B) (p : ℤ)).symm
    have harg : (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C)) : ℤ) : ℝ) / (p : ℝ) =
        (((H * C : ℤ) : ℝ) / (p : ℝ) + ((u : ℝ) / (p : ℝ)) * (k : ℝ)) +
        (((H * A * (k : ℤ) ^ 2 + ((H * B) / (p : ℤ)) * (k : ℤ) : ℤ) : ℝ)) := by
      have hZ : H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) =
          H * C + (u : ℤ) * (k : ℤ) +
          (p : ℤ) * (H * A * (k : ℤ) ^ 2 + ((H * B) / (p : ℤ)) * (k : ℤ)) := by
        have h1 : H * B * (k : ℤ) =
            (p : ℤ) * (((H * B) / (p : ℤ)) * (k : ℤ)) + (u : ℤ) * (k : ℤ) := by
          calc H * B * (k : ℤ) = ((p : ℤ) * ((H * B) / (p : ℤ)) + (u : ℤ)) * (k : ℤ) := by
                rw [← hdiv]
            _ = _ := by ring
        linarith [show H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) =
            (p : ℤ) * (H * A * (k : ℤ) ^ 2) + H * B * (k : ℤ) + H * C by ring]
      have hR : (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C)) : ℤ) : ℝ) =
          ((H * C : ℤ) : ℝ) + (u : ℝ) * (k : ℝ) +
          (p : ℝ) * (((H * A * (k : ℤ) ^ 2 + ((H * B) / (p : ℤ)) * (k : ℤ) : ℤ) : ℝ)) := by
        exact_mod_cast hZ
      rw [hR]
      field_simp [hp_pos.ne']
    rw [harg, eC_add_int]
  rw [hfactor, norm_mul, eC_norm, one_mul]
  have hmin : 1 / (p : ℝ) ≤ min ((u : ℝ) / (p : ℝ)) (1 - (u : ℝ) / (p : ℝ)) := by
    apply le_min
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hu_pos) hp_pos.le
    · have hle : (u : ℝ) ≤ (p : ℝ) - 1 := by
        have : u + 1 ≤ p := hu_lt
        have : (u : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
        linarith
      have h1 : 1 - (u : ℝ) / (p : ℝ) = ((p : ℝ) - (u : ℝ)) / (p : ℝ) := by
        field_simp [hp_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  calc ‖∑ k ∈ Finset.Ico 0 L, eC (((u : ℝ) / (p : ℝ)) * (k : ℝ))‖
      ≤ 1 / (2 * min ((u : ℝ) / (p : ℝ)) (1 - (u : ℝ) / (p : ℝ))) :=
        norm_sum_eC_Ico_le 0 L hθ0 hθ1
    _ ≤ 1 / (2 * (1 / (p : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = (p : ℝ) / 2 := by field_simp [hp_pos.ne']

/-- Multi-digit Fourier/Weyl avoidance bound: there exists an absolute constant `M ≥ 1` such that
for any prime `p > M`, `D ≥ 2`, any set `S ⊆ Icc 1 D` of digit levels, and `F : ℕ → ℕ` matching
`A * p * k^2 + B * k + C` with `¬ p ∣ 2 * A` and `¬ p ∣ B`, the number of `k < L` (`L ≥ 1`)
with `2 * (F k % p^j) < p^j` for all `j ∈ S` is bounded by
`(102/199)^|S| * L + (4 * M)^|S| * ((if 1 ∈ S then p / 2 else 0) + W)`. -/
@[category API, AMS 11]
theorem exists_card_range_quad_digitSet_le :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ {p : ℕ}, p.Prime → M < p →
      ∀ {D L : ℕ}, 2 ≤ D → 1 ≤ L →
      ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 D →
      ∀ {A B C : ℤ}, ¬ (p : ℤ) ∣ (2 * A) → ¬ (p : ℤ) ∣ B →
      ∀ (F : ℕ → ℕ),
        (∀ k, (F k : ℤ) = A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) →
      (((Finset.range L).filter (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ((4 * (M : ℝ)) ^ S.card) *
          ((if 1 ∈ S then (p : ℝ) / 2 else 0) +
            Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
              2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
                (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))) := by
  obtain ⟨M, c, hM1, hc0, hc_norm, hc_im, hc_nonneg, hc_ge1⟩ := exists_trig_majorant_half
  refine ⟨M, hM1, fun {p} hp hp_big {D L} hD hL S hS_sub {A B C} hA hB F hF => ?_⟩
  set I : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
  set P_trig : ℝ → ℝ := fun t => (∑ h ∈ I, c h * eC ((h : ℝ) * t)).re
  set W : ℝ := Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
    2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))
  set B_err : ℝ := (if 1 ∈ S then (p : ℝ) / 2 else 0) + W
  -- Step 1: Indicator bound via product of P_trig
  have hind : (((Finset.range L).filter
      (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card : ℝ) ≤
      ∑ k ∈ Finset.range L, ∏ j ∈ S, P_trig ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with hgood
    · rw [Nat.cast_one]
      have hge : ∀ j ∈ S, (1 : ℝ) ≤ P_trig ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) := by
        intro j hj
        apply hc_ge1
        have hlt := hgood j hj
        have hpj_pos : (0 : ℝ) < ((p ^ j : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos j
        have hdiv : (F k : ℝ) / ((p ^ j : ℕ) : ℝ) =
            ((F k / p ^ j : ℕ) : ℝ) + ((F k % p ^ j : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) := by
          have := Nat.div_add_mod (F k) (p ^ j)
          have hR : (F k : ℝ) = ((p ^ j : ℕ) : ℝ) * ((F k / p ^ j : ℕ) : ℝ) +
              ((F k % p ^ j : ℕ) : ℝ) := by exact_mod_cast this.symm
          rw [hR]
          field_simp [hpj_pos.ne']
        have hfrac : Int.fract ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) =
            ((F k % p ^ j : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) := by
          rw [hdiv, add_comm]
          have h1 : Int.fract (((F k % p ^ j : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) +
              ((F k / p ^ j : ℕ) : ℝ)) =
              Int.fract (((F k % p ^ j : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) :=
            Int.fract_add_natCast _ _
          rw [h1, Int.fract_eq_self]
          refine ⟨by positivity, (div_lt_one hpj_pos).mpr ?_⟩
          exact_mod_cast Nat.mod_lt (F k) (pow_pos hp.pos j)
        rw [hfrac, div_le_iff₀ hpj_pos]
        have : (2 : ℝ) * ((F k % p ^ j : ℕ) : ℝ) < ((p ^ j : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      have h1_prod : (1 : ℝ) = ∏ _j ∈ S, (1 : ℝ) := (Finset.prod_const_one (s := S)).symm
      rw [h1_prod]
      exact Finset.prod_le_prod (fun _ _ => zero_le_one) hge
    · push_cast
      exact Finset.prod_nonneg (fun j _ => hc_nonneg _)
  -- Step 2: Expand ∏_{j ∈ S} P_trig as real part of complex product
  have hprod_re : ∀ k : ℕ,
      ∏ j ∈ S, P_trig ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) =
      (∏ j ∈ S, ∑ h ∈ I, c h * eC ((h : ℝ) * ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)))).re := by
    intro k
    have hcast : ((∏ j ∈ S, P_trig ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) : ℝ) : ℂ) =
        ∏ j ∈ S, ∑ h ∈ I, c h * eC ((h : ℝ) * ((F k : ℝ) / ((p ^ j : ℕ) : ℝ))) := by
      push_cast
      apply Finset.prod_congr rfl
      intro j _
      apply Complex.ext
      · simp [P_trig]
      · simp [hc_im]
    have h := congrArg Complex.re hcast
    rw [Complex.ofReal_re] at h
    exact h
  -- Step 3: Expand product of sums over Fintype / Finset.pi
  -- Use `Finset.prod_sum` (Fintype.piFinset) over `Φ := S.pi (fun _ => I)`
  set Φ := S.pi (fun _ => I)
  have hexpand_k : ∀ k : ℕ,
      ∏ j ∈ S, ∑ h ∈ I, c h * eC ((h : ℝ) * ((F k : ℝ) / ((p ^ j : ℕ) : ℝ))) =
      ∑ φ ∈ Φ, (∏ j ∈ S.attach, c (φ j.1 j.2)) *
        eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ))) := by
    intro k
    rw [Finset.prod_sum]
    apply Finset.sum_congr rfl
    intro φ _
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod_eC : ∀ (T : Finset {x // x ∈ S}),
        ∏ j ∈ T, eC ((φ j.1 j.2 : ℝ) * ((F k : ℝ) / ((p ^ j.1 : ℕ) : ℝ))) =
        eC ((F k : ℝ) * ∑ j ∈ T, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ))) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp [eC]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, mul_add, eC_add, ih]
        congr 2
        ring
    exact hprod_eC S.attach
  have hsum_eq : ∑ k ∈ Finset.range L, ∏ j ∈ S, P_trig ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) =
      (∑ φ ∈ Φ, (∏ j ∈ S.attach, c (φ j.1 j.2)) *
        ∑ k ∈ Finset.range L,
          eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))).re := by
    simp_rw [hprod_re]
    rw [← Complex.re_sum]
    congr 1
    simp_rw [hexpand_k]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro φ _
    rw [← Finset.mul_sum]
  -- Define the zero tuple φ₀ ∈ Φ
  set φ₀ : ∀ j ∈ S, ℤ := fun _ _ => 0
  have hφ₀_mem : φ₀ ∈ Φ := by
    simp only [Φ, Finset.mem_pi, I, Finset.mem_Ioo, φ₀]
    intro _ _; omega
  -- Evaluate the φ₀ term
  have hzero_term : ((∏ j ∈ S.attach, c (φ₀ j.1 j.2)) *
      ∑ k ∈ Finset.range L,
        eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ₀ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))).re =
      ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) := by
    have h1 : ∏ j ∈ S.attach, c (φ₀ j.1 j.2) = (((102 / 199 : ℝ) ^ S.card : ℝ) : ℂ) := by
      have : ∀ j ∈ S.attach, c (φ₀ j.1 j.2) = ((102 / 199 : ℝ) : ℂ) := fun _ _ => hc0
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_attach]
      push_cast; rfl
    have h2 : ∑ k ∈ Finset.range L,
        eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ₀ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ))) = (L : ℂ) := by
      have : ∀ k ∈ Finset.range L,
          eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ₀ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ))) = 1 := by
        intro k _; simp [φ₀, eC]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h1, h2]
    norm_cast
  -- Bound every nonzero φ ∈ Φ \ {φ₀}
  have hnz_term : ∀ φ ∈ Φ.erase φ₀,
      ‖(∏ j ∈ S.attach, c (φ j.1 j.2)) *
        ∑ k ∈ Finset.range L,
          eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))‖ ≤
      (2 : ℝ) ^ S.card * B_err := by
    intro φ hφ
    rw [Finset.mem_erase] at hφ
    obtain ⟨hφ_ne, hφ_mem⟩ := hφ
    rw [norm_mul]
    have hcoeff_bd : ‖∏ j ∈ S.attach, c (φ j.1 j.2)‖ ≤ (2 : ℝ) ^ S.card := by
      rw [norm_prod]
      calc ∏ j ∈ S.attach, ‖c (φ j.1 j.2)‖
          ≤ ∏ _j ∈ S.attach, (2 : ℝ) := by
            apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            intro j _
            exact hc_norm _ (Finset.mem_pi.mp hφ_mem j.1 j.2)
        _ = (2 : ℝ) ^ S.card := by rw [Finset.prod_const, Finset.card_attach]
    -- Find largest j* ∈ S with φ j* ≠ 0
    have hex_nz : ∃ j : {x // x ∈ S}, φ j.1 j.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ_ne
      funext a ha
      exact hall ⟨a, ha⟩
    set S_nz : Finset ℕ := S.filter (fun j => ∃ hj : j ∈ S, φ j hj ≠ 0)
    have hSnz_ne : S_nz.Nonempty := by
      obtain ⟨⟨j, hj⟩, hne⟩ := hex_nz
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, ⟨hj, hne⟩⟩⟩
    set jstar : ℕ := S_nz.max' hSnz_ne
    have hjstar_mem_nz : jstar ∈ S_nz := Finset.max'_mem S_nz hSnz_ne
    have hjstar_mem : jstar ∈ S := (Finset.mem_filter.mp hjstar_mem_nz).1
    have hjstar_nz : φ jstar hjstar_mem ≠ 0 := by
      obtain ⟨_, hne⟩ := (Finset.mem_filter.mp hjstar_mem_nz).2
      exact hne
    have hjstar_bounds : 1 ≤ jstar ∧ jstar ≤ D := Finset.mem_Icc.mp (hS_sub hjstar_mem)
    have hjstar_max : ∀ j (hj : j ∈ S), jstar < j → φ j hj = 0 := by
      intro j hj hgt
      by_contra hne
      have hmem : j ∈ S_nz := Finset.mem_filter.mpr ⟨hj, ⟨hj, hne⟩⟩
      have hle : j ≤ jstar := Finset.le_max' S_nz j hmem
      omega
    -- Write ∑_{j ∈ S} φ(j) / p^j = H / p^jstar with ¬ p ∣ H
    set H : ℤ := ∑ j ∈ S.attach.filter (fun x => x.1 ≤ jstar),
      φ j.1 j.2 * (p : ℤ) ^ (jstar - j.1)
    have hsum_eq_H : ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)) =
        (H : ℝ) / ((p ^ jstar : ℕ) : ℝ) := by
      have hzero_gt : ∀ j ∈ S.attach, j ∉ S.attach.filter (fun x => x.1 ≤ jstar) →
          ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)) = 0 := by
        intro j _ hnot
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, not_le] at hnot
        rw [hjstar_max j.1 j.2 hnot]
        simp
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_gt]
      dsimp only [H]
      rw [Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j.1 ≤ jstar := (Finset.mem_filter.mp hj).2
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpow : ((p ^ jstar : ℕ) : ℝ) = ((p ^ j.1 : ℕ) : ℝ) * ((p ^ (jstar - j.1) : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hjle]
      rw [hpow]
      push_cast
      field_simp [hp_ne]
    have hp_ndvd_H : ¬ (p : ℤ) ∣ H := by
      set jstar_sub : {x // x ∈ S} := ⟨jstar, hjstar_mem⟩
      have hmem_filt : jstar_sub ∈ S.attach.filter (fun x => x.1 ≤ jstar) :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, le_refl _⟩
      have hH_split : H = φ jstar hjstar_mem +
          ∑ j ∈ (S.attach.filter (fun x => x.1 ≤ jstar)).erase jstar_sub,
            φ j.1 j.2 * (p : ℤ) ^ (jstar - j.1) := by
        dsimp only [H]
        rw [← Finset.add_sum_erase _ _ hmem_filt]
        simp [jstar_sub]
      have hrest_dvd : (p : ℤ) ∣
          ∑ j ∈ (S.attach.filter (fun x => x.1 ≤ jstar)).erase jstar_sub,
            φ j.1 j.2 * (p : ℤ) ^ (jstar - j.1) := by
        apply Finset.dvd_sum
        intro j hj
        rw [Finset.mem_erase, Finset.mem_filter] at hj
        have hne_val : j.1 ≠ jstar := fun h => hj.1 (Subtype.ext h)
        have hlt : j.1 < jstar := lt_of_le_of_ne hj.2.2 hne_val
        have hpos : 1 ≤ jstar - j.1 := by omega
        exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
      intro hdvdH
      rw [hH_split] at hdvdH
      have hdvd_top : (p : ℤ) ∣ φ jstar hjstar_mem := (dvd_add_left hrest_dvd).mp hdvdH
      have hbounds : -(M : ℤ) < φ jstar hjstar_mem ∧ φ jstar hjstar_mem < M :=
        Finset.mem_Ioo.mp (Finset.mem_pi.mp hφ_mem jstar hjstar_mem)
      have habs_lt : |φ jstar hjstar_mem| < (p : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      obtain ⟨t, ht⟩ := hdvd_top
      have ht0 : t = 0 := by
        by_contra hne
        have h1t : 1 ≤ |t| := Int.one_le_abs hne
        have habs : |φ jstar hjstar_mem| = (p : ℤ) * |t| := by
          rw [ht, abs_mul, abs_of_nonneg (by exact_mod_cast hp.pos.le)]
        have : (p : ℤ) ≤ |φ jstar hjstar_mem| := by
          have : (0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.pos.le
          nlinarith
        linarith
      exact hjstar_nz (by rw [ht, ht0, mul_zero])
    -- Bound the exponential sum by B_err
    have hexp_bd : ‖∑ k ∈ Finset.range L,
        eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))‖ ≤ B_err := by
      have hrew : ∑ k ∈ Finset.range L,
          eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range L,
            eC (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) : ℤ) : ℝ) /
              ((p ^ jstar : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hsum_eq_H]
        congr 1
        have hFk : (F k : ℝ) = ((A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C : ℤ) : ℝ) := by
          exact_mod_cast hF k
        rw [hFk]
        push_cast
        ring
      rw [hrew]
      by_cases hj1 : jstar = 1
      · -- Case j* = 1 (implies 1 ∈ S)
        have h1S : 1 ∈ S := hj1 ▸ hjstar_mem
        rw [hj1, pow_one]
        have hlin := linear_quad_sum_le hp L (A := A) (C := C) hB hp_ndvd_H
        have hW_nn : 0 ≤ W := Real.sqrt_nonneg _
        dsimp only [B_err]
        simp only [h1S, ↓reduceIte]
        linarith
      · -- Case j* ≥ 2: apply weyl_quad_bound with r = j* - 1
        set r := jstar - 1
        have hr1 : 1 ≤ r := by omega
        have hr_le : r ≤ D - 1 := by omega
        have hj_eq : jstar = r + 1 := by omega
        rw [hj_eq]
        have hweyl := weyl_quad_bound hp hr1 hL (B := B) (C := C) hA hp_ndvd_H
        have hpr_ge : (p : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by
          have : p ≤ p ^ r := by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr1
          exact_mod_cast this
        have hpr_le : ((p ^ r : ℕ) : ℝ) ≤ ((p ^ (D - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right hp.pos hr_le
        have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos r
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hlog_le : Real.log ((p ^ r : ℕ) : ℝ) ≤ Real.log ((p ^ (D - 1) : ℕ) : ℝ) :=
          Real.log_le_log hpr_pos hpr_le
        have hlog_nn : 0 ≤ Real.log ((p ^ r : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (pow_pos hp.pos r : 1 ≤ p ^ r))
        have h1 : 2 * (L : ℝ) ^ 2 / ((p ^ r : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (p : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hp_pos hpr_ge
        have h2 : 2 * ((L : ℝ) + ((p ^ r : ℕ) : ℝ)) * (Real.log ((p ^ r : ℕ) : ℝ) + 2) ≤
            2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
              (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) := by
          apply mul_le_mul
          · linarith
          · linarith
          · linarith
          · positivity
        have hsq_le : ‖∑ k ∈ Finset.range L,
            eC (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) : ℤ) : ℝ) /
              ((p ^ (r + 1) : ℕ) : ℝ))‖ ^ 2 ≤
            2 * (L : ℝ) ^ 2 / (p : ℝ) +
            2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
              (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) := by linarith
        have hsqrt : ‖∑ k ∈ Finset.range L,
            eC (((H * (A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) : ℤ) : ℝ) /
              ((p ^ (r + 1) : ℕ) : ℝ))‖ ≤ W := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hsq_le
        have hif_nn : 0 ≤ (if 1 ∈ S then (p : ℝ) / 2 else 0) := by
          split_ifs <;> positivity
        dsimp only [B_err]
        linarith
    have hB_nn : 0 ≤ B_err := by
      dsimp only [B_err]
      have : 0 ≤ W := Real.sqrt_nonneg _
      split_ifs <;> positivity
    exact mul_le_mul hcoeff_bd hexp_bd (norm_nonneg _) (by positivity)
  -- Step 4: Combine φ₀ and Φ.erase φ₀
  have hcard_I : I.card ≤ 2 * M := by
    dsimp only [I]
    rw [Int.card_Ioo]
    omega
  have hcard_Φ : (Φ.erase φ₀).card ≤ (2 * M) ^ S.card := by
    calc (Φ.erase φ₀).card ≤ Φ.card := Finset.card_erase_le
      _ = ∏ _j ∈ S, I.card := Finset.card_pi S (fun _ => I)
      _ = I.card ^ S.card := Finset.prod_const _
      _ ≤ (2 * M) ^ S.card := Nat.pow_le_pow_left hcard_I _
  have hB_nn : 0 ≤ B_err := by
    dsimp only [B_err]
    have : 0 ≤ W := Real.sqrt_nonneg _
    split_ifs <;> positivity
  calc (((Finset.range L).filter
          (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card : ℝ)
      ≤ ∑ k ∈ Finset.range L, ∏ j ∈ S, P_trig ((F k : ℝ) / ((p ^ j : ℕ) : ℝ)) := hind
    _ = (∑ φ ∈ Φ, (∏ j ∈ S.attach, c (φ j.1 j.2)) *
          ∑ k ∈ Finset.range L,
            eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))).re := hsum_eq
    _ = ((∏ j ∈ S.attach, c (φ₀ j.1 j.2)) *
          ∑ k ∈ Finset.range L,
            eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ₀ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))).re +
        (∑ φ ∈ Φ.erase φ₀, (∏ j ∈ S.attach, c (φ j.1 j.2)) *
          ∑ k ∈ Finset.range L,
            eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))).re := by
        rw [← Finset.add_sum_erase _ _ hφ₀_mem, Complex.add_re]
    _ ≤ ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ∑ φ ∈ Φ.erase φ₀,
          ‖(∏ j ∈ S.attach, c (φ j.1 j.2)) *
            ∑ k ∈ Finset.range L,
              eC ((F k : ℝ) * ∑ j ∈ S.attach, ((φ j.1 j.2 : ℝ) / ((p ^ j.1 : ℕ) : ℝ)))‖ := by
        rw [hzero_term]
        gcongr
        exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ∑ _φ ∈ Φ.erase φ₀, (2 : ℝ) ^ S.card * B_err := by
        gcongr with φ hφ
        exact hnz_term φ hφ
    _ = ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ((Φ.erase φ₀).card : ℝ) * ((2 : ℝ) ^ S.card * B_err) := by simp
    _ ≤ ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ((2 * (M : ℝ)) ^ S.card) * ((2 : ℝ) ^ S.card * B_err) := by
        have h1 : ((Φ.erase φ₀).card : ℝ) ≤ (2 * (M : ℝ)) ^ S.card := by exact_mod_cast hcard_Φ
        have h2 : 0 ≤ (2 : ℝ) ^ S.card * B_err := by positivity
        exact add_le_add_right (mul_le_mul_of_nonneg_right h1 h2) _
    _ = ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) + ((4 * (M : ℝ)) ^ S.card) * B_err := by
        have hpow : (2 * (M : ℝ)) ^ S.card * (2 : ℝ) ^ S.card = (4 * (M : ℝ)) ^ S.card := by
          rw [← mul_pow]; ring
        rw [← mul_assoc, hpow]

/-! ### Section 4A: The Algebraic Pair `N(x) = (2x - 1)(3x + 1)` and `M(x) = x(6x - 1)` -/

/-- Left element of the consecutive pair: `N(x) = (2x - 1)(3x + 1)`. -/
def pairN (x : ℕ) : ℕ := (2 * x - 1) * (3 * x + 1)

/-- Right element of the consecutive pair: `M(x) = x(6x - 1)`. -/
def pairM (x : ℕ) : ℕ := x * (6 * x - 1)

@[category API, AMS 11]
private lemma pairN_add_one {x : ℕ} (hx : 1 ≤ x) : pairN x + 1 = pairM x := by
  unfold pairN pairM
  zify [show 1 ≤ 2 * x by omega, show 1 ≤ 6 * x by omega]
  ring

@[category API, AMS 11]
private lemma pairM_add_one_mod72 {x : ℕ} (hx : 1 ≤ x) (h72 : x % 72 = 7) :
    72 ∣ pairM x + 1 ∧ 2 ∣ pairN x ∧ ¬ 4 ∣ pairN x ∧ ¬ 2 ∣ pairM x ∧
      ¬ 3 ∣ pairN x ∧ ¬ 3 ∣ pairM x := by
  obtain ⟨q, hq⟩ : ∃ q, x = 72 * q + 7 := ⟨x / 72, by omega⟩
  have hM : pairM x = (72 * q + 7) * (432 * q + 41) := by
    unfold pairM; rw [hq]
    congr 1; omega
  have hN : pairN x = (144 * q + 13) * (216 * q + 22) := by
    unfold pairN; rw [hq]
    congr 1 <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨432 * q ^ 2 + 83 * q + 4, ?_⟩; rw [hM]; ring
  · refine ⟨(144 * q + 13) * (108 * q + 11), ?_⟩; rw [hN]; ring
  · intro hdvd
    have hmod : pairN x % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hN, Nat.mul_mod] at hmod
    have h1 : (144 * q + 13) % 4 = 1 := by omega
    have h2 : (216 * q + 22) % 4 = 2 := by omega
    rw [h1, h2] at hmod; norm_num at hmod
  · intro hdvd
    have hmod : pairM x % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hM, Nat.mul_mod] at hmod
    have h1 : (72 * q + 7) % 2 = 1 := by omega
    have h2 : (432 * q + 41) % 2 = 1 := by omega
    rw [h1, h2] at hmod; norm_num at hmod
  · intro hdvd
    have hmod : pairN x % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hN, Nat.mul_mod] at hmod
    have h1 : (144 * q + 13) % 3 = 1 := by omega
    have h2 : (216 * q + 22) % 3 = 1 := by omega
    rw [h1, h2] at hmod; norm_num at hmod
  · intro hdvd
    have hmod : pairM x % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hM, Nat.mul_mod] at hmod
    have h1 : (72 * q + 7) % 3 = 1 := by omega
    have h2 : (432 * q + 41) % 3 = 2 := by omega
    rw [h1, h2] at hmod; norm_num at hmod

/-- If `72 ∣ M + 1` and `M > m` with `m ∈ {3, 4}`, then `Erdos389AtPrime m (M - m) p` holds
for all primes `p ≤ m` (namely `p = 2` and `p = 3`). -/
@[category API, AMS 11]
private lemma erdos389AtPrime_small_of_dvd_72 {m M : ℕ} (hm : m = 3 ∨ m = 4) (hMm : m < M)
    (h72 : 72 ∣ M + 1) :
    ∀ p : ℕ, p.Prime → p ≤ m → Erdos389AtPrime m (M - m) p := by
  intro p hp hpm
  have hp23 : p = 2 ∨ p = 3 := by
    have h2 := hp.two_le
    rcases hm with rfl | rfl
    · omega
    · by_cases h4 : p = 4
      · subst h4; exact absurd hp (by decide)
      · omega
  have hlog : Nat.log p (m + 2 * (M - m)) < 2 * M + 1 := by
    have hle : Nat.log p (m + 2 * (M - m)) ≤ m + 2 * (M - m) := Nat.log_le_self p _
    omega
  rw [erdos389AtPrime_iff_floor_sum hp hlog]
  have h2m : m + 2 * (M - m) = 2 * M - m := by omega
  have hmk : m + (M - m) = M := by omega
  rw [h2m, hmk]
  obtain ⟨q, hq⟩ := h72
  have hterm : ∀ j ∈ Finset.Ico 1 (2 * M + 1),
      2 * (M / p ^ j) ≤ (2 * M - m) / p ^ j + m / p ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rcases hp23 with rfl | rfl
    · have h8 : M = 8 * (9 * q) - 1 := by omega
      have hq_pos : 1 ≤ 9 * q := by omega
      by_cases hj3 : j ≤ 3
      · interval_cases j <;> rcases hm with rfl | rfl <;> omega
      · have h16 : 16 ≤ 2 ^ j := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h8dvd : 8 ∣ 2 ^ j := by
          have : 2 ^ 3 ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
          simpa using this
        have hrem7 : 7 ≤ M % 2 ^ j := by
          have hmod8 : (M % 2 ^ j) % 8 = M % 8 := Nat.mod_mod_of_dvd M h8dvd
          have hM8 : M % 8 = 7 := by omega
          omega
        have hdiv_le : 2 * (M / 2 ^ j) ≤ (2 * M - m) / 2 ^ j := by
          have h1 : 2 ^ j * (2 * (M / 2 ^ j)) ≤ 2 * M - m := by
            have hdm := Nat.div_add_mod M (2 ^ j)
            have hmul : 2 ^ j * (2 * (M / 2 ^ j)) = 2 * (2 ^ j * (M / 2 ^ j)) := by ring
            omega
          exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) j)).mpr (by linarith)
        exact le_trans hdiv_le (Nat.le_add_right _ _)
    · have h9 : M = 9 * (8 * q) - 1 := by omega
      have hq_pos : 1 ≤ 8 * q := by omega
      by_cases hj2 : j ≤ 2
      · interval_cases j <;> rcases hm with rfl | rfl <;> omega
      · have h27 : 27 ≤ 3 ^ j := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h9dvd : 9 ∣ 3 ^ j := by
          have : 3 ^ 2 ∣ 3 ^ j := pow_dvd_pow 3 (by omega)
          simpa using this
        have hrem8 : 8 ≤ M % 3 ^ j := by
          have hmod9 : (M % 3 ^ j) % 9 = M % 9 := Nat.mod_mod_of_dvd M h9dvd
          have hM9 : M % 9 = 8 := by omega
          omega
        have hdiv_le : 2 * (M / 3 ^ j) ≤ (2 * M - m) / 3 ^ j := by
          have h1 : 3 ^ j * (2 * (M / 3 ^ j)) ≤ 2 * M - m := by
            have hdm := Nat.div_add_mod M (3 ^ j)
            have hmul : 3 ^ j * (2 * (M / 3 ^ j)) = 2 * (3 ^ j * (M / 3 ^ j)) := by ring
            omega
          exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) j)).mpr (by linarith)
        exact le_trans hdiv_le (Nat.le_add_right _ _)
  calc 2 * ∑ j ∈ Finset.Ico 1 (2 * M + 1), M / p ^ j
      = ∑ j ∈ Finset.Ico 1 (2 * M + 1), 2 * (M / p ^ j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.Ico 1 (2 * M + 1), ((2 * M - m) / p ^ j + m / p ^ j) :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.Ico 1 (2 * M + 1), (2 * M - m) / p ^ j +
        ∑ j ∈ Finset.Ico 1 (2 * M + 1), m / p ^ j := Finset.sum_add_distrib

/-- For every prime `p ≥ 5`, there exists `r` with `1 ≤ r < p` such that `p` divides none of
`r`, `2*r - 1`, `3*r + 1`, `6*r - 1` (hence `¬ p ∣ pairN r` and `¬ p ∣ pairM r`). -/
@[category API, AMS 11]
private lemma exists_good_residue_mod_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ ¬ p ∣ pairN r ∧ ¬ p ∣ pairM r := by
  have : Fact p.Prime := ⟨hp⟩
  set bad : Finset (ZMod p) := {0, (2 : ZMod p)⁻¹, -((3 : ZMod p)⁻¹), (6 : ZMod p)⁻¹}
  have hbad_card : bad.card ≤ 4 := by
    have h1 : bad.card ≤ ({(2 : ZMod p)⁻¹, -((3 : ZMod p)⁻¹), (6 : ZMod p)⁻¹} : Finset (ZMod p)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ({(2 : ZMod p)⁻¹, -((3 : ZMod p)⁻¹), (6 : ZMod p)⁻¹} : Finset (ZMod p)).card ≤
        ({-((3 : ZMod p)⁻¹), (6 : ZMod p)⁻¹} : Finset (ZMod p)).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : ({-((3 : ZMod p)⁻¹), (6 : ZMod p)⁻¹} : Finset (ZMod p)).card ≤
        ({(6 : ZMod p)⁻¹} : Finset (ZMod p)).card + 1 :=
      Finset.card_insert_le _ _
    have h4 : ({(6 : ZMod p)⁻¹} : Finset (ZMod p)).card = 1 := Finset.card_singleton _
    omega
  have hlt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hz0 : z ≠ 0 := fun h => hz_not (by simp [bad, h])
  have hz2 : z ≠ (2 : ZMod p)⁻¹ := fun h => hz_not (by simp [bad, h])
  have hz3 : z ≠ -((3 : ZMod p)⁻¹) := fun h => hz_not (by simp [bad, h])
  have hz6 : z ≠ (6 : ZMod p)⁻¹ := fun h => hz_not (by simp [bad, h])
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have : (6 : ZMod p) = (2 : ZMod p) * (3 : ZMod p) := by norm_num
    rw [this] at h
    exact (mul_eq_zero.mp h).elim h2ne h3ne
  set r := z.val
  have hr_lt : r < p := z.val_lt
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : z.val = 0 := by omega
    apply hz0
    rw [← ZMod.natCast_zmod_val z, hr0, Nat.cast_zero]
  have hz_eq : (r : ZMod p) = z := ZMod.natCast_zmod_val z
  refine ⟨r, hr_pos, hr_lt, ?_, ?_⟩
  · intro hdvd
    have h0 : ((pairN r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    unfold pairN at h0
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_add] at h0
    push_cast at h0
    rw [hz_eq] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · apply hz2
      have h1 : (2 : ZMod p) * z = 1 := sub_eq_zero.mp h
      calc z = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * z) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        _ = (2 : ZMod p)⁻¹ := by rw [h1, mul_one]
    · apply hz3
      have h1 : (3 : ZMod p) * z = -1 := eq_neg_of_add_eq_zero_left h
      calc z = (3 : ZMod p)⁻¹ * ((3 : ZMod p) * z) := by rw [← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
        _ = -((3 : ZMod p)⁻¹) := by rw [h1, mul_neg, mul_one]
  · intro hdvd
    have h0 : ((pairM r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    unfold pairM at h0
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * r)] at h0
    push_cast at h0
    rw [hz_eq] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hz0 h
    · apply hz6
      have h1 : (6 : ZMod p) * z = 1 := sub_eq_zero.mp h
      calc z = (6 : ZMod p)⁻¹ * ((6 : ZMod p) * z) := by rw [← mul_assoc, inv_mul_cancel₀ h6ne, one_mul]
        _ = (6 : ZMod p)⁻¹ := by rw [h1, mul_one]

/-- Chinese Remainder Theorem construction of an arithmetic progression `x ≡ r₀ (mod Q₀)`
with `72 ∣ Q₀`, `r₀ % 72 = 7`, all prime factors of `Q₀` at most `P₀`, and `p ∤ pairN x`,
`p ∤ pairM x` for every prime `5 ≤ p ≤ P₀`. -/
@[category API, AMS 11]
private lemma exists_small_prime_avoidance_ap (P₀ : ℕ) (hP₀ : 5 ≤ P₀) :
    ∃ Q₀ r₀ : ℕ, 72 ∣ Q₀ ∧ 1 ≤ Q₀ ∧ r₀ < Q₀ ∧ 1 ≤ r₀ ∧ r₀ % 72 = 7 ∧
      (∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ P₀) ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ P₀ → ∀ x : ℕ, 1 ≤ x → x % Q₀ = r₀ →
        ¬ p ∣ pairN x ∧ ¬ p ∣ pairM x) := by
  -- Induction over finite sets S of primes in [5, P₀]
  have hCRT : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≤ P₀) →
      ∃ Q r : ℕ, 72 ∣ Q ∧ 1 ≤ Q ∧ r < Q ∧ r % 72 = 7 ∧
        (∀ p : ℕ, p.Prime → p ∣ Q → p = 2 ∨ p = 3 ∨ p ∈ S) ∧
        (∀ p ∈ S, ∀ x : ℕ, 1 ≤ x → x % Q = r → ¬ p ∣ pairN x ∧ ¬ p ∣ pairM x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨72, 7, dvd_refl 72, by omega, by omega, by omega, ?_, by simp⟩
      intro p hp hdvd
      have hle : p ≤ 72 := Nat.le_of_dvd (by norm_num) hdvd
      have h2 := hp.two_le
      by_cases h23 : p = 2 ∨ p = 3
      · rcases h23 with rfl | rfl
        · left; rfl
        · right; left; rfl
      · exfalso
        have hcop : Nat.Coprime p 72 := by
          have h1 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h =>
            h23 (Or.inl (le_antisymm (Nat.le_of_dvd (by norm_num) h) h2))
          have h2' : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun h =>
            h23 (Or.inr (by have := Nat.le_of_dvd (by norm_num) h; omega))
          have h8 : Nat.Coprime p (2 ^ 3) := h1.pow_right 3
          have h9 : Nat.Coprime p (3 ^ 2) := h2'.pow_right 2
          simpa using h8.mul_right h9
        have := Nat.dvd_gcd (dvd_refl p) hdvd
        rw [hcop.gcd_eq_one] at this
        have := Nat.le_of_dvd (by norm_num) this
        omega
    | @insert q s hqnot ih =>
      intro hS
      have hq : q.Prime ∧ 5 ≤ q ∧ q ≤ P₀ := hS q (Finset.mem_insert_self q s)
      obtain ⟨Q, r, h72Q, hQ1, hrQ, hr72, hQdvd, hSavoid⟩ :=
        ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime Q q := by
        rw [Nat.coprime_comm]
        exact hq.1.coprime_iff_not_dvd.mpr fun hdvd => by
          rcases hQdvd q hq.1 hdvd with h2 | h3 | hmem
          · omega
          · omega
          · exact hqnot hmem
      obtain ⟨rq, hrq1, hrq_lt, hqN, hqM⟩ := exists_good_residue_mod_prime hq.1 hq.2.1
      set cr := Nat.chineseRemainder hcop r rq
      set R := cr.val % (Q * q)
      have hQq_pos : 0 < Q * q := Nat.mul_pos (by omega) hq.1.pos
      have hR_modQ : R % Q = r := by
        have h1 : R % Q = cr.val % Q := Nat.mod_mod_of_dvd cr.val (dvd_mul_right Q q)
        rw [h1]
        have h2 : cr.val ≡ r [MOD Q] := cr.property.1
        rw [Nat.ModEq] at h2
        rw [h2, Nat.mod_eq_of_lt hrQ]
      have hR_modq : R % q = rq := by
        have h1 : R % q = cr.val % q := Nat.mod_mod_of_dvd cr.val (dvd_mul_left q Q)
        rw [h1]
        have h2 : cr.val ≡ rq [MOD q] := cr.property.2
        rw [Nat.ModEq] at h2
        rw [h2, Nat.mod_eq_of_lt hrq_lt]
      refine ⟨Q * q, R, dvd_mul_of_dvd_left h72Q q, by omega, Nat.mod_lt _ hQq_pos, ?_, ?_, ?_⟩
      · have : R % 72 = (R % Q) % 72 := (Nat.mod_mod_of_dvd R h72Q).symm
        rw [this, hR_modQ, hr72]
      · intro p hp hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · rcases hQdvd p hp h1 with rfl | rfl | hmem
          · left; rfl
          · right; left; rfl
          · right; right; exact Finset.mem_insert_of_mem hmem
        · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.1).mp h2
          subst heq
          right; right; exact Finset.mem_insert_self p s
      · intro p hp x hx hxmod
        rcases Finset.mem_insert.mp hp with rfl | hmem
        · -- p = q: x ≡ rq (mod q), so pairN x ≡ pairN rq and pairM x ≡ pairM rq (mod q)
          have hxq : x % p = rq := by
            have : x % p = (x % (Q * p)) % p := (Nat.mod_mod_of_dvd x (dvd_mul_left p Q)).symm
            rw [this, hxmod, hR_modq]
          have hNmod : (pairN x : ℤ) ≡ (pairN rq : ℤ) [ZMOD (p : ℤ)] := by
            unfold pairN
            zify [show 1 ≤ 2 * x by omega, show 1 ≤ 2 * rq by omega]
            have hxz : (x : ℤ) ≡ (rq : ℤ) [ZMOD (p : ℤ)] := by
              rw [Int.ModEq]; exact_mod_cast (by rw [hxq, Nat.mod_eq_of_lt hrq_lt] : x % p = rq % p)
            exact ((hxz.mul_left 2).sub_right 1).mul ((hxz.mul_left 3).add_right 1)
          have hMmod : (pairM x : ℤ) ≡ (pairM rq : ℤ) [ZMOD (p : ℤ)] := by
            unfold pairM
            zify [show 1 ≤ 6 * x by omega, show 1 ≤ 6 * rq by omega]
            have hxz : (x : ℤ) ≡ (rq : ℤ) [ZMOD (p : ℤ)] := by
              rw [Int.ModEq]; exact_mod_cast (by rw [hxq, Nat.mod_eq_of_lt hrq_lt] : x % p = rq % p)
            exact hxz.mul ((hxz.mul_left 6).sub_right 1)
          constructor
          · intro hdvd
            apply hqN
            have hz : (p : ℤ) ∣ (pairN x : ℤ) := by exact_mod_cast hdvd
            have h0 : (pairN x : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hz
            exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (hNmod.symm.trans h0))
          · intro hdvd
            apply hqM
            have hz : (p : ℤ) ∣ (pairM x : ℤ) := by exact_mod_cast hdvd
            have h0 : (pairM x : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hz
            exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (hMmod.symm.trans h0))
        · have hxQ : x % Q = r := by
            have : x % Q = (x % (Q * q)) % Q := (Nat.mod_mod_of_dvd x (dvd_mul_right Q q)).symm
            rw [this, hxmod, hR_modQ]
          exact hSavoid p hmem x hx hxQ
  obtain ⟨Q₀, r₀, h72, hQ1, hrQ, hr72, hQdvd, havoid⟩ :=
    hCRT ((Finset.Icc 5 P₀).filter Nat.Prime) (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.2, hp.1.1, hp.1.2⟩)
  refine ⟨Q₀, r₀, h72, hQ1, hrQ, by omega, hr72, ?_, ?_⟩
  · intro p hp hdvd
    rcases hQdvd p hp hdvd with rfl | rfl | hmem
    · omega
    · omega
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  · intro p hp hp5 hpP x hx hxmod
    exact havoid p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpP⟩, hp⟩) x hx hxmod

/-- Large-prime auto-pass for the three favorable factors `x`, `2x - 1`, and `3x + 1`:
whenever `p > 5` is prime and `p^2 > 10 * (3x + 1)`, dividing any of these three factors
automatically guarantees `2 * ((val / p) % p) ≥ p` (a base-`p` carry at the units digit!). -/
@[category API, AMS 11]
private lemma large_prime_auto_pass_x {p x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 1 ≤ x)
    (hdvd : p ∣ x) (hbig : 2 * x < p ^ 2) :
    p ≤ 2 * ((pairM x / p) % p) := by
  obtain ⟨a, ha⟩ := hdvd
  have ha_pos : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, mul_zero] at ha; omega
  have h2a_lt : 2 * a < p := by
    have : (2 * a) * p < p * p := by rw [← sq]; nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have hdiv : pairM x / p = (6 * a ^ 2 - 1) * p + (p - a) := by
    unfold pairM
    rw [ha]
    have hmul : p * a * (6 * (p * a) - 1) = p * ((6 * a ^ 2 - 1) * p + (p - a)) := by
      zify [show 1 ≤ 6 * (p * a) by nlinarith, show 1 ≤ 6 * a ^ 2 by nlinarith,
        show a ≤ p by omega]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p - a < p)]
  omega

@[category API, AMS 11]
private lemma large_prime_auto_pass_2x1 {p x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 1 ≤ x)
    (hdvd : p ∣ 2 * x - 1) (hbig : 10 * x < p ^ 2) :
    p ≤ 2 * ((pairN x / p) % p) := by
  obtain ⟨a, ha⟩ := hdvd
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have ha_odd : a % 2 = 1 := by
    have hodd : (p * a) % 2 = 1 := by omega
    rw [Nat.mul_mod, hp_odd] at hodd
    omega
  have ha_pos : 1 ≤ a := by omega
  have h5a_lt : 5 * a < p := by
    have hpa : p * a < 2 * x := by omega
    have hmul : (5 * a) * p < p * p := by
      have : p * p = p ^ 2 := (sq p).symm
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2q : 2 ∣ 3 * a ^ 2 - 1 := by
    have ha2 : a ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, ha_odd]
    have h3a2 : (3 * a ^ 2) % 2 = 1 := by rw [Nat.mul_mod, ha2]
    omega
  have h2r : 2 ∣ p + 5 * a := by omega
  obtain ⟨q, hq⟩ := h2q
  obtain ⟨r, hr⟩ := h2r
  have hdiv : pairN x / p = q * p + r := by
    unfold pairN
    have h2N : 2 * ((2 * x - 1) * (3 * x + 1)) = 2 * (p * (q * p + r)) := by
      have h2x : 2 * x = p * a + 1 := by omega
      have h3x : 2 * (3 * x + 1) = 3 * (p * a) + 5 := by omega
      calc 2 * ((2 * x - 1) * (3 * x + 1)) = (2 * x - 1) * (2 * (3 * x + 1)) := by ring
        _ = (p * a) * (3 * (p * a) + 5) := by rw [ha, h3x]
        _ = p * ((3 * a ^ 2 - 1) * p + (p + 5 * a)) := by
            zify [show 1 ≤ 3 * a ^ 2 by nlinarith]
            ring
        _ = p * ((2 * q) * p + 2 * r) := by rw [hq, hr]
        _ = 2 * (p * (q * p + r)) := by ring
    have hN : (2 * x - 1) * (3 * x + 1) = p * (q * p + r) := by omega
    rw [hN, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : r < p)]
  omega

@[category API, AMS 11]
private lemma large_prime_auto_pass_3x1 {p x : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) (hx : 1 ≤ x)
    (hdvd : p ∣ 3 * x + 1) (hbig : 10 * (3 * x + 1) < p ^ 2) :
    p ≤ 2 * ((pairN x / p) % p) := by
  obtain ⟨a, ha⟩ := hdvd
  have ha_pos : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, mul_zero] at ha; omega
  have h10a_lt : 10 * a < p := by
    have : (10 * a) * p < p * p := by rw [← sq]; nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have h3a : a % 3 ≠ 0 := by
    intro h0
    have : (p * a) % 3 = 0 := by rw [Nat.mul_mod, h0]; norm_num
    omega
  have h3q : 3 ∣ 2 * a ^ 2 - 2 := by
    have hsq : (a * a) % 3 = 1 := by
      rw [Nat.mul_mod]
      have : a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases this with h | h <;> rw [h]
    have : (2 * a ^ 2) % 3 = 2 := by rw [Nat.mul_mod, sq, hsq]
    omega
  have h3r : 3 ∣ 2 * p - 5 * a := by
    have hp3 : (p * a) % 3 = 1 := by omega
    rw [Nat.mul_mod] at hp3
    have ha12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hp12 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by intro h0; rw [h0] at hp3; norm_num at hp3
      omega
    rcases ha12 with h1 | h1 <;> rcases hp12 with h2 | h2
    · omega
    · rw [h1, h2] at hp3; norm_num at hp3
    · rw [h1, h2] at hp3; norm_num at hp3
    · omega
  obtain ⟨q, hq⟩ := h3q
  obtain ⟨r, hr⟩ := h3r
  have hdiv : pairN x / p = q * p + r := by
    unfold pairN
    have h3N : 3 * ((2 * x - 1) * (3 * x + 1)) = 3 * (p * (q * p + r)) := by
      have h2x : 3 * (2 * x - 1) = 2 * (p * a) - 5 := by omega
      calc 3 * ((2 * x - 1) * (3 * x + 1)) = (3 * (2 * x - 1)) * (3 * x + 1) := by ring
        _ = (2 * (p * a) - 5) * (p * a) := by rw [h2x, ha]
        _ = p * ((2 * a ^ 2 - 2) * p + (2 * p - 5 * a)) := by
            zify [show 5 ≤ 2 * (p * a) by nlinarith, show 2 ≤ 2 * a ^ 2 by nlinarith,
              show 5 * a ≤ 2 * p by omega]
            ring
        _ = p * ((3 * q) * p + 3 * r) := by rw [hq, hr]
        _ = 3 * (p * (q * p + r)) := by ring
    have hN : (2 * x - 1) * (3 * x + 1) = p * (q * p + r) := by omega
    rw [hN, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : r < p)]
  omega

/-- Bridge from `NoCarryUpTo` failure to `CentralBinomDvdSet`: if `N ≥ 1` is squarefree and every
prime divisor `p ∣ N` admits some `j ≥ 1` with `p^j ≤ 2 * ((N / p) % p^j)`, then
`N ∈ CentralBinomDvdSet`. -/
@[category API, AMS 11]
private lemma mem_centralBinomDvdSet_of_exists_carry {N : ℕ} (hN : 1 ≤ N)
    (hsqf : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ N)
    (hcarry : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j ≥ 1, p ^ j ≤ 2 * ((N / p) % p ^ j)) :
    N ∈ CentralBinomDvdSet := by
  apply mem_centralBinomDvdSet_of_safe_bands hN
  · intro p hp
    by_contra hgt
    have h2 : 2 ≤ N.factorization p := by omega
    have hdvd : p ^ 2 ∣ N :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr h2
    exact hsqf p hp hdvd
  · intro p hp hdvd
    obtain ⟨j, hj1, hge⟩ := hcarry p hp hdvd
    set u := N / p
    have hN_eq : N = p * u := (Nat.mul_div_cancel' hdvd).symm
    set a := u / p ^ j
    refine ⟨j + 1, by omega, a, ?_, ?_⟩
    · have hdiv : p ^ j * a + u % p ^ j = u := Nat.div_add_mod u (p ^ j)
      have h1 : (2 * a + 1) * p ^ j ≤ 2 * u := by nlinarith
      calc (2 * a + 1) * p ^ (j + 1) = p * ((2 * a + 1) * p ^ j) := by rw [pow_succ']; ring
        _ ≤ p * (2 * u) := Nat.mul_le_mul_left p h1
        _ = 2 * N := by rw [hN_eq]; ring
    · have hdiv : p ^ j * a + u % p ^ j = u := Nat.div_add_mod u (p ^ j)
      have hlt := Nat.mod_lt u (pow_pos hp.pos j)
      have h1 : 2 * u < 2 * (a + 1) * p ^ j := by nlinarith
      calc 2 * N = p * (2 * u) := by rw [hN_eq]; ring
        _ < p * (2 * (a + 1) * p ^ j) := Nat.mul_lt_mul_of_pos_left h1 hp.pos
        _ = 2 * (a + 1) * p ^ (j + 1) := by rw [pow_succ']; ring

/-- Every even positive integer `N` with `2 ∣ N` automatically has a base-2 carry for `N / 2`. -/
@[category API, AMS 11]
private lemma exists_carry_two {N : ℕ} (hN : 2 ≤ N) (h2 : 2 ∣ N) :
    ∃ j ≥ 1, 2 ^ j ≤ 2 * ((N / 2) % 2 ^ j) := by
  set u := N / 2
  have hu : 1 ≤ u := by omega
  set j := Nat.log 2 u + 1
  refine ⟨j, by omega, ?_⟩
  have hlo : 2 ^ (j - 1) ≤ u := Nat.pow_log_le_self 2 (by omega)
  have hhi : u < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) u
  rw [Nat.mod_eq_of_lt hhi]
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  omega

/-- The `i`-th linear factor (`0 ↦ x`, `1 ↦ 2x-1`, `2 ↦ 3x+1`, `3 ↦ 6x-1`). -/
private def linFactor (i : Fin 4) (x : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => 2 * x - 1
  | ⟨2, _⟩ => 3 * x + 1
  | ⟨3, _⟩ => 6 * x - 1

/-- The corresponding product (`pairM` for `i = 0, 3` and `pairN` for `i = 1, 2`). -/
private def valFactor (i : Fin 4) (x : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => pairM x
  | ⟨1, _⟩ => pairN x
  | ⟨2, _⟩ => pairN x
  | ⟨3, _⟩ => pairM x

open scoped Classical in
/-- The set of `t ∈ Ico T (2 * T)` failing at factor `i : Fin 4` and prime `p`. -/
private noncomputable def badFactorSet (Q₀ r₀ T : ℕ) (i : Fin 4) (p : ℕ) : Finset ℕ :=
  (Finset.Ico T (2 * T)).filter
    (fun t => p ∣ linFactor i (Q₀ * t + r₀) ∧
      ∀ j ≥ 1, 2 * ((valFactor i (Q₀ * t + r₀) / p) % p ^ j) < p ^ j)

open scoped Classical in
/-- Unified parameterization of all four linear factors along `x(t) = Q₀ * t + r₀`:
for `t ∈ Ico T (2 * T)` divisible by `p > P₀` at factor `i ∈ {0, 1, 2, 3}`, the quotient
`val(x(t)) / p` runs along `F(k) = (6 * Q₀^2) * p * k^2 + B * k + C` for `k < T / p + 1`
with `¬ p ∣ 2 * (6 * Q₀^2)` and `¬ p ∣ B`. -/
@[category API, AMS 11]
private lemma factor_ap_quad_param {Q₀ r₀ T p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hpQ : ¬ p ∣ Q₀) (hr1 : 1 ≤ r₀) (_hT : 1 ≤ T)
    (i : Fin 4) :
    badFactorSet Q₀ r₀ T i p = ∅ ∨
      ∃ (B C : ℤ) (F : ℕ → ℕ),
        ¬ (p : ℤ) ∣ (2 * ((6 * Q₀ ^ 2 : ℕ) : ℤ)) ∧
        ¬ (p : ℤ) ∣ B ∧
        (∀ k, (F k : ℤ) = ((6 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) ∧
        (∀ S : Finset ℕ, (∀ j ∈ S, 1 ≤ j) →
          (badFactorSet Q₀ r₀ T i p).card ≤ ((Finset.range (T / p + 1)).filter
            (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card) := by
  set Lf := linFactor i
  set Vf := valFactor i
  set Bad := badFactorSet Q₀ r₀ T i p
  by_cases hempty : Bad = ∅
  · exact Or.inl hempty
  right
  have hne : Bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  set t₀ : ℕ := Bad.min' hne
  have ht₀_mem : t₀ ∈ Bad := Finset.min'_mem Bad hne
  have ht₀_ico : T ≤ t₀ ∧ t₀ < 2 * T := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₀_mem).1
  have ht₀_dvd : p ∣ Lf (Q₀ * t₀ + r₀) := (Finset.mem_filter.mp ht₀_mem).2.1
  set x₀ : ℕ := Q₀ * t₀ + r₀
  have hx₀ : 1 ≤ x₀ := by omega
  have hp_dvd_V0 : p ∣ Vf x₀ := by
    fin_cases i
    · exact dvd_mul_of_dvd_left ht₀_dvd _
    · exact dvd_mul_of_dvd_left ht₀_dvd _
    · exact dvd_mul_of_dvd_right ht₀_dvd _
    · exact dvd_mul_of_dvd_right ht₀_dvd _
  set B : ℤ := (12 * (x₀ : ℤ) - 1) * (Q₀ : ℤ)
  set C : ℤ := ((Vf x₀ / p : ℕ) : ℤ)
  set F : ℕ → ℕ := fun k => Vf (Q₀ * (t₀ + p * k) + r₀) / p
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpQ_Z : ¬ (p : ℤ) ∣ (Q₀ : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  have hndvd_small : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → ¬ (p : ℤ) ∣ (n : ℤ) := by
    intro n hn1 hn5 hdvd
    have hnat : p ∣ n := Int.natCast_dvd_natCast.mp hdvd
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hnat
    omega
  have hndvd_A : ¬ (p : ℤ) ∣ (2 * ((6 * Q₀ ^ 2 : ℕ) : ℤ)) := by
    intro h
    have h1 : (p : ℤ) ∣ (2 * (2 * 3)) * ((Q₀ : ℤ) * (Q₀ : ℤ)) := by
      convert h using 1; push_cast; ring
    rcases hpZ.dvd_or_dvd h1 with h12 | hQ2
    · rcases hpZ.dvd_or_dvd h12 with h2 | h6
      · exact hndvd_small 2 (by norm_num) (by norm_num) h2
      · rcases hpZ.dvd_or_dvd h6 with h2' | h3
        · exact hndvd_small 2 (by norm_num) (by norm_num) h2'
        · exact hndvd_small 3 (by norm_num) (by norm_num) h3
    · exact (hpZ.dvd_or_dvd hQ2).elim hpQ_Z hpQ_Z
  have hndvd_B : ¬ (p : ℤ) ∣ B := by
    intro h
    rcases hpZ.dvd_or_dvd h with h12x | hQ
    · have hL : (p : ℤ) ∣ (Lf x₀ : ℤ) := by exact_mod_cast ht₀_dvd
      fin_cases i
      · have h1 : (p : ℤ) ∣ (1 : ℕ) := by
          have : ((1 : ℕ) : ℤ) = 12 * (x₀ : ℤ) - (12 * (x₀ : ℤ) - 1) := by ring
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hL 12) h12x
        exact hndvd_small 1 (by norm_num) (by norm_num) h1
      · have h5 : (p : ℤ) ∣ (5 : ℕ) := by
          have hL' : (p : ℤ) ∣ 2 * (x₀ : ℤ) - 1 := by
            dsimp only [Lf, linFactor] at hL
            have hge : 1 ≤ 2 * x₀ := by omega
            rwa [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
          have : ((5 : ℕ) : ℤ) = (12 * (x₀ : ℤ) - 1) - 6 * (2 * (x₀ : ℤ) - 1) := by ring
          rw [this]
          exact dvd_sub h12x (dvd_mul_of_dvd_right hL' 6)
        exact hndvd_small 5 (by norm_num) (by norm_num) h5
      · have h5 : (p : ℤ) ∣ (5 : ℕ) := by
          have hL' : (p : ℤ) ∣ 3 * (x₀ : ℤ) + 1 := by
            dsimp only [Lf, linFactor] at hL
            rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
          have : ((5 : ℕ) : ℤ) = 4 * (3 * (x₀ : ℤ) + 1) - (12 * (x₀ : ℤ) - 1) := by ring
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hL' 4) h12x
        exact hndvd_small 5 (by norm_num) (by norm_num) h5
      · have h1 : (p : ℤ) ∣ (1 : ℕ) := by
          have hL' : (p : ℤ) ∣ 6 * (x₀ : ℤ) - 1 := by
            dsimp only [Lf, linFactor] at hL
            have hge : 1 ≤ 6 * x₀ := by omega
            rwa [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
          have : ((1 : ℕ) : ℤ) = (12 * (x₀ : ℤ) - 1) - 2 * (6 * (x₀ : ℤ) - 1) := by ring
          rw [this]
          exact dvd_sub h12x (dvd_mul_of_dvd_right hL' 2)
        exact hndvd_small 1 (by norm_num) (by norm_num) h1
    · exact hpQ_Z hQ
  have hF_eq : ∀ k : ℕ,
      (F k : ℤ) = ((6 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C := by
    intro k
    have hV_diff : (Vf (Q₀ * (t₀ + p * k) + r₀) : ℤ) =
        (Vf x₀ : ℤ) + (p : ℤ) * (((6 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ)) := by
      have hx_eq : Q₀ * (t₀ + p * k) + r₀ = x₀ + Q₀ * p * k := by dsimp only [x₀]; ring
      rw [hx_eq]
      fin_cases i
      · dsimp only [Vf, valFactor, pairM, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 6 * x₀)]
        push_cast; ring
      · dsimp only [Vf, valFactor, pairN, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 2 * x₀)]
        push_cast; ring
      · dsimp only [Vf, valFactor, pairN, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 2 * x₀)]
        push_cast; ring
      · dsimp only [Vf, valFactor, pairM, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 6 * x₀)]
        push_cast; ring
    have hV0_mul : (Vf x₀ : ℤ) = (p : ℤ) * C := by
      dsimp only [C]
      exact_mod_cast (Nat.mul_div_cancel' hp_dvd_V0).symm
    have hV_mul : (Vf (Q₀ * (t₀ + p * k) + r₀) : ℤ) =
        (p : ℤ) * (((6 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) := by
      rw [hV_diff, hV0_mul]; ring
    have hp_dvd_Vk : p ∣ Vf (Q₀ * (t₀ + p * k) + r₀) := by
      apply Int.natCast_dvd_natCast.mp
      exact ⟨_, hV_mul⟩
    have hF_mul : (p : ℤ) * (F k : ℤ) = (Vf (Q₀ * (t₀ + p * k) + r₀) : ℤ) := by
      dsimp only [F]
      exact_mod_cast Nat.mul_div_cancel' hp_dvd_Vk
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_left_cancel₀ hp_ne (hF_mul.trans hV_mul)
  have hp_sub_of_dvd : ∀ t, t₀ ≤ t → p ∣ Lf (Q₀ * t + r₀) → p ∣ (t - t₀) := by
    intro t hge hd
    have hdiff : (p : ℤ) ∣ (Lf (Q₀ * t + r₀) : ℤ) - (Lf x₀ : ℤ) :=
      dvd_sub (by exact_mod_cast hd) (by exact_mod_cast ht₀_dvd)
    have hQ_sub : (p : ℤ) ∣ ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
      fin_cases i
      · dsimp only [Lf, linFactor] at hdiff
        have heq' : ((Q₀ * t + r₀ : ℕ) : ℤ) - (x₀ : ℤ) = (Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ) := by
          dsimp only [x₀]; rw [Nat.cast_sub hge]; push_cast; ring
        rwa [heq'] at hdiff
      · dsimp only [Lf, linFactor] at hdiff
        have h2 : (p : ℤ) ∣ (2 : ℕ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((2 * (Q₀ * t + r₀) - 1 : ℕ) : ℤ) - ((2 * x₀ - 1 : ℕ) : ℤ) =
              ((2 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * (Q₀ * t + r₀)),
              Nat.cast_sub (by omega : 1 ≤ 2 * x₀), Nat.cast_sub hge]
            dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd h2).resolve_left (hndvd_small 2 (by norm_num) (by norm_num))
      · dsimp only [Lf, linFactor] at hdiff
        have h3 : (p : ℤ) ∣ (3 : ℕ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((3 * (Q₀ * t + r₀) + 1 : ℕ) : ℤ) - ((3 * x₀ + 1 : ℕ) : ℤ) =
              ((3 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub hge]; dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd h3).resolve_left (hndvd_small 3 (by norm_num) (by norm_num))
      · dsimp only [Lf, linFactor] at hdiff
        have h6 : (p : ℤ) ∣ ((2 : ℕ) * (3 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((6 * (Q₀ * t + r₀) - 1 : ℕ) : ℤ) - ((6 * x₀ - 1 : ℕ) : ℤ) =
              ((2 : ℕ) * (3 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 6 * (Q₀ * t + r₀)),
              Nat.cast_sub (by omega : 1 ≤ 6 * x₀), Nat.cast_sub hge]
            dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd h6).resolve_left fun h =>
          (hpZ.dvd_or_dvd h).elim
            (hndvd_small 2 (by norm_num) (by norm_num))
            (hndvd_small 3 (by norm_num) (by norm_num))
    exact Int.natCast_dvd_natCast.mp ((hpZ.dvd_or_dvd hQ_sub).resolve_left hpQ_Z)
  refine ⟨B, C, F, hndvd_A, hndvd_B, hF_eq, ?_⟩
  intro S hS1
  apply Finset.card_le_card_of_injOn (fun t => (t - t₀) / p)
  · intro t ht
    simp only [Finset.mem_coe] at ht
    have ht_ge : t₀ ≤ t := Finset.min'_le Bad t ht
    have ht_ico : T ≤ t ∧ t < 2 * T := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
    have ht_dvd : p ∣ Lf (Q₀ * t + r₀) := (Finset.mem_filter.mp ht).2.1
    have ht_nc : ∀ j ≥ 1, 2 * ((Vf (Q₀ * t + r₀) / p) % p ^ j) < p ^ j :=
      (Finset.mem_filter.mp ht).2.2
    have hp_sub : p ∣ (t - t₀) := hp_sub_of_dvd t ht_ge ht_dvd
    have ht_eq : t₀ + p * ((t - t₀) / p) = t := by
      have := Nat.mul_div_cancel' hp_sub
      omega
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, fun j hj => ?_⟩
    · have : t - t₀ < T := by omega
      have : (t - t₀) / p ≤ T / p := Nat.div_le_div_right this.le
      omega
    · dsimp only [F]
      rw [ht_eq]
      exact ht_nc j (hS1 j hj)
  · intro t₁ h1 t₂ h2 heq
    simp only [Finset.mem_coe] at h1 h2
    have hge1 : t₀ ≤ t₁ := Finset.min'_le Bad t₁ h1
    have hge2 : t₀ ≤ t₂ := Finset.min'_le Bad t₂ h2
    have hd1 : p ∣ Lf (Q₀ * t₁ + r₀) := (Finset.mem_filter.mp h1).2.1
    have hd2 : p ∣ Lf (Q₀ * t₂ + r₀) := (Finset.mem_filter.mp h2).2.1
    have h1eq := Nat.mul_div_cancel' (hp_sub_of_dvd t₁ hge1 hd1)
    have h2eq := Nat.mul_div_cancel' (hp_sub_of_dvd t₂ hge2 hd2)
    dsimp only at heq
    rw [heq] at h1eq
    omega

/-! ### Section 4B: Asymptotic Failure Budget and Main Infinitude Theorems -/

/-- Telescoping bound `∑_{k ∈ Ioc a b} 1 / k^2 ≤ 1 / a` for `a ≥ 1`. -/
@[category API, AMS 11]
private lemma sum_inv_sq_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · have : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  have hlt : a < b := by omega
  have hterm : ∀ k ∈ Finset.Ioc a b,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      have : (k - 1 : ℕ) + 1 = k := by omega
      have hR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
      linarith
    have hrhs : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      field_simp; linarith
    rw [hrhs]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
  have htel : ∀ m : ℕ, a ≤ m →
      ∑ k ∈ Finset.Ioc a m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / (a : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ihr =>
      have hIoc : Finset.Ioc a (r + 1) = insert (r + 1) (Finset.Ioc a r) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ihr]
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]; ring
  calc ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ioc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel b hlt.le
    _ ≤ 1 / (a : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        linarith

open scoped Classical in
/-- Count of `t ∈ Ico T (2 * T)` for which some prime `p > P₀` satisfies
`p^2 ∣ pairN (Q₀ * t + r₀)` or `p^2 ∣ pairM (Q₀ * t + r₀)`. -/
@[category API, AMS 11]
private lemma card_badSquares_le {Q₀ r₀ P₀ T : ℕ} (hP₀ : 5 ≤ P₀) (hQ1 : 1 ≤ Q₀)
    (hr1 : 1 ≤ r₀) (hrQ : r₀ < Q₀) (hT : 1 ≤ T)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ P₀) :
    (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
      (p ^ 2 ∣ pairN (Q₀ * t + r₀) ∨ p ^ 2 ∣ pairM (Q₀ * t + r₀)))).card : ℝ) ≤
      4 * ((T : ℝ) / (P₀ : ℝ) + Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ))) := by
  set S_max := Nat.sqrt (13 * Q₀ * T)
  set Pset := (Finset.Ioc P₀ S_max).filter Nat.Prime
  set BadSq := (Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
    (p ^ 2 ∣ pairN (Q₀ * t + r₀) ∨ p ^ 2 ∣ pairM (Q₀ * t + r₀)))
  -- Every t ∈ BadSq has some i : Fin 4 and p ∈ Pset with p^2 ∣ linFactor i (Q₀ * t + r₀)
  have hcover : BadSq ⊆ (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
      Pset.biUnion (fun p => (Finset.Ico T (2 * T)).filter
        (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀)))) := by
    intro t ht
    simp only [BadSq, Finset.mem_filter, Finset.mem_Ico] at ht
    obtain ⟨⟨ht1, ht2⟩, p, hp, hpP, hsq⟩ := ht
    set x := Q₀ * t + r₀
    have hx1 : 1 ≤ x := by omega
    have hx_le_2 : x ≤ 2 * Q₀ * T := by
      have ht_le : t + 1 ≤ 2 * T := ht2
      have h1 : Q₀ * t + Q₀ ≤ 2 * Q₀ * T := by
        calc Q₀ * t + Q₀ = Q₀ * (t + 1) := by ring
          _ ≤ Q₀ * (2 * T) := Nat.mul_le_mul_left Q₀ ht_le
          _ = 2 * Q₀ * T := by ring
      omega
    have hx_le : 6 * x - 1 ≤ 13 * Q₀ * T := by
      have h1 : 6 * x ≤ 12 * Q₀ * T := by
        calc 6 * x ≤ 6 * (2 * Q₀ * T) := Nat.mul_le_mul_left 6 hx_le_2
          _ = 12 * Q₀ * T := by ring
      have h2 : 12 * Q₀ * T ≤ 13 * Q₀ * T := by
        have : 12 * (Q₀ * T) ≤ 13 * (Q₀ * T) := Nat.mul_le_mul_right _ (by norm_num)
        linarith
      omega
    -- Show ∃ i : Fin 4, p^2 ∣ linFactor i x
    have hex_i : ∃ i : Fin 4, p ^ 2 ∣ linFactor i x := by
      rcases hsq with hN | hM
      · -- p^2 ∣ (2x - 1) * (3x + 1); since ¬ (p ∣ 2x-1 ∧ p ∣ 3x+1), p^2 divides one of them
        have hnotboth : ¬ (p ∣ 2 * x - 1 ∧ p ∣ 3 * x + 1) := by
          rintro ⟨h1, h2⟩
          have h5 : p ∣ 5 := by
            have h1Z : (p : ℤ) ∣ 2 * (x : ℤ) - 1 := by
              have : (p : ℤ) ∣ ((2 * x - 1 : ℕ) : ℤ) := by exact_mod_cast h1
              rwa [Nat.cast_sub (by omega : 1 ≤ 2 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
            have h2Z : (p : ℤ) ∣ 3 * (x : ℤ) + 1 := by
              have : (p : ℤ) ∣ ((3 * x + 1 : ℕ) : ℤ) := by exact_mod_cast h2
              rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
            have : (5 : ℤ) = 2 * (3 * (x : ℤ) + 1) - 3 * (2 * (x : ℤ) - 1) := by ring
            have h5Z : (p : ℤ) ∣ (5 : ℕ) := by
              rw [Nat.cast_ofNat, this]
              exact dvd_sub (dvd_mul_of_dvd_right h2Z 2) (dvd_mul_of_dvd_right h1Z 3)
            exact Int.natCast_dvd_natCast.mp h5Z
          have hle : p ≤ 5 := Nat.le_of_dvd (by norm_num) h5
          omega
        by_cases h1 : p ∣ 2 * x - 1
        · have hcop : Nat.Coprime (p ^ 2) (3 * x + 1) :=
            (hp.coprime_iff_not_dvd.mpr (fun h2 => hnotboth ⟨h1, h2⟩)).pow_left 2
          exact ⟨⟨1, by omega⟩, hcop.dvd_of_dvd_mul_right hN⟩
        · have hcop : Nat.Coprime (p ^ 2) (2 * x - 1) :=
            (hp.coprime_iff_not_dvd.mpr h1).pow_left 2
          exact ⟨⟨2, by omega⟩, hcop.dvd_of_dvd_mul_left hN⟩
      · -- p^2 ∣ x * (6x - 1); gcd(x, 6x - 1) = 1
        have hnotboth : ¬ (p ∣ x ∧ p ∣ 6 * x - 1) := by
          rintro ⟨h1, h2⟩
          have h1dvd : p ∣ 1 := by
            have h1Z : (p : ℤ) ∣ (x : ℤ) := by exact_mod_cast h1
            have h2Z : (p : ℤ) ∣ 6 * (x : ℤ) - 1 := by
              have : (p : ℤ) ∣ ((6 * x - 1 : ℕ) : ℤ) := by exact_mod_cast h2
              rwa [Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
            have : (1 : ℤ) = 6 * (x : ℤ) - (6 * (x : ℤ) - 1) := by ring
            have hZ : (p : ℤ) ∣ (1 : ℕ) := by
              rw [Nat.cast_one, this]
              exact dvd_sub (dvd_mul_of_dvd_right h1Z 6) h2Z
            exact Int.natCast_dvd_natCast.mp hZ
          have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1dvd
          omega
        by_cases h1 : p ∣ x
        · have hcop : Nat.Coprime (p ^ 2) (6 * x - 1) :=
            (hp.coprime_iff_not_dvd.mpr (fun h2 => hnotboth ⟨h1, h2⟩)).pow_left 2
          exact ⟨⟨0, by omega⟩, hcop.dvd_of_dvd_mul_right hM⟩
        · have hcop : Nat.Coprime (p ^ 2) x :=
            (hp.coprime_iff_not_dvd.mpr h1).pow_left 2
          exact ⟨⟨3, by omega⟩, hcop.dvd_of_dvd_mul_left hM⟩
    obtain ⟨i, hi⟩ := hex_i
    have hLpos : 0 < linFactor i x := by fin_cases i <;> dsimp only [linFactor] <;> omega
    have hLle : linFactor i x ≤ 13 * Q₀ * T := by fin_cases i <;> dsimp only [linFactor] <;> omega
    have hp2_le : p ^ 2 ≤ 13 * Q₀ * T := (Nat.le_of_dvd hLpos hi).trans hLle
    have hp_le_S : p ≤ S_max := Nat.le_sqrt.mpr (by rw [← sq]; exact hp2_le)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Pset, Finset.mem_filter,
      Finset.mem_Ioc, Finset.mem_Ico]
    exact ⟨i, p, ⟨⟨hpP, hp_le_S⟩, hp⟩, ⟨ht1, ht2⟩, hi⟩
  -- For each i : Fin 4 and p ∈ Pset, at most T / p^2 + 1 values of t ∈ Ico T (2 * T) have p^2 ∣ linFactor i
  have hsingle : ∀ (i : Fin 4) (p : ℕ), p ∈ Pset →
      (((Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀))).card : ℝ) ≤
        (T : ℝ) / ((p : ℝ) ^ 2) + 1 := by
    intro i p hpP
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hpP
    obtain ⟨⟨hpP0, _⟩, hp⟩ := hpP
    set E := (Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀))
    by_cases he : E = ∅
    · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    set t₀ := E.min' hne
    have ht₀_mem : t₀ ∈ E := Finset.min'_mem E hne
    have ht₀_ico : T ≤ t₀ ∧ t₀ < 2 * T := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_dvd : p ^ 2 ∣ linFactor i (Q₀ * t₀ + r₀) := (Finset.mem_filter.mp ht₀_mem).2
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp h; omega
    have hcop_cQ : ∀ c : ℕ, 1 ≤ c → c ≤ 6 → Nat.Coprime (p ^ 2) (c * Q₀) := by
      intro c hc1 hc6
      have hp6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
      have hc : ¬ p ∣ c := fun h => by
        have hle : p ≤ c := Nat.le_of_dvd (by omega) h
        omega
      exact ((hp.coprime_iff_not_dvd.mpr hc).mul_right (hp.coprime_iff_not_dvd.mpr hpQ)).pow_left 2
    have hsub_dvd : ∀ t ∈ E, p ^ 2 ∣ (t - t₀) := by
      intro t ht
      have hge : t₀ ≤ t := Finset.min'_le E t ht
      have hd : p ^ 2 ∣ linFactor i (Q₀ * t + r₀) := (Finset.mem_filter.mp ht).2
      have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ (linFactor i (Q₀ * t + r₀) : ℤ) - (linFactor i (Q₀ * t₀ + r₀) : ℤ) :=
        dvd_sub (by exact_mod_cast hd) (by exact_mod_cast ht₀_dvd)
      have hnat_mul : ∀ c : ℕ, 1 ≤ c → c ≤ 6 →
          (linFactor i (Q₀ * t + r₀) : ℤ) - (linFactor i (Q₀ * t₀ + r₀) : ℤ) =
            ((c * Q₀ : ℕ) : ℤ) * ((t - t₀ : ℕ) : ℤ) →
          p ^ 2 ∣ (t - t₀) := by
        intro c hc1 hc6 hrew
        rw [hrew] at hdiff
        have hnat : p ^ 2 ∣ (c * Q₀) * (t - t₀) := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdiff)
        exact (hcop_cQ c hc1 hc6).dvd_of_dvd_mul_left hnat
      fin_cases i
      · exact hnat_mul 1 (by norm_num) (by norm_num) (by
          dsimp only [linFactor]; rw [Nat.cast_sub hge]; push_cast; ring)
      · exact hnat_mul 2 (by norm_num) (by norm_num) (by
          dsimp only [linFactor]
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * (Q₀ * t + r₀)),
            Nat.cast_sub (by omega : 1 ≤ 2 * (Q₀ * t₀ + r₀)), Nat.cast_sub hge]
          push_cast; ring)
      · exact hnat_mul 3 (by norm_num) (by norm_num) (by
          dsimp only [linFactor]; rw [Nat.cast_sub hge]; push_cast; ring)
      · exact hnat_mul 6 (by norm_num) (by norm_num) (by
          dsimp only [linFactor]
          rw [Nat.cast_sub (by omega : 1 ≤ 6 * (Q₀ * t + r₀)),
            Nat.cast_sub (by omega : 1 ≤ 6 * (Q₀ * t₀ + r₀)), Nat.cast_sub hge]
          push_cast; ring)
    have hcard : E.card ≤ T / p ^ 2 + 1 := by
      rw [← Finset.card_range (T / p ^ 2 + 1)]
      apply Finset.card_le_card_of_injOn (fun t => (t - t₀) / p ^ 2)
      · intro t ht
        simp only [Finset.mem_coe] at ht
        have ht_ico : T ≤ t ∧ t < 2 * T := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
        simp only [Finset.mem_coe, Finset.mem_range]
        have : t - t₀ < T := by omega
        have : (t - t₀) / p ^ 2 ≤ T / p ^ 2 := Nat.div_le_div_right this.le
        omega
      · intro t₁ h1 t₂ h2 heq
        simp only [Finset.mem_coe] at h1 h2
        have hge1 : t₀ ≤ t₁ := Finset.min'_le E t₁ h1
        have hge2 : t₀ ≤ t₂ := Finset.min'_le E t₂ h2
        have h1eq := Nat.mul_div_cancel' (hsub_dvd t₁ h1)
        have h2eq := Nat.mul_div_cancel' (hsub_dvd t₂ h2)
        dsimp only at heq
        rw [heq] at h1eq
        omega
    have hdiv : ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((p : ℝ) ^ 2) := by
      have := Nat.cast_div_le (m := T) (n := p ^ 2) (α := ℝ)
      simpa using this
    have hcardR : (E.card : ℝ) ≤ ((T / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  -- Sum over i ∈ Fin 4 and p ∈ Pset
  have hsum_Pset : ∑ p ∈ Pset, ((T : ℝ) / ((p : ℝ) ^ 2) + 1) ≤
      (T : ℝ) / (P₀ : ℝ) + Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ)) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p ∈ Pset, (T : ℝ) / ((p : ℝ) ^ 2) ≤ (T : ℝ) / (P₀ : ℝ) := by
      calc ∑ p ∈ Pset, (T : ℝ) / ((p : ℝ) ^ 2)
          = (T : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (T : ℝ) * ∑ k ∈ Finset.Ioc P₀ S_max, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ (T : ℝ) * (1 / (P₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by omega)) (Nat.cast_nonneg T)
        _ = (T : ℝ) / (P₀ : ℝ) := by ring
    have h2 : ∑ _p ∈ Pset, (1 : ℝ) ≤ Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : Pset.card ≤ S_max := by
        calc Pset.card ≤ (Finset.Ioc P₀ S_max).card := Finset.card_filter_le _ _
          _ = S_max - P₀ := Nat.card_Ioc P₀ S_max
          _ ≤ S_max := Nat.sub_le _ _
      have hS_le : (S_max : ℝ) ≤ Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : S_max * S_max ≤ 13 * Q₀ * T := Nat.sqrt_le _
        rw [sq]; exact_mod_cast this
      exact (Nat.cast_le.mpr hcard).trans hS_le
    linarith
  have hcard_le : BadSq.card ≤ ∑ i : Fin 4, ∑ p ∈ Pset,
      ((Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀))).card := by
    calc BadSq.card
        ≤ ((Finset.univ : Finset (Fin 4)).biUnion (fun i =>
            Pset.biUnion (fun p => (Finset.Ico T (2 * T)).filter
              (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀))))).card := Finset.card_le_card hcover
      _ ≤ ∑ i : Fin 4, (Pset.biUnion (fun p => (Finset.Ico T (2 * T)).filter
            (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀)))).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 4, ∑ p ∈ Pset,
            ((Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀))).card :=
          Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
  calc (BadSq.card : ℝ)
      ≤ ∑ i : Fin 4, ∑ p ∈ Pset,
          (((Finset.Ico T (2 * T)).filter
            (fun t => p ^ 2 ∣ linFactor i (Q₀ * t + r₀))).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ _i : Fin 4, ∑ p ∈ Pset, ((T : ℝ) / ((p : ℝ) ^ 2) + 1) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => hsingle i p hp
    _ ≤ ∑ _i : Fin 4, ((T : ℝ) / (P₀ : ℝ) + Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ))) :=
        Finset.sum_le_sum fun _ _ => hsum_Pset
    _ = 4 * ((T : ℝ) / (P₀ : ℝ) + Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ))) := by simp; ring

/-- Trivial bound on `badFactorSet`: at most `T / p + 1` elements. -/
@[category API, AMS 11]
private lemma card_badFactorSet_trivial {Q₀ r₀ T p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hpQ : ¬ p ∣ Q₀) (hr1 : 1 ≤ r₀) (hT : 1 ≤ T) (i : Fin 4) :
    ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
  have hparam := factor_ap_quad_param (T := T) hp hp5 hpQ hr1 hT i
  rcases hparam with hempty | ⟨_, _, _, _, _, _, hcard⟩
  · have : badFactorSet Q₀ r₀ T i p = ∅ := hempty
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · have hle : (badFactorSet Q₀ r₀ T i p).card ≤ T / p + 1 := by
      have h0 := hcard ∅ (by simp)
      calc (badFactorSet Q₀ r₀ T i p).card
          ≤ ((Finset.range (T / p + 1)).filter _).card := h0
        _ ≤ (Finset.range (T / p + 1)).card := Finset.card_filter_le _ _
        _ = T / p + 1 := Finset.card_range _
    have hdiv : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
      have := Nat.cast_div_le (m := T) (n := p) (α := ℝ); simpa using this
    have hR : ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((T / p : ℕ) : ℝ) + 1 := by
      exact_mod_cast hle
    linarith

/-- Hensel bound on `badFactorSet` for any `D ≥ 1` with `p > 2000` and `p^(D+1) ≤ T`. -/
@[category API, AMS 11]
private lemma card_badFactorSet_hensel {Q₀ r₀ T p : ℕ} (hp : p.Prime) (hp2000 : 2000 < p)
    (hpQ : ¬ p ∣ Q₀) (hr1 : 1 ≤ r₀) (hT : 1 ≤ T) (i : Fin 4) (D : ℕ) :
    ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      (501 / 1000 : ℝ) ^ D * ((T : ℝ) / (p : ℝ)) +
      2 * (501 / 1000 : ℝ) ^ D * ((p : ℝ) ^ D) := by
  have hparam := factor_ap_quad_param (T := T) hp (by omega) hpQ hr1 hT i
  rcases hparam with hempty | ⟨B, C, F, _, hB, hF, hcard⟩
  · have : badFactorSet Q₀ r₀ T i p = ∅ := hempty
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · have hle1 := hcard (Finset.Icc 1 D) (fun j hj => (Finset.mem_Icc.mp hj).1)
    have hle2 := card_range_quad_noCarry_le hp (by omega) hB F hF D (T / p + 1)
    have hcard_nat : (badFactorSet Q₀ r₀ T i p).card ≤
        ((T / p + 1) / p ^ D + 1) * ((p + 1) / 2) ^ D :=
      hle1.trans hle2
    have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (501 / 1000 : ℝ) * (p : ℝ) := by
      have h1 : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
        have := Nat.cast_div_le (m := p + 1) (n := 2) (α := ℝ)
        simpa using this
      have hpR : (2000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2000.le
      linarith
    have hpow : ((((p + 1) / 2 : ℕ) ^ D : ℕ) : ℝ) ≤ (501 / 1000 : ℝ) ^ D * (p : ℝ) ^ D := by
      push_cast
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hhalf D
    have hdiv_le : (((T / p + 1) / p ^ D + 1 : ℕ) : ℝ) ≤
        (T : ℝ) / ((p : ℝ) ^ (D + 1)) + 2 := by
      have hpD_pos : (0 : ℝ) < (p : ℝ) ^ D := by positivity
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have h1 : (((T / p + 1) / p ^ D : ℕ) : ℝ) ≤ ((T / p : ℕ) + 1 : ℝ) / ((p : ℝ) ^ D) := by
        have := Nat.cast_div_le (m := T / p + 1) (n := p ^ D) (α := ℝ)
        simpa using this
      have h2 : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
        have := Nat.cast_div_le (m := T) (n := p) (α := ℝ)
        simpa using this
      have h3 : (1 : ℝ) / ((p : ℝ) ^ D) ≤ 1 := by
        rw [div_le_one hpD_pos]
        exact_mod_cast (pow_pos hp.pos D : 1 ≤ p ^ D)
      have h4 : ((T : ℝ) / (p : ℝ)) / ((p : ℝ) ^ D) = (T : ℝ) / ((p : ℝ) ^ (D + 1)) := by
        rw [div_div, pow_succ']
      have h5 : ((T / p : ℕ) + 1 : ℝ) / ((p : ℝ) ^ D) ≤
          (T : ℝ) / ((p : ℝ) ^ (D + 1)) + 1 := by
        rw [add_div]
        have h2' : ((T / p : ℕ) : ℝ) / ((p : ℝ) ^ D) ≤ ((T : ℝ) / (p : ℝ)) / ((p : ℝ) ^ D) :=
          div_le_div_of_nonneg_right h2 hpD_pos.le
        linarith
      push_cast
      linarith
    have hmul : ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((T : ℝ) / ((p : ℝ) ^ (D + 1)) + 2) * ((501 / 1000 : ℝ) ^ D * (p : ℝ) ^ D) := by
      have hR : ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (((T / p + 1) / p ^ D + 1 : ℕ) : ℝ) * ((((p + 1) / 2 : ℕ) ^ D : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      exact hR.trans (mul_le_mul hdiv_le hpow (by positivity) (by positivity))
    have heq : ((T : ℝ) / ((p : ℝ) ^ (D + 1)) + 2) * ((501 / 1000 : ℝ) ^ D * (p : ℝ) ^ D) =
        (501 / 1000 : ℝ) ^ D * ((T : ℝ) / (p : ℝ)) +
        2 * (501 / 1000 : ℝ) ^ D * ((p : ℝ) ^ D) := by
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ']
      field_simp [hp_ne]
    linarith

/-- Telescoping bound `∑_{k ∈ Ioc a b} 1 / (k * √k) ≤ 2 / √a` for `a ≥ 1`. -/
@[category API, AMS 11]
private lemma sum_inv_mul_sqrt_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 / Real.sqrt (a : ℝ) := by
  by_cases hab : b ≤ a
  · have : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  have hlt : a < b := by omega
  have htel : ∀ m : ℕ, a ≤ m →
      ∑ k ∈ Finset.Ioc a m,
        (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
        2 / Real.sqrt (a : ℝ) - 2 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ihr =>
      have hIoc : Finset.Ioc a (r + 1) = insert (r + 1) (Finset.Ioc a r) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ihr]
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]; ring
  calc ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
      ≤ ∑ k ∈ Finset.Ioc a b,
          (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum fun k hk => inv_mul_sqrt_le_two_sub (by
          have := (Finset.mem_Ioc.mp hk).1; omega)
    _ = 2 / Real.sqrt (a : ℝ) - 2 / Real.sqrt (b : ℝ) := htel b hlt.le
    _ ≤ 2 / Real.sqrt (a : ℝ) := by
        have : (0 : ℝ) ≤ 2 / Real.sqrt (b : ℝ) := by positivity
        linarith

/-- Reusable Fourier/Weyl range sum bound for a single factor `i : Fin 4` over primes
`p ∈ (a, b]` using a digit subset `S ⊆ Icc 1 D` (`D ≥ 2`). -/
@[category API, AMS 11]
private lemma fourier_range_sum_le {M : ℕ}
    (hM_spec : ∀ {p : ℕ}, p.Prime → M < p →
      ∀ {D L : ℕ}, 2 ≤ D → 1 ≤ L →
      ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 D →
      ∀ {A B C : ℤ}, ¬ (p : ℤ) ∣ (2 * A) → ¬ (p : ℤ) ∣ B →
      ∀ (F : ℕ → ℕ),
        (∀ k, (F k : ℤ) = A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) →
      (((Finset.range L).filter (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ((4 * (M : ℝ)) ^ S.card) *
          ((if 1 ∈ S then (p : ℝ) / 2 else 0) +
            Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
              2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
                (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))))
    {Q₀ r₀ P₀ T a b D : ℕ} (hP₀ : 5 ≤ P₀) (hr1 : 1 ≤ r₀) (hT : 2 ≤ T)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ P₀)
    (ha_big : max M P₀ ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hD : 2 ≤ D)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 D) (i : Fin 4) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      ((102 / 199 : ℝ) ^ S.card) * (T : ℝ) *
        (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) +
      ((102 / 199 : ℝ) ^ S.card) * (b : ℝ) +
      ((4 * (M : ℝ)) ^ S.card) *
        ((if 1 ∈ S then (b : ℝ) ^ 2 else 0) +
          6 * (T : ℝ) / Real.sqrt (a : ℝ) +
          2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
          2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
  have ha2 : 2 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  set Pset := (Finset.Ioc a b).filter Nat.Prime
  set R_const : ℝ :=
    (if 1 ∈ S then (b : ℝ) else 0) +
    2 * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
    2 * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))
  have hR_nn : 0 ≤ R_const := by
    dsimp only [R_const]
    have : 0 ≤ (if 1 ∈ S then (b : ℝ) else 0) := by split_ifs <;> positivity
    positivity
  -- Pointwise bound on each p ∈ Pset
  have hpt : ∀ p ∈ Pset, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      ((102 / 199 : ℝ) ^ S.card) * ((T : ℝ) / (p : ℝ) + 1) +
      ((4 * (M : ℝ)) ^ S.card) * (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
    intro p hpP
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hpP
    obtain ⟨⟨hap, hpb⟩, hp⟩ := hpP
    have hpM : M < p := by omega
    have hp5 : 5 < p := by omega
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp h; omega
    have hparam := factor_ap_quad_param (T := T) hp hp5 hpQ hr1 (by omega) i
    rcases hparam with hempty | ⟨B, C, F, hA, hB, hF, hcard⟩
    · have : badFactorSet Q₀ r₀ T i p = ∅ := hempty
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
    · set L := T / p + 1
      have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
      have hcard1 := hcard S (fun j hj => (Finset.mem_Icc.mp (hS_sub hj)).1)
      have hcard2 := hM_spec hp hpM hD hL1 S hS_sub hA hB F hF
      have hLR : (L : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
        dsimp only [L]
        have h1 : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
          have := Nat.cast_div_le (m := T) (n := p) (α := ℝ); simpa using this
        push_cast; linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hp_le_b : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast hpb
      have ha_le_p : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast hap.le
      have hp_le_T : (p : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hpb.trans hbT)
      have hL_le_2Tp : (L : ℝ) ≤ 2 * (T : ℝ) / (p : ℝ) := by
        have h1 : (1 : ℝ) ≤ (T : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_T
        linarith [show 2 * (T : ℝ) / (p : ℝ) = (T : ℝ) / (p : ℝ) + (T : ℝ) / (p : ℝ) by ring]
      have hL_le_2Ta : (L : ℝ) ≤ 2 * (T : ℝ) / (a : ℝ) := by
        calc (L : ℝ) ≤ 2 * (T : ℝ) / (p : ℝ) := hL_le_2Tp
          _ ≤ 2 * (T : ℝ) / (a : ℝ) := div_le_div_of_nonneg_left (by positivity) ha_pos ha_le_p
      have hlog_bd : Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2 ≤ (D : ℝ) * Real.log (T : ℝ) + 2 := by
        have hpow_log : Real.log ((p ^ (D - 1) : ℕ) : ℝ) = ((D - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
        rw [hpow_log]
        have h1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
        have h2 : Real.log (p : ℝ) ≤ Real.log (T : ℝ) := Real.log_le_log hp_pos hp_le_T
        have h3 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
        nlinarith
      have hsqrt_split : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
          Real.sqrt (u + v + w) ≤ Real.sqrt u + Real.sqrt v + Real.sqrt w := by
        intro u v w hu hv hw
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hsu := Real.mul_self_sqrt hu
        have hsv := Real.mul_self_sqrt hv
        have hsw := Real.mul_self_sqrt hw
        have h1 : 0 ≤ Real.sqrt u * Real.sqrt v := by positivity
        have h2 : 0 ≤ Real.sqrt u * Real.sqrt w := by positivity
        have h3 : 0 ≤ Real.sqrt v * Real.sqrt w := by positivity
        nlinarith
      have hlog_nn : 0 ≤ Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2 := by
        have : 0 ≤ Real.log ((p ^ (D - 1) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (pow_pos hp.pos (D - 1) : 1 ≤ p ^ (D - 1)))
        linarith
      have hW_bd : Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
          2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
            (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2)) ≤
          3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) +
          2 * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
          2 * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
        have hrew : 2 * (L : ℝ) ^ 2 / (p : ℝ) +
            2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
              (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) =
            2 * (L : ℝ) ^ 2 / (p : ℝ) +
            2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) +
            2 * ((p ^ (D - 1) : ℕ) : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) := by ring
        rw [hrew]
        refine (hsqrt_split _ _ _ (by positivity) (by positivity) (by positivity)).trans ?_
        have hs1 : Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ)) ≤
            3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have hL2 : (L : ℝ) ^ 2 ≤ (2 * (T : ℝ) / (p : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hL_le_2Tp 2
          have h1 : 2 * (L : ℝ) ^ 2 / (p : ℝ) ≤ 2 * (2 * (T : ℝ) / (p : ℝ)) ^ 2 / (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hp_pos.le
          have h2 : 2 * (2 * (T : ℝ) / (p : ℝ)) ^ 2 / (p : ℝ) =
              8 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by ring
          have h3 : (3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 =
              9 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
          have hnn : 0 ≤ (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by positivity
          calc 2 * (L : ℝ) ^ 2 / (p : ℝ)
              ≤ 2 * (2 * (T : ℝ) / (p : ℝ)) ^ 2 / (p : ℝ) := h1
            _ = 8 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := h2
            _ ≤ 9 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by
                have he8 : 8 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) = 8 * ((T : ℝ) ^ 2 / ((p : ℝ) ^ 3)) := by ring
                have he9 : 9 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) = 9 * ((T : ℝ) ^ 2 / ((p : ℝ) ^ 3)) := by ring
                linarith
            _ = (3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := h3.symm
        have hs2 : Real.sqrt (2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2)) ≤
            2 * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
          have h1 : 2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) ≤
              4 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
            have hmul := mul_le_mul hL_le_2Ta hlog_bd hlog_nn (by positivity)
            have heq' : 2 * (2 * (T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
                4 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by ring
            linarith
          calc Real.sqrt (2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))
              ≤ Real.sqrt (4 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) :=
                Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt (2 * ((p ^ (D - 1) : ℕ) : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2)) ≤
            2 * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
          have hpD : ((p ^ (D - 1) : ℕ) : ℝ) ≤ (b : ℝ) ^ (D - 1) := by
            rw [Nat.cast_pow]; exact pow_le_pow_left₀ hp_pos.le hp_le_b _
          have h1 : 2 * ((p ^ (D - 1) : ℕ) : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) ≤
              4 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
            have hmul := mul_le_mul hpD hlog_bd hlog_nn (by positivity)
            have hnn : 0 ≤ (b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2) := by positivity
            linarith
          calc Real.sqrt (2 * ((p ^ (D - 1) : ℕ) : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))
              ≤ Real.sqrt (4 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) :=
                Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        linarith
      have hif_le : (if 1 ∈ S then (p : ℝ) / 2 else 0) ≤ (if 1 ∈ S then (b : ℝ) else 0) := by
        split_ifs <;> linarith
      have hcard_comb : ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
          ((4 * (M : ℝ)) ^ S.card) *
            ((if 1 ∈ S then (p : ℝ) / 2 else 0) +
              Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
                2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
                  (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))) :=
        (Nat.cast_le.mpr hcard1).trans hcard2
      have h1 : ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) ≤
          ((102 / 199 : ℝ) ^ S.card) * ((T : ℝ) / (p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      have h2 : ((4 * (M : ℝ)) ^ S.card) *
          ((if 1 ∈ S then (p : ℝ) / 2 else 0) +
            Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
              2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
                (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))) ≤
          ((4 * (M : ℝ)) ^ S.card) * (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [R_const]
        linarith
      linarith
  -- Sum hpt over p ∈ Pset
  have hPset_card : (Pset.card : ℝ) ≤ (b : ℝ) := by
    have h1 : Pset.card ≤ b := by
      calc Pset.card ≤ (Finset.Ioc a b).card := Finset.card_filter_le _ _
        _ = b - a := Nat.card_Ioc a b
        _ ≤ b := Nat.sub_le b a
    exact_mod_cast h1
  have hsum_inv : ∑ p ∈ Pset, ((T : ℝ) / (p : ℝ) + 1) ≤
      (T : ℝ) * (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) + (b : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmert : ∑ p ∈ Pset, (T : ℝ) / (p : ℝ) ≤
        (T : ℝ) * (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) := by
      calc ∑ p ∈ Pset, (T : ℝ) / (p : ℝ)
          = (T : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (T : ℝ) * (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (mertens_second_upper ha2 hab) hT_pos.le
    linarith
  have hsum_err : ∑ p ∈ Pset, (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤
      (b : ℝ) * R_const + 6 * (T : ℝ) / Real.sqrt (a : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (Pset.card : ℝ) * R_const ≤ (b : ℝ) * R_const :=
      mul_le_mul_of_nonneg_right hPset_card hR_nn
    have h2 : ∑ p ∈ Pset, 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        6 * (T : ℝ) / Real.sqrt (a : ℝ) := by
      calc ∑ p ∈ Pset, 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))
          = (3 * (T : ℝ)) * ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (3 * (T : ℝ)) * ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ (3 * (T : ℝ)) * (2 / Real.sqrt (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_Ioc_le (by omega)) (by positivity)
        _ = 6 * (T : ℝ) / Real.sqrt (a : ℝ) := by ring
    linarith
  calc ∑ p ∈ Pset, ((badFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ Pset, (((102 / 199 : ℝ) ^ S.card) * ((T : ℝ) / (p : ℝ) + 1) +
          ((4 * (M : ℝ)) ^ S.card) * (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) :=
        Finset.sum_le_sum hpt
    _ = ((102 / 199 : ℝ) ^ S.card) * (∑ p ∈ Pset, ((T : ℝ) / (p : ℝ) + 1)) +
        ((4 * (M : ℝ)) ^ S.card) *
          (∑ p ∈ Pset, (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((102 / 199 : ℝ) ^ S.card) *
          ((T : ℝ) * (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) + (b : ℝ)) +
        ((4 * (M : ℝ)) ^ S.card) * ((b : ℝ) * R_const + 6 * (T : ℝ) / Real.sqrt (a : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
          (mul_le_mul_of_nonneg_left hsum_err (by positivity))
    _ = ((102 / 199 : ℝ) ^ S.card) * (T : ℝ) *
          (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) +
        ((102 / 199 : ℝ) ^ S.card) * (b : ℝ) +
        ((4 * (M : ℝ)) ^ S.card) *
          ((if 1 ∈ S then (b : ℝ) ^ 2 else 0) +
            6 * (T : ℝ) / Real.sqrt (a : ℝ) +
            2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
            2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
        dsimp only [R_const]
        split_ifs <;> ring

/-- Elementary exponential lower bound: `1 + x + x^2 / 2 + x^3 / 6 ≤ exp x` for `0 ≤ x`. -/
@[category API, AMS 11]
private lemma poly3_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

/-- Log upper bound from `poly3_le_exp`: if `0 < y`, `0 ≤ x`, and `y ≤ 1 + x + x^2 / 2 + x^3 / 6`,
then `Real.log y ≤ x`. -/
@[category API, AMS 11]
private lemma log_le_of_poly3 {y x : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (h : y ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6) : Real.log y ≤ x := by
  have h1 : y ≤ Real.exp x := h.trans (poly3_le_exp hx)
  have h2 := Real.log_le_log hy h1
  rwa [Real.log_exp] at h2

/-- Geometric sum upper bound: for `0 ≤ r < 1` and `m ≤ n`,
`∑ k ∈ Icc m n, r^k ≤ r^m / (1 - r)`. -/
@[category API, AMS 11]
private lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m n : ℕ) :
    ∑ k ∈ Finset.Icc m n, r ^ k ≤ r ^ m / (1 - r) := by
  by_cases hmn : n < m
  · have : Finset.Icc m n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 m) (by linarith)
  have hshift : ∑ k ∈ Finset.Icc m n, r ^ k =
      r ^ m * ∑ j ∈ Finset.range (n - m + 1), r ^ j := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij (fun j => m + j)
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; exact Nat.add_left_cancel h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - m, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro j _; rw [pow_add]
  rw [hshift, geom_sum_eq hr1.ne]
  have hrew : (r ^ (n - m + 1) - 1) / (r - 1) = (1 - r ^ (n - m + 1)) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hrew]
  have h1 : (1 - r ^ (n - m + 1)) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (n - m + 1)]) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 m)
  linarith [show r ^ m * (1 / (1 - r)) = r ^ m / (1 - r) by ring]

/-- Elementary bound `(k + 2) * (501/1000)^k ≤ 2 * (4/5)^k` for all `k : ℕ`. -/
@[category API, AMS 11]
private lemma linear_mul_half_pow_le (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k ≤ 2 * (4 / 5 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hstep : ((m + 3 : ℕ) : ℝ) * (501 / 1000 : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * (4 / 5 : ℝ) := by
      push_cast; nlinarith
    calc ((m + 1 + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ (m + 1)
        = (((m + 3 : ℕ) : ℝ) * (501 / 1000 : ℝ)) * (501 / 1000 : ℝ) ^ m := by
            rw [pow_succ]; ring
      _ ≤ (((m + 2 : ℕ) : ℝ) * (4 / 5 : ℝ)) * (501 / 1000 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (4 / 5 : ℝ) * (((m + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ m) := by ring
      _ ≤ (4 / 5 : ℝ) * (2 * (4 / 5 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 2 * (4 / 5 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- `7 ≤ Real.log 2000`. -/
@[category API, AMS 11]
private lemma seven_le_log_2000 : (7 : ℝ) ≤ Real.log (2000 : ℝ) := by
  have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he7 : Real.exp 7 ≤ 2000 := by
    have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hle : (Real.exp 1) ^ 7 ≤ (2.72 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 7
    linarith [show (2.72 : ℝ) ^ 7 ≤ 2000 by norm_num]
  have hlog := Real.log_le_log (Real.exp_pos 7) he7
  rwa [Real.log_exp] at hlog

/-- Hensel range sum bound: for a single factor `i : Fin 4` and `T` with `Real.log T ≥ 300000`,
the sum of `(badFactorSet Q₀ r₀ T i p).card` over primes `p ∈ (2000, ⌊T^(1/5)⌋₊]`
is at most `(34 / 1000) * T`. -/
@[category API, AMS 11]
private lemma hensel_range_sum_le {Q₀ r₀ T : ℕ} (hr1 : 1 ≤ r₀) (hT : 2 ≤ T)
    (hlogT : (300000 : ℝ) ≤ Real.log (T : ℝ))
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000) (i : Fin 4) :
    ∑ p ∈ (Finset.Ioc 2000 ⌊(T : ℝ) ^ (1 / 5 : ℝ)⌋₊).filter Nat.Prime,
        ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      (34 / 1000 : ℝ) * (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlog2000_ge7 : (7 : ℝ) ≤ Real.log (2000 : ℝ) := seven_le_log_2000
  set P_h := ⌊(T : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set K_max := ⌊Real.log (T : ℝ) / Real.log (2000 : ℝ)⌋₊ + 1
  set a : ℕ → ℕ := fun k => max 2000 ⌊(T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))⌋₊
  set b : ℕ → ℕ := fun k => ⌊(T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊
  -- Cover all primes p ∈ (2000, P_h] by shells k ∈ Icc 4 K_max
  have hcover : (Finset.Ioc 2000 P_h).filter Nat.Prime ⊆
      (Finset.Icc 4 K_max).biUnion (fun k => (Finset.Ioc (a k) (b k)).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp2000, hpPh⟩, hprime⟩ := hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog2000_lt : Real.log (2000 : ℝ) < Real.log (p : ℝ) :=
      Real.log_lt_log (by norm_num) (by exact_mod_cast hp2000)
    -- p ≤ T^(1/5) ⇒ 5 ≤ log T / log p
    have hp_le_rpow : (p : ℝ) ≤ (T : ℝ) ^ (1 / 5 : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp hpPh
    have h5_le : (5 : ℝ) ≤ Real.log (T : ℝ) / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]
      have hlog_le := Real.log_le_log hp_pos hp_le_rpow
      rw [Real.log_rpow hT_pos] at hlog_le
      linarith
    set q := ⌊Real.log (T : ℝ) / Real.log (p : ℝ)⌋₊
    have hq5 : 5 ≤ q := (Nat.le_floor_iff (by positivity)).mpr h5_le
    set k := q - 1
    have hk4 : 4 ≤ k := by omega
    have hk_le : k ≤ K_max := by
      have hdiv_lt : Real.log (T : ℝ) / Real.log (p : ℝ) ≤
          Real.log (T : ℝ) / Real.log (2000 : ℝ) :=
        div_le_div_of_nonneg_left hlogT_pos.le (by linarith) hlog2000_lt.le
      have hq_le : q ≤ ⌊Real.log (T : ℝ) / Real.log (2000 : ℝ)⌋₊ := Nat.floor_mono hdiv_lt
      omega
    have hk1_eq : k + 1 = q := by omega
    have hpb : p ≤ b k := by
      dsimp only [b]
      rw [Nat.le_floor_iff (by positivity)]
      have hq_le : (q : ℝ) ≤ Real.log (T : ℝ) / Real.log (p : ℝ) := Nat.floor_le (by positivity)
      rw [← hk1_eq, le_div_iff₀ hlogp_pos] at hq_le
      have hlog_le : Real.log (p : ℝ) ≤ Real.log ((T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [Real.log_rpow hT_pos]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hk1_pos]
        linarith
      exact (Real.log_le_log_iff hp_pos (by positivity)).mp hlog_le
    have hap : a k < p := by
      dsimp only [a]
      rw [max_lt_iff]
      refine ⟨hp2000, ?_⟩
      have hlt : Real.log (T : ℝ) / Real.log (p : ℝ) < ((k + 2 : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one (Real.log (T : ℝ) / Real.log (p : ℝ))
        have h2 : (q : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by
          have : q + 1 = k + 2 := by omega
          exact_mod_cast this
        linarith
      rw [div_lt_iff₀ hlogp_pos] at hlt
      have hlog_lt : Real.log ((T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))) < Real.log (p : ℝ) := by
        rw [Real.log_rpow hT_pos]
        have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [one_div_mul_eq_div, div_lt_iff₀ hk2_pos]
        linarith
      have hrpow_lt : (T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ)) < (p : ℝ) :=
        (Real.log_lt_log_iff (by positivity) hp_pos).mp hlog_lt
      have hfl_le : (⌊(T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))⌋₊ : ℝ) ≤ (T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ)) :=
        Nat.floor_le (by positivity)
      exact_mod_cast lt_of_le_of_lt hfl_le hrpow_lt
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨k, ⟨hk4, hk_le⟩, ⟨hap, hpb⟩, hprime⟩
  -- Bound each shell k ∈ Icc 4 K_max
  have hshell : ∀ k ∈ Finset.Icc 4 K_max,
      ∑ p ∈ (Finset.Ioc (a k) (b k)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (T : ℝ) * ((26 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
          26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hempty : b k ≤ a k
    · have h0 : Finset.Ioc (a k) (b k) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [h0, Finset.filter_empty, Finset.sum_empty]
      positivity
    have hab : a k < b k := by omega
    have ha2000 : 2000 ≤ a k := le_max_left _ _
    have hb2000 : 2000 < b k := by omega
    have ha_pos : (0 : ℝ) < (a k : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (b k : ℝ) := by positivity
    have hloga_ge7 : (7 : ℝ) ≤ Real.log (a k : ℝ) :=
      hlog2000_ge7.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha2000))
    have hloga_pos : 0 < Real.log (a k : ℝ) := by linarith
    have hlogb_ge_a : Real.log (a k : ℝ) ≤ Real.log (b k : ℝ) :=
      Real.log_le_log ha_pos (by exact_mod_cast hab.le)
    -- Upper bound on log (b k)
    have hbk_le_rpow : (b k : ℝ) ≤ (T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
    have hbk_pow_le_T : (b k : ℝ) ^ (k + 1) ≤ (T : ℝ) := by
      have h1 : (b k : ℝ) ^ (k + 1) ≤ ((T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) :=
        pow_le_pow_left₀ hb_pos.le hbk_le_rpow (k + 1)
      have h2 : ((T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (T : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [one_div_mul_cancel hne, Real.rpow_one]
      linarith
    have hlogb_le : Real.log (b k : ℝ) ≤ Real.log (T : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log hb_pos hbk_le_rpow
      rwa [Real.log_rpow hT_pos, one_div_mul_eq_div] at h1
    -- Lower bound on log (a k)
    have hloga_lo : Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / 1000 ≤ Real.log (a k : ℝ) := by
      set y := (T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))
      have hy_pos : 0 < y := by positivity
      have hlogy : Real.log y = Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        dsimp only [y]; rw [Real.log_rpow hT_pos, one_div_mul_eq_div]
      by_cases hy2000 : y ≤ 2000
      · have hle : y ≤ (a k : ℝ) := hy2000.trans (by exact_mod_cast ha2000)
        have := Real.log_le_log hy_pos hle
        linarith
      · have hy_gt : 2000 < y := lt_of_not_ge hy2000
        have hfl_ge : (1999 / 2000 : ℝ) * y ≤ (a k : ℝ) := by
          have h1 : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
          have h2 : (⌊y⌋₊ : ℝ) ≤ (a k : ℝ) := by exact_mod_cast le_max_right 2000 ⌊y⌋₊
          linarith
        have hlog_ge := Real.log_le_log (by positivity) hfl_ge
        rw [Real.log_mul (by norm_num) hy_pos.ne', hlogy] at hlog_ge
        have hlog1999 : -(1 / 1000 : ℝ) ≤ Real.log (1999 / 2000 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2000 / 1999)
          rw [show Real.log (1999 / 2000 : ℝ) = -Real.log (2000 / 1999 : ℝ) by
            rw [← Real.log_inv]; norm_num]
          linarith
        linarith
    have hlogT_div_le : Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ (7001 / 7000 : ℝ) * Real.log (a k : ℝ) := by
      linarith
    -- Mertens upper bound on shell k
    have hmert_k : Real.log (Real.log (b k : ℝ) / Real.log (a k : ℝ)) + 15 / Real.log (a k : ℝ) ≤
        (1 / 5 : ℝ) + 1 / 7000 + 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
      have hratio : Real.log (b k : ℝ) / Real.log (a k : ℝ) ≤
          (7001 / 7000 : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hloga_pos]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have h1 : Real.log (T : ℝ) / ((k + 1 : ℕ) : ℝ) =
            (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) *
              (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by field_simp
        rw [h1] at hlogb_le
        have h2 : (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) *
            (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
            ((7001 / 7000 : ℝ) * Real.log (a k : ℝ)) *
              (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hlogT_div_le (by positivity)
        linarith
      have hlog_rat : Real.log (Real.log (b k : ℝ) / Real.log (a k : ℝ)) ≤
          1 / 5 + 1 / 7000 := by
        have h1 : Real.log (Real.log (b k : ℝ) / Real.log (a k : ℝ)) ≤
            Real.log ((7001 / 7000 : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) :=
          Real.log_le_log (div_pos (by linarith) hloga_pos) hratio
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        have h2 : Real.log (7001 / 7000 : ℝ) ≤ 1 / 7000 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7001 / 7000)]
        have h3 : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 / 5 := by
          have hle1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
          have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          have hk5 : (5 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + 1)
          have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / 5 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk5
          linarith
        linarith
      have h15 : 15 / Real.log (a k : ℝ) ≤ 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
        have h1 : (7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤ Real.log (a k : ℝ) := by
          linarith
        have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) (by positivity) h1
        have h3 : 15 / ((7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ))) =
            (15 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
          field_simp
        have h4 : (15 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) ≤
            16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogT_pos.le
          have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
          nlinarith
        linarith
      linarith
    -- Remainder bound on shell k: 2 * (primesLE (b k)).card * (b k)^k ≤ T * (1/20 + 10*(k+2)/log T)
    have hrem_k : 2 * (((Finset.Ioc (a k) (b k)).filter Nat.Prime).card : ℝ) * ((b k : ℝ) ^ k) ≤
        (T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) := by
      have hsub_pr : (Finset.Ioc (a k) (b k)).filter Nat.Prime ⊆ Nat.primesLE (b k) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hcard_le : (((Finset.Ioc (a k) (b k)).filter Nat.Prime).card : ℝ) ≤
          Real.sqrt (b k : ℝ) + 4 * (b k : ℝ) / Real.log (b k : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_pr)).trans (primesLE_card_le (by omega))
      have hsq_term : Real.sqrt (b k : ℝ) * (b k : ℝ) ^ k ≤ (T : ℝ) / 40 := by
        have h40 : (40 : ℝ) ≤ Real.sqrt (b k : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hb_pos.le]
          have : (1600 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast (by omega : 1600 ≤ b k)
          linarith
        have h1 : 40 * (Real.sqrt (b k : ℝ) * (b k : ℝ) ^ k) ≤ (b k : ℝ) ^ (k + 1) := by
          have h2 : 40 * Real.sqrt (b k : ℝ) ≤ Real.sqrt (b k : ℝ) * Real.sqrt (b k : ℝ) :=
            mul_le_mul_of_nonneg_right h40 (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt hb_pos.le] at h2
          rw [pow_succ']
          have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hb_pos.le k)
          linarith
        linarith
      have hlog_term : (4 * (b k : ℝ) / Real.log (b k : ℝ)) * (b k : ℝ) ^ k ≤
          5 * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
        have heq : (4 * (b k : ℝ) / Real.log (b k : ℝ)) * (b k : ℝ) ^ k =
            4 * (b k : ℝ) ^ (k + 1) / Real.log (b k : ℝ) := by
          rw [pow_succ']; ring
        rw [heq]
        have h1 : 4 * (b k : ℝ) ^ (k + 1) / Real.log (b k : ℝ) ≤
            4 * (T : ℝ) / Real.log (a k : ℝ) :=
          div_le_div₀ (by positivity) (by linarith) hloga_pos hlogb_ge_a
        have h2 : (7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤ Real.log (a k : ℝ) := by
          linarith
        have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (T : ℝ)) (by positivity) h2
        have h4 : 4 * (T : ℝ) / ((7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ))) =
            (4 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
          field_simp
        have h5 : (4 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) ≤
            5 * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogT_pos.le
          have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (T : ℝ) := by positivity
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hb_pos.le k)
      rw [add_mul] at hmul
      have hsum_bd : 2 * (Real.sqrt (b k : ℝ) * (b k : ℝ) ^ k +
          4 * (b k : ℝ) / Real.log (b k : ℝ) * (b k : ℝ) ^ k) ≤
          (T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) := by
        have hrew : (T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) =
            2 * ((T : ℝ) / 40 + 5 * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ)) := by ring
        rw [hrew]
        linarith
      linarith
    -- Sum card_badFactorSet_hensel over p ∈ (a k, b k] prime
    set Sk := (Finset.Ioc (a k) (b k)).filter Nat.Prime
    have hpt_k : ∀ p ∈ Sk, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (501 / 1000 : ℝ) ^ k * ((T : ℝ) / (p : ℝ)) +
        2 * (501 / 1000 : ℝ) ^ k * ((b k : ℝ) ^ k) := by
      intro p hp
      simp only [Sk, Finset.mem_filter, Finset.mem_Ioc] at hp
      obtain ⟨⟨hap, hpb⟩, hprime⟩ := hp
      have hp2000 : 2000 < p := by omega
      have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hprime h; omega
      have hbd := card_badFactorSet_hensel (T := T) hprime hp2000 hpQ hr1 (by omega) i k
      have hpow_le : (p : ℝ) ^ k ≤ (b k : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpb) k
      have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ 2 * (501 / 1000 : ℝ) ^ k)
      have hrew : 2 * (501 / 1000 : ℝ) ^ k * (p : ℝ) ^ k ≤ 2 * (501 / 1000 : ℝ) ^ k * (b k : ℝ) ^ k := hmul
      linarith
    calc ∑ p ∈ Sk, ((badFactorSet Q₀ r₀ T i p).card : ℝ)
        ≤ ∑ p ∈ Sk, ((501 / 1000 : ℝ) ^ k * ((T : ℝ) / (p : ℝ)) +
            2 * (501 / 1000 : ℝ) ^ k * ((b k : ℝ) ^ k)) := Finset.sum_le_sum hpt_k
      _ = (501 / 1000 : ℝ) ^ k * (T : ℝ) * (∑ p ∈ Sk, (1 : ℝ) / (p : ℝ)) +
          (501 / 1000 : ℝ) ^ k * (2 * (Sk.card : ℝ) * ((b k : ℝ) ^ k)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro p _; ring
          · ring
      _ ≤ (501 / 1000 : ℝ) ^ k * (T : ℝ) *
            (Real.log (Real.log (b k : ℝ) / Real.log (a k : ℝ)) + 15 / Real.log (a k : ℝ)) +
          (501 / 1000 : ℝ) ^ k *
            ((T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mertens_second_upper (by omega) hab.le) (by positivity))
            (mul_le_mul_of_nonneg_left hrem_k (by positivity))
      _ ≤ (501 / 1000 : ℝ) ^ k * (T : ℝ) *
            ((1 / 5 : ℝ) + 1 / 7000 + 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) +
          (501 / 1000 : ℝ) ^ k *
            ((T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ))) := by
          gcongr
      _ ≤ (T : ℝ) * ((26 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
            26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) := by
          have hnn : 0 ≤ (501 / 1000 : ℝ) ^ k * (T : ℝ) := by positivity
          have hlhs : (501 / 1000 : ℝ) ^ k * (T : ℝ) *
              ((1 / 5 : ℝ) + 1 / 7000 + 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) +
              (501 / 1000 : ℝ) ^ k *
                ((T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ))) =
              ((501 / 1000 : ℝ) ^ k * (T : ℝ)) *
                ((1 / 5 + 1 / 7000 + 1 / 20 : ℝ) + 26 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) := by ring
          have hrhs : (T : ℝ) * ((26 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
              26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) =
              ((501 / 1000 : ℝ) ^ k * (T : ℝ)) *
                ((26 / 100 : ℝ) + 26 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) := by ring
          rw [hlhs, hrhs]
          apply mul_le_mul_of_nonneg_left _ hnn
          norm_num
  -- Sum hshell over k ∈ Icc 4 K_max
  have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := by
    intro s t f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
        have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
        linarith
      linarith
  have hsum_main : ∑ k ∈ Finset.Icc 4 K_max, (501 / 1000 : ℝ) ^ k ≤ 127 / 1000 := by
    calc ∑ k ∈ Finset.Icc 4 K_max, (501 / 1000 : ℝ) ^ k
        ≤ (501 / 1000 : ℝ) ^ 4 / (1 - 501 / 1000) :=
          sum_Icc_pow_le (by norm_num) (by norm_num) 4 K_max
      _ ≤ 127 / 1000 := by norm_num
  have hsum_err : ∑ k ∈ Finset.Icc 4 K_max, ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k ≤ 10 := by
    calc ∑ k ∈ Finset.Icc 4 K_max, ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.Icc 4 K_max, 2 * (4 / 5 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => linear_mul_half_pow_le k
      _ = 2 * ∑ k ∈ Finset.Icc 4 K_max, (4 / 5 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((4 / 5 : ℝ) ^ 4 / (1 - 4 / 5)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le (by norm_num) (by norm_num) 4 K_max) (by norm_num)
      _ ≤ 10 := by norm_num
  calc ∑ p ∈ (Finset.Ioc 2000 P_h).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 4 K_max).biUnion (fun k => (Finset.Ioc (a k) (b k)).filter Nat.Prime),
          ((badFactorSet Q₀ r₀ T i p).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.Icc 4 K_max,
          ∑ p ∈ (Finset.Ioc (a k) (b k)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) :=
        hbiUnion_le _ _ _ (fun _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.Icc 4 K_max,
          (T : ℝ) * ((26 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
            26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) :=
        Finset.sum_le_sum hshell
    _ = (T : ℝ) * ((26 / 100 : ℝ) * (∑ k ∈ Finset.Icc 4 K_max, (501 / 1000 : ℝ) ^ k) +
          (26 / Real.log (T : ℝ)) *
            (∑ k ∈ Finset.Icc 4 K_max, ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ (T : ℝ) * ((26 / 100 : ℝ) * (127 / 1000) + (26 / Real.log (T : ℝ)) * 10) := by
        gcongr
    _ ≤ (34 / 1000 : ℝ) * (T : ℝ) := by
        have h1 : (26 / Real.log (T : ℝ)) * 10 ≤ 260 / 300000 := by
          have h2 : 260 / Real.log (T : ℝ) ≤ 260 / 300000 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogT
          have h3 : (26 / Real.log (T : ℝ)) * 10 = 260 / Real.log (T : ℝ) := by ring
          linarith
        nlinarith

/-- Elementary asymptotic dominance: for any `k : ℕ`, `ε > 0`, and `C : ℝ`,
`C * (log T)^k < T^ε` holds for all sufficiently large `T : ℕ`. -/
@[category API, AMS 11]
private lemma eventually_log_pow_lt_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ T : ℕ in Filter.atTop, C * (Real.log (T : ℝ)) ^ k < (T : ℝ) ^ ε := by
  set δ : ℝ := ε / ((k + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  set C' : ℝ := max 1 (|C| / δ ^ k + 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set T₀ : ℕ := ⌈C' ^ (1 / δ)⌉₊ + 2
  rw [Filter.eventually_atTop]
  refine ⟨T₀, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
  -- Real.log T ≤ T^δ / δ
  have hlog_le : Real.log (T : ℝ) ≤ (T : ℝ) ^ δ / δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos δ)
    rw [Real.log_rpow hT_pos] at h1
    rw [le_div_iff₀ hδ]
    linarith
  have hpow_le : (Real.log (T : ℝ)) ^ k ≤ (T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k := by
    calc (Real.log (T : ℝ)) ^ k
        ≤ ((T : ℝ) ^ δ / δ) ^ k := pow_le_pow_left₀ hlogT_nn hlog_le k
      _ = ((T : ℝ) ^ δ) ^ k / δ ^ k := div_pow _ _ k
      _ = (T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, mul_comm]
  have hTδ_gt : C' < (T : ℝ) ^ δ := by
    have hceil : C' ^ (1 / δ) < (T : ℝ) := by
      have h1 : C' ^ (1 / δ) ≤ (⌈C' ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈C' ^ (1 / δ)⌉₊ : ℝ) + 2 ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hceil hδ
    rw [← Real.rpow_mul hC'_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    exact hpow
  have hsplit : (T : ℝ) ^ ε = (T : ℝ) ^ ((k : ℝ) * δ) * (T : ℝ) ^ δ := by
    rw [← Real.rpow_add hT_pos]
    congr 1
    dsimp only [δ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk1]
  have hC_lt : C / δ ^ k < (T : ℝ) ^ δ := by
    have h1 : C ≤ |C| := le_abs_self C
    have h2 : C / δ ^ k ≤ |C| / δ ^ k := div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : |C| / δ ^ k + 1 ≤ C' := le_max_right _ _
    linarith
  have hmul : (C / δ ^ k) * (T : ℝ) ^ ((k : ℝ) * δ) < (T : ℝ) ^ δ * (T : ℝ) ^ ((k : ℝ) * δ) :=
    mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hT_pos _)
  have hC_pow : C * (Real.log (T : ℝ)) ^ k ≤ |C| * ((T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k) := by
    calc C * (Real.log (T : ℝ)) ^ k
        ≤ |C| * (Real.log (T : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hlogT_nn k)
      _ ≤ |C| * ((T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k) :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg C)
  have habs_lt : |C| / δ ^ k < (T : ℝ) ^ δ := by
    have : |C| / δ ^ k + 1 ≤ C' := le_max_right _ _
    linarith
  have hmul2 : (|C| / δ ^ k) * (T : ℝ) ^ ((k : ℝ) * δ) < (T : ℝ) ^ δ * (T : ℝ) ^ ((k : ℝ) * δ) :=
    mul_lt_mul_of_pos_right habs_lt (Real.rpow_pos_of_pos hT_pos _)
  have heq1 : |C| * ((T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k) = (|C| / δ ^ k) * (T : ℝ) ^ ((k : ℝ) * δ) := by
    ring
  rw [hsplit]
  linarith

/-- Eventually `C ≤ Real.log (T : ℝ)` for any constant `C : ℝ`. -/
@[category API, AMS 11]
private lemma eventually_le_log (C : ℝ) :
    ∀ᶠ T : ℕ in Filter.atTop, C ≤ Real.log (T : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp C⌉₊ + 1, fun T hT => ?_⟩
  have h1 : Real.exp C ≤ (T : ℝ) := by
    have h2 : Real.exp C ≤ (⌈Real.exp C⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp C⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hlog := Real.log_le_log (Real.exp_pos C) h1
  rwa [Real.log_exp] at hlog

/-- Helper for Term 5 of `fourier_window_algebra`. -/
@[category API, AMS 11]
private lemma fourier_window_ht5 {a b T D : ℕ} {α β cS mS η : ℝ}
    (hcS_pos : 0 < cS) (hmS_nn : 0 ≤ mS) (hη_pos : 0 < η)
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hlogT_100 : (100 : ℝ) ≤ Real.log (T : ℝ))
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hb_pos : (0 : ℝ) < (b : ℝ))
    (h_alo : (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 ≤ (a : ℝ))
    (h_bhi : (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (h_ba : (20 * (mS + 1) / (cS * η)) ^ 2 * ((D : ℝ) + 2) * Real.log (T : ℝ) <
      (T : ℝ) ^ (1 + α - 2 * β)) :
    mS * (2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) ≤
      cS * (η / 10) * (T : ℝ) := by
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hsq_le : (b : ℝ) ^ 2 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
      (cS * η / (20 * (mS + 1))) ^ 2 * (T : ℝ) ^ 2 := by
    have hb2 : (b : ℝ) ^ 2 ≤ (T : ℝ) ^ (2 * β) / (Real.log (T : ℝ)) ^ 8 := by
      have h1 := pow_le_pow_left₀ hb_pos.le h_bhi 2
      rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ β), ← Real.rpow_mul hT_pos.le] at h1
      have heq1 : β * (2 : ℕ) = 2 * β := by push_cast; ring
      have heq2 : ((Real.log (T : ℝ)) ^ 4) ^ 2 = (Real.log (T : ℝ)) ^ 8 := by ring
      rwa [heq1, heq2] at h1
    have ha_inv : (T : ℝ) / (a : ℝ) ≤ (T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5 := by
      have h1 : (T : ℝ) / (a : ℝ) ≤ (T : ℝ) / ((T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5) :=
        div_le_div_of_nonneg_left hT_pos.le (by positivity) h_alo
      have h2 : (T : ℝ) / ((T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5) =
          (T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5 := by
        rw [div_div_eq_mul_div, mul_div_right_comm, Real.rpow_sub hT_pos, Real.rpow_one]
      linarith
    have hDlog : (D : ℝ) * Real.log (T : ℝ) + 2 ≤ ((D : ℝ) + 2) * Real.log (T : ℝ) := by
      linarith [show ((D : ℝ) + 2) * Real.log (T : ℝ) = (D : ℝ) * Real.log (T : ℝ) + 2 * Real.log (T : ℝ) by ring]
    have hmul : (b : ℝ) ^ 2 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
        ((T : ℝ) ^ (2 * β) / (Real.log (T : ℝ)) ^ 8) *
          (((T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5) * (((D : ℝ) + 2) * Real.log (T : ℝ))) :=
      mul_le_mul hb2 (mul_le_mul ha_inv hDlog (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hsimp : ((T : ℝ) ^ (2 * β) / (Real.log (T : ℝ)) ^ 8) *
        (((T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5) * (((D : ℝ) + 2) * Real.log (T : ℝ))) =
        ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 := by
      have hrpow : (T : ℝ) ^ (2 * β) * (T : ℝ) ^ (1 - α) = (T : ℝ) ^ (1 + 2 * β - α) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      have hne : Real.log (T : ℝ) ≠ 0 := hlogT_pos.ne'
      calc _ = ((D : ℝ) + 2) * ((T : ℝ) ^ (2 * β) * (T : ℝ) ^ (1 - α)) *
            ((Real.log (T : ℝ)) ^ 6 / (Real.log (T : ℝ)) ^ 8) := by ring
        _ = ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 := by
            rw [hrpow]; field_simp [hne]
    have hpow_comb : (T : ℝ) ^ (1 + 2 * β - α) * (T : ℝ) ^ (1 + α - 2 * β) = (T : ℝ) ^ 2 := by
      rw [← Real.rpow_add hT_pos, show (1 + 2 * β - α) + (1 + α - 2 * β) = (2 : ℕ) by push_cast; ring,
        Real.rpow_natCast]
    have hdom : ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 ≤
        (cS * η / (20 * (mS + 1))) ^ 2 * (T : ℝ) ^ 2 := by
      have hlog1 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
      have h1 : ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 ≤
          ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) := by
        calc _ ≤ ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog1
          _ = _ := div_one _
      have hba' : ((20 * (mS + 1) / (cS * η)) ^ 2 * ((D : ℝ) + 2)) ≤ (T : ℝ) ^ (1 + α - 2 * β) := by
        have h2' : ((20 * (mS + 1) / (cS * η)) ^ 2 * ((D : ℝ) + 2)) * 1 ≤
            ((20 * (mS + 1) / (cS * η)) ^ 2 * ((D : ℝ) + 2)) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_right hba' (Real.rpow_pos_of_pos hT_pos (1 + 2 * β - α)).le
      rw [mul_comm ((T : ℝ) ^ (1 + α - 2 * β)), hpow_comb] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (cS * η / (20 * (mS + 1))) ^ 2)
      have hcancel : (cS * η / (20 * (mS + 1))) ^ 2 *
          ((20 * (mS + 1) / (cS * η)) ^ 2 * ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α)) =
          ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) := by
        have hcne : cS * η ≠ 0 := by positivity
        have hmne : 20 * (mS + 1) ≠ 0 := by positivity
        field_simp [hcne, hmne]
      linarith
    linarith
  have hsqrt_le : (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
      (cS * η / (20 * (mS + 1))) * (T : ℝ) := by
    have hlhs : (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
        Real.sqrt ((b : ℝ) ^ 2 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
      rw [Real.sqrt_mul (sq_nonneg (b : ℝ)), Real.sqrt_sq hb_pos.le]
    rw [hlhs, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rwa [mul_pow]
  have hmul : mS * (2 * ((b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)))) ≤
      mS * (2 * ((cS * η / (20 * (mS + 1))) * (T : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hmS_nn
  have hratio : mS * (2 * (cS * η / (20 * (mS + 1)))) ≤ cS * (η / 10) := by
    have h1 : mS / (mS + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : mS * (2 * (cS * η / (20 * (mS + 1)))) = (mS / (mS + 1)) * (cS * (η / 10)) := by
      have : mS + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ cS * (η / 10))
    linarith
  have h4 := mul_le_mul_of_nonneg_right hratio hT_pos.le
  linarith [show mS * (2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) =
      mS * (2 * ((b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)))) by ring,
    show mS * (2 * ((cS * η / (20 * (mS + 1))) * (T : ℝ))) =
      mS * (2 * (cS * η / (20 * (mS + 1)))) * (T : ℝ) by ring]

/-- Helper for Term 6 of `fourier_window_algebra`. -/
@[category API, AMS 11]
private lemma fourier_window_ht6 {b T D : ℕ} {β cS mS η : ℝ}
    (hD : 2 ≤ D) (hD_exp : ((D + 1 : ℕ) : ℝ) * β ≤ 2)
    (hcS_pos : 0 < cS) (hmS_nn : 0 ≤ mS) (hη_pos : 0 < η)
    (hT2 : 2 ≤ T) (hlogT_100 : (100 : ℝ) ≤ Real.log (T : ℝ))
    (hb_pos : (0 : ℝ) < (b : ℝ))
    (h_bhi : (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (h_log_D : (100 * (mS + 1) * ((D : ℝ) + 2) / (cS * η)) ^ 2 ≤ Real.log (T : ℝ)) :
    mS * (2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) ≤
      cS * (η / 10) * (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hbd_pow : (b : ℝ) ^ 2 * (b : ℝ) ^ (D - 1) = (b : ℝ) ^ (D + 1) := by
    rw [← pow_add]; congr 1; omega
  have hbD1 : (b : ℝ) ^ (D + 1) ≤ (T : ℝ) ^ 2 / (Real.log (T : ℝ)) ^ 4 := by
    have h1 := pow_le_pow_left₀ hb_pos.le h_bhi (D + 1)
    rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ β), ← Real.rpow_mul hT_pos.le] at h1
    have hT2' : (T : ℝ) ^ (β * ((D + 1 : ℕ) : ℝ)) ≤ (T : ℝ) ^ 2 := by
      calc (T : ℝ) ^ (β * ((D + 1 : ℕ) : ℝ)) ≤ (T : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T))
              (by rw [mul_comm]; exact hD_exp)
        _ = (T : ℝ) ^ 2 := by norm_cast
    have hlog4' : (Real.log (T : ℝ)) ^ 4 ≤ ((Real.log (T : ℝ)) ^ 4) ^ (D + 1) := by
      have h1' : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      calc (Real.log (T : ℝ)) ^ 4 = ((Real.log (T : ℝ)) ^ 4) ^ 1 := (pow_one _).symm
        _ ≤ ((Real.log (T : ℝ)) ^ 4) ^ (D + 1) := pow_le_pow_right₀ h1' (by omega)
    calc (b : ℝ) ^ (D + 1) ≤ (T : ℝ) ^ (β * ((D + 1 : ℕ) : ℝ)) / ((Real.log (T : ℝ)) ^ 4) ^ (D + 1) := h1
      _ ≤ (T : ℝ) ^ 2 / (Real.log (T : ℝ)) ^ 4 := div_le_div₀ (by positivity) hT2' (by positivity) hlog4'
  have hDlog : (D : ℝ) * Real.log (T : ℝ) + 2 ≤ ((D : ℝ) + 2) * Real.log (T : ℝ) := by
    linarith [show ((D : ℝ) + 2) * Real.log (T : ℝ) = (D : ℝ) * Real.log (T : ℝ) + 2 * Real.log (T : ℝ) by ring]
  have hsq_le : (b : ℝ) ^ 2 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
      (cS * η / (20 * (mS + 1))) ^ 2 * (T : ℝ) ^ 2 := by
    have h1 : (b : ℝ) ^ 2 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
        (b : ℝ) ^ (D + 1) * ((D : ℝ) * Real.log (T : ℝ) + 2) := by rw [← mul_assoc, hbd_pow]
    rw [h1]
    have h2 : (b : ℝ) ^ (D + 1) * ((D : ℝ) * Real.log (T : ℝ) + 2) ≤
        ((T : ℝ) ^ 2 / (Real.log (T : ℝ)) ^ 4) * (((D : ℝ) + 2) * Real.log (T : ℝ)) :=
      mul_le_mul hbD1 hDlog (by positivity) (by positivity)
    have h3 : ((T : ℝ) ^ 2 / (Real.log (T : ℝ)) ^ 4) * (((D : ℝ) + 2) * Real.log (T : ℝ)) =
        (((D : ℝ) + 2) / (Real.log (T : ℝ)) ^ 3) * (T : ℝ) ^ 2 := by
      have hne : Real.log (T : ℝ) ≠ 0 := hlogT_pos.ne'
      field_simp [hne]
    have h4 : ((D : ℝ) + 2) / (Real.log (T : ℝ)) ^ 3 ≤ (cS * η / (20 * (mS + 1))) ^ 2 := by
      have h5 : ((D : ℝ) + 2) / (Real.log (T : ℝ)) ^ 3 ≤ ((D : ℝ) + 2) / Real.log (T : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hlogT_pos
        calc Real.log (T : ℝ) = (Real.log (T : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (T : ℝ)) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : ((D : ℝ) + 2) / Real.log (T : ℝ) ≤ (cS * η / (20 * (mS + 1))) ^ 2 := by
        rw [div_le_iff₀ hlogT_pos]
        have hsub : (20 * (mS + 1) * ((D : ℝ) + 2) / (cS * η)) ^ 2 ≤ Real.log (T : ℝ) := by
          have hle : 20 * (mS + 1) * ((D : ℝ) + 2) / (cS * η) ≤
              100 * (mS + 1) * ((D : ℝ) + 2) / (cS * η) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hnn : 0 ≤ (mS + 1) * ((D : ℝ) + 2) := by positivity
            linarith [show 20 * (mS + 1) * ((D : ℝ) + 2) = 20 * ((mS + 1) * ((D : ℝ) + 2)) by ring,
              show 100 * (mS + 1) * ((D : ℝ) + 2) = 100 * ((mS + 1) * ((D : ℝ) + 2)) by ring]
          exact (pow_le_pow_left₀ (by positivity) hle 2).trans h_log_D
        have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (cS * η / (20 * (mS + 1))) ^ 2)
        have hcancel : (cS * η / (20 * (mS + 1))) ^ 2 *
            (20 * (mS + 1) * ((D : ℝ) + 2) / (cS * η)) ^ 2 = ((D : ℝ) + 2) ^ 2 := by
          have hcne : cS * η ≠ 0 := by positivity
          have hmne : 20 * (mS + 1) ≠ 0 := by positivity
          field_simp [hcne, hmne]
        have hDle : (D : ℝ) + 2 ≤ ((D : ℝ) + 2) ^ 2 := by
          have hD1 : (1 : ℝ) ≤ (D : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (D : ℝ) by positivity]
          have := mul_le_mul_of_nonneg_left hD1 (by positivity : (0 : ℝ) ≤ (D : ℝ) + 2)
          linarith [sq ((D : ℝ) + 2)]
        linarith
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (T : ℝ) ^ 2)
    linarith
  have hsqrt_le : (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
      (cS * η / (20 * (mS + 1))) * (T : ℝ) := by
    have hlhs : (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
        Real.sqrt ((b : ℝ) ^ 2 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
      rw [Real.sqrt_mul (sq_nonneg (b : ℝ)), Real.sqrt_sq hb_pos.le]
    rw [hlhs, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rwa [mul_pow]
  have hmul : mS * (2 * ((b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)))) ≤
      mS * (2 * ((cS * η / (20 * (mS + 1))) * (T : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hmS_nn
  have hratio : mS * (2 * (cS * η / (20 * (mS + 1)))) ≤ cS * (η / 10) := by
    have h1 : mS / (mS + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : mS * (2 * (cS * η / (20 * (mS + 1)))) = (mS / (mS + 1)) * (cS * (η / 10)) := by
      have : mS + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ cS * (η / 10))
    linarith
  have h4 := mul_le_mul_of_nonneg_right hratio hT_pos.le
  linarith [show mS * (2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) =
      mS * (2 * ((b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)))) by ring,
    show mS * (2 * ((cS * η / (20 * (mS + 1))) * (T : ℝ))) =
      mS * (2 * (cS * η / (20 * (mS + 1)))) * (T : ℝ) by ring]

/-- Pure real-analytic algebra for a single Fourier/Weyl window bound (factored out to keep
`eventually_fourier_window` lightweight). -/
@[category API, AMS 11]
private lemma fourier_window_algebra {a b T D : ℕ} {α β C_log cS mS : ℝ} {has1 : Bool}
    (hα : 0 < α) (hαβ : α < β) (hD : 2 ≤ D)
    (h1S : has1 = true → β ≤ 1 / 2)
    (hD_exp : ((D + 1 : ℕ) : ℝ) * β ≤ 2)
    (hcS_pos : 0 < cS) (hmS_nn : 0 ≤ mS)
    (hC : Real.log (β / ((999 / 1000 : ℝ) * α)) < C_log)
    (hT2 : 2 ≤ T) (ha2 : 2 ≤ a) (hab : a ≤ b)
    (h_alo : (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 ≤ (a : ℝ))
    (h_bhi : (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (h_log100 : (100 : ℝ) ≤ Real.log (T : ℝ))
    (h_log_a : (10000 / α) ^ 2 ≤ Real.log (T : ℝ))
    (h_log_15 : 300 / (α * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α)))) ≤ Real.log (T : ℝ))
    (h_log_m : mS * 10 / (cS * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α)))) ≤ Real.log (T : ℝ))
    (h_log_D : (100 * (mS + 1) * ((D : ℝ) + 2) /
        (cS * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))))) ^ 2 ≤ Real.log (T : ℝ))
    (h_bT : 10 / (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))) < (T : ℝ) ^ (1 - β))
    (h_sqa : (60 * (mS + 1) / (cS * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))))) ^ 2 *
        (Real.log (T : ℝ)) ^ 5 < (T : ℝ) ^ α)
    (h_ba : (20 * (mS + 1) / (cS * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))))) ^ 2 *
        ((D : ℝ) + 2) * Real.log (T : ℝ) < (T : ℝ) ^ (1 + α - 2 * β)) :
    cS * (T : ℝ) * (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) +
      cS * (b : ℝ) +
      mS * ((if has1 = true then (b : ℝ) ^ 2 else 0) +
        6 * (T : ℝ) / Real.sqrt (a : ℝ) +
        2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
        2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) ≤
    cS * C_log * (T : ℝ) := by
  set η : ℝ := C_log - Real.log (β / ((999 / 1000 : ℝ) * α))
  have hη_pos : 0 < η := by linarith
  have hβ : 0 < β := hα.trans hαβ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  -- Bound log a ≥ (999/1000) * α * log T
  have hloga_ge : (999 / 1000 : ℝ) * α * Real.log (T : ℝ) ≤ Real.log (a : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h_alo
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hT_pos, Real.log_pow] at h1
    push_cast at h1
    have hloglog : Real.log (Real.log (T : ℝ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
      rw [Real.log_sqrt hlogT_pos.le] at hsq
      linarith
    have hsq_ge : 10000 / α ≤ Real.sqrt (Real.log (T : ℝ)) := by
      rw [Real.le_sqrt (by positivity) hlogT_pos.le]; exact h_log_a
    have h10sq : 10 * Real.sqrt (Real.log (T : ℝ)) ≤ (1 / 1000 : ℝ) * α * Real.log (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg (Real.log (T : ℝ)))
      rw [Real.mul_self_sqrt hlogT_pos.le] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ α / 1000)
      have hrew : (α / 1000) * (10000 / α * Real.sqrt (Real.log (T : ℝ))) =
          10 * Real.sqrt (Real.log (T : ℝ)) := by field_simp [hα.ne']; ring
      linarith
    linarith
  -- Bound log b ≤ β * log T
  have hlogb_le : Real.log (b : ℝ) ≤ β * Real.log (T : ℝ) := by
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have hb_le_rpow : (b : ℝ) ≤ (T : ℝ) ^ β := by
      calc (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4 := h_bhi
        _ ≤ (T : ℝ) ^ β / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ β := div_one _
    have h1 := Real.log_le_log hb_pos hb_le_rpow
    rwa [Real.log_rpow hT_pos] at h1
  -- Term 1
  have ht1 : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ) ≤
      Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10 := by
    have hloga_pos : 0 < Real.log (a : ℝ) := lt_of_lt_of_le (by positivity) hloga_ge
    have hlogb_pos : 0 < Real.log (b : ℝ) :=
      lt_of_lt_of_le hloga_pos (Real.log_le_log ha_pos (by exact_mod_cast hab))
    have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ β / ((999 / 1000 : ℝ) * α) := by
      have h1 : Real.log (b : ℝ) / Real.log (a : ℝ) ≤
          (β * Real.log (T : ℝ)) / ((999 / 1000 : ℝ) * α * Real.log (T : ℝ)) :=
        div_le_div₀ (by positivity) hlogb_le (by positivity) hloga_ge
      have h2 : (β * Real.log (T : ℝ)) / ((999 / 1000 : ℝ) * α * Real.log (T : ℝ)) =
          β / ((999 / 1000 : ℝ) * α) := by field_simp [hlogT_pos.ne']
      linarith
    have hlog_le := Real.log_le_log (div_pos hlogb_pos hloga_pos) hrat
    have h15 : 15 / Real.log (a : ℝ) ≤ η / 10 := by
      have hmul : 300 / η ≤ α * Real.log (T : ℝ) := by
        rw [div_le_iff₀ hη_pos]
        rw [div_le_iff₀ (by positivity)] at h_log_15
        linarith [show Real.log (T : ℝ) * (α * η) = α * Real.log (T : ℝ) * η by ring]
      have h1 : 150 / η ≤ (999 / 1000 : ℝ) * α * Real.log (T : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 999 / 1000)
        have h3 : (150 : ℝ) / η ≤ (999 / 1000 : ℝ) * (300 / η) := by
          have hinv : (0 : ℝ) ≤ 1 / η := by positivity
          linarith [show (150 : ℝ) / η = 150 * (1 / η) by ring,
            show (999 / 1000 : ℝ) * (300 / η) = (2997 / 10 : ℝ) * (1 / η) by ring]
        linarith [show (999 / 1000 : ℝ) * (α * Real.log (T : ℝ)) =
          (999 / 1000 : ℝ) * α * Real.log (T : ℝ) by ring]
      have h2 : 150 / η ≤ Real.log (a : ℝ) := h1.trans hloga_ge
      rw [div_le_iff₀ hloga_pos]
      rw [div_le_iff₀ hη_pos] at h2
      linarith [show η / 10 * Real.log (a : ℝ) = Real.log (a : ℝ) * η / 10 by ring]
    linarith
  -- Term 2
  have ht2 : cS * (b : ℝ) ≤ cS * (η / 10) * (T : ℝ) := by
    have hb_le_rpow : (b : ℝ) ≤ (T : ℝ) ^ β := by
      have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      calc (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4 := h_bhi
        _ ≤ (T : ℝ) ^ β / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ β := div_one _
    have h1 : (b : ℝ) ≤ (η / 10) * (T : ℝ) := by
      have h2 : (T : ℝ) ^ β * (10 / η) ≤ (T : ℝ) ^ β * (T : ℝ) ^ (1 - β) :=
        mul_le_mul_of_nonneg_left h_bT.le (by positivity)
      rw [← Real.rpow_add hT_pos, show β + (1 - β) = 1 by ring, Real.rpow_one] at h2
      have h3 : (b : ℝ) * (10 / η) ≤ (T : ℝ) :=
        (mul_le_mul_of_nonneg_right hb_le_rpow (by positivity)).trans h2
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ η / 10)
      have heq : (b : ℝ) * (10 / η) * (η / 10) = (b : ℝ) := by field_simp [hη_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hcS_pos.le
    linarith [show cS * ((η / 10) * (T : ℝ)) = cS * (η / 10) * (T : ℝ) by ring]
  -- Term 3
  have ht3 : mS * (if has1 = true then (b : ℝ) ^ 2 else 0) ≤ cS * (η / 10) * (T : ℝ) := by
    cases has1 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; positivity
    | true =>
      simp only [↓reduceIte]
      have hβ2 : β ≤ 1 / 2 := h1S rfl
      have hb2 : (b : ℝ) ^ 2 ≤ (T : ℝ) / Real.log (T : ℝ) := by
        have h1' : (b : ℝ) ^ 2 ≤ ((T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4) ^ 2 :=
          pow_le_pow_left₀ hb_pos.le h_bhi 2
        rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ β), ← Real.rpow_mul hT_pos.le] at h1'
        have hT2b : (T : ℝ) ^ (β * (2 : ℕ)) ≤ (T : ℝ) := by
          calc (T : ℝ) ^ (β * (2 : ℕ)) ≤ (T : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T))
                  (by push_cast; linarith)
            _ = (T : ℝ) := Real.rpow_one _
        have hlog8 : Real.log (T : ℝ) ≤ ((Real.log (T : ℝ)) ^ 4) ^ 2 := by
          have : (1 : ℝ) ≤ Real.log (T : ℝ) := by linarith
          calc Real.log (T : ℝ) = (Real.log (T : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log (T : ℝ)) ^ 8 := pow_le_pow_right₀ this (by norm_num)
            _ = ((Real.log (T : ℝ)) ^ 4) ^ 2 := by ring
        calc (b : ℝ) ^ 2 ≤ (T : ℝ) ^ (β * (2 : ℕ)) / ((Real.log (T : ℝ)) ^ 4) ^ 2 := h1'
          _ ≤ (T : ℝ) / Real.log (T : ℝ) := div_le_div₀ hT_pos.le hT2b hlogT_pos hlog8
      have hdiv : mS / Real.log (T : ℝ) ≤ cS * (η / 10) := by
        rw [div_le_iff₀ hlogT_pos]
        rw [div_le_iff₀ (by positivity)] at h_log_m
        linarith [show cS * (η / 10) * Real.log (T : ℝ) = Real.log (T : ℝ) * (cS * η) / 10 by ring]
      calc mS * (b : ℝ) ^ 2 ≤ mS * ((T : ℝ) / Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hb2 hmS_nn
        _ = (mS / Real.log (T : ℝ)) * (T : ℝ) := by ring
        _ ≤ (cS * (η / 10)) * (T : ℝ) := mul_le_mul_of_nonneg_right hdiv hT_pos.le
  -- Term 4
  have ht4 : mS * (6 * (T : ℝ) / Real.sqrt (a : ℝ)) ≤ cS * (η / 10) * (T : ℝ) := by
    have hsq_ge : 60 * (mS + 1) / (cS * η) ≤ Real.sqrt (a : ℝ) := by
      rw [Real.le_sqrt (by positivity) ha_pos.le]
      have h1 : (60 * (mS + 1) / (cS * η)) ^ 2 ≤ (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 := by
        rw [le_div_iff₀ (by positivity)]; exact h_sqa.le
      linarith
    have hinv : 6 * mS / Real.sqrt (a : ℝ) ≤ cS * (η / 10) := by
      have hsq_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
      rw [div_le_iff₀ hsq_pos]
      have h1 : 60 * mS / (cS * η) ≤ Real.sqrt (a : ℝ) := by
        have : 60 * mS / (cS * η) ≤ 60 * (mS + 1) / (cS * η) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      rw [div_le_iff₀ (by positivity)] at h1
      linarith [show cS * (η / 10) * Real.sqrt (a : ℝ) = Real.sqrt (a : ℝ) * (cS * η) / 10 by ring]
    calc mS * (6 * (T : ℝ) / Real.sqrt (a : ℝ))
        = (6 * mS / Real.sqrt (a : ℝ)) * (T : ℝ) := by ring
      _ ≤ (cS * (η / 10)) * (T : ℝ) := mul_le_mul_of_nonneg_right hinv hT_pos.le
  have ht5 := fourier_window_ht5 hcS_pos hmS_nn hη_pos hT_pos h_log100 ha_pos hb_pos h_alo h_bhi h_ba
  have ht6 := fourier_window_ht6 hD hD_exp hcS_pos hmS_nn hη_pos hT2 h_log100 hb_pos h_bhi h_log_D
  have hcomb : cS * (T : ℝ) *
        (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 15 / Real.log (a : ℝ)) ≤
      cS * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) :=
    mul_le_mul_of_nonneg_left ht1 (by positivity)
  have hexpand : mS * ((if has1 = true then (b : ℝ) ^ 2 else 0) +
      6 * (T : ℝ) / Real.sqrt (a : ℝ) +
      2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
      2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) =
      mS * (if has1 = true then (b : ℝ) ^ 2 else 0) +
      mS * (6 * (T : ℝ) / Real.sqrt (a : ℝ)) +
      mS * (2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) +
      mS * (2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
    ring
  have htarget : cS * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) +
      cS * (η / 10) * (T : ℝ) +
      (cS * (η / 10) * (T : ℝ) + cS * (η / 10) * (T : ℝ) +
        cS * (η / 10) * (T : ℝ) + cS * (η / 10) * (T : ℝ)) ≤
      cS * C_log * (T : ℝ) := by
    have hnn : 0 ≤ cS * (T : ℝ) * η := by positivity
    linarith [show cS * C_log * (T : ℝ) =
        cS * (T : ℝ) * Real.log (β / ((999 / 1000 : ℝ) * α)) + cS * (T : ℝ) * η by
      dsimp only [η]; ring,
      show cS * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) +
        cS * (η / 10) * (T : ℝ) +
        (cS * (η / 10) * (T : ℝ) + cS * (η / 10) * (T : ℝ) +
          cS * (η / 10) * (T : ℝ) + cS * (η / 10) * (T : ℝ)) =
        cS * (T : ℝ) * Real.log (β / ((999 / 1000 : ℝ) * α)) + (6 / 10 : ℝ) * (cS * (T : ℝ) * η) by ring]
  linarith

/-- Reusable asymptotic Fourier/Weyl window bound: if `a T ≥ T^α / (log T)^5` and
`b T ≤ T^β / (log T)^4` eventually with `0 < α < β < 1`, `(D + 1) * β ≤ 2`, `2 * β < 1 + α`,
`1 ∈ S → β ≤ 1/2`, and `Real.log (β / (999/1000 * α)) < C_log`, then eventually
`∑_{p ∈ (a T, b T] prime} (badFactorSet Q₀ r₀ T i p).card ≤ (102/199)^|S| * C_log * T`. -/
@[category API, AMS 11]
private lemma eventually_fourier_window {M Q₀ r₀ : ℕ} (hr1 : 1 ≤ r₀)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000)
    (hM_spec : ∀ {p : ℕ}, p.Prime → M < p →
      ∀ {D L : ℕ}, 2 ≤ D → 1 ≤ L →
      ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 D →
      ∀ {A B C : ℤ}, ¬ (p : ℤ) ∣ (2 * A) → ¬ (p : ℤ) ∣ B →
      ∀ (F : ℕ → ℕ),
        (∀ k, (F k : ℤ) = A * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) →
      (((Finset.range L).filter (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ S.card) * (L : ℝ) +
        ((4 * (M : ℝ)) ^ S.card) *
          ((if 1 ∈ S then (p : ℝ) / 2 else 0) +
            Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
              2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) *
                (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))))
    {a b : ℕ → ℕ} {α β C_log : ℝ} {D : ℕ} {S : Finset ℕ}
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hD : 2 ≤ D) (hS_sub : S ⊆ Finset.Icc 1 D)
    (h1S : 1 ∈ S → β ≤ 1 / 2)
    (hD_exp : ((D + 1 : ℕ) : ℝ) * β ≤ 2)
    (h2b : 2 * β < 1 + α)
    (hC : Real.log (β / ((999 / 1000 : ℝ) * α)) < C_log)
    (ha_lo : ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 ≤ (a T : ℝ))
    (hb_hi : ∀ᶠ T : ℕ in Filter.atTop, (b T : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (hab : ∀ᶠ T : ℕ in Filter.atTop, a T ≤ b T)
    (i : Fin 4) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (a T) (b T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ S.card) * C_log * (T : ℝ) := by
  set cS : ℝ := (102 / 199 : ℝ) ^ S.card
  set mS : ℝ := (4 * (M : ℝ)) ^ S.card
  set η : ℝ := C_log - Real.log (β / ((999 / 1000 : ℝ) * α))
  have hcS_pos : 0 < cS := by positivity
  have hmS_nn : 0 ≤ mS := by positivity
  have hη_pos : 0 < η := by linarith
  have hE_log : ∀ᶠ T : ℕ in Filter.atTop,
      max (100 : ℝ) (max ((10000 / α) ^ 2)
        (max (300 / (α * η))
          (max (mS * 10 / (cS * η) + 1) ((100 * (mS + 1) * ((D : ℝ) + 2) / (cS * η)) ^ 2 + 1)))) ≤
      Real.log (T : ℝ) := eventually_le_log _
  have hE_T2 : ∀ᶠ T : ℕ in Filter.atTop, 2 ≤ T := Filter.eventually_ge_atTop 2
  have hE_a_big : ∀ᶠ T : ℕ in Filter.atTop,
      (((max M 2000 : ℕ) : ℝ) + 1) * (Real.log (T : ℝ)) ^ 5 < (T : ℝ) ^ α :=
    eventually_log_pow_lt_rpow 5 hα _
  have hE_b_T : ∀ᶠ T : ℕ in Filter.atTop,
      (10 / η) * (Real.log (T : ℝ)) ^ 0 < (T : ℝ) ^ (1 - β) :=
    eventually_log_pow_lt_rpow 0 (by linarith) _
  have hE_sqrt_a : ∀ᶠ T : ℕ in Filter.atTop,
      (60 * (mS + 1) / (cS * η)) ^ 2 * (Real.log (T : ℝ)) ^ 5 < (T : ℝ) ^ α :=
    eventually_log_pow_lt_rpow 5 hα _
  have hE_b_a : ∀ᶠ T : ℕ in Filter.atTop,
      ((20 * (mS + 1) / (cS * η)) ^ 2 * ((D : ℝ) + 2)) * (Real.log (T : ℝ)) ^ 1 <
        (T : ℝ) ^ (1 + α - 2 * β) :=
    eventually_log_pow_lt_rpow 1 (by linarith) _
  filter_upwards [ha_lo, hb_hi, hab, hE_log, hE_T2, hE_a_big, hE_b_T, hE_sqrt_a, hE_b_a] with
    T h_alo h_bhi h_ab h_log hT2 h_abig h_bT h_sqa h_ba
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_100 : (100 : ℝ) ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) h_log
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have ha_ge_max : max M 2000 ≤ a T := by
    have h1 : (((max M 2000 : ℕ) : ℝ) + 1) < (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 := by
      rw [lt_div_iff₀ (by positivity)]; exact h_abig
    have h2 : ((max M 2000 : ℕ) : ℝ) ≤ (a T : ℝ) := by linarith
    exact_mod_cast h2
  have hb_le_T : b T ≤ T := by
    have h1 : (T : ℝ) ^ β ≤ (T : ℝ) := by
      calc (T : ℝ) ^ β ≤ (T : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) hβ1.le
        _ = (T : ℝ) := Real.rpow_one _
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have h2 : (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4 ≤ (T : ℝ) := by
      calc (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4 ≤ (T : ℝ) ^ β / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ β := div_one _
        _ ≤ (T : ℝ) := h1
    exact_mod_cast h_bhi.trans h2
  have hmain := fourier_range_sum_le hM_spec (P₀ := 2000) (by norm_num) hr1 hT2 hQdvd
    ha_ge_max h_ab hb_le_T hD S hS_sub i
  have ha2 : 2 ≤ a T := by
    have : 2000 ≤ a T := le_trans (le_max_right M 2000) ha_ge_max
    omega
  have h_log_a : (10000 / α) ^ 2 ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h_log)
  have h_log_15 : 300 / (α * η) ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h_log))
  have h_log_m : mS * 10 / (cS * η) ≤ Real.log (T : ℝ) := by
    have := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h_log)))
    linarith
  have h_log_D : (100 * (mS + 1) * ((D : ℝ) + 2) / (cS * η)) ^ 2 ≤ Real.log (T : ℝ) := by
    have := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h_log)))
    linarith
  simp only [pow_zero, mul_one] at h_bT
  simp only [pow_one] at h_ba
  have halg := fourier_window_algebra (has1 := decide (1 ∈ S)) (cS := cS) (mS := mS)
    hα hαβ hD (fun h => h1S (of_decide_eq_true h)) hD_exp hcS_pos hmS_nn hC
    hT2 ha2 h_ab h_alo h_bhi hlogT_100 h_log_a h_log_15 h_log_m h_log_D h_bT h_sqa h_ba
  have hite : (if decide (1 ∈ S) = true then (b T : ℝ) ^ 2 else 0) =
      (if 1 ∈ S then (b T : ℝ) ^ 2 else 0) := by
    by_cases h1 : 1 ∈ S <;> simp [h1]
  rw [hite] at halg
  exact hmain.trans halg

/-- Asymptotic bound on the tiny strip `(P3 T, P3t T]` (trivial bound `T/p + 1`, total `≤ 1/1000 * T`). -/
@[category API, AMS 11]
private lemma eventually_strip_window {Q₀ r₀ : ℕ} (hQ1 : 1 ≤ Q₀) (hr1 : 1 ≤ r₀)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000)
    (hP3_lo_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤
        (⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ))
    (hP3_2000 : ∀ᶠ T : ℕ in Filter.atTop,
      2000 ≤ ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊)
    (h33t_ev : ∀ᶠ T : ℕ in Filter.atTop,
      ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ ≤
        ⌊Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ))⌋₊)
    (i : Fin 4) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
          ⌊Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ))⌋₊).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (1 / 1000 : ℝ) * (T : ℝ) := by
  filter_upwards [hP3_lo_ev, hP3_2000, h33t_ev,
    eventually_le_log (max (10000000000 : ℝ) (100000 * Real.log (61 * (Q₀ : ℝ)))),
    eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 2) (10000 * Real.sqrt (61 * (Q₀ : ℝ))),
    Filter.eventually_ge_atTop 2] with T hP3_lo hP3_ge h33t hlog hsq_dom hT2
  set P3T := ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  set P3tT := ⌊Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ))⌋₊
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT : (10000000000 : ℝ) ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlogQ : 100000 * Real.log (61 * (Q₀ : ℝ)) ≤ Real.log (T : ℝ) := le_trans (le_max_right _ _) hlog
  have hP3_pos : (0 : ℝ) < (P3T : ℝ) := by exact_mod_cast (by omega : 0 < P3T)
  have hP3t_pos : (0 : ℝ) < (P3tT : ℝ) := by exact_mod_cast (by omega : 0 < P3tT)
  have hpt : ∀ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime,
      ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp.2 h; omega
    exact card_badFactorSet_trivial hp.2 (by omega) hpQ hr1 (by omega) i
  have hcard_le : (((Finset.Ioc P3T P3tT).filter Nat.Prime).card : ℝ) ≤
      (1 / 10000 : ℝ) * (T : ℝ) := by
    have hc : ((Finset.Ioc P3T P3tT).filter Nat.Prime).card ≤ P3tT := by
      calc _ ≤ (Finset.Ioc P3T P3tT).card := Finset.card_filter_le _ _
        _ = P3tT - P3T := Nat.card_Ioc _ _
        _ ≤ P3tT := Nat.sub_le _ _
    have hfl : (P3tT : ℝ) ≤ Real.sqrt (61 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      calc (P3tT : ℝ) ≤ Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) := Nat.floor_le (by positivity)
        _ = Real.sqrt (61 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
    simp only [pow_zero, mul_one] at hsq_dom
    have hmul : 10000 * Real.sqrt (61 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsq_dom.le (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).le
      rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hcR : (((Finset.Ioc P3T P3tT).filter Nat.Prime).card : ℝ) ≤ (P3tT : ℝ) := by
      exact_mod_cast hc
    linarith
  have hlogP3_ge : (4999 / 10000 : ℝ) * Real.log (T : ℝ) ≤ Real.log (P3T : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hP3_lo
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hT_pos, Real.log_pow] at h1
    push_cast at h1
    have hloglog : Real.log (Real.log (T : ℝ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
      rw [Real.log_sqrt hlogT_pos.le] at hsq; linarith
    have hsq : (100000 : ℝ) ≤ Real.sqrt (Real.log (T : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hlogT_pos.le]; linarith
    have h10sq : 10 * Real.sqrt (Real.log (T : ℝ)) ≤ (1 / 10000 : ℝ) * Real.log (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (Real.log (T : ℝ)))
      rw [Real.mul_self_sqrt hlogT_pos.le] at hmul
      linarith
    linarith
  have hlogP3t_le : Real.log (P3tT : ℝ) ≤ (5001 / 10000 : ℝ) * Real.log (T : ℝ) := by
    have hfl : (P3tT : ℝ) ≤ Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) := Nat.floor_le (by positivity)
    have h1 := Real.log_le_log hP3t_pos hfl
    rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) hT_pos.ne'] at h1
    linarith
  have hlogP3_pos : 0 < Real.log (P3T : ℝ) := by linarith
  have hlogP3t_pos : 0 < Real.log (P3tT : ℝ) :=
    lt_of_lt_of_le hlogP3_pos (Real.log_le_log hP3_pos (by exact_mod_cast h33t))
  have hrat : Real.log (P3tT : ℝ) / Real.log (P3T : ℝ) ≤ 5001 / 4999 := by
    have h1 : Real.log (P3tT : ℝ) / Real.log (P3T : ℝ) ≤
        ((5001 / 10000 : ℝ) * Real.log (T : ℝ)) / ((4999 / 10000 : ℝ) * Real.log (T : ℝ)) :=
      div_le_div₀ (by positivity) hlogP3t_le (by positivity) hlogP3_ge
    have hne : Real.log (T : ℝ) ≠ 0 := hlogT_pos.ne'
    have h2 : ((5001 / 10000 : ℝ) * Real.log (T : ℝ)) / ((4999 / 10000 : ℝ) * Real.log (T : ℝ)) =
        5001 / 4999 := by field_simp [hne]
    linarith
  have hlog_rat : Real.log (Real.log (P3tT : ℝ) / Real.log (P3T : ℝ)) ≤ 5 / 10000 := by
    have h1 := Real.log_le_log (div_pos hlogP3t_pos hlogP3_pos) hrat
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5001 / 4999)
    linarith
  have h15 : 15 / Real.log (P3T : ℝ) ≤ 1 / 10000 := by
    rw [div_le_iff₀ hlogP3_pos]; linarith
  have hmert := mertens_second_upper (by omega : 2 ≤ P3T) h33t
  calc ∑ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime, ((T : ℝ) / (p : ℝ) + 1) :=
        Finset.sum_le_sum hpt
    _ = (T : ℝ) * (∑ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (((Finset.Ioc P3T P3tT).filter Nat.Prime).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ (T : ℝ) * (Real.log (Real.log (P3tT : ℝ) / Real.log (P3T : ℝ)) + 15 / Real.log (P3T : ℝ)) +
        (1 / 10000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmert hT_pos.le
        linarith
    _ ≤ (T : ℝ) * (5 / 10000 + 1 / 10000) + (1 / 10000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          Real.log (Real.log (P3tT : ℝ) / Real.log (P3T : ℝ)) + 15 / Real.log (P3T : ℝ) ≤
            5 / 10000 + 1 / 10000) hT_pos.le
        linarith
    _ ≤ (1 / 1000 : ℝ) * (T : ℝ) := by linarith

/-- Asymptotic bound on the large range `(P2 T, 13 * Q₀ * T]` for Factor 3 (trivial bound +
Mertens + Chebyshev `primesLE_card_le`, total `≤ 415/1000 * T`). -/
@[category API, AMS 11]
private lemma eventually_large_window {Q₀ r₀ : ℕ} (hQ1 : 1 ≤ Q₀) (hr1 : 1 ≤ r₀)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000)
    (hP2_lo_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤
        (⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ))
    (hP2_2000 : ∀ᶠ T : ℕ in Filter.atTop,
      2000 ≤ ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊)
    (h2max_ev : ∀ᶠ T : ℕ in Filter.atTop,
      ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ ≤ 13 * Q₀ * T) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ (13 * Q₀ * T)).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (415 / 1000 : ℝ) * (T : ℝ) := by
  filter_upwards [hP2_lo_ev, hP2_2000, h2max_ev,
    eventually_le_log (max (10000000000 : ℝ)
      (max (1000 * Real.log (13 * (Q₀ : ℝ))) (50000 * (13 * (Q₀ : ℝ))))),
    eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 2)
      (1000 * Real.sqrt (13 * (Q₀ : ℝ))),
    Filter.eventually_ge_atTop 2] with T hP2_lo hP2_ge h2max hlog hsq_dom hT2
  set P2T := ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  set PmaxT := 13 * Q₀ * T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT : (10000000000 : ℝ) ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlogQ : 1000 * Real.log (13 * (Q₀ : ℝ)) ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog)
  have hlog_pi : 50000 * (13 * (Q₀ : ℝ)) ≤ Real.log (T : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog)
  have hP2_pos : (0 : ℝ) < (P2T : ℝ) := by exact_mod_cast (by omega : 0 < P2T)
  have hPmax_ge : 2 ≤ PmaxT := by omega
  have hpt : ∀ p ∈ (Finset.Ioc P2T PmaxT).filter Nat.Prime,
      ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp.2 h; omega
    exact card_badFactorSet_trivial hp.2 (by omega) hpQ hr1 (by omega) ⟨3, by omega⟩
  have hlogP2_ge : (666 / 1000 : ℝ) * Real.log (T : ℝ) ≤ Real.log (P2T : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hP2_lo
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hT_pos, Real.log_pow] at h1
    push_cast at h1
    have hloglog : Real.log (Real.log (T : ℝ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
      rw [Real.log_sqrt hlogT_pos.le] at hsq; linarith
    have hsq : (100000 : ℝ) ≤ Real.sqrt (Real.log (T : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) hlogT_pos.le]; linarith
    have h10sq : 10 * Real.sqrt (Real.log (T : ℝ)) ≤ (1 / 10000 : ℝ) * Real.log (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (Real.log (T : ℝ)))
      rw [Real.mul_self_sqrt hlogT_pos.le] at hmul
      linarith
    linarith
  have hlogPmax_le : Real.log (PmaxT : ℝ) ≤ (1001 / 1000 : ℝ) * Real.log (T : ℝ) := by
    have hcast : (PmaxT : ℝ) = (13 * (Q₀ : ℝ)) * (T : ℝ) := by
      dsimp only [PmaxT]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) hT_pos.ne']
    linarith
  have hlogP2_pos : 0 < Real.log (P2T : ℝ) := by linarith
  have hlogPmax_pos : 0 < Real.log (PmaxT : ℝ) :=
    lt_of_lt_of_le hlogP2_pos (Real.log_le_log hP2_pos (by exact_mod_cast h2max))
  have hrat : Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ) ≤ 1001 / 666 := by
    have h1 : Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ) ≤
        ((1001 / 1000 : ℝ) * Real.log (T : ℝ)) / ((666 / 1000 : ℝ) * Real.log (T : ℝ)) :=
      div_le_div₀ (by positivity) hlogPmax_le (by positivity) hlogP2_ge
    have hne : Real.log (T : ℝ) ≠ 0 := hlogT_pos.ne'
    have h2 : ((1001 / 1000 : ℝ) * Real.log (T : ℝ)) / ((666 / 1000 : ℝ) * Real.log (T : ℝ)) =
        1001 / 666 := by field_simp [hne]
    linarith
  have hlog_rat : Real.log (Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ)) ≤ 41 / 100 := by
    have h1 := Real.log_le_log (div_pos hlogPmax_pos hlogP2_pos) hrat
    have h2 : Real.log (1001 / 666 : ℝ) ≤ 41 / 100 :=
      log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h15 : 15 / Real.log (P2T : ℝ) ≤ 1 / 1000 := by
    rw [div_le_iff₀ hlogP2_pos]; linarith
  have hcard_le : (((Finset.Ioc P2T PmaxT).filter Nat.Prime).card : ℝ) ≤
      (2 / 1000 : ℝ) * (T : ℝ) := by
    have hsub : (Finset.Ioc P2T PmaxT).filter Nat.Prime ⊆ Nat.primesLE PmaxT := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hpi := primesLE_card_le hPmax_ge
    have hc : (((Finset.Ioc P2T PmaxT).filter Nat.Prime).card : ℝ) ≤
        Real.sqrt (PmaxT : ℝ) + 4 * (PmaxT : ℝ) / Real.log (PmaxT : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hpi
    have hPmax_cast : (PmaxT : ℝ) = 13 * (Q₀ : ℝ) * (T : ℝ) := by
      dsimp only [PmaxT]; push_cast; ring
    have hsq_term : Real.sqrt (PmaxT : ℝ) ≤ (1 / 1000 : ℝ) * (T : ℝ) := by
      rw [hPmax_cast, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
      simp only [pow_zero, mul_one] at hsq_dom
      have h1 := mul_le_mul_of_nonneg_right hsq_dom.le (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).le
      rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      linarith
    have hlog_ge_T : Real.log (T : ℝ) ≤ Real.log (PmaxT : ℝ) := by
      apply Real.log_le_log hT_pos
      dsimp only [PmaxT]; exact_mod_cast (by nlinarith : T ≤ 13 * Q₀ * T)
    have hdiv_term : 4 * (PmaxT : ℝ) / Real.log (PmaxT : ℝ) ≤ (1 / 1000 : ℝ) * (T : ℝ) := by
      have h1 : 4 * (PmaxT : ℝ) / Real.log (PmaxT : ℝ) ≤ 4 * (PmaxT : ℝ) / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogT_pos hlog_ge_T
      have h2 : 4 * (PmaxT : ℝ) / Real.log (T : ℝ) ≤ (1 / 1000 : ℝ) * (T : ℝ) := by
        rw [div_le_iff₀ hlogT_pos, hPmax_cast]
        have hmul := mul_le_mul_of_nonneg_right hlog_pi hT_pos.le
        linarith [show (1 / 1000 : ℝ) * (T : ℝ) * Real.log (T : ℝ) = (Real.log (T : ℝ) * (T : ℝ)) / 1000 by ring,
          show 50000 * (13 * (Q₀ : ℝ)) * (T : ℝ) = 50000 * (13 * (Q₀ : ℝ) * (T : ℝ)) by ring,
          show 4 * (13 * (Q₀ : ℝ) * (T : ℝ)) = 4 * (13 * (Q₀ : ℝ) * (T : ℝ)) by ring]
      linarith
    linarith
  have hmert := mertens_second_upper (by omega : 2 ≤ P2T) h2max
  calc ∑ p ∈ (Finset.Ioc P2T PmaxT).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc P2T PmaxT).filter Nat.Prime, ((T : ℝ) / (p : ℝ) + 1) :=
        Finset.sum_le_sum hpt
    _ = (T : ℝ) * (∑ p ∈ (Finset.Ioc P2T PmaxT).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (((Finset.Ioc P2T PmaxT).filter Nat.Prime).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ (T : ℝ) * (Real.log (Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ)) + 15 / Real.log (P2T : ℝ)) +
        (2 / 1000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmert hT_pos.le
        linarith
    _ ≤ (T : ℝ) * (41 / 100 + 1 / 1000) + (2 / 1000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          Real.log (Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ)) + 15 / Real.log (P2T : ℝ) ≤
            41 / 100 + 1 / 1000) hT_pos.le
        linarith
    _ ≤ (415 / 1000 : ℝ) * (T : ℝ) := by linarith

open scoped Classical in
/-- Given concrete thresholds `P₀ ≤ Ph ≤ P6 ≤ P5 ≤ P4 ≤ P3 ≤ P3t ≤ P2 ≤ Pmax` and range bounds
whose total bad-element count is strictly less than `T`, produce a surviving `x ≥ X₀` with
`x % 72 = 7` and `pairN x, pairM x ∈ CentralBinomDvdSet`. Parameterizing over opaque `P₀` and
threshold integers keeps `Finset.Ioc P₀ _` out of kernel/typechecker literal reduction. -/
@[category API, AMS 11]
private lemma exists_good_pair_of_bounds {P₀ Q₀ r₀ X₀ T Ph P6 P5 P4 P3 P3t P2 Pmax : ℕ}
    (hP₀5 : 5 ≤ P₀) (h72Q : 72 ∣ Q₀) (hQ1 : 1 ≤ Q₀) (hrQ : r₀ < Q₀) (hr1 : 1 ≤ r₀)
    (hr72 : r₀ % 72 = 7)
    (havoid : ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ P₀ → ∀ x : ℕ, 1 ≤ x → x % Q₀ = r₀ →
      ¬ p ∣ pairN x ∧ ¬ p ∣ pairM x)
    (hTX : max X₀ 2 ≤ T)
    (h0 : P₀ ≤ Ph) (h1 : Ph ≤ P6) (h2 : P6 ≤ P5) (h3 : P5 ≤ P4)
    (h4 : P4 ≤ P3) (h5 : P3 ≤ P3t) (h6 : P3t ≤ P2) (h7 : P2 ≤ Pmax)
    (hP3t_sq : ∀ p : ℕ, P3t < p → 61 * Q₀ * T < p ^ 2)
    (hPmax_ge : 12 * Q₀ * T ≤ Pmax)
    (hsq_bd : (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
        (p ^ 2 ∣ pairN (Q₀ * t + r₀) ∨ p ^ 2 ∣ pairM (Q₀ * t + r₀)))).card : ℝ) ≤
        (3 / 1000 : ℝ) * (T : ℝ))
    (hH_bd : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P₀ Ph).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (34 / 1000 : ℝ) * (T : ℝ))
    (h6_bd : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc Ph P6).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 6) * (37 / 100 : ℝ) * (T : ℝ))
    (h5_bd : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P6 P5).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 5) * (17 / 100 : ℝ) * (T : ℝ))
    (h4_bd : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P5 P4).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 4) * (20 / 100 : ℝ) * (T : ℝ))
    (h3_bd : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P4 P3).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 3) * (235 / 1000 : ℝ) * (T : ℝ))
    (hst_bd : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P3 P3t).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (1 / 1000 : ℝ) * (T : ℝ))
    (h2_bd : ∑ p ∈ (Finset.Ioc P3t P2).filter Nat.Prime,
        ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (30 / 100 : ℝ) * (T : ℝ))
    (hL_bd : ∑ p ∈ (Finset.Ioc P2 Pmax).filter Nat.Prime,
        ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (415 / 1000 : ℝ) * (T : ℝ)) :
    ∃ x ≥ X₀, x % 72 = 7 ∧
      pairN x ∈ CentralBinomDvdSet ∧ pairM x ∈ CentralBinomDvdSet := by
  have hT2 : 2 ≤ T := le_trans (le_max_right X₀ 2) hTX
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  -- Helper to split a prime-filtered Ioc sum at an intermediate point
  have hsplit_sum : ∀ (a b c : ℕ) (f : ℕ → ℝ), a ≤ b → b ≤ c →
      ∑ p ∈ (Finset.Ioc a c).filter Nat.Prime, f p =
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, f p +
        ∑ p ∈ (Finset.Ioc b c).filter Nat.Prime, f p := by
    intro a b c f hab hbc
    have hunion : (Finset.Ioc a c).filter Nat.Prime =
        (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.Ioc b c).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨ha, hc⟩, hp⟩
        by_cases hpb : p ≤ b
        · exact Or.inl ⟨⟨ha, hpb⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hc⟩, hp⟩
      · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨hb, hc⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc a b).filter Nat.Prime) ((Finset.Ioc b c).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.sum_union hdisj]
  -- Define the union of all bad t ∈ Ico T (2 * T)
  set BadSq := (Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
    (p ^ 2 ∣ pairN (Q₀ * t + r₀) ∨ p ^ 2 ∣ pairM (Q₀ * t + r₀)))
  set Bad4 := (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
    ((Finset.Ioc P₀ P3t).filter Nat.Prime).biUnion (fun p =>
      badFactorSet Q₀ r₀ T i p))
  set Bad3Hi := ((Finset.Ioc P3t Pmax).filter Nat.Prime).biUnion (fun p =>
    badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p)
  set AllBad := (BadSq ∪ Bad4) ∪ Bad3Hi
  have hBad4_card : (Bad4.card : ℝ) ≤
      4 * ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
        ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
        ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) * (T : ℝ) := by
    have hnat : Bad4.card ≤ ∑ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P₀ P3t).filter Nat.Prime, (badFactorSet Q₀ r₀ T i p).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have hR : (Bad4.card : ℝ) ≤ ∑ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P₀ P3t).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) := by
      exact_mod_cast hnat
    have hper : ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc P₀ P3t).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
            ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
            ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) * (T : ℝ) := by
      intro i
      rw [hsplit_sum P₀ Ph P3t _ h0 (by omega),
        hsplit_sum Ph P6 P3t _ h1 (by omega),
        hsplit_sum P6 P5 P3t _ h2 (by omega),
        hsplit_sum P5 P4 P3t _ h3 (by omega),
        hsplit_sum P4 P3 P3t _ h4 h5]
      have := hH_bd i; have := h6_bd i; have := h5_bd i
      have := h4_bd i; have := h3_bd i; have := hst_bd i
      linarith
    calc (Bad4.card : ℝ)
        ≤ ∑ _i : Fin 4,
            ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
              ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
              ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) * (T : ℝ) :=
          hR.trans (Finset.sum_le_sum fun i _ => hper i)
      _ = _ := by simp; ring
  have hBad3Hi_card : (Bad3Hi.card : ℝ) ≤
      ((102 / 199 : ℝ) * (30 / 100) + (415 / 1000 : ℝ)) * (T : ℝ) := by
    have hnat : Bad3Hi.card ≤
        ∑ p ∈ (Finset.Ioc P3t Pmax).filter Nat.Prime,
          (badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card := Finset.card_biUnion_le
    have hR : (Bad3Hi.card : ℝ) ≤
        ∑ p ∈ (Finset.Ioc P3t Pmax).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) := by exact_mod_cast hnat
    rw [hsplit_sum P3t P2 Pmax _ h6 h7] at hR
    linarith
  have hAllBad_lt : AllBad.card < (Finset.Ico T (2 * T)).card := by
    have hcard_ico : (Finset.Ico T (2 * T)).card = T := by rw [Nat.card_Ico]; omega
    rw [hcard_ico]
    have hnat : AllBad.card ≤ BadSq.card + Bad4.card + Bad3Hi.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hR : (AllBad.card : ℝ) ≤ (BadSq.card : ℝ) + (Bad4.card : ℝ) + (Bad3Hi.card : ℝ) := by
      exact_mod_cast hnat
    have hconst : (3 / 1000 : ℝ) +
        4 * ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
          ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
          ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) +
        ((102 / 199 : ℝ) * (30 / 100) + (415 / 1000 : ℝ)) < 1 := by norm_num
    have hsum_le : (AllBad.card : ℝ) ≤
        ((3 / 1000 : ℝ) +
          4 * ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
            ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
            ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) +
          ((102 / 199 : ℝ) * (30 / 100) + (415 / 1000 : ℝ))) * (T : ℝ) := by
      have hmul_sum : (3 / 1000 : ℝ) * (T : ℝ) +
          4 * ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
            ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
            ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) * (T : ℝ) +
          ((102 / 199 : ℝ) * (30 / 100) + (415 / 1000 : ℝ)) * (T : ℝ) =
          ((3 / 1000 : ℝ) +
            4 * ((34 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 6) * (37 / 100) +
              ((102 / 199 : ℝ) ^ 5) * (17 / 100) + ((102 / 199 : ℝ) ^ 4) * (20 / 100) +
              ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) +
            ((102 / 199 : ℝ) * (30 / 100) + (415 / 1000 : ℝ))) * (T : ℝ) := by ring
      linarith
    have hmul_lt := mul_lt_mul_of_pos_right hconst hT_pos
    rw [one_mul] at hmul_lt
    have hstrict : (AllBad.card : ℝ) < (T : ℝ) := lt_of_le_of_lt hsum_le hmul_lt
    exact_mod_cast hstrict
  -- Pick a surviving t ∈ Ico T (2 * T) \ AllBad
  obtain ⟨t, ht_ico, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hAllBad_lt
  have ht_bounds : T ≤ t ∧ t < 2 * T := Finset.mem_Ico.mp ht_ico
  have ht_notSq : t ∉ BadSq := by
    intro h; apply ht_not; exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  have ht_not4 : t ∉ Bad4 := by
    intro h; apply ht_not; exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  have ht_not3Hi : t ∉ Bad3Hi := by
    intro h; apply ht_not; exact Finset.mem_union.mpr (Or.inr h)
  set x := Q₀ * t + r₀
  have hx_ge : X₀ ≤ x := by
    have hTX0 : X₀ ≤ T := le_trans (le_max_left X₀ 2) hTX
    have hQt : T ≤ Q₀ * t := le_trans ht_bounds.1 (Nat.le_mul_of_pos_left t hQ1)
    omega
  have hx1 : 1 ≤ x := by omega
  have hx_modQ : x % Q₀ = r₀ := by
    dsimp only [x]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrQ]
  have hx72 : x % 72 = 7 := by
    have h1 : x % 72 = (x % Q₀) % 72 := (Nat.mod_mod_of_dvd x h72Q).symm
    rw [h1, hx_modQ, hr72]
  have hmod72 := pairM_add_one_mod72 hx1 hx72
  have hx_le_2 : x ≤ 2 * Q₀ * T := by
    have h1 : Q₀ * t + Q₀ ≤ 2 * Q₀ * T := by
      calc Q₀ * t + Q₀ = Q₀ * (t + 1) := by ring
        _ ≤ Q₀ * (2 * T) := Nat.mul_le_mul_left Q₀ ht_bounds.2
        _ = 2 * Q₀ * T := by ring
    omega
  have hP3t_sq' : ∀ p : ℕ, P3t < p → 10 * (3 * x + 1) < p ^ 2 := by
    intro p hp
    have hsqN : 61 * Q₀ * T < p ^ 2 := hP3t_sq p hp
    have hQ2 : 72 ≤ Q₀ := Nat.le_of_dvd (by omega) h72Q
    have hQT : 10 ≤ Q₀ * T := by
      calc 10 ≤ 72 := by norm_num
        _ ≤ Q₀ := hQ2
        _ ≤ Q₀ * T := Nat.le_mul_of_pos_right Q₀ (by omega)
    have h2 : 2 * Q₀ * T = 2 * (Q₀ * T) := by ring
    have h61 : 61 * Q₀ * T = 61 * (Q₀ * T) := by ring
    omega
  have hcarry_of_not_bad : ∀ (i : Fin 4) (p : ℕ), p ∣ linFactor i x →
      t ∉ badFactorSet Q₀ r₀ T i p →
      ∃ j ≥ 1, p ^ j ≤ 2 * ((valFactor i x / p) % p ^ j) := by
    intro i p hdvd hnot
    by_contra hnone
    push Not at hnone
    apply hnot
    simp only [badFactorSet, Finset.mem_filter]
    exact ⟨ht_ico, hdvd, fun j hj => hnone j hj⟩
  have hsqf_NM : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ pairN x ∧ ¬ p ^ 2 ∣ pairM x := by
    intro p hp
    by_cases h2 : p = 2
    · subst h2; exact ⟨by simpa using hmod72.2.2.1, fun h => hmod72.2.2.2.1 (dvd_trans (by decide : 2 ∣ 2 ^ 2) h)⟩
    by_cases h3 : p = 3
    · subst h3
      exact ⟨fun h => hmod72.2.2.2.2.1 (dvd_trans (by decide : 3 ∣ 3 ^ 2) h),
        fun h => hmod72.2.2.2.2.2 (dvd_trans (by decide : 3 ∣ 3 ^ 2) h)⟩
    by_cases hP₀_le : p ≤ P₀
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_cases h4 : p = 4
        · subst h4; exact absurd hp (by decide)
        · omega
      have hav := havoid p hp hp5 hP₀_le x hx1 hx_modQ
      exact ⟨fun h => hav.1 (dvd_trans (dvd_pow_self p (by norm_num)) h),
        fun h => hav.2 (dvd_trans (dvd_pow_self p (by norm_num)) h)⟩
    · have hgt : P₀ < p := by omega
      constructor
      · intro h; apply ht_notSq
        simp only [BadSq, Finset.mem_filter]; exact ⟨ht_ico, p, hp, hgt, Or.inl h⟩
      · intro h; apply ht_notSq
        simp only [BadSq, Finset.mem_filter]; exact ⟨ht_ico, p, hp, hgt, Or.inr h⟩
  refine ⟨x, hx_ge, hx72, ?_, ?_⟩
  · -- pairN x ∈ CentralBinomDvdSet
    have hN2 : 2 ≤ pairN x := by
      unfold pairN
      calc 2 ≤ 1 * (3 * x + 1) := by omega
        _ ≤ (2 * x - 1) * (3 * x + 1) := Nat.mul_le_mul_right _ (by omega)
    apply mem_centralBinomDvdSet_of_exists_carry (by omega) (fun p hp => (hsqf_NM p hp).1)
    intro p hp hdvd
    by_cases h2 : p = 2
    · subst h2; exact exists_carry_two hN2 hdvd
    by_cases h3 : p = 3
    · subst h3; exact absurd hdvd hmod72.2.2.2.2.1
    by_cases hP₀_le : p ≤ P₀
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_cases h4 : p = 4
        · subst h4; exact absurd hp (by decide)
        · omega
      exact absurd hdvd (havoid p hp hp5 hP₀_le x hx1 hx_modQ).1
    · have hgt : P₀ < p := by omega
      rcases hp.dvd_mul.mp hdvd with h2x | h3x
      · by_cases hle : p ≤ P3t
        · have hnot : t ∉ badFactorSet Q₀ r₀ T ⟨1, by omega⟩ p := by
            intro hmem; apply ht_not4
            simp only [Bad4, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨1, by omega⟩, p, ⟨⟨hgt, hle⟩, hp⟩, hmem⟩
          exact hcarry_of_not_bad ⟨1, by omega⟩ p h2x hnot
        · refine ⟨1, le_refl 1, ?_⟩
          simpa using large_prime_auto_pass_2x1 hp (by omega) hx1 h2x (by have := hP3t_sq' p (by omega); omega)
      · by_cases hle : p ≤ P3t
        · have hnot : t ∉ badFactorSet Q₀ r₀ T ⟨2, by omega⟩ p := by
            intro hmem; apply ht_not4
            simp only [Bad4, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨2, by omega⟩, p, ⟨⟨hgt, hle⟩, hp⟩, hmem⟩
          exact hcarry_of_not_bad ⟨2, by omega⟩ p h3x hnot
        · refine ⟨1, le_refl 1, ?_⟩
          simpa using large_prime_auto_pass_3x1 hp (by omega) hx1 h3x (hP3t_sq' p (by omega))
  · -- pairM x ∈ CentralBinomDvdSet
    have hM1 : 1 ≤ pairM x := by
      unfold pairM
      calc 1 ≤ 1 * 1 := by norm_num
        _ ≤ x * (6 * x - 1) := Nat.mul_le_mul hx1 (by omega)
    apply mem_centralBinomDvdSet_of_exists_carry hM1 (fun p hp => (hsqf_NM p hp).2)
    intro p hp hdvd
    by_cases h2 : p = 2
    · subst h2; exact absurd hdvd hmod72.2.2.2.1
    by_cases h3 : p = 3
    · subst h3; exact absurd hdvd hmod72.2.2.2.2.2
    by_cases hP₀_le : p ≤ P₀
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_cases h4 : p = 4
        · subst h4; exact absurd hp (by decide)
        · omega
      exact absurd hdvd (havoid p hp hp5 hP₀_le x hx1 hx_modQ).2
    · have hgt : P₀ < p := by omega
      rcases hp.dvd_mul.mp hdvd with hx_d | h6x
      · by_cases hle : p ≤ P3t
        · have hnot : t ∉ badFactorSet Q₀ r₀ T ⟨0, by omega⟩ p := by
            intro hmem; apply ht_not4
            simp only [Bad4, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨0, by omega⟩, p, ⟨⟨hgt, hle⟩, hp⟩, hmem⟩
          exact hcarry_of_not_bad ⟨0, by omega⟩ p hx_d hnot
        · refine ⟨1, le_refl 1, ?_⟩
          simpa using large_prime_auto_pass_x hp (by omega) hx1 hx_d (by have := hP3t_sq' p (by omega); omega)
      · by_cases hle : p ≤ P3t
        · have hnot : t ∉ badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p := by
            intro hmem; apply ht_not4
            simp only [Bad4, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨3, by omega⟩, p, ⟨⟨hgt, hle⟩, hp⟩, hmem⟩
          exact hcarry_of_not_bad ⟨3, by omega⟩ p h6x hnot
        · have hp_le_max : p ≤ Pmax := by
            have h1 : p ≤ 6 * x - 1 := Nat.le_of_dvd (by omega) h6x
            have h2 : 6 * x - 1 ≤ 6 * x := Nat.sub_le _ _
            have h12 : 6 * (2 * Q₀ * T) = 12 * Q₀ * T := by ring
            omega
          have hnot : t ∉ badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p := by
            intro hmem; apply ht_not3Hi
            simp only [Bad3Hi, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨p, ⟨⟨by omega, hp_le_max⟩, hp⟩, hmem⟩
          exact hcarry_of_not_bad ⟨3, by omega⟩ p h6x hnot

open scoped Classical in
/-- For every `X₀ : ℕ`, there exists `x ≥ X₀` with `x % 72 = 7` such that both
`pairN x = (2x - 1)(3x + 1)` and `pairM x = x(6x - 1) = pairN x + 1` belong to
`CentralBinomDvdSet`. -/
@[category API, AMS 11]
theorem exists_good_pair_ge (X₀ : ℕ) :
    ∃ x ≥ X₀, x % 72 = 7 ∧
      pairN x ∈ CentralBinomDvdSet ∧ pairM x ∈ CentralBinomDvdSet := by
  obtain ⟨Q₀, r₀, h72Q, hQ1, hrQ, hr1, hr72, hQdvd, havoid⟩ :=
    exists_small_prime_avoidance_ap 2000 (by norm_num)
  obtain ⟨M, hM1, hM_spec⟩ := exists_card_range_quad_digitSet_le
  -- Define the 8 threshold functions of T
  let Ph : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let P6 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (2 / 7 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P5 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P4 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (2 / 5 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P3 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P3t : ℕ → ℕ := fun T => ⌊Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ))⌋₊
  let P2 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let Pmax : ℕ → ℕ := fun T => 13 * Q₀ * T
  -- Helper: floor of T^γ / (log T)^4 satisfies both lower T^γ / (log T)^5 and upper T^γ / (log T)^4
  have hfl_bounds : ∀ γ : ℝ, 0 < γ →
      (∀ᶠ T : ℕ in Filter.atTop,
        (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 5 ≤ (⌊(T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ)) ∧
      (∀ᶠ T : ℕ in Filter.atTop,
        (⌊(T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ) ≤ (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4) := by
    intro γ hγ
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_le_log 10, eventually_log_pow_lt_rpow 4 hγ 2] with T hlog hdom
      have hlog_pos : 0 < Real.log (T : ℝ) := by linarith
      have h1 : (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 - 1 <
          (⌊(T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) < (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 := by
        rw [lt_div_iff₀ (by positivity)]; exact hdom
      have h3 : (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 5 ≤
          (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 / 2 := by
        have hrew : (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 / 2 =
            (T : ℝ) ^ γ / (2 * (Real.log (T : ℝ)) ^ 4) := by ring
        rw [hrew]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : 2 * (Real.log (T : ℝ)) ^ 4 ≤ Real.log (T : ℝ) * (Real.log (T : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [show (Real.log (T : ℝ)) ^ 5 = Real.log (T : ℝ) * (Real.log (T : ℝ)) ^ 4 by ring]
      linarith
    · filter_upwards [eventually_le_log 1] with T _
      exact Nat.floor_le (by positivity)
  -- Helper: ordering between floors of T^γ₁ / (log T)^4 and T^γ₂ / (log T)^4
  have hfl_ord : ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ < γ₂ →
      ∀ᶠ T : ℕ in Filter.atTop,
        ⌊(T : ℝ) ^ γ₁ / (Real.log (T : ℝ)) ^ 4⌋₊ ≤ ⌊(T : ℝ) ^ γ₂ / (Real.log (T : ℝ)) ^ 4⌋₊ := by
    intro γ₁ γ₂ hγ₁ hlt
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_le_log 1] with T hT _
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) hlt.le
  -- Check lower/upper bounds for Ph and P3t
  have hPh_lo : ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ) ^ (1 / 5 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (Ph T : ℝ) := by
    filter_upwards [eventually_le_log 10, eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 5) 2] with
      T hlog hdom
    simp only [pow_zero, mul_one] at hdom
    have h1 : (T : ℝ) ^ (1 / 5 : ℝ) - 1 < (Ph T : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (T : ℝ) ^ (1 / 5 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ (1 / 5 : ℝ) / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      calc (2 : ℝ) ≤ 10 ^ 5 := by norm_num
        _ ≤ (Real.log (T : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog 5
    linarith
  have hP3t_lo : ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (P3t T : ℝ) := by
    filter_upwards [eventually_le_log 10, Filter.eventually_ge_atTop 4] with T hlog hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hQ1R : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ1
    have hsq_ge : Real.sqrt (T : ℝ) ≤ Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hsqrt_rpow : Real.sqrt (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hsq2 : (2 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hT_pos.le]; exact_mod_cast hT
    have h1 : Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) - 1 < (P3t T : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ (1 / 2 : ℝ) / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      calc (2 : ℝ) ≤ 10 ^ 5 := by norm_num
        _ ≤ (Real.log (T : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog 5
    linarith
  -- Orderings of all thresholds
  have hord_2000_Ph : ∀ᶠ T : ℕ in Filter.atTop, 2000 ≤ Ph T := by
    filter_upwards [eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 5) 2001] with T hdom
    simp only [pow_zero, mul_one] at hdom
    exact (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have hord_Ph_P6 : ∀ᶠ T : ℕ in Filter.atTop, Ph T ≤ P6 T := by
    filter_upwards [eventually_log_pow_lt_rpow 4 (by norm_num : (0 : ℝ) < 2 / 7 - 1 / 5) 1,
      Filter.eventually_ge_atTop 2, eventually_le_log 1] with T hdom hT _
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    apply Nat.floor_mono
    rw [le_div_iff₀ (by positivity)]
    have h1 : (T : ℝ) ^ (1 / 5 : ℝ) * (Real.log (T : ℝ)) ^ 4 ≤
        (T : ℝ) ^ (1 / 5 : ℝ) * (T : ℝ) ^ (2 / 7 - 1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← Real.rpow_add hT_pos, show (1 / 5 : ℝ) + (2 / 7 - 1 / 5) = 2 / 7 by ring] at h1
    exact h1
  have hord_P6_P5 : ∀ᶠ T : ℕ in Filter.atTop, P6 T ≤ P5 T :=
    hfl_ord (2 / 7) (1 / 3) (by norm_num) (by norm_num)
  have hord_P5_P4 : ∀ᶠ T : ℕ in Filter.atTop, P5 T ≤ P4 T :=
    hfl_ord (1 / 3) (2 / 5) (by norm_num) (by norm_num)
  have hord_P4_P3 : ∀ᶠ T : ℕ in Filter.atTop, P4 T ≤ P3 T :=
    hfl_ord (2 / 5) (1 / 2) (by norm_num) (by norm_num)
  have hord_P3_P3t : ∀ᶠ T : ℕ in Filter.atTop, P3 T ≤ P3t T := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_le_log 2] with T hT hlog
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hQ1R : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ1
    apply Nat.floor_mono
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    calc (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4
        ≤ (T : ℝ) ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
      _ = Real.sqrt (T : ℝ) := by rw [div_one, Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
  have hord_P3t_P2 : ∀ᶠ T : ℕ in Filter.atTop, P3t T ≤ P2 T := by
    filter_upwards [eventually_log_pow_lt_rpow 4 (by norm_num : (0 : ℝ) < 2 / 3 - 1 / 2)
        (Real.sqrt (61 * (Q₀ : ℝ))),
      Filter.eventually_ge_atTop 2, eventually_le_log 1] with T hdom hT _
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    apply Nat.floor_mono
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) = Real.sqrt (61 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
    rw [hsq]
    have h1 : Real.sqrt (61 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) * (Real.log (T : ℝ)) ^ 4 =
        (T : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt (61 * (Q₀ : ℝ)) * (Real.log (T : ℝ)) ^ 4) := by ring
    rw [h1]
    have h2 : (T : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt (61 * (Q₀ : ℝ)) * (Real.log (T : ℝ)) ^ 4) ≤
        (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (2 / 3 - 1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hdom.le (by positivity)
    rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (2 / 3 - 1 / 2) = 2 / 3 by ring] at h2
    exact h2
  have hord_P2_Pmax : ∀ᶠ T : ℕ in Filter.atTop, P2 T ≤ Pmax T := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_le_log 2] with T hT hlog
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have h1 : (P2 T : ℝ) ≤ (T : ℝ) := by
      calc (P2 T : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4 := Nat.floor_le (by positivity)
        _ ≤ (T : ℝ) ^ (2 / 3 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ (2 / 3 : ℝ) := div_one _
        _ ≤ (T : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) (by norm_num)
        _ = (T : ℝ) := Real.rpow_one _
    have h2 : P2 T ≤ T := by exact_mod_cast h1
    dsimp only [Pmax]
    nlinarith
  -- Apply eventually_fourier_window to all 5 Fourier ranges!
  have hF6 : ∀ i : Fin 4, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (Ph T) (P6 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 6) * (37 / 100 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 6).card = 6 := by decide
    have hlog_c : Real.log ((2 / 7 : ℝ) / ((999 / 1000 : ℝ) * (1 / 5))) < 37 / 100 := by
      have h1 : Real.log ((2 / 7 : ℝ) / ((999 / 1000 : ℝ) * (1 / 5))) ≤ 36 / 100 :=
        log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := eventually_fourier_window hr1 hQdvd hM_spec
      (a := Ph) (b := P6) (α := 1 / 5) (β := 2 / 7) (C_log := 37 / 100) (D := 6) (S := Finset.Icc 1 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      hPh_lo (hfl_bounds (2 / 7) (by norm_num)).2 hord_Ph_P6 i
    simpa [hS] using h
  have hF5 : ∀ i : Fin 4, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P6 T) (P5 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 5) * (17 / 100 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 5).card = 5 := by decide
    have hlog_c : Real.log ((1 / 3 : ℝ) / ((999 / 1000 : ℝ) * (2 / 7))) < 17 / 100 := by
      have h1 : Real.log ((1 / 3 : ℝ) / ((999 / 1000 : ℝ) * (2 / 7))) ≤ 16 / 100 :=
        log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := eventually_fourier_window hr1 hQdvd hM_spec
      (a := P6) (b := P5) (α := 2 / 7) (β := 1 / 3) (C_log := 17 / 100) (D := 5) (S := Finset.Icc 1 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (2 / 7) (by norm_num)).1 (hfl_bounds (1 / 3) (by norm_num)).2 hord_P6_P5 i
    simpa [hS] using h
  have hF4 : ∀ i : Fin 4, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P5 T) (P4 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 4) * (20 / 100 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 4).card = 4 := by decide
    have hlog_c : Real.log ((2 / 5 : ℝ) / ((999 / 1000 : ℝ) * (1 / 3))) < 20 / 100 := by
      have h1 : Real.log ((2 / 5 : ℝ) / ((999 / 1000 : ℝ) * (1 / 3))) ≤ 19 / 100 :=
        log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := eventually_fourier_window hr1 hQdvd hM_spec
      (a := P5) (b := P4) (α := 1 / 3) (β := 2 / 5) (C_log := 20 / 100) (D := 4) (S := Finset.Icc 1 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (1 / 3) (by norm_num)).1 (hfl_bounds (2 / 5) (by norm_num)).2 hord_P5_P4 i
    simpa [hS] using h
  have hF3 : ∀ i : Fin 4, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P4 T) (P3 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 3) * (235 / 1000 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 3).card = 3 := by decide
    have hlog_c : Real.log ((1 / 2 : ℝ) / ((999 / 1000 : ℝ) * (2 / 5))) < 235 / 1000 := by
      have h1 : Real.log ((1 / 2 : ℝ) / ((999 / 1000 : ℝ) * (2 / 5))) ≤ 23 / 100 :=
        log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := eventually_fourier_window hr1 hQdvd hM_spec
      (a := P4) (b := P3) (α := 2 / 5) (β := 1 / 2) (C_log := 235 / 1000) (D := 3) (S := Finset.Icc 1 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (2 / 5) (by norm_num)).1 (hfl_bounds (1 / 2) (by norm_num)).2 hord_P4_P3 i
    simpa [hS] using h
  have hF2 : ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (30 / 100 : ℝ) * (T : ℝ) := by
    have hS_sub : ({2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
    have hS_card : ({2} : Finset ℕ).card = 1 := by decide
    have h1not : 1 ∉ ({2} : Finset ℕ) := by decide
    have hlog_c : Real.log ((2 / 3 : ℝ) / ((999 / 1000 : ℝ) * (1 / 2))) < 30 / 100 := by
      have h1 : Real.log ((2 / 3 : ℝ) / ((999 / 1000 : ℝ) * (1 / 2))) ≤ 29 / 100 :=
        log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := eventually_fourier_window hr1 hQdvd hM_spec
      (a := P3t) (b := P2) (α := 1 / 2) (β := 2 / 3) (C_log := 30 / 100) (D := 2) (S := {2})
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS_sub
      (fun h1 => absurd h1 h1not) (by norm_num) (by norm_num) hlog_c
      hP3t_lo (hfl_bounds (2 / 3) (by norm_num)).2 hord_P3t_P2 ⟨3, by omega⟩
    simpa [hS_card] using h
  -- Tiny strip (P3, P3t] (≤ 1/1000 * T per factor)
  have hP3_2000 : ∀ᶠ T : ℕ in Filter.atTop, 2000 ≤ P3 T := by
    filter_upwards [hord_2000_Ph, hord_Ph_P6, hord_P6_P5, hord_P5_P4, hord_P4_P3] with T h0 h1 h2 h3 h4
    omega
  have hP2_2000 : ∀ᶠ T : ℕ in Filter.atTop, 2000 ≤ P2 T := by
    filter_upwards [hP3_2000, hord_P3_P3t, hord_P3t_P2] with T h0 h1 h2
    omega
  have hStrip : ∀ i : Fin 4, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P3 T) (P3t T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (1 / 1000 : ℝ) * (T : ℝ) :=
    fun i => eventually_strip_window hQ1 hr1 hQdvd (hfl_bounds (1 / 2) (by norm_num)).1
      hP3_2000 hord_P3_P3t i
  -- Large range (P2, Pmax] for Factor 3 (≤ 415/1000 * T)
  have hLarge : ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P2 T) (Pmax T)).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (415 / 1000 : ℝ) * (T : ℝ) :=
    eventually_large_window hQ1 hr1 hQdvd (hfl_bounds (2 / 3) (by norm_num)).1
      hP2_2000 hord_P2_Pmax
  -- Bad squares eventually ≤ (3/1000) * T
  have hBadSq_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ 2000 < p ∧
        (p ^ 2 ∣ pairN (Q₀ * t + r₀) ∨ p ^ 2 ∣ pairM (Q₀ * t + r₀)))).card : ℝ) ≤
        (3 / 1000 : ℝ) * (T : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 2)
        (4000 * Real.sqrt (13 * (Q₀ : ℝ)))] with T hT2 hsq_dom
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hbd := card_badSquares_le (P₀ := 2000) (T := T) (by norm_num) hQ1 hr1 hrQ (by omega) hQdvd
    simp only [pow_zero, mul_one] at hsq_dom
    have h1 := mul_le_mul_of_nonneg_right hsq_dom.le (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).le
    rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hsq : Real.sqrt (13 * (Q₀ : ℝ) * (T : ℝ)) = Real.sqrt (13 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
    rw [hsq] at hbd
    linarith
  -- Hensel range eventually ≤ (34/1000) * T per factor
  have hHensel : ∀ i : Fin 4, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc 2000 (Ph T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (34 / 1000 : ℝ) * (T : ℝ) := by
    intro i
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_le_log 300000] with T hT2 hlog
    exact hensel_range_sum_le hr1 hT2 hlog hQdvd i
  -- Combine all asymptotic events to pick a single large T ≥ max X₀ 2
  have hAll_ev : ∀ᶠ T : ℕ in Filter.atTop,
      max X₀ 2 ≤ T ∧
      2000 ≤ Ph T ∧ Ph T ≤ P6 T ∧ P6 T ≤ P5 T ∧ P5 T ≤ P4 T ∧
      P4 T ≤ P3 T ∧ P3 T ≤ P3t T ∧ P3t T ≤ P2 T ∧ P2 T ≤ Pmax T ∧
      (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ 2000 < p ∧
        (p ^ 2 ∣ pairN (Q₀ * t + r₀) ∨ p ^ 2 ∣ pairM (Q₀ * t + r₀)))).card : ℝ) ≤
        (3 / 1000 : ℝ) * (T : ℝ) ∧
      (∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc 2000 (Ph T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (34 / 1000 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc (Ph T) (P6 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 6) * (37 / 100 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc (P6 T) (P5 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 5) * (17 / 100 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc (P5 T) (P4 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 4) * (20 / 100 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc (P4 T) (P3 T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 3) * (235 / 1000 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc (P3 T) (P3t T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (1 / 1000 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (30 / 100 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P2 T) (Pmax T)).filter Nat.Prime,
          ((badFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (415 / 1000 : ℝ) * (T : ℝ)) := by
    have hH_all : ∀ᶠ T : ℕ in Filter.atTop, ∀ i : Fin 4,
        ∑ p ∈ (Finset.Ioc 2000 (Ph T)).filter Nat.Prime, ((badFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (34 / 1000 : ℝ) * (T : ℝ) := Filter.eventually_all.mpr hHensel
    have hF6_all := Filter.eventually_all.mpr hF6
    have hF5_all := Filter.eventually_all.mpr hF5
    have hF4_all := Filter.eventually_all.mpr hF4
    have hF3_all := Filter.eventually_all.mpr hF3
    have hSt_all := Filter.eventually_all.mpr hStrip
    filter_upwards [Filter.eventually_ge_atTop (max X₀ 2), hord_2000_Ph, hord_Ph_P6, hord_P6_P5,
      hord_P5_P4, hord_P4_P3, hord_P3_P3t, hord_P3t_P2, hord_P2_Pmax, hBadSq_ev,
      hH_all, hF6_all, hF5_all, hF4_all, hF3_all, hSt_all, hF2, hLarge] with
      T hTX h0 h1 h2 h3 h4 h5 h6 h7 hsq hH h6' h5' h4' h3' hst h2' hL
    exact ⟨hTX, h0, h1, h2, h3, h4, h5, h6, h7, hsq, hH, h6', h5', h4', h3', hst, h2', hL⟩
  obtain ⟨T, hTX, h0, h1, h2, h3, h4, h5, h6, h7, hsq_bd, hH_bd, h6_bd, h5_bd, h4_bd, h3_bd,
    hst_bd, h2_bd, hL_bd⟩ := hAll_ev.exists
  have hP3t_sq : ∀ p : ℕ, P3t T < p → 61 * Q₀ * T < p ^ 2 := by
    intro p hp
    have hfl : Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)) < (p : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (61 * (Q₀ : ℝ) * (T : ℝ)))
      have hp' : (P3t T : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hsq : 61 * (Q₀ : ℝ) * (T : ℝ) < (p : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hfl (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact_mod_cast hsq
  have hPmax_ge : 12 * Q₀ * T ≤ Pmax T := by dsimp only [Pmax]; nlinarith
  exact exists_good_pair_of_bounds (P₀ := 2000) (by norm_num) h72Q hQ1 hrQ hr1 hr72 havoid
    hTX h0 h1 h2 h3 h4 h5 h6 h7 hP3t_sq hPmax_ge
    hsq_bd hH_bd h6_bd h5_bd h4_bd h3_bd hst_bd h2_bd hL_bd

/-! ### Section 5: Main Unconditional Theorems -/

/-- Unconditional theorem: there exist infinitely many consecutive pairs `(N, N + 1)` both
belonging to the Pomerance–Ford–Konyagin set $\mathcal{A} = \{N \ge 1 \mid N \mid \binom{2N}{N}\}$. -/
@[category research solved, AMS 11]
theorem infinitely_many_consecutive_centralBinomDvd :
    ∀ N₀ : ℕ, ∃ N ≥ N₀, N ∈ CentralBinomDvdSet ∧ N + 1 ∈ CentralBinomDvdSet := by
  intro N₀
  obtain ⟨x, hx, _, hN, hM⟩ := exists_good_pair_ge (max N₀ 1)
  have hx1 : 1 ≤ x := le_trans (le_max_right N₀ 1) hx
  have hxN : N₀ ≤ x := le_trans (le_max_left N₀ 1) hx
  have hN_ge : N₀ ≤ pairN x := by
    unfold pairN
    have h2x : 1 ≤ 2 * x - 1 := by omega
    nlinarith
  exact ⟨pairN x, hN_ge, hN, by rwa [pairN_add_one hx1]⟩

/-- Unconditional theorem: Erdős Problem 389 has infinitely many solutions $k \ge 1$ for $n = 4$. -/
@[category research solved, AMS 11]
theorem erdos389_four_infinitely_many :
    ∀ k₀ : ℕ, ∃ k ≥ k₀, Erdos389Dvd 4 k := by
  intro k₀
  obtain ⟨x, hx, hx72, hN, hM⟩ := exists_good_pair_ge (k₀ + 10)
  have hx1 : 1 ≤ x := by omega
  set M := pairM x
  have hM_ge : k₀ + 10 ≤ M := by
    dsimp only [M]
    unfold pairM
    have h6x : 1 ≤ 6 * x - 1 := by omega
    nlinarith
  have h72 : 72 ∣ M + 1 := (pairM_add_one_mod72 hx1 hx72).1
  refine ⟨M - 3, by omega, ?_⟩
  rw [erdos389Dvd_iff_small_primes_and_consecutive_A (m := 3) (k := M - 3) (by omega) (by omega)]
  refine ⟨erdos389AtPrime_small_of_dvd_72 (Or.inl rfl) (by omega) h72, fun d hd => ?_⟩
  have hd2 : d < 2 := by omega
  interval_cases d
  · have heq : 3 + (M - 3) - 0 = pairM x := by omega
    rw [heq]
    exact centralBinomDvdSet_subset_above 3 hM
  · have heq : 3 + (M - 3) - 1 = pairN x := by have := pairN_add_one hx1; omega
    rw [heq]
    exact centralBinomDvdSet_subset_above 3 hN

/-- Unconditional theorem: Erdős Problem 389 has infinitely many solutions $k \ge 1$ for $n = 5$. -/
@[category research solved, AMS 11]
theorem erdos389_five_infinitely_many :
    ∀ k₀ : ℕ, ∃ k ≥ k₀, Erdos389Dvd 5 k := by
  intro k₀
  obtain ⟨x, hx, hx72, hN, hM⟩ := exists_good_pair_ge (k₀ + 10)
  have hx1 : 1 ≤ x := by omega
  set M := pairM x
  have hM_ge : k₀ + 10 ≤ M := by
    dsimp only [M]
    unfold pairM
    have h6x : 1 ≤ 6 * x - 1 := by omega
    nlinarith
  have h72 : 72 ∣ M + 1 := (pairM_add_one_mod72 hx1 hx72).1
  refine ⟨M - 4, by omega, ?_⟩
  rw [erdos389Dvd_iff_small_primes_and_consecutive_A (m := 4) (k := M - 4) (by omega) (by omega)]
  refine ⟨erdos389AtPrime_small_of_dvd_72 (Or.inr rfl) (by omega) h72, fun d hd => ?_⟩
  have hd2 : d < 2 := by omega
  interval_cases d
  · have heq : 4 + (M - 4) - 0 = pairM x := by omega
    rw [heq]
    exact centralBinomDvdSet_subset_above 4 hM
  · have heq : 4 + (M - 4) - 1 = pairN x := by have := pairN_add_one hx1; omega
    rw [heq]
    exact centralBinomDvdSet_subset_above 4 hN

end Erdos389Proofs
