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

/-!
# General-n Reductions, Necessity of Smooth Runs, and the L = 4 Algebraic Obstruction

*Reference:* [erdosproblems.com/389](https://www.erdosproblems.com/389)

This module connects the consecutive-run characterization of Erdős Problem #389 directly to the
official statement `Erdos389.erdos_389` and formalizes the sharp structural obstructions to
extending the polynomial-splitting method past $L = 3$:

1. **Congruence-free general reductions (Section 1):**
   * `erdos_389_of_arbitrarily_long_runs_in_A`: if $\mathcal{A} = \{N \ge 1 \mid N \mid \binom{2N}{N}\}$
     contains a run of $L$ consecutive integers for every $L$ — with **no congruence hypothesis** —
     then `Erdos389.erdos_389` holds! (A run of length $m + D(m) + \lceil m/2 \rceil$ automatically
     contains a sub-window hitting $M \equiv -1 \pmod{D(m)}$.)
   * `erdos_389_infinitely_many_of_infinitely_many_runs_in_A`: infinitely many runs of every length
     in $\mathcal{A}$ imply infinitely many solutions $k \ge 1$ for every $n \ge 1$.
   * `erdos_389_of_arbitrarily_long_runs_in_A_above`: same congruence-free reduction for
     $\mathcal{A}_m$.
   * `erdos_389_of_inductive_run_step`: starting from our unconditional $L = 3$ theorem
     `infinitely_many_consecutive_triple_centralBinomDvd`, isolates the exact inductive step
     $L \to L + 1$ ($L \ge 3$) that would imply `Erdos389.erdos_389`.
   * `erdos_389_one_through_seven_infinitely_many`: unified unconditional infinitude against the
     exact `389.lean` predicate for all $1 \le n \le 7$.

2. **Necessity of consecutive $\sqrt{2N}$-smooth runs (Section 2):**
   * `centralBinomDvdSet_prime_sq_le`: every $N \in \mathcal{A}$ is $\sqrt{2N}$-smooth
     ($p \mid N \implies p^2 \le 2N$).
   * `erdos_389_iff_forall_m_goodRun`: exact equivalence between `Erdos389.erdos_389` and
     consecutive runs in $\mathcal{A}_m$ with small-prime compatibility for every $m \ge 2$.
   * `erdos_389_implies_consecutive_sqrt_smooth_runs`: any proof of `Erdos389.erdos_389` (by any
     family of $k$) necessarily yields arbitrarily long consecutive runs of $\sqrt{2M}$-smooth
     integers (for primes $p > 2L$).

3. **Sharp algebraic obstruction at $L = 4$ (Section 3):**
   * `no_four_squares_in_ap`: Fermat's theorem (proved via Euler's infinite descent) that no four
     distinct integer squares can form an arithmetic progression.
   * `no_four_consecutive_split_quadratics`: no non-constant integer quadratic $Ax^2 + Bx + C$
     splits into linear factors over $\mathbb{Q}$ at four consecutive shifts, proving that $L = 3$
     (`Erdos389Triples.lean`) is the exact theoretical ceiling of 1-variable quadratic splitting.
-/

@[expose] public section

namespace Erdos389Proofs

/-! ### Section 1: Congruence-Free General Reductions to `Erdos389.erdos_389` -/

/-- Pigeonhole congruence lemma: among any `D ≥ 1` consecutive integers starting at `a`,
there is an element `M` satisfying `D ∣ M + 1`. -/
@[category API, AMS 11]
private lemma exists_dvd_succ_in_block {D : ℕ} (hD : 1 ≤ D) (a : ℕ) :
    ∃ r < D, D ∣ (a + r) + 1 := by
  set rem := (a + 1) % D
  have hrem_lt : rem < D := Nat.mod_lt (a + 1) (by omega)
  by_cases h0 : rem = 0
  · refine ⟨0, by omega, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (by simpa [rem] using h0)
  · refine ⟨D - rem, by omega, ?_⟩
    have hdiv := Nat.div_add_mod (a + 1) D
    refine ⟨(a + 1) / D + 1, ?_⟩
    have hrem_def : (a + 1) % D = rem := rfl
    have hmul : D * ((a + 1) / D + 1) = D * ((a + 1) / D) + D := by ring
    omega

/-- **Congruence-free general reduction for $\mathcal{A}_m$:** if for every $m \ge 2$ and every
$L \ge 1$ there exists a run of $L$ consecutive elements in `CentralBinomDvdAbove m`, then
`Erdos389.erdos_389` holds for all $n \ge 1$. -/
@[category research solved, AMS 11]
theorem erdos_389_of_arbitrarily_long_runs_in_A_above
    (h : ∀ m ≥ 2, ∀ L : ℕ, ∃ N ≥ 1, ∀ j < L, N + j ∈ CentralBinomDvdAbove m) :
    ∀ n ≥ 1, ∃ k ≥ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact ⟨1, le_refl 1, erdos389_one 1⟩
    · exact erdos389_two_infinitely_many 1
  · set m := n - 1
    have hm2 : 2 ≤ m := by omega
    have hnm : m + 1 = n := by omega
    obtain ⟨D, hD1, hD⟩ := exists_modulus_small_primes m
    set L0 := (m + 1) / 2
    obtain ⟨N, hN1, hrun⟩ := h m hm2 (m + L0 + D)
    obtain ⟨r, hrD, hDr⟩ := exists_dvd_succ_in_block hD1 (N + m + L0)
    set M := N + m + L0 + r
    have hMm : m < M := by omega
    have hk1 : 1 ≤ M - m := by omega
    refine ⟨M - m, hk1, ?_⟩
    rw [← hnm]
    change Erdos389Dvd (m + 1) (M - m)
    rw [erdos389Dvd_iff_small_primes_and_consecutive_A hm2 hk1]
    refine ⟨hD M hMm hDr, fun d hd => ?_⟩
    have hd_lt : d < L0 := by omega
    have hidx : m + (M - m) - d = N + (m + L0 + r - d) := by omega
    rw [hidx]
    exact hrun (m + L0 + r - d) (by omega)

/-- **Congruence-free general reduction for $\mathcal{A}$:** if the Pomerance–Ford–Konyagin set
`CentralBinomDvdSet` contains a run of $L$ consecutive integers for every $L$ (with **no**
congruence condition), then the official `Erdos389.erdos_389` holds for every $n \ge 1$. -/
@[category research solved, AMS 11]
theorem erdos_389_of_arbitrarily_long_runs_in_A
    (h : ∀ L : ℕ, ∃ N ≥ 1, ∀ j < L, N + j ∈ CentralBinomDvdSet) :
    ∀ n ≥ 1, ∃ k ≥ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  apply erdos_389_of_arbitrarily_long_runs_in_A_above
  intro m _ L
  obtain ⟨N, hN1, hrun⟩ := h L
  exact ⟨N, hN1, fun j hj => centralBinomDvdSet_subset_above m (hrun j hj)⟩

/-- **Congruence-free infinitude reduction for $\mathcal{A}$:** if `CentralBinomDvdSet` contains
infinitely many consecutive $L$-runs for every $L$, then Erdős Problem #389 has infinitely many
solutions $k \ge 1$ for every $n \ge 1$. -/
@[category research solved, AMS 11]
theorem erdos_389_infinitely_many_of_infinitely_many_runs_in_A
    (h : ∀ L : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn k₀
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact ⟨max k₀ 1, le_refl _, erdos389_one (max k₀ 1)⟩
    · exact erdos389_two_infinitely_many (max k₀ 1)
  · set m := n - 1
    have hm2 : 2 ≤ m := by omega
    have hnm : m + 1 = n := by omega
    obtain ⟨D, hD1, hD⟩ := exists_modulus_small_primes m
    set L0 := (m + 1) / 2
    obtain ⟨N, hN_ge, hrun⟩ := h (m + L0 + D) (max k₀ 1 + 1)
    obtain ⟨r, hrD, hDr⟩ := exists_dvd_succ_in_block hD1 (N + m + L0)
    set M := N + m + L0 + r
    have hMm : m < M := by omega
    have hk_ge : max k₀ 1 ≤ M - m := by omega
    have hk1 : 1 ≤ M - m := le_trans (le_max_right k₀ 1) hk_ge
    refine ⟨M - m, hk_ge, ?_⟩
    rw [← hnm]
    change Erdos389Dvd (m + 1) (M - m)
    rw [erdos389Dvd_iff_small_primes_and_consecutive_A hm2 hk1]
    refine ⟨hD M hMm hDr, fun d hd => ?_⟩
    have hd_lt : d < L0 := by omega
    have hidx : m + (M - m) - d = N + (m + L0 + r - d) := by omega
    rw [hidx]
    exact centralBinomDvdSet_subset_above m (hrun (m + L0 + r - d) (by omega))

/-- **Isolated inductive step from $L = 3$:** starting from our unconditional base case
`infinitely_many_consecutive_triple_centralBinomDvd` ($L = 3$), any inductive step lifting
infinitely many $L$-runs in $\mathcal{A}$ to $(L + 1)$-runs ($L \ge 3$) implies infinitely many
solutions to `Erdos389.erdos_389` for every $n \ge 1$. -/
@[category research solved, AMS 11]
theorem erdos_389_of_inductive_run_step
    (hstep : ∀ L ≥ 3,
      (∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet) →
      (∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L + 1, N + j ∈ CentralBinomDvdSet)) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  have hbase : ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < 3, N + j ∈ CentralBinomDvdSet := by
    intro N₀
    obtain ⟨N, hN, h0, h1, h2⟩ := infinitely_many_consecutive_triple_centralBinomDvd N₀
    refine ⟨N, hN, fun j hj => ?_⟩
    interval_cases j
    · simpa using h0
    · exact h1
    · exact h2
  have hall_ge3 : ∀ L : ℕ, 3 ≤ L → ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => exact hbase
    | succ r hr ih => exact hstep r hr ih
  apply erdos_389_infinitely_many_of_infinitely_many_runs_in_A
  intro L N₀
  obtain ⟨N, hN, hrun⟩ := hall_ge3 (max L 3) (le_max_right L 3) N₀
  exact ⟨N, hN, fun j hj => hrun j (lt_of_lt_of_le hj (le_max_left L 3))⟩

/-- Unified unconditional infinitude theorem directly against the exact `389.lean` predicate
for all $1 \le n \le 7$. -/
@[category research solved, AMS 11]
theorem erdos_389_one_through_seven_infinitely_many :
    ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn1 hn7 k₀
  interval_cases n
  · exact ⟨max k₀ 1, le_refl _, erdos389_one (max k₀ 1)⟩
  · exact erdos389_two_infinitely_many (max k₀ 1)
  · exact erdos389_three_infinitely_many (max k₀ 1)
  · exact erdos_389_four_infinitely_many_explicit (max k₀ 1)
  · exact erdos_389_five_infinitely_many_explicit (max k₀ 1)
  · exact erdos_389_six_infinitely_many_explicit (max k₀ 1)
  · exact erdos_389_seven_infinitely_many_explicit (max k₀ 1)

/-! ### Section 2: Exact Characterization and Necessity of Consecutive Smooth Runs -/

/-- Every element $N \in \mathcal{A}$ is $\sqrt{2N}$-smooth: if $p$ is prime and $p \mid N$,
then $p^2 \le 2N$. -/
@[category API, AMS 11]
theorem centralBinomDvdSet_prime_sq_le {N p : ℕ} (hN : N ∈ CentralBinomDvdSet)
    (hp : p.Prime) (hpN : p ∣ N) : p ^ 2 ≤ 2 * N := by
  have hN1 : 1 ≤ N := hN.1
  have hdvd : N ∣ (2 * N).choose N := hN.2
  by_contra hlt
  push Not at hlt
  have hvp_ge : 1 ≤ N.factorization p := by
    have h0 : N.factorization p ≠ 0 := by
      rw [Finsupp.mem_support_iff.symm, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩
    omega
  have hchoose_pos : 0 < (2 * N).choose N := Nat.choose_pos (by omega)
  have hle_fac : N.factorization p ≤ ((2 * N).choose N).factorization p :=
    (Nat.factorization_le_iff_dvd (by omega) hchoose_pos.ne').mpr hdvd p
  -- Compute v_p(C(2N, N)) = v_p((2N)!) - 2 v_p(N!) = 0 when 2N < p^2 and p ∣ N
  have hfact_eq : (2 * N).choose N * (Nat.factorial N * Nat.factorial N) = Nat.factorial (2 * N) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial N N
    simpa [two_mul, mul_assoc] using h
  have hpos_fac : Nat.factorial N ≠ 0 := (Nat.factorial_pos _).ne'
  have hfac_add : ((2 * N).choose N).factorization p + 2 * (Nat.factorial N).factorization p =
      (Nat.factorial (2 * N)).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hfact_eq
    rw [Nat.factorization_mul hchoose_pos.ne' (mul_ne_zero hpos_fac hpos_fac),
      Nat.factorization_mul hpos_fac hpos_fac, Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hlog2 : Nat.log p (2 * N) < 2 := Nat.log_lt_of_lt_pow (by omega) hlt
  have hlog1 : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hv2N : (Nat.factorial (2 * N)).factorization p = (2 * N) / p := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2) hlog2]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [hIco]
  have hvN : (Nat.factorial N).factorization p = N / p := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2) hlog1]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [hIco]
  obtain ⟨q, rfl⟩ := hpN
  have hdiv1 : p * q / p = q := Nat.mul_div_right q hp.pos
  have hdiv2 : 2 * (p * q) / p = 2 * q := by
    rw [show 2 * (p * q) = p * (2 * q) by ring, Nat.mul_div_right _ hp.pos]
  rw [hv2N, hvN, hdiv1, hdiv2] at hfac_add
  omega

/-- Exact equivalence between the official `Erdos389.erdos_389` statement and the existence of
small-prime-compatible consecutive runs in `CentralBinomDvdAbove m` for every $m \ge 2$. -/
@[category research solved, AMS 11]
theorem erdos_389_iff_forall_m_goodRun :
    (∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)) ↔
      ∀ m ≥ 2, ∃ M > m,
        (∀ p : ℕ, p.Prime → p ≤ m → Erdos389AtPrime m (M - m) p) ∧
        (∀ d < (m + 1) / 2, M - d ∈ CentralBinomDvdAbove m) := by
  constructor
  · intro h m hm
    obtain ⟨k, hk1, hdvd⟩ := h (m + 1) (by omega)
    have hdvd' : Erdos389Dvd (m + 1) k := hdvd
    rw [erdos389Dvd_iff_small_primes_and_consecutive_A hm hk1] at hdvd'
    refine ⟨m + k, by omega, ?_, ?_⟩
    · simpa [Nat.add_sub_cancel_left] using hdvd'.1
    · intro d hd
      exact hdvd'.2 d (by omega)
  · intro h n hn
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · exact ⟨1, le_refl 1, erdos389_one 1⟩
      · exact erdos389_two_infinitely_many 1
    · set m := n - 1
      have hm2 : 2 ≤ m := by omega
      have hnm : m + 1 = n := by omega
      obtain ⟨M, hMm, hsmall, hrun⟩ := h m hm2
      refine ⟨M - m, by omega, ?_⟩
      rw [← hnm]
      change Erdos389Dvd (m + 1) (M - m)
      rw [erdos389Dvd_iff_small_primes_and_consecutive_A hm2 (by omega)]
      refine ⟨hsmall, fun d hd => ?_⟩
      have heq : m + (M - m) - d = M - d := by omega
      rw [heq]
      exact hrun d (by omega)

/-- **Necessity of consecutive $\sqrt{2N}$-smooth runs:** ANY proof of `Erdos389.erdos_389`
(regardless of construction or family of $k$) necessarily produces, for every $L \ge 1$, a run of
$L$ consecutive integers $N, N + 1, \dots, N + L - 1$ whose prime divisors $> 2L$ all satisfy
$p^2 \le 2(N + L)$. Thus no non-consecutive pattern can bypass consecutive smooth runs. -/
@[category research solved, AMS 11]
theorem erdos_389_implies_consecutive_sqrt_smooth_runs
    (h : ∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)) :
    ∀ L ≥ 1, ∃ N ≥ 1, ∀ j < L, ∀ p : ℕ, p.Prime → 2 * L < p → p ∣ N + j →
      p ^ 2 ≤ 2 * (N + L) := by
  intro L hL
  obtain ⟨k, hk1, hdvd⟩ := h (2 * L + 1) (by omega)
  have hdvd' : Erdos389Dvd (2 * L + 1) k := hdvd
  set M := 2 * L + k
  set N := M - (L - 1)
  have hN1 : 1 ≤ N := by omega
  refine ⟨N, hN1, fun j hj p hp hp2L hpdvd => ?_⟩
  set d := (L - 1) - j
  have hd2 : 2 * d < 2 * L := by omega
  have hNd : N + j = 2 * L + k - d := by omega
  rw [hNd] at hpdvd
  by_contra hlt
  push Not at hlt
  have hsq : 2 * L + 2 * k < p ^ 2 := by omega
  exact not_dvd_of_erdos389Dvd_of_sq_gt hdvd' hp (by omega) hsq hd2 hpdvd

/-! ### Section 3: Sharp Algebraic Obstruction at $L = 4$ (Fermat's 4-Squares-in-AP Theorem) -/

/-- Factoring `x * y = u * v` for coprime positive integers produces four pairwise coprime
positive integers `g₁, g₂, g₃, g₄` with `x = g₁*g₂`, `y = g₃*g₄`, `u = g₁*g₃`, `v = g₂*g₄`. -/
@[category API, AMS 11]
private lemma nat_mul_eq_mul_coprime {x y u v : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (_hv : 0 < v)
    (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v) (heq : x * y = u * v) :
    ∃ g₁ g₂ g₃ g₄ : ℕ, 0 < g₁ ∧ 0 < g₂ ∧ 0 < g₃ ∧ 0 < g₄ ∧
      x = g₁ * g₂ ∧ y = g₃ * g₄ ∧ u = g₁ * g₃ ∧ v = g₂ * g₄ ∧
      Nat.Coprime g₁ g₂ ∧ Nat.Coprime g₁ g₃ ∧ Nat.Coprime g₁ g₄ ∧
      Nat.Coprime g₂ g₃ ∧ Nat.Coprime g₂ g₄ ∧ Nat.Coprime g₃ g₄ := by
  set g₁ := Nat.gcd x u
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left u hx
  have hg₁x : g₁ ∣ x := Nat.gcd_dvd_left x u
  have hg₁u : g₁ ∣ u := Nat.gcd_dvd_right x u
  set g₂ := x / g₁
  set g₃ := u / g₁
  have hx_eq : x = g₁ * g₂ := (Nat.mul_div_cancel' hg₁x).symm
  have hu_eq : u = g₁ * g₃ := (Nat.mul_div_cancel' hg₁u).symm
  have hg₂_pos : 0 < g₂ := by
    rcases Nat.eq_zero_or_pos g₂ with h0 | hpos
    · rw [h0, mul_zero] at hx_eq; omega
    · exact hpos
  have hg₃_pos : 0 < g₃ := by
    rcases Nat.eq_zero_or_pos g₃ with h0 | hpos
    · rw [h0, mul_zero] at hu_eq; omega
    · exact hpos
  have hcop23 : Nat.Coprime g₂ g₃ := Nat.coprime_div_gcd_div_gcd hg₁_pos
  have hmul23 : g₂ * y = g₃ * v := by
    have h1 : g₁ * (g₂ * y) = g₁ * (g₃ * v) := by
      calc g₁ * (g₂ * y) = (g₁ * g₂) * y := by ring
        _ = x * y := by rw [← hx_eq]
        _ = u * v := heq
        _ = (g₁ * g₃) * v := by rw [hu_eq]
        _ = g₁ * (g₃ * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg₁_pos h1
  have hg₃y : g₃ ∣ y := hcop23.symm.dvd_of_dvd_mul_left ⟨v, by linarith⟩
  set g₄ := y / g₃
  have hy_eq : y = g₃ * g₄ := (Nat.mul_div_cancel' hg₃y).symm
  have hg₄_pos : 0 < g₄ := by
    rcases Nat.eq_zero_or_pos g₄ with h0 | hpos
    · rw [h0, mul_zero] at hy_eq; omega
    · exact hpos
  have hv_eq : v = g₂ * g₄ := by
    have h1 : g₃ * v = g₃ * (g₂ * g₄) := by
      calc g₃ * v = g₂ * y := hmul23.symm
        _ = g₂ * (g₃ * g₄) := by rw [hy_eq]
        _ = g₃ * (g₂ * g₄) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg₃_pos h1
  have hcop12 : Nat.Coprime g₁ g₂ := by
    rw [hu_eq, hv_eq] at huv
    exact (Nat.coprime_mul_iff_left.mp huv).1 |> Nat.coprime_mul_iff_right.mp |>.1
  have hcop13 : Nat.Coprime g₁ g₃ := by
    rw [hx_eq, hy_eq] at hxy
    exact (Nat.coprime_mul_iff_left.mp hxy).1 |> Nat.coprime_mul_iff_right.mp |>.1
  have hcop14 : Nat.Coprime g₁ g₄ := by
    rw [hx_eq, hy_eq] at hxy
    exact (Nat.coprime_mul_iff_left.mp hxy).1 |> Nat.coprime_mul_iff_right.mp |>.2
  have hcop24 : Nat.Coprime g₂ g₄ := by
    rw [hx_eq, hy_eq] at hxy
    exact (Nat.coprime_mul_iff_left.mp hxy).2 |> Nat.coprime_mul_iff_right.mp |>.2
  have hcop34 : Nat.Coprime g₃ g₄ := by
    rw [hu_eq, hv_eq] at huv
    exact (Nat.coprime_mul_iff_left.mp huv).2 |> Nat.coprime_mul_iff_right.mp |>.2
  exact ⟨g₁, g₂, g₃, g₄, hg₁_pos, hg₂_pos, hg₃_pos, hg₄_pos,
    hx_eq, hy_eq, hu_eq, hv_eq, hcop12, hcop13, hcop14, hcop23, hcop24, hcop34⟩

/-- Helper: if `Nat.Coprime a b` and `b < a`, then `Nat.Coprime (a^2 - b^2) (a * b)`. -/
@[category API, AMS 11]
private lemma coprime_sq_sub_mul {a b : ℕ} (hcop : Nat.Coprime a b) (hba : b < a) :
    Nat.Coprime (a ^ 2 - b ^ 2) (a * b) := by
  have hba2 : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba.le 2
  rw [Nat.coprime_mul_iff_right]
  refine ⟨?_, ?_⟩
  · apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqa : q ∣ a := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
    have hqsub : q ∣ a ^ 2 - b ^ 2 := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
    have hqa2 : q ∣ a ^ 2 := dvd_trans hqa (dvd_pow_self a (by norm_num))
    have hqb2 : q ∣ b ^ 2 := by
      have : a ^ 2 = (a ^ 2 - b ^ 2) + b ^ 2 := (Nat.sub_add_cancel hba2).symm
      exact (Nat.dvd_add_right hqsub).mp (this ▸ hqa2)
    have hqb : q ∣ b := hq.dvd_of_dvd_pow hqb2
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
  · apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqb : q ∣ b := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
    have hqsub : q ∣ a ^ 2 - b ^ 2 := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
    have hqb2 : q ∣ b ^ 2 := dvd_trans hqb (dvd_pow_self b (by norm_num))
    have hqa2 : q ∣ a ^ 2 := by
      have : a ^ 2 = (a ^ 2 - b ^ 2) + b ^ 2 := (Nat.sub_add_cancel hba2).symm
      rw [this]; exact dvd_add hqsub hqb2
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa2
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)

/-- Descent step from Euler's intermediate system `p^2 - q^2 = 2 * r * s`, `r^2 - s^2 = p * q`
(with `p, q` odd, `r + s` odd, pairwise coprime, `q < p`, `s < r`) to a strictly smaller
4-term arithmetic progression of squares `(A^2, B^2, C^2, D^2)` with `max A D ≤ r + s`. -/
@[category API, AMS 11]
private lemma descent_from_euler_system {p q r s : ℕ}
    (hq : 0 < q) (hqp : q < p) (hs : 0 < s) (hsr : s < r)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hrs_odd : (r + s) % 2 = 1)
    (hcop_pq : Nat.Coprime p q) (hcop_rs : Nat.Coprime r s)
    (heq1 : p ^ 2 - q ^ 2 = 2 * r * s) (heq2 : r ^ 2 - s ^ 2 = p * q) :
    ∃ A B C D : ℕ, A ^ 2 + C ^ 2 = 2 * B ^ 2 ∧ B ^ 2 + D ^ 2 = 2 * C ^ 2 ∧
      A ≠ B ∧ max A D ≤ r + s := by
  have hrs_cop : Nat.Coprime (r + s) (r - s) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨w, hw, hwdvd⟩ := Nat.exists_prime_and_dvd hne
    have hw1 : w ∣ r + s := dvd_trans hwdvd (Nat.gcd_dvd_left _ _)
    have hw2 : w ∣ r - s := dvd_trans hwdvd (Nat.gcd_dvd_right _ _)
    have hw_ne2 : w ≠ 2 := by
      intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hw1; omega
    have hw2r : w ∣ 2 * r := by
      have : 2 * r = (r + s) + (r - s) := by omega
      rw [this]; exact dvd_add hw1 hw2
    have hw2s : w ∣ 2 * s := by
      rw [show 2 * s = (r + s) - (r - s) by omega]
      exact Nat.dvd_sub hw1 hw2
    have hwr : w ∣ r := (hw.dvd_mul.mp hw2r).resolve_left fun h2 =>
      hw_ne2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp h2)
    have hws : w ∣ s := (hw.dvd_mul.mp hw2s).resolve_left fun h2 =>
      hw_ne2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp h2)
    exact hw.not_dvd_one (hcop_rs.gcd_eq_one ▸ Nat.dvd_gcd hwr hws)
  have hprod : (r + s) * (r - s) = p * q := by
    rw [← heq2]
    zify [hsr.le, Nat.pow_le_pow_left hsr.le 2]
    ring
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hAB, hCD, hAC, hBD, _, _, hcopAD, hcopBC, _, _⟩ :=
    nat_mul_eq_mul_coprime (by omega) (by omega) (by omega) hq hrs_cop hcop_pq hprod
  -- 2 * (p^2 - q^2) = 4 * r * s = (r+s)^2 - (r-s)^2 => A^2 * (2*C^2 - B^2) = D^2 * (2*B^2 - C^2)
  have hkeyZ : (A : ℤ) ^ 2 * (2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2) =
      (D : ℤ) ^ 2 * (2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2) := by
    have h1 : 2 * ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) = ((r + s : ℕ) : ℤ) ^ 2 - ((r - s : ℕ) : ℤ) ^ 2 := by
      have h1' : ((p ^ 2 - q ^ 2 : ℕ) : ℤ) = (2 * r * s : ℕ) := by exact_mod_cast heq1
      rw [Nat.cast_sub (Nat.pow_le_pow_left hqp.le 2)] at h1'
      rw [Nat.cast_add, Nat.cast_sub hsr.le]; push_cast at h1' ⊢; linarith
    have hpZ : (p : ℤ) = (A : ℤ) * (C : ℤ) := by exact_mod_cast hAC
    have hqZ : (q : ℤ) = (B : ℤ) * (D : ℤ) := by exact_mod_cast hBD
    have hABZ : ((r + s : ℕ) : ℤ) = (A : ℤ) * (B : ℤ) := by exact_mod_cast hAB
    have hCDZ : ((r - s : ℕ) : ℤ) = (C : ℤ) * (D : ℤ) := by exact_mod_cast hCD
    rw [hpZ, hqZ, hABZ, hCDZ] at h1
    linarith
  -- Both 2*C^2 - B^2 and 2*B^2 - C^2 must be positive!
  have hpos_both : 0 < 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 ∧ 0 < 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 := by
    have hA2 : (0 : ℤ) < (A : ℤ) ^ 2 := by positivity
    have hD2 : (0 : ℤ) < (D : ℤ) ^ 2 := by positivity
    have hB2 : (0 : ℤ) < (B : ℤ) ^ 2 := by positivity
    have hC2 : (0 : ℤ) < (C : ℤ) ^ 2 := by positivity
    set U : ℤ := 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2
    set V : ℤ := 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2
    have hUV : (A : ℤ) ^ 2 * U = (D : ℤ) ^ 2 * V := hkeyZ
    have h3B : 2 * V + U = 3 * (B : ℤ) ^ 2 := by dsimp only [U, V]; ring
    have hUpos : 0 < U := by
      by_contra hUle
      push Not at hUle
      have hAU : (A : ℤ) ^ 2 * U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA2.le hUle
      have hDV : (D : ℤ) ^ 2 * V ≤ 0 := hUV ▸ hAU
      have hVle : V ≤ 0 := nonpos_of_mul_nonpos_right hDV hD2
      linarith
    have hVpos : 0 < V := by
      have hAU : 0 < (A : ℤ) ^ 2 * U := mul_pos hA2 hUpos
      have hDV : 0 < (D : ℤ) ^ 2 * V := hUV ▸ hAU
      exact pos_of_mul_pos_right hDV hD2.le
    exact ⟨hUpos, hVpos⟩
  have hB2_le : B ^ 2 < 2 * C ^ 2 := by
    have : (B : ℤ) ^ 2 < 2 * (C : ℤ) ^ 2 := by linarith [hpos_both.1]
    exact_mod_cast this
  have hC2_le : C ^ 2 < 2 * B ^ 2 := by
    have : (C : ℤ) ^ 2 < 2 * (B : ℤ) ^ 2 := by linarith [hpos_both.2]
    exact_mod_cast this
  have hkeyN : A ^ 2 * (2 * C ^ 2 - B ^ 2) = D ^ 2 * (2 * B ^ 2 - C ^ 2) := by
    zify [hB2_le.le, hC2_le.le]; exact hkeyZ
  have hcopA2D2 : Nat.Coprime (A ^ 2) (D ^ 2) := (hcopAD.pow_left 2).pow_right 2
  have hA2_dvd : A ^ 2 ∣ 2 * B ^ 2 - C ^ 2 :=
    hcopA2D2.dvd_of_dvd_mul_left ⟨2 * C ^ 2 - B ^ 2, hkeyN.symm⟩
  obtain ⟨k, hk_eq⟩ := hA2_dvd
  have hk_eq2 : 2 * C ^ 2 - B ^ 2 = D ^ 2 * k := by
    have h1 : A ^ 2 * (2 * C ^ 2 - B ^ 2) = A ^ 2 * (D ^ 2 * k) := by
      calc A ^ 2 * (2 * C ^ 2 - B ^ 2) = D ^ 2 * (2 * B ^ 2 - C ^ 2) := hkeyN
        _ = D ^ 2 * (A ^ 2 * k) := by rw [hk_eq]
        _ = A ^ 2 * (D ^ 2 * k) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hA 2) h1
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk_eq; omega
    · exact hpos
  have hk_dvd3 : k ∣ 3 := by
    have hk_3B2 : k ∣ 3 * B ^ 2 := by
      refine ⟨2 * A ^ 2 + D ^ 2, ?_⟩
      have h1 : 2 * (2 * B ^ 2 - C ^ 2) + (2 * C ^ 2 - B ^ 2) = 3 * B ^ 2 := by
        zify [hB2_le.le, hC2_le.le]; ring
      rw [hk_eq, hk_eq2] at h1; linarith
    have hk_3C2 : k ∣ 3 * C ^ 2 := by
      refine ⟨A ^ 2 + 2 * D ^ 2, ?_⟩
      have h1 : (2 * B ^ 2 - C ^ 2) + 2 * (2 * C ^ 2 - B ^ 2) = 3 * C ^ 2 := by
        zify [hB2_le.le, hC2_le.le]; ring
      rw [hk_eq, hk_eq2] at h1; linarith
    have hgcd : Nat.gcd (3 * B ^ 2) (3 * C ^ 2) = 3 := by
      rw [Nat.gcd_mul_left, ((hcopBC.pow_left 2).pow_right 2).gcd_eq_one, mul_one]
    rw [← hgcd]; exact Nat.dvd_gcd hk_3B2 hk_3C2
  have hk_eq1 : k = 1 := by
    have hk_le3 : k ≤ 3 := Nat.le_of_dvd (by norm_num) hk_dvd3
    interval_cases k
    · rfl
    · exfalso; norm_num at hk_dvd3
    · exfalso
      -- 3 ∣ 2*B^2 - C^2 implies 3 ∣ B and 3 ∣ C, contradicting Nat.Coprime B C!
      have hmod3 : (2 * B ^ 2 - C ^ 2) % 3 = 0 := by rw [hk_eq]; omega
      have h3BC : 3 ∣ B ∧ 3 ∣ C := by
        have h2B : (2 * (B % 3) ^ 2) % 3 = ((C % 3) ^ 2) % 3 := by
          have hadd : (2 * B ^ 2 - C ^ 2) + C ^ 2 = 2 * B ^ 2 := Nat.sub_add_cancel hC2_le.le
          have hm : (2 * B ^ 2) % 3 = (C ^ 2) % 3 := by omega
          have hBsq : (2 * B ^ 2) % 3 = (2 * (B % 3) ^ 2) % 3 := by
            rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod]
          have hCsq : (C ^ 2) % 3 = ((C % 3) ^ 2) % 3 := Nat.pow_mod C 2 3
          omega
        have hB3 : B % 3 < 3 := Nat.mod_lt B (by norm_num)
        have hC3 : C % 3 < 3 := Nat.mod_lt C (by norm_num)
        have hzero : B % 3 = 0 ∧ C % 3 = 0 := by
          generalize B % 3 = b3 at h2B hB3
          generalize C % 3 = c3 at h2B hC3
          interval_cases b3 <;> interval_cases c3 <;> simp_all
        exact ⟨Nat.dvd_of_mod_eq_zero hzero.1, Nat.dvd_of_mod_eq_zero hzero.2⟩
      have h31 : 3 ∣ 1 := hcopBC.gcd_eq_one ▸ Nat.dvd_gcd h3BC.1 h3BC.2
      norm_num at h31
  rw [hk_eq1, mul_one] at hk_eq hk_eq2
  have hAP1 : A ^ 2 + C ^ 2 = 2 * B ^ 2 := by
    have := Nat.sub_add_cancel hC2_le.le; linarith
  have hAP2 : B ^ 2 + D ^ 2 = 2 * C ^ 2 := by
    have := Nat.sub_add_cancel hB2_le.le; linarith
  have hne : A ≠ B := by
    intro hAB_eq
    subst hAB_eq
    have hCA : C ^ 2 = A ^ 2 := by linarith
    have hDA : D ^ 2 = A ^ 2 := by linarith
    have hCeq : C = A := by
      by_contra hneC
      rcases lt_or_gt_of_ne hneC with hlt | hgt
      · exact absurd hCA (Nat.pow_lt_pow_left hlt (by norm_num : 2 ≠ 0)).ne
      · exact absurd hCA.symm (Nat.pow_lt_pow_left hgt (by norm_num : 2 ≠ 0)).ne
    have hDeq : D = A := by
      by_contra hneD
      rcases lt_or_gt_of_ne hneD with hlt | hgt
      · exact absurd hDA (Nat.pow_lt_pow_left hlt (by norm_num : 2 ≠ 0)).ne
      · exact absurd hDA.symm (Nat.pow_lt_pow_left hgt (by norm_num : 2 ≠ 0)).ne
    rw [hCeq] at hAC; rw [hDeq] at hBD
    omega
  have hA_le : A ≤ r + s := by rw [hAB]; exact Nat.le_mul_of_pos_right A hB
  have hD_le : D ≤ r + s := by
    calc D ≤ C * D := Nat.le_mul_of_pos_left D hC
      _ = r - s := hCD.symm
      _ ≤ r + s := by omega
  exact ⟨A, B, C, D, hAP1, hAP2, hne, max_le hA_le hD_le⟩

/-- Descent step from an ordered odd pairwise-coprime 4-term AP of squares
`a₁ < b₁ < c₁ < d₁` to a strictly smaller non-constant 4-term AP `(A^2, B^2, C^2, D^2)`
with `max A D < d₁`. -/
@[category API, AMS 11]
private lemma descent_from_odd_coprime_ap {a₁ b₁ c₁ d₁ : ℕ}
    (hab : a₁ < b₁) (hbc : b₁ < c₁) (hcd : c₁ < d₁)
    (ha_odd : a₁ % 2 = 1) (hb_odd : b₁ % 2 = 1) (hc_odd : c₁ % 2 = 1) (hd_odd : d₁ % 2 = 1)
    (hcop_ac : Nat.Coprime a₁ c₁) (hcop_bd : Nat.Coprime b₁ d₁)
    (h1' : a₁ ^ 2 + c₁ ^ 2 = 2 * b₁ ^ 2) (h2' : b₁ ^ 2 + d₁ ^ 2 = 2 * c₁ ^ 2) :
    ∃ A B C D : ℕ, A ^ 2 + C ^ 2 = 2 * B ^ 2 ∧ B ^ 2 + D ^ 2 = 2 * C ^ 2 ∧
      A ≠ B ∧ max A D < d₁ := by
  set x := (c₁ + a₁) / 2
  set y := (c₁ - a₁) / 2
  set u := (d₁ + b₁) / 2
  set v := (d₁ - b₁) / 2
  have hxy_sum : x + y = c₁ := by omega
  have hxy_sub : x - y = a₁ := by omega
  have huv_sum : u + v = d₁ := by omega
  have huv_sub : u - v = b₁ := by omega
  have hxy_gt : y < x := by omega
  have huv_gt : v < u := by omega
  have hy_pos : 0 < y := by omega
  have hv_pos : 0 < v := by omega
  have hcop_xy : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hqx : q ∣ x := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqy : q ∣ y := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqc : q ∣ c₁ := hxy_sum ▸ dvd_add hqx hqy
    have hqa : q ∣ a₁ := hxy_sub ▸ Nat.dvd_sub hqx hqy
    exact hq.not_dvd_one (hcop_ac.gcd_eq_one ▸ Nat.dvd_gcd hqa hqc)
  have hcop_uv : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hqu : q ∣ u := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqv : q ∣ v := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqd1 : q ∣ d₁ := huv_sum ▸ dvd_add hqu hqv
    have hqb1 : q ∣ b₁ := huv_sub ▸ Nat.dvd_sub hqu hqv
    exact hq.not_dvd_one (hcop_bd.gcd_eq_one ▸ Nat.dvd_gcd hqb1 hqd1)
  have hxy_sq : x ^ 2 + y ^ 2 = b₁ ^ 2 := by
    have h1 : (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by zify [hxy_gt.le]; ring
    rw [hxy_sum, hxy_sub] at h1; linarith
  have hxy_eq_uv : x * y = u * v := by
    have h1 : 4 * (x * y) = c₁ ^ 2 - a₁ ^ 2 := by
      zify [hxy_gt.le, Nat.pow_le_pow_left (by omega : a₁ ≤ c₁) 2]
      have hcZ : (c₁ : ℤ) = (x : ℤ) + (y : ℤ) := by exact_mod_cast hxy_sum.symm
      have haZ : (a₁ : ℤ) = (x : ℤ) - (y : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hxy_sub
        rw [Nat.cast_sub hxy_gt.le] at this; exact this.symm
      rw [hcZ, haZ]; ring
    have h2 : 4 * (u * v) = d₁ ^ 2 - b₁ ^ 2 := by
      zify [huv_gt.le, Nat.pow_le_pow_left (by omega : b₁ ≤ d₁) 2]
      have hdZ : (d₁ : ℤ) = (u : ℤ) + (v : ℤ) := by exact_mod_cast huv_sum.symm
      have hbZ : (b₁ : ℤ) = (u : ℤ) - (v : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) huv_sub
        rw [Nat.cast_sub huv_gt.le] at this; exact this.symm
      rw [hdZ, hbZ]; ring
    have h3 : c₁ ^ 2 - a₁ ^ 2 = d₁ ^ 2 - b₁ ^ 2 := by
      have ha2 : a₁ ^ 2 ≤ c₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hb2 : b₁ ^ 2 ≤ d₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    omega
  obtain ⟨g₁, g₂, g₃, g₄, hg₁, hg₂, hg₃, hg₄, hx_eq, hy_eq, hu_eq, hv_eq,
    _, _, hcop14, hcop23, _, _⟩ :=
    nat_mul_eq_mul_coprime (by omega) hy_pos (by omega) hv_pos hcop_xy hcop_uv hxy_eq_uv
  have hg14 : g₄ < g₁ := by
    have h1 : g₃ * g₄ < g₁ * g₂ := by rw [← hx_eq, ← hy_eq]; exact hxy_gt
    have h2 : g₂ * g₄ < g₁ * g₃ := by rw [← hu_eq, ← hv_eq]; exact huv_gt
    have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h3 : g₄ ^ 2 * (g₂ * g₃) < g₁ ^ 2 * (g₂ * g₃) := by
      have hl : g₄ ^ 2 * (g₂ * g₃) = (g₃ * g₄) * (g₂ * g₄) := by ring
      have hr : g₁ ^ 2 * (g₂ * g₃) = (g₁ * g₂) * (g₁ * g₃) := by ring
      rw [hl, hr]; exact hmul
    have h4 : g₄ ^ 2 < g₁ ^ 2 := Nat.lt_of_mul_lt_mul_right h3
    by_contra hle; push Not at hle
    exact not_le.mpr h4 (Nat.pow_le_pow_left hle 2)
  have hfact_Z : ((g₁ : ℤ) ^ 2 - (g₄ : ℤ) ^ 2) * ((g₃ : ℤ) ^ 2 - (g₂ : ℤ) ^ 2) =
      2 * (g₁ : ℤ) * (g₂ : ℤ) * (g₃ : ℤ) * (g₄ : ℤ) := by
    have hb1 : (b₁ : ℤ) = (g₁ : ℤ) * (g₃ : ℤ) - (g₂ : ℤ) * (g₄ : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) huv_sub
      rw [Nat.cast_sub huv_gt.le, hu_eq, hv_eq] at this; push_cast at this; exact this.symm
    have hb2 : (b₁ : ℤ) ^ 2 = (g₁ : ℤ) ^ 2 * (g₂ : ℤ) ^ 2 + (g₃ : ℤ) ^ 2 * (g₄ : ℤ) ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ℤ) hxy_sq
      rw [hx_eq, hy_eq] at this; push_cast at this; linarith
    rw [hb1] at hb2; linarith
  have hg23 : g₂ < g₃ := by
    have h1 : (0 : ℤ) < (g₁ : ℤ) ^ 2 - (g₄ : ℤ) ^ 2 := by
      have hsq : g₄ ^ 2 < g₁ ^ 2 := Nat.pow_lt_pow_left hg14 (by norm_num)
      have hsqZ : ((g₄ : ℤ) ^ 2) < ((g₁ : ℤ) ^ 2) := by exact_mod_cast hsq
      linarith
    have h2 : (0 : ℤ) < 2 * (g₁ : ℤ) * (g₂ : ℤ) * (g₃ : ℤ) * (g₄ : ℤ) := by positivity
    have h3 : (0 : ℤ) < (g₃ : ℤ) ^ 2 - (g₂ : ℤ) ^ 2 :=
      pos_of_mul_pos_right (hfact_Z.symm ▸ h2) h1.le
    have h4 : g₂ ^ 2 < g₃ ^ 2 := by exact_mod_cast (by linarith : (g₂ : ℤ) ^ 2 < (g₃ : ℤ) ^ 2)
    by_contra hle; push Not at hle
    exact not_le.mpr h4 (Nat.pow_le_pow_left hle 2)
  have hfact_N : (g₁ ^ 2 - g₄ ^ 2) * (g₃ ^ 2 - g₂ ^ 2) = 2 * (g₁ * g₄) * (g₂ * g₃) := by
    zify [Nat.pow_le_pow_left hg14.le 2, Nat.pow_le_pow_left hg23.le 2]; linarith
  have hdvd14 : g₁ * g₄ ∣ g₃ ^ 2 - g₂ ^ 2 :=
    (coprime_sq_sub_mul hcop14 hg14).symm.dvd_of_dvd_mul_left ⟨2 * (g₂ * g₃), by linarith⟩
  have hdvd23 : g₂ * g₃ ∣ g₁ ^ 2 - g₄ ^ 2 := by
    rw [mul_comm g₂ g₃]
    exact (coprime_sq_sub_mul hcop23.symm hg23).symm.dvd_of_dvd_mul_right
      ⟨2 * (g₁ * g₄), by rw [hfact_N]; ring⟩
  obtain ⟨k₁, hk₁⟩ := hdvd23
  obtain ⟨k₂, hk₂⟩ := hdvd14
  have hk12 : k₁ * k₂ = 2 := by
    have h1 : (g₁ * g₄ * (g₂ * g₃)) * (k₁ * k₂) = (g₁ * g₄ * (g₂ * g₃)) * 2 := by
      calc (g₁ * g₄ * (g₂ * g₃)) * (k₁ * k₂)
          = (g₂ * g₃ * k₁) * (g₁ * g₄ * k₂) := by ring
        _ = (g₁ ^ 2 - g₄ ^ 2) * (g₃ ^ 2 - g₂ ^ 2) := by rw [← hk₁, ← hk₂]
        _ = (g₁ * g₄ * (g₂ * g₃)) * 2 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hpar_xy : (g₁ * g₂ + g₃ * g₄) % 2 = 1 := by rw [← hx_eq, ← hy_eq, hxy_sum]; exact hc_odd
  have hlt_d1 : g₁ + g₄ < d₁ ∧ g₃ + g₂ < d₁ := by
    have hd_eq : d₁ = g₁ * g₃ + g₂ * g₄ := by rw [← hu_eq, ← hv_eq, huv_sum]
    have hg1_ge2 : 2 ≤ g₁ := by omega
    have hg3_ge2 : 2 ≤ g₃ := by omega
    constructor
    · have h1 : 2 * g₁ ≤ g₁ * g₃ := by rw [mul_comm 2 g₁]; exact Nat.mul_le_mul_left g₁ hg3_ge2
      have h2 : g₄ ≤ g₂ * g₄ := Nat.le_mul_of_pos_left g₄ hg₂
      omega
    · have h1 : 2 * g₃ ≤ g₁ * g₃ := Nat.mul_le_mul_right g₃ hg1_ge2
      have h2 : g₂ ≤ g₂ * g₄ := Nat.le_mul_of_pos_right g₂ hg₄
      omega
  have hk1_cases : (k₁ = 2 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 2) := by
    have hk1_le : k₁ ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨k₂, hk12.symm⟩
    have hk1_pos : 0 < k₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hk12)
    interval_cases k₁
    · right; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
  rcases hk1_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hg14_even : (g₁ ^ 2 - g₄ ^ 2) % 2 = 0 := by rw [hk₁]; omega
    have hodd14 : g₁ % 2 = 1 ∧ g₄ % 2 = 1 := by
      have hpar14 : g₁ % 2 = g₄ % 2 := by
        have h1 := Nat.sub_add_cancel (Nat.pow_le_pow_left hg14.le 2)
        have h2 : (g₁ ^ 2) % 2 = (g₄ ^ 2) % 2 := by omega
        rw [Nat.pow_mod g₁, Nat.pow_mod g₄] at h2
        have hlt1 : g₁ % 2 < 2 := Nat.mod_lt g₁ (by norm_num)
        have hlt4 : g₄ % 2 < 2 := Nat.mod_lt g₄ (by norm_num)
        generalize g₁ % 2 = a2 at h2 hlt1; generalize g₄ % 2 = b2 at h2 hlt4
        interval_cases a2 <;> interval_cases b2 <;> simp_all
      by_contra hnot
      have h21 : g₁ % 2 = 0 := by omega
      have h24 : g₄ % 2 = 0 := by omega
      exact Nat.prime_two.not_dvd_one (hcop14.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h21) (Nat.dvd_of_mod_eq_zero h24))
    have hodd32 : (g₃ + g₂) % 2 = 1 := by
      have hm1 : (g₁ * g₂) % 2 = g₂ % 2 := by rw [Nat.mul_mod, hodd14.1]; omega
      have hm2 : (g₃ * g₄) % 2 = g₃ % 2 := by rw [Nat.mul_mod, hodd14.2]; omega
      omega
    obtain ⟨A, B, C, D, hAP1, hAP2, hneAB, hmax⟩ := descent_from_euler_system
      hg₄ hg14 hg₂ hg23 hodd14.1 hodd14.2 hodd32 hcop14 hcop23.symm
      (by rw [hk₁]; ring) (by rw [hk₂]; ring)
    exact ⟨A, B, C, D, hAP1, hAP2, hneAB, lt_of_le_of_lt hmax hlt_d1.2⟩
  · have hg32_even : (g₃ ^ 2 - g₂ ^ 2) % 2 = 0 := by rw [hk₂]; omega
    have hodd32 : g₃ % 2 = 1 ∧ g₂ % 2 = 1 := by
      have hpar32 : g₃ % 2 = g₂ % 2 := by
        have h1 := Nat.sub_add_cancel (Nat.pow_le_pow_left hg23.le 2)
        have h2 : (g₃ ^ 2) % 2 = (g₂ ^ 2) % 2 := by omega
        rw [Nat.pow_mod g₃, Nat.pow_mod g₂] at h2
        have hlt3 : g₃ % 2 < 2 := Nat.mod_lt g₃ (by norm_num)
        have hlt2 : g₂ % 2 < 2 := Nat.mod_lt g₂ (by norm_num)
        generalize g₃ % 2 = a2 at h2 hlt3; generalize g₂ % 2 = b2 at h2 hlt2
        interval_cases a2 <;> interval_cases b2 <;> simp_all
      by_contra hnot
      have h23 : g₃ % 2 = 0 := by omega
      have h22 : g₂ % 2 = 0 := by omega
      exact Nat.prime_two.not_dvd_one (hcop23.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h22) (Nat.dvd_of_mod_eq_zero h23))
    have hodd14 : (g₁ + g₄) % 2 = 1 := by
      have hm1 : (g₁ * g₂) % 2 = g₁ % 2 := by rw [Nat.mul_mod, hodd32.2]; omega
      have hm2 : (g₃ * g₄) % 2 = g₄ % 2 := by rw [Nat.mul_mod, hodd32.1]; omega
      omega
    obtain ⟨A, B, C, D, hAP1, hAP2, hneAB, hmax⟩ := descent_from_euler_system
      hg₂ hg23 hg₄ hg14 hodd32.1 hodd32.2 hodd14 hcop23.symm hcop14
      (by rw [hk₂]; ring) (by rw [hk₁]; ring)
    exact ⟨A, B, C, D, hAP1, hAP2, hneAB, lt_of_le_of_lt hmax hlt_d1.1⟩

/-- **Fermat's Theorem on Four Squares in Arithmetic Progression (Euler 1780):** no four
integer squares can form a non-constant arithmetic progression. -/
@[category research solved, AMS 11]
theorem no_four_squares_in_ap (a b c d : ℤ)
    (h1 : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h2 : b ^ 2 + d ^ 2 = 2 * c ^ 2) :
    a ^ 2 = b ^ 2 := by
  by_contra hne
  -- Clean strong induction on M = max a₀ d₀
  have hmain : ∀ M : ℕ, ∀ a₀ b₀ c₀ d₀ : ℕ, max a₀ d₀ ≤ M →
      a₀ ^ 2 + c₀ ^ 2 = 2 * b₀ ^ 2 → b₀ ^ 2 + d₀ ^ 2 = 2 * c₀ ^ 2 → a₀ ≠ b₀ → False := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro a₀ b₀ c₀ d₀ hM h1N h2N hneN
      -- Orient so a < b < c < d
      have horient : ∃ a₁ b₁ c₁ d₁ : ℕ, a₁ < b₁ ∧ b₁ < c₁ ∧ c₁ < d₁ ∧ d₁ ≤ M ∧
          a₁ ^ 2 + c₁ ^ 2 = 2 * b₁ ^ 2 ∧ b₁ ^ 2 + d₁ ^ 2 = 2 * c₁ ^ 2 := by
        rcases lt_or_gt_of_ne hneN with hab | hba
        · have hab2 : a₀ ^ 2 < b₀ ^ 2 := Nat.pow_lt_pow_left hab (by norm_num)
          have hbc2 : b₀ ^ 2 < c₀ ^ 2 := by omega
          have hcd2 : c₀ ^ 2 < d₀ ^ 2 := by omega
          have hbc : b₀ < c₀ := by
            by_contra hle; push Not at hle; exact not_le.mpr hbc2 (Nat.pow_le_pow_left hle 2)
          have hcd : c₀ < d₀ := by
            by_contra hle; push Not at hle; exact not_le.mpr hcd2 (Nat.pow_le_pow_left hle 2)
          exact ⟨a₀, b₀, c₀, d₀, hab, hbc, hcd, le_trans (le_max_right a₀ d₀) hM, h1N, h2N⟩
        · have hba2 : b₀ ^ 2 < a₀ ^ 2 := Nat.pow_lt_pow_left hba (by norm_num)
          have hcb2 : c₀ ^ 2 < b₀ ^ 2 := by omega
          have hdc2 : d₀ ^ 2 < c₀ ^ 2 := by omega
          have hcb : c₀ < b₀ := by
            by_contra hle; push Not at hle; exact not_le.mpr hcb2 (Nat.pow_le_pow_left hle 2)
          have hdc : d₀ < c₀ := by
            by_contra hle; push Not at hle; exact not_le.mpr hdc2 (Nat.pow_le_pow_left hle 2)
          exact ⟨d₀, c₀, b₀, a₀, hdc, hcb, hba, le_trans (le_max_left a₀ d₀) hM,
            by linarith, by linarith⟩
      obtain ⟨a₁, b₁, c₁, d₁, hab, hbc, hcd, hdM, h1', h2'⟩ := horient
      -- Divide out g = gcd(a₁, gcd(b₁, gcd(c₁, d₁)))
      set g := Nat.gcd a₁ (Nat.gcd b₁ (Nat.gcd c₁ d₁))
      have hg_pos : 0 < g := by
        have hd_pos : 0 < d₁ := by omega
        have hcd_pos : 0 < Nat.gcd c₁ d₁ := Nat.gcd_pos_of_pos_right c₁ hd_pos
        have hbcd_pos : 0 < Nat.gcd b₁ (Nat.gcd c₁ d₁) := Nat.gcd_pos_of_pos_right b₁ hcd_pos
        exact Nat.gcd_pos_of_pos_right a₁ hbcd_pos
      by_cases hg1 : 1 < g
      · have hga : g ∣ a₁ := Nat.gcd_dvd_left _ _
        have hgb : g ∣ b₁ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hgc : g ∣ c₁ := dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have hgd : g ∣ d₁ := dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        have hd_lt : d₁ / g < M := by
          have : d₁ / g < d₁ := Nat.div_lt_self (by omega) hg1
          omega
        have ha_eq := Nat.mul_div_cancel' hga
        have hb_eq := Nat.mul_div_cancel' hgb
        have hc_eq := Nat.mul_div_cancel' hgc
        have hd_eq := Nat.mul_div_cancel' hgd
        have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
        have h1d : (a₁ / g) ^ 2 + (c₁ / g) ^ 2 = 2 * (b₁ / g) ^ 2 := by
          apply Nat.eq_of_mul_eq_mul_left hg2_pos
          calc g ^ 2 * ((a₁ / g) ^ 2 + (c₁ / g) ^ 2)
              = (g * (a₁ / g)) ^ 2 + (g * (c₁ / g)) ^ 2 := by ring
            _ = a₁ ^ 2 + c₁ ^ 2 := by rw [ha_eq, hc_eq]
            _ = 2 * b₁ ^ 2 := h1'
            _ = 2 * (g * (b₁ / g)) ^ 2 := by rw [hb_eq]
            _ = g ^ 2 * (2 * (b₁ / g) ^ 2) := by ring
        have h2d : (b₁ / g) ^ 2 + (d₁ / g) ^ 2 = 2 * (c₁ / g) ^ 2 := by
          apply Nat.eq_of_mul_eq_mul_left hg2_pos
          calc g ^ 2 * ((b₁ / g) ^ 2 + (d₁ / g) ^ 2)
              = (g * (b₁ / g)) ^ 2 + (g * (d₁ / g)) ^ 2 := by ring
            _ = b₁ ^ 2 + d₁ ^ 2 := by rw [hb_eq, hd_eq]
            _ = 2 * c₁ ^ 2 := h2'
            _ = 2 * (g * (c₁ / g)) ^ 2 := by rw [hc_eq]
            _ = g ^ 2 * (2 * (c₁ / g) ^ 2) := by ring
        have hne_d : a₁ / g ≠ b₁ / g := fun heq => by rw [heq] at ha_eq; omega
        have hmax_le : max (a₁ / g) (d₁ / g) ≤ d₁ / g :=
          max_le (Nat.div_le_div_right (by omega)) (le_refl _)
        exact ih (d₁ / g) hd_lt (a₁ / g) (b₁ / g) (c₁ / g) (d₁ / g) hmax_le h1d h2d hne_d
      -- Now g = 1, so a₁, b₁, c₁, d₁ have gcd 1, hence are all odd and pairwise coprime
      have hg_eq1 : g = 1 := by omega
      have hnot_all_dvd : ∀ q : ℕ, q.Prime → ¬ (q ∣ a₁ ∧ q ∣ b₁ ∧ q ∣ c₁ ∧ q ∣ d₁) := by
        rintro q hq ⟨haq, hbq, hcq, hdq⟩
        have hqg : q ∣ g := Nat.dvd_gcd haq (Nat.dvd_gcd hbq (Nat.dvd_gcd hcq hdq))
        rw [hg_eq1] at hqg
        exact hq.not_dvd_one hqg
      have ha_odd : a₁ % 2 = 1 := by
        by_contra hne2
        have ha2 : a₁ % 2 = 0 := by omega
        have hc2 : c₁ % 2 = 0 := by
          have : (a₁ ^ 2 + c₁ ^ 2) % 2 = 0 := by rw [h1']; omega
          have h1 : (a₁ ^ 2) % 2 = 0 := by rw [Nat.pow_mod, ha2]
          have h2 : (c₁ ^ 2) % 2 = 0 := by omega
          rw [Nat.pow_mod] at h2
          have : c₁ % 2 < 2 := Nat.mod_lt c₁ (by norm_num)
          interval_cases (c₁ % 2) <;> simp_all
        have hb2 : b₁ % 2 = 0 := by
          have h4a : 4 ∣ a₁ ^ 2 := by
            obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha2; exact ⟨k ^ 2, by ring⟩
          have h4c : 4 ∣ c₁ ^ 2 := by
            obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hc2; exact ⟨k ^ 2, by ring⟩
          have h4b : 4 ∣ 2 * b₁ ^ 2 := by rw [← h1']; exact dvd_add h4a h4c
          have h2b2 : 2 ∣ b₁ ^ 2 := by obtain ⟨k, hk⟩ := h4b; exact ⟨k, by omega⟩
          exact Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow h2b2)
        have hd2 : d₁ % 2 = 0 := by
          have : (b₁ ^ 2 + d₁ ^ 2) % 2 = 0 := by rw [h2']; omega
          have h1 : (b₁ ^ 2) % 2 = 0 := by rw [Nat.pow_mod, hb2]
          have h2 : (d₁ ^ 2) % 2 = 0 := by omega
          rw [Nat.pow_mod] at h2
          have : d₁ % 2 < 2 := Nat.mod_lt d₁ (by norm_num)
          interval_cases (d₁ % 2) <;> simp_all
        exact hnot_all_dvd 2 Nat.prime_two
          ⟨Nat.dvd_of_mod_eq_zero ha2, Nat.dvd_of_mod_eq_zero hb2,
            Nat.dvd_of_mod_eq_zero hc2, Nat.dvd_of_mod_eq_zero hd2⟩
      have hc_odd : c₁ % 2 = 1 := by
        have : (a₁ ^ 2 + c₁ ^ 2) % 2 = 0 := by rw [h1']; omega
        have h1 : (a₁ ^ 2) % 2 = 1 := by rw [Nat.pow_mod, ha_odd]
        have h2 : (c₁ ^ 2) % 2 = 1 := by omega
        rw [Nat.pow_mod] at h2
        have : c₁ % 2 < 2 := Nat.mod_lt c₁ (by norm_num)
        interval_cases (c₁ % 2) <;> simp_all
      have hb_odd : b₁ % 2 = 1 := by
        by_contra hne2
        have hb2 : b₁ % 2 = 0 := by omega
        have hd2 : d₁ % 2 = 0 := by
          have : (b₁ ^ 2 + d₁ ^ 2) % 2 = 0 := by rw [h2']; omega
          have h1 : (b₁ ^ 2) % 2 = 0 := by rw [Nat.pow_mod, hb2]
          have h2 : (d₁ ^ 2) % 2 = 0 := by omega
          rw [Nat.pow_mod] at h2
          have : d₁ % 2 < 2 := Nat.mod_lt d₁ (by norm_num)
          interval_cases (d₁ % 2) <;> simp_all
        have h4b : 4 ∣ b₁ ^ 2 := by obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hb2; exact ⟨k ^ 2, by ring⟩
        have h4d : 4 ∣ d₁ ^ 2 := by obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hd2; exact ⟨k ^ 2, by ring⟩
        have h4c : 4 ∣ 2 * c₁ ^ 2 := by rw [← h2']; exact dvd_add h4b h4d
        have h2c2 : 2 ∣ c₁ ^ 2 := by obtain ⟨k, hk⟩ := h4c; exact ⟨k, by omega⟩
        have hc2 := Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow h2c2)
        omega
      have hd_odd : d₁ % 2 = 1 := by
        have : (b₁ ^ 2 + d₁ ^ 2) % 2 = 0 := by rw [h2']; omega
        have h1 : (b₁ ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hb_odd]
        have h2 : (d₁ ^ 2) % 2 = 1 := by omega
        rw [Nat.pow_mod] at h2
        have : d₁ % 2 < 2 := Nat.mod_lt d₁ (by norm_num)
        interval_cases (d₁ % 2) <;> simp_all
      have hcop_ac : Nat.Coprime a₁ c₁ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hqa : q ∣ a₁ := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
        have hqc : q ∣ c₁ := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
        have hq_ne2 : q ≠ 2 := fun h2 => by subst h2; have := Nat.mod_eq_zero_of_dvd hqa; omega
        have hq2b : q ∣ 2 * b₁ ^ 2 := by
          rw [← h1']; exact dvd_add (dvd_trans hqa (dvd_pow_self a₁ (by norm_num)))
            (dvd_trans hqc (dvd_pow_self c₁ (by norm_num)))
        have hqb : q ∣ b₁ := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq2b).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
        have hqd2 : q ∣ d₁ ^ 2 := by
          have : q ∣ b₁ ^ 2 + d₁ ^ 2 := by
            rw [h2']; exact dvd_mul_of_dvd_right (dvd_trans hqc (dvd_pow_self c₁ (by norm_num))) 2
          exact (Nat.dvd_add_right (dvd_trans hqb (dvd_pow_self b₁ (by norm_num)))).mp this
        exact hnot_all_dvd q hq ⟨hqa, hqb, hqc, hq.dvd_of_dvd_pow hqd2⟩
      have hcop_bd : Nat.Coprime b₁ d₁ := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hqb : q ∣ b₁ := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
        have hqd : q ∣ d₁ := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
        have hq_ne2 : q ≠ 2 := fun h2 => by subst h2; have := Nat.mod_eq_zero_of_dvd hqb; omega
        have hq2c : q ∣ 2 * c₁ ^ 2 := by
          rw [← h2']; exact dvd_add (dvd_trans hqb (dvd_pow_self b₁ (by norm_num)))
            (dvd_trans hqd (dvd_pow_self d₁ (by norm_num)))
        have hqc : q ∣ c₁ := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hq2c).resolve_left fun h2 =>
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
        have hqa2 : q ∣ a₁ ^ 2 := by
          have : q ∣ a₁ ^ 2 + c₁ ^ 2 := by
            rw [h1']; exact dvd_mul_of_dvd_right (dvd_trans hqb (dvd_pow_self b₁ (by norm_num))) 2
          exact (Nat.dvd_add_left (dvd_trans hqc (dvd_pow_self c₁ (by norm_num)))).mp this
        exact hnot_all_dvd q hq ⟨hq.dvd_of_dvd_pow hqa2, hqb, hqc, hqd⟩
      obtain ⟨A, B, C, D, hAP1, hAP2, hneAB, hmax⟩ :=
        descent_from_odd_coprime_ap hab hbc hcd ha_odd hb_odd hc_odd hd_odd hcop_ac hcop_bd h1' h2'
      exact ih (max A D) (lt_of_lt_of_le hmax hdM) A B C D (le_refl _) hAP1 hAP2 hneAB
  -- Convert integer (a, b, c, d) to natural numbers via Int.natAbs
  have ha2 : ((a.natAbs : ℕ) : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
  have hb2 : ((b.natAbs : ℕ) : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
  have hc2 : ((c.natAbs : ℕ) : ℤ) ^ 2 = c ^ 2 := Int.natAbs_sq c
  have hd2 : ((d.natAbs : ℕ) : ℤ) ^ 2 = d ^ 2 := Int.natAbs_sq d
  have h1N : a.natAbs ^ 2 + c.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
    zify; rw [sq_abs, sq_abs, sq_abs]; exact h1
  have h2N : b.natAbs ^ 2 + d.natAbs ^ 2 = 2 * c.natAbs ^ 2 := by
    zify; rw [sq_abs, sq_abs, sq_abs]; exact h2
  have hneN : a.natAbs ≠ b.natAbs := fun heq => by
    apply hne; rw [← ha2, ← hb2, heq]
  exact hmain (max a.natAbs d.natAbs) a.natAbs b.natAbs c.natAbs d.natAbs (le_refl _) h1N h2N hneN

/-- **Sharp algebraic obstruction to quadratic splitting at $L = 4$:** no non-constant integer
quadratic polynomial $Ax^2 + Bx + C$ ($A \neq 0$) splits into linear factors over $\mathbb{Q}$
at four consecutive shifts $j = 0, 1, 2, 3$ (equivalently, its four discriminants
$B^2 - 4A(C + j)$ cannot all be integer squares). Thus $L = 3$ (`Erdos389Triples.lean`) is the
exact theoretical ceiling of 1-variable quadratic splitting. -/
@[category research solved, AMS 11]
theorem no_four_consecutive_split_quadratics (A B C : ℤ) (hA : A ≠ 0) :
    ¬ (∀ j : Fin 4, ∃ s : ℤ, B ^ 2 - 4 * A * (C + j.val) = s ^ 2) := by
  intro hall
  obtain ⟨s₀, hs₀⟩ := hall ⟨0, by omega⟩
  obtain ⟨s₁, hs₁⟩ := hall ⟨1, by omega⟩
  obtain ⟨s₂, hs₂⟩ := hall ⟨2, by omega⟩
  obtain ⟨s₃, hs₃⟩ := hall ⟨3, by omega⟩
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hs₀ hs₁ hs₂ hs₃
  have h1 : s₀ ^ 2 + s₂ ^ 2 = 2 * s₁ ^ 2 := by linarith
  have h2 : s₁ ^ 2 + s₃ ^ 2 = 2 * s₂ ^ 2 := by linarith
  have heq := no_four_squares_in_ap s₀ s₁ s₂ s₃ h1 h2
  have h4A : 4 * A = 0 := by linarith
  omega

end Erdos389Proofs
