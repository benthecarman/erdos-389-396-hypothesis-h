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

/-!
# Partial Results and Structural Theory for Erdős Problem 389

*Reference:* [erdosproblems.com/389](https://www.erdosproblems.com/389)

This file develops a kernel-checked structural theory for Erdős Problem 389:
for $n \ge 1$, does there exist $k \ge 1$ such that
$\prod_{i=0}^{k-1} (n + i) \mid \prod_{i=0}^{k-1} (n + k + i)$?

Setting $m = n - 1$ and $M = m + k$, we prove:
1. Exact equivalences with binomial divisibility $\binom{2M}{m} \mid \binom{2M}{M}$ and
   $\binom{M}{m} \mid \binom{2M - m}{M}$, factorial valuations, Ulas's base-$p$ digit-sum
   criterion, and residue-floor sums.
2. Exact large-prime analysis ($p > m$): primes with $m \le 2(M \bmod p)$ automatically pass;
   every prime $p > \max(m, \sqrt{2M - m})$ cannot divide any of the $\lceil m/2 \rceil$
   consecutive integers $M, M - 1, \dots, M - \lceil m/2 \rceil + 1$ (smoothness obstruction);
   and for odd $p > m$ dividing $M - d$ with $2d < m$, the $p$-adic condition holds if and only
   if $v_p(M - d) \le v_p(\binom{2(M - d)}{M - d})$ (exact reduction to consecutive elements of
   the Pomerance–Ford–Konyagin set $\mathcal{A} = \{N : N \mid \binom{2N}{N}\}$).
3. Absence of local obstructions: for every $m \ge 1$, there is a modulus $D \ge 1$ such that
   every $M > m$ with $D \mid M + 1$ satisfies the $p$-adic condition for all primes $p \le m$.
4. Kernel-checked proofs (without `native_decide`) for $n = 1$, an infinite parameterized family
   $M = pq$ ($3 \le p$, $3p < 2q < 4p$) for $n = 2, 3$, and concrete witnesses for $1 \le n \le 21$
   (up to $k = 1{,}019{,}547{,}825$).
5. A self-contained proof of Chebyshev's $(x, \frac{4}{3} x]$ prime-gap theorem via the
   $30$-periodic identity $T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)$, yielding an unconditional
   proof (Ulas–Schinzel 2013) that Erdős Problem 389 has infinitely many valid $k$ for $n = 2$
   and $n = 3$.
6. Master general-$n$ reduction theorems characterizing Erdős Problem 389 via consecutive runs
   of length $\lceil (n - 1) / 2 \rceil$ in $\mathcal{A}_m$, the even/odd $(2L, 2L + 1)$ pairing
   theorem, prime-power exclusions from $\mathcal{A}$, and a general safe-band criterion for
   squarefree elements of $\mathcal{A}$.
-/

@[expose] public section

namespace Erdos389Proofs

open Finset Nat

/-- The divisibility predicate in Erdős Problem 389:
$\prod_{i=0}^{k-1} (n + i) \mid \prod_{i=0}^{k-1} (n + k + i)$. -/
def Erdos389Dvd (n k : ℕ) : Prop :=
  ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)

/-! ### Section 1: Factorial and binomial equivalences -/

/-- Product of `k` consecutive integers starting at `m + 1` times `m!` equals `(m + k)!`. -/
@[category API, AMS 11]
theorem prod_range_add_mul_factorial (m k : ℕ) :
    (∏ i ∈ Finset.range k, (m + 1 + i)) * m ! = (m + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih]
    have h : m + 1 + k = m + k + 1 := by omega
    rw [h, mul_comm (m + k)!, ← Nat.factorial_succ, ← Nat.add_assoc]

/-- Product of `k` consecutive integers starting at `m + 1 + k` times `(m + k)!` equals
`(m + 2 * k)!`. -/
@[category API, AMS 11]
theorem prod_range_add_add_mul_factorial (m k : ℕ) :
    (∏ i ∈ Finset.range k, (m + 1 + k + i)) * (m + k)! = (m + 2 * k)! := by
  have h := prod_range_add_mul_factorial (m + k) k
  have heq : (∏ i ∈ Finset.range k, (m + k + 1 + i)) =
      ∏ i ∈ Finset.range k, (m + 1 + k + i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    omega
  rw [heq] at h
  convert h using 2
  omega

/-- Factorial characterization of `Erdos389Dvd (m + 1) k`:
$((m+k)!)^2 \mid (m + 2k)! \, m!$. -/
@[category API, AMS 11]
theorem erdos389Dvd_iff_factorial_dvd (m k : ℕ) :
    Erdos389Dvd (m + 1) k ↔ (m + k)! * (m + k)! ∣ (m + 2 * k)! * m ! := by
  unfold Erdos389Dvd
  have hpos : 0 < (m + k)! * m ! := mul_pos (factorial_pos _) (factorial_pos _)
  rw [← mul_dvd_mul_iff_right hpos.ne']
  have h1 : (∏ i ∈ Finset.range k, (m + 1 + i)) * ((m + k)! * m !) = (m + k)! * (m + k)! := by
    calc (∏ i ∈ Finset.range k, (m + 1 + i)) * ((m + k)! * m !)
        = (m + k)! * ((∏ i ∈ Finset.range k, (m + 1 + i)) * m !) := by ring
      _ = (m + k)! * (m + k)! := by rw [prod_range_add_mul_factorial]
  have h2 : (∏ i ∈ Finset.range k, (m + 1 + k + i)) * ((m + k)! * m !) =
      (m + 2 * k)! * m ! := by
    calc (∏ i ∈ Finset.range k, (m + 1 + k + i)) * ((m + k)! * m !)
        = ((∏ i ∈ Finset.range k, (m + 1 + k + i)) * (m + k)!) * m ! := by ring
      _ = (m + 2 * k)! * m ! := by rw [prod_range_add_add_mul_factorial]
  rw [h1, h2]

/-- Binomial characterization of `Erdos389Dvd (m + 1) k` with $M = m + k$:
$\binom{2M}{m} \mid \binom{2M}{M}$. -/
@[category API, AMS 11]
theorem erdos389Dvd_iff_choose_dvd (m k : ℕ) :
    Erdos389Dvd (m + 1) k ↔ (2 * (m + k)).choose m ∣ (2 * (m + k)).choose (m + k) := by
  rw [erdos389Dvd_iff_factorial_dvd]
  set M := m + k
  have h2M_sub : 2 * M - m = m + 2 * k := by omega
  have h2M_subM : 2 * M - M = M := by omega
  have hch1 : (2 * M).choose m * (m ! * (m + 2 * k)!) = (2 * M)! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * M) (k := m) (by omega)
    rw [h2M_sub] at this
    linarith [mul_assoc ((2 * M).choose m) m ! (m + 2 * k)!]
  have hch2 : (2 * M).choose M * (M ! * M !) = (2 * M)! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * M) (k := M) (by omega)
    rw [h2M_subM] at this
    linarith [mul_assoc ((2 * M).choose M) M ! M !]
  have hfac_pos : 0 < (2 * M)! := factorial_pos _
  have hprod_pos : 0 < m ! * (m + 2 * k)! * (M ! * M !) := by positivity
  constructor
  · intro h
    rw [← mul_dvd_mul_iff_right hprod_pos.ne']
    have hl : (2 * M).choose m * (m ! * (m + 2 * k)! * (M ! * M !)) = (2 * M)! * (M ! * M !) := by
      calc (2 * M).choose m * (m ! * (m + 2 * k)! * (M ! * M !))
          = ((2 * M).choose m * (m ! * (m + 2 * k)!)) * (M ! * M !) := by ring
        _ = (2 * M)! * (M ! * M !) := by rw [hch1]
    have hr : (2 * M).choose M * (m ! * (m + 2 * k)! * (M ! * M !)) =
        (2 * M)! * ((m + 2 * k)! * m !) := by
      calc (2 * M).choose M * (m ! * (m + 2 * k)! * (M ! * M !))
          = ((2 * M).choose M * (M ! * M !)) * ((m + 2 * k)! * m !) := by ring
        _ = (2 * M)! * ((m + 2 * k)! * m !) := by rw [hch2]
    rw [hl, hr]
    exact mul_dvd_mul_left _ h
  · intro h
    rw [← mul_dvd_mul_iff_left hfac_pos.ne']
    have hl : (2 * M)! * (M ! * M !) = (2 * M).choose m * (m ! * (m + 2 * k)! * (M ! * M !)) := by
      calc (2 * M)! * (M ! * M !)
          = ((2 * M).choose m * (m ! * (m + 2 * k)!)) * (M ! * M !) := by rw [hch1]
        _ = (2 * M).choose m * (m ! * (m + 2 * k)! * (M ! * M !)) := by ring
    have hr : (2 * M)! * ((m + 2 * k)! * m !) =
        (2 * M).choose M * (m ! * (m + 2 * k)! * (M ! * M !)) := by
      calc (2 * M)! * ((m + 2 * k)! * m !)
          = ((2 * M).choose M * (M ! * M !)) * ((m + 2 * k)! * m !) := by rw [hch2]
        _ = (2 * M).choose M * (m ! * (m + 2 * k)! * (M ! * M !)) := by ring
    rw [hl, hr]
    exact mul_dvd_mul_right h _

/-- Alternative binomial characterization of `Erdos389Dvd (m + 1) k` with $M = m + k$:
$\binom{M}{m} \mid \binom{2M - m}{M}$. -/
@[category API, AMS 11]
theorem erdos389Dvd_iff_choose_mid_dvd (m k : ℕ) :
    Erdos389Dvd (m + 1) k ↔ (m + k).choose m ∣ (m + 2 * k).choose (m + k) := by
  rw [erdos389Dvd_iff_factorial_dvd]
  set M := m + k
  have h1 : M.choose m * (m ! * k !) = M ! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := M) (k := m) (by omega)
    have hsub : M - m = k := by omega
    rw [hsub] at this
    linarith [mul_assoc (M.choose m) m ! k !]
  have h2 : (m + 2 * k).choose M * (M ! * k !) = (m + 2 * k)! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := m + 2 * k) (k := M) (by omega)
    have hsub : m + 2 * k - M = k := by omega
    rw [hsub] at this
    linarith [mul_assoc ((m + 2 * k).choose M) M ! k !]
  have hpos : 0 < m ! * k ! * M ! := by positivity
  have hl : M.choose m * (m ! * k ! * M !) = M ! * M ! := by
    calc M.choose m * (m ! * k ! * M !)
        = (M.choose m * (m ! * k !)) * M ! := by ring
      _ = M ! * M ! := by rw [h1]
  have hr : (m + 2 * k).choose M * (m ! * k ! * M !) = (m + 2 * k)! * m ! := by
    calc (m + 2 * k).choose M * (m ! * k ! * M !)
        = ((m + 2 * k).choose M * (M ! * k !)) * m ! := by ring
      _ = (m + 2 * k)! * m ! := by rw [h2]
  rw [← hl, ← hr, mul_dvd_mul_iff_right hpos.ne']

/-! ### Section 2: Prime valuation, digit-sum, and floor-sum characterizations -/

/-- The `p`-adic valuation inequality for `Erdos389Dvd (m + 1) k` at a prime `p`. -/
def Erdos389AtPrime (m k p : ℕ) : Prop :=
  2 * (m + k)!.factorization p ≤ (m + 2 * k)!.factorization p + (m !).factorization p

/-- `Erdos389Dvd (m + 1) k` holds iff `Erdos389AtPrime m k p` holds for every prime `p`. -/
@[category API, AMS 11]
theorem erdos389Dvd_iff_forall_prime (m k : ℕ) :
    Erdos389Dvd (m + 1) k ↔ ∀ p : ℕ, p.Prime → Erdos389AtPrime m k p := by
  rw [erdos389Dvd_iff_factorial_dvd,
    ← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  rw [Finsupp.le_def]
  simp only [Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply, ← two_mul, Erdos389AtPrime]
  constructor
  · intro h p _; exact h p
  · intro h p
    by_cases hp : p.Prime
    · exact h p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The sum of base-$p$ digits of $n$ is at most $n$ for $p \ge 2$. -/
@[category API, AMS 11]
theorem digits_sum_le_self {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, (p.digits n).sum ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn), List.sum_cons]
      have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hih := ih (n / p) hdiv_lt
      have hdm := Nat.div_add_mod n p
      have hle : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Ulas's base-$p$ digit-sum criterion at a single prime `p`:
`Erdos389AtPrime m k p` holds iff $s_p(m + 2k) + s_p(m) \le 2 s_p(m + k)$. -/
@[category API, AMS 11]
theorem erdos389AtPrime_iff_digits_sum {m k p : ℕ} (hp : p.Prime) :
    Erdos389AtPrime m k p ↔
      (p.digits (m + 2 * k)).sum + (p.digits m).sum ≤ 2 * (p.digits (m + k)).sum := by
  unfold Erdos389AtPrime
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← mul_le_mul_iff_right₀ hp1]
  have h1 := Nat.sub_one_mul_factorization_factorial (n := m + k) hp
  have h2 := Nat.sub_one_mul_factorization_factorial (n := m + 2 * k) hp
  have h3 := Nat.sub_one_mul_factorization_factorial (n := m) hp
  have hle1 : (p.digits (m + k)).sum ≤ m + k := digits_sum_le_self hp.two_le (m + k)
  have hle2 : (p.digits (m + 2 * k)).sum ≤ m + 2 * k := digits_sum_le_self hp.two_le (m + 2 * k)
  have hle3 : (p.digits m).sum ≤ m := digits_sum_le_self hp.two_le m
  have hlhs : (p - 1) * (2 * (m + k)!.factorization p) =
      2 * (m + k - (p.digits (m + k)).sum) := by
    calc (p - 1) * (2 * (m + k)!.factorization p)
        = 2 * ((p - 1) * (m + k)!.factorization p) := by ring
      _ = 2 * (m + k - (p.digits (m + k)).sum) := by rw [h1]
  have hrhs : (p - 1) * ((m + 2 * k)!.factorization p + (m !).factorization p) =
      (m + 2 * k - (p.digits (m + 2 * k)).sum) + (m - (p.digits m).sum) := by
    rw [mul_add, h2, h3]
  rw [hlhs, hrhs]
  omega

/-- Global Ulas base-$p$ digit-sum criterion for Erdős Problem 389. -/
@[category API, AMS 11]
theorem erdos389Dvd_iff_digits_sum (m k : ℕ) :
    Erdos389Dvd (m + 1) k ↔
      ∀ p : ℕ, p.Prime →
        (p.digits (m + 2 * k)).sum + (p.digits m).sum ≤ 2 * (p.digits (m + k)).sum := by
  rw [erdos389Dvd_iff_forall_prime]
  exact forall₂_congr fun p hp => erdos389AtPrime_iff_digits_sum hp

/-- Legendre floor-sum characterization of `Erdos389AtPrime m k p`. -/
@[category API, AMS 11]
theorem erdos389AtPrime_iff_floor_sum {m k p b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (m + 2 * k) < b) :
    Erdos389AtPrime m k p ↔
      2 * ∑ j ∈ Finset.Ico 1 b, (m + k) / p ^ j ≤
        (∑ j ∈ Finset.Ico 1 b, (m + 2 * k) / p ^ j) + ∑ j ∈ Finset.Ico 1 b, m / p ^ j := by
  unfold Erdos389AtPrime
  have hb1 : Nat.log p (m + k) < b := (Nat.log_mono_right (by omega)).trans_lt hb
  have hb2 : Nat.log p m < b := (Nat.log_mono_right (by omega)).trans_lt hb
  rw [Nat.factorization_factorial hp hb, Nat.factorization_factorial hp hb1,
    Nat.factorization_factorial hp hb2]

/-- Single prime-power identity: for any $q > 0$,
$\lfloor (m + 2k)/q \rfloor + \lfloor m/q \rfloor - 2 \lfloor (m+k)/q \rfloor
= \lfloor (2((m+k) \bmod q) - (m \bmod q)) / q \rfloor$ in $\mathbb{Z}$. -/
@[category API, AMS 11]
theorem residue_floor_term (m k q : ℕ) (hq : 0 < q) :
    (((m + 2 * k) / q : ℕ) : ℤ) + ((m / q : ℕ) : ℤ) - 2 * (((m + k) / q : ℕ) : ℤ) =
      (2 * (((m + k) % q : ℕ) : ℤ) - ((m % q : ℕ) : ℤ)) / (q : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  set M := m + k
  set a : ℤ := ((M / q : ℕ) : ℤ)
  set b : ℤ := ((m / q : ℕ) : ℤ)
  set r : ℤ := ((M % q : ℕ) : ℤ)
  set s : ℤ := ((m % q : ℕ) : ℤ)
  have hM : (M : ℤ) = (q : ℤ) * a + r := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod M q).symm
    simpa [a, r] using h
  have hm : (m : ℤ) = (q : ℤ) * b + s := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod m q).symm
    simpa [b, s] using h
  have htop : ((m + 2 * k : ℕ) : ℤ) = (2 * a - b) * (q : ℤ) + (2 * r - s) := by
    have h2 : ((m + 2 * k : ℕ) : ℤ) = 2 * (M : ℤ) - (m : ℤ) := by omega
    rw [h2, hM, hm]
    ring
  have hdiv : (((m + 2 * k) / q : ℕ) : ℤ) = (2 * a - b) + (2 * r - s) / (q : ℤ) := by
    have h1 : (((m + 2 * k) / q : ℕ) : ℤ) = ((m + 2 * k : ℕ) : ℤ) / (q : ℤ) := by
      exact_mod_cast (Int.natCast_ediv (m + 2 * k) q).symm
    rw [h1, htop, Int.mul_add_ediv_right _ _ hqZ.ne']
  rw [hdiv]
  ring

/-- Residue-floor sum characterization of `Erdos389AtPrime m k p` in $\mathbb{Z}$. -/
@[category API, AMS 11]
theorem erdos389AtPrime_iff_residue_floor_sum {m k p b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (m + 2 * k) < b) :
    Erdos389AtPrime m k p ↔
      (0 : ℤ) ≤ ∑ j ∈ Finset.Ico 1 b,
        (2 * (((m + k) % p ^ j : ℕ) : ℤ) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) := by
  rw [erdos389AtPrime_iff_floor_sum hp hb]
  have hsum :
      ∑ j ∈ Finset.Ico 1 b,
        (2 * (((m + k) % p ^ j : ℕ) : ℤ) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) =
      (((∑ j ∈ Finset.Ico 1 b, (m + 2 * k) / p ^ j) +
          ∑ j ∈ Finset.Ico 1 b, m / p ^ j : ℕ) : ℤ) -
        ((2 * ∑ j ∈ Finset.Ico 1 b, (m + k) / p ^ j : ℕ) : ℤ) := by
    have hcongr : ∀ j ∈ Finset.Ico 1 b,
        (2 * (((m + k) % p ^ j : ℕ) : ℤ) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) =
        (((m + 2 * k) / p ^ j : ℕ) : ℤ) + ((m / p ^ j : ℕ) : ℤ) -
          2 * (((m + k) / p ^ j : ℕ) : ℤ) := fun j _ =>
      (residue_floor_term m k (p ^ j) (pow_pos hp.pos j)).symm
    rw [Finset.sum_congr rfl hcongr]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
  rw [hsum, sub_nonneg, Nat.cast_le]

/-! ### Section 3: Large-prime analysis, smoothness obstruction, and central binomial reduction -/

/-- If `m ≤ 2 * ((m + k) % p)` at a prime `p > m`, then every residue-floor term is nonnegative,
so `Erdos389AtPrime m k p` holds automatically. -/
@[category API, AMS 11]
theorem erdos389AtPrime_of_two_mul_mod_ge {m k p : ℕ} (hp : p.Prime)
    (hmp : m < p) (hmod : m ≤ 2 * ((m + k) % p)) :
    Erdos389AtPrime m k p := by
  rw [erdos389AtPrime_iff_residue_floor_sum hp (Nat.lt_succ_self _)]
  refine Finset.sum_nonneg fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hpdvd : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hmod_le : (m + k) % p ≤ (m + k) % p ^ j := by
    rw [← Nat.mod_mod_of_dvd (m + k) hpdvd]
    exact Nat.mod_le _ _
  have hm_mod : m % p ^ j = m := Nat.mod_eq_of_lt (hmp.trans_le (Nat.le_self_pow (by omega) p))
  rw [hm_mod]
  refine Int.ediv_nonneg ?_ (Int.natCast_nonneg _)
  omega

/-- Smoothness obstruction: if `Erdos389Dvd (m + 1) k` holds, then NO prime `p` with
`m < p` and `m + 2 * k < p ^ 2` can divide any of the $\lceil m/2 \rceil$ consecutive integers
$(m + k) - d$ with $2d < m$. -/
@[category API, AMS 11]
theorem not_dvd_of_erdos389Dvd_of_sq_gt {m k p d : ℕ} (h : Erdos389Dvd (m + 1) k)
    (hp : p.Prime) (hmp : m < p) (hsq : m + 2 * k < p ^ 2) (hd : 2 * d < m) :
    ¬ (p ∣ (m + k) - d) := by
  intro hdvd
  have hat := (erdos389Dvd_iff_forall_prime m k).mp h p hp
  have hlog : Nat.log p (m + 2 * k) < 2 := by
    by_cases h0 : m + 2 * k = 0
    · simp [h0]
    · exact Nat.log_lt_of_lt_pow h0 hsq
  rw [erdos389AtPrime_iff_residue_floor_sum hp hlog] at hat
  have hIco : Finset.Ico 1 2 = {1} := rfl
  rw [hIco, Finset.sum_singleton, pow_one] at hat
  have hd_le : d ≤ m + k := by omega
  have hMmod : (m + k) % p = d := by
    obtain ⟨t, ht⟩ := hdvd
    have hM : m + k = d + p * t := by omega
    rw [hM, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hm_mod : m % p = m := Nat.mod_eq_of_lt hmp
  rw [hMmod, hm_mod] at hat
  have hden : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hdm := Int.mul_ediv_add_emod (2 * (d : ℤ) - (m : ℤ)) (p : ℤ)
  have hrem := Int.emod_nonneg (2 * (d : ℤ) - (m : ℤ)) hden.ne'
  have hmul_nonneg : (0 : ℤ) ≤ (p : ℤ) * ((2 * (d : ℤ) - (m : ℤ)) / (p : ℤ)) :=
    mul_nonneg hden.le hat
  omega

/-- Exact reduction to central binomial divisibility (the Pomerance–Ford–Konyagin set
$\mathcal{A} = \{N : N \mid \binom{2N}{N}\}$) at every odd prime $p > m$:
if $p \mid (m + k) - d$ with $2d < m$, then `Erdos389AtPrime m k p` holds if and only if
$v_p((m+k) - d) \le v_p\bigl(\binom{2((m+k)-d)}{(m+k)-d}\bigr)$. -/
@[category API, AMS 11]
theorem erdos389AtPrime_iff_centralBinom_of_dvd {m k p d : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hmp : m < p) (hd : 2 * d < m)
    (hdvd : p ∣ (m + k) - d) :
    Erdos389AtPrime m k p ↔
      ((m + k) - d).factorization p ≤ (Nat.centralBinom ((m + k) - d)).factorization p := by
  set M := m + k
  set N := M - d
  have hM_eq : M = N + d := by omega
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have : M = d := by omega
    omega
  set e := N.factorization p
  have he_pos : 0 < e := hp.factorization_pos_of_dvd hN_pos.ne' hdvd
  have hpe_dvd : p ^ e ∣ N := Nat.ordProj_dvd N p
  obtain ⟨u, hu⟩ := hpe_dvd
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this, mul_zero] at hu
    omega
  have hp_ndvd_u : ¬ p ∣ u := by
    intro hpu
    have hpe1 : p ^ (e + 1) ∣ N := by
      obtain ⟨v, hv⟩ := hpu
      exact ⟨v, by rw [hu, hv, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hN_pos.ne').mp hpe1
    omega
  have hp_ndvd_2u : ¬ p ∣ 2 * u := by
    intro h2u
    rcases hp.dvd_mul.mp h2u with h2 | hu'
    · have := Nat.le_of_dvd (by norm_num) h2
      have := hp.two_le
      omega
    · exact hp_ndvd_u hu'
  set b := max (Nat.log p (m + 2 * k)) (Nat.log p (2 * N)) + 1
  have hb1 : Nat.log p (m + 2 * k) < b := by omega
  have hb2 : Nat.log p (2 * N) < b := by omega
  have hb_N : Nat.log p N < b := (Nat.log_mono_right (by omega)).trans_lt hb2
  have he_lt_b : e < b := by
    have hpe_le : p ^ e ≤ N := Nat.le_of_dvd hN_pos (Nat.ordProj_dvd N p)
    have : e ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hpe_le
    omega
  have hcb_fac : (Nat.centralBinom N).factorization p + 2 * (N !).factorization p =
      (2 * N)!.factorization p := by
    have hcb : Nat.centralBinom N * (N ! * N !) = (2 * N)! := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have := Nat.choose_mul_factorial_mul_factorial (n := 2 * N) (k := N) (by omega)
      have hsub : 2 * N - N = N := by omega
      rw [hsub] at this
      linarith [mul_assoc ((2 * N).choose N) N ! N !]
    have hcb_ne : Nat.centralBinom N ≠ 0 := (Nat.centralBinom_pos N).ne'
    have h1 := congrArg (fun x => x.factorization p) hcb
    simp only [Nat.factorization_mul hcb_ne (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)),
      Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, ← two_mul] at h1
    exact h1
  have hcb_int : ((Nat.centralBinom N).factorization p : ℤ) =
      ∑ j ∈ Finset.Ico 1 b, ((((2 * N) / p ^ j : ℕ) : ℤ) - 2 * ((N / p ^ j : ℕ) : ℤ)) := by
    have h2N := Nat.factorization_factorial hp hb2
    have hN := Nat.factorization_factorial hp hb_N
    have hlin : ((Nat.centralBinom N).factorization p : ℤ) =
        (((2 * N)!.factorization p : ℕ) : ℤ) - 2 * (((N !).factorization p : ℕ) : ℤ) := by
      omega
    rw [hlin, h2N, hN]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
  have hdiff_sum :
      ∑ j ∈ Finset.Ico 1 b,
        (2 * (((M % p ^ j : ℕ) : ℤ)) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) =
      ((Nat.centralBinom N).factorization p : ℤ) - (e : ℤ) := by
    rw [hcb_int]
    have hsplit1 : Finset.Ico 1 b = Finset.Ico 1 (e + 1) ∪ Finset.Ico (e + 1) b := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico 1 (e + 1)) (Finset.Ico (e + 1) b) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit1, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hlow_lhs : ∑ j ∈ Finset.Ico 1 (e + 1),
        (2 * (((M % p ^ j : ℕ) : ℤ)) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) = -(e : ℤ) := by
      have hterm : ∀ j ∈ Finset.Ico 1 (e + 1),
          (2 * (((M % p ^ j : ℕ) : ℤ)) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) = -1 := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hpj_dvd : p ^ j ∣ N := (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd N p)
        have hpj_gt_m : m < p ^ j := hmp.trans_le (Nat.le_self_pow (by omega) p)
        have hMmod : M % p ^ j = d := by
          obtain ⟨t, ht⟩ := hpj_dvd
          rw [hM_eq, ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hmmod : m % p ^ j = m := Nat.mod_eq_of_lt hpj_gt_m
        rw [hMmod, hmmod]
        have hq : (0 : ℤ) < (p ^ j : ℕ) := Int.natCast_pos.mpr (pow_pos hp.pos j)
        have h1 : (2 * (d : ℤ) - (m : ℤ)) = (-1) * ((p ^ j : ℕ) : ℤ) +
            ((p ^ j : ℕ) + 2 * (d : ℤ) - (m : ℤ)) := by ring
        rw [h1, Int.mul_add_ediv_right _ _ hq.ne']
        have hrem : ((p ^ j : ℕ) + 2 * (d : ℤ) - (m : ℤ)) / ((p ^ j : ℕ) : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) (by omega)
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel]
      simp
    have hlow_rhs : ∑ j ∈ Finset.Ico 1 (e + 1),
        ((((2 * N) / p ^ j : ℕ) : ℤ) - 2 * ((N / p ^ j : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hpj_dvd : p ^ j ∣ N := (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd N p)
      rw [Nat.mul_div_assoc 2 hpj_dvd]
      push_cast
      ring
    have hhigh : ∑ j ∈ Finset.Ico (e + 1) b,
        (2 * (((M % p ^ j : ℕ) : ℤ)) - ((m % p ^ j : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) =
        ∑ j ∈ Finset.Ico (e + 1) b,
          ((((2 * N) / p ^ j : ℕ) : ℤ) - 2 * ((N / p ^ j : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [← residue_floor_term m k (p ^ j) (pow_pos hp.pos j)]
      have hpj_gt_m : m < p ^ j := hmp.trans_le (Nat.le_self_pow (by omega) p)
      have hm_div : m / p ^ j = 0 := Nat.div_eq_of_lt hpj_gt_m
      set r := j - e
      have hr_pos : 1 ≤ r := by omega
      have hj_eq : j = e + r := by omega
      have hpe_gt_m : m < p ^ e := hmp.trans_le (Nat.le_self_pow he_pos.ne' p)
      have hM_div : M / p ^ j = N / p ^ j := by
        rw [hM_eq, hj_eq, pow_add, hu]
        have h1 : (p ^ e * u + d) / (p ^ e * p ^ r) = u / p ^ r := by
          rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (pow_pos hp.pos e),
            Nat.div_eq_of_lt (by omega : d < p ^ e), add_zero]
        have h2 : (p ^ e * u) / (p ^ e * p ^ r) = u / p ^ r :=
          Nat.mul_div_mul_left u (p ^ r) (pow_pos hp.pos e)
        rw [h1, h2]
      have htop_div : (m + 2 * k) / p ^ j = (2 * N) / p ^ j := by
        have htop_eq : m + 2 * k + (m - 2 * d) = 2 * N := by
          dsimp only [N, M]
          omega
        have hrem_pos : 1 ≤ (2 * u) % p ^ r :=
          Nat.pos_of_ne_zero fun hmod0 =>
            hp_ndvd_2u ((dvd_pow_self p (by omega)).trans (Nat.dvd_of_mod_eq_zero hmod0))
        have h2N_eq : 2 * N = p ^ e * (2 * u) := by rw [hu]; ring
        have hq_2N : (2 * N) / p ^ j = (2 * u) / p ^ r := by
          rw [h2N_eq, hj_eq, pow_add]
          exact Nat.mul_div_mul_left (2 * u) (p ^ r) (pow_pos hp.pos e)
        rw [hq_2N]
        have hdiv_mod := Nat.div_add_mod (2 * u) (p ^ r)
        set q := (2 * u) / p ^ r
        set rem := (2 * u) % p ^ r
        have hrem_lt : rem < p ^ r := Nat.mod_lt _ (pow_pos hp.pos r)
        have htop_decomp : m + 2 * k = p ^ j * q + (p ^ e * rem - (m - 2 * d)) := by
          have hmul : p ^ e * (2 * u) = p ^ j * q + p ^ e * rem := by
            rw [hj_eq, pow_add, mul_assoc, ← mul_add, hdiv_mod]
          have hle : m - 2 * d ≤ p ^ e * rem := by
            have : p ^ e ≤ p ^ e * rem := Nat.le_mul_of_pos_right _ hrem_pos
            omega
          omega
        have hrem_bound : p ^ e * rem - (m - 2 * d) < p ^ j := by
          have h1 : p ^ e * rem < p ^ e * p ^ r :=
            Nat.mul_lt_mul_of_pos_left hrem_lt (pow_pos hp.pos e)
          rw [hj_eq, pow_add]
          omega
        rw [htop_decomp, Nat.mul_add_div (pow_pos hp.pos j),
          Nat.div_eq_of_lt hrem_bound, add_zero]
      rw [hm_div, hM_div, htop_div]
      simp
    rw [hlow_lhs, hlow_rhs, hhigh]
    ring
  rw [erdos389AtPrime_iff_residue_floor_sum hp hb1, hdiff_sum]
  omega

/-! ### Section 4: Absence of local obstructions (small primes theorem) -/

/-- For every $m$, there exists a modulus $D \ge 1$ such that every $M > m$ with $D \mid M + 1$
satisfies `Erdos389AtPrime m (M - m) p` for all primes $p \le m$. -/
@[category API, AMS 11]
theorem exists_modulus_small_primes (m : ℕ) :
    ∃ D ≥ 1, ∀ M > m, D ∣ M + 1 → ∀ p, p.Prime → p ≤ m → Erdos389AtPrime m (M - m) p := by
  let S := (Finset.range (m + 1)).filter Nat.Prime
  let D := ∏ q ∈ S, q ^ (Nat.log q m + 1)
  have hD_pos : 0 < D := Finset.prod_pos fun q hq =>
    pow_pos (Finset.mem_filter.mp hq).2.pos _
  refine ⟨D, hD_pos, fun M hMm hDM p hp hpm => ?_⟩
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hpr_dvd : p ^ (Nat.log p m + 1) ∣ M + 1 :=
    (Finset.dvd_prod_of_mem (fun q => q ^ (Nat.log q m + 1)) hpS).trans hDM
  set r := Nat.log p m + 1
  have hm_lt_pr : m < p ^ r := Nat.lt_pow_succ_log_self hp.one_lt m
  have hk_add : m + (M - m) = M := by omega
  rw [erdos389AtPrime_iff_residue_floor_sum hp (Nat.lt_succ_self _)]
  refine Finset.sum_nonneg fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [hk_add]
  refine Int.ediv_nonneg ?_ (Int.natCast_nonneg _)
  by_cases hjr : j ≤ r
  · have hpj_dvd : p ^ j ∣ M + 1 := (pow_dvd_pow p hjr).trans hpr_dvd
    obtain ⟨t, ht⟩ := hpj_dvd
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have hMmod : M % p ^ j = p ^ j - 1 := by
      have hM : M = p ^ j * (t - 1) + (p ^ j - 1) := by
        have h1 : p ^ j * t = p ^ j * (t - 1) + p ^ j := by
          cases t with
          | zero => omega
          | succ t' => simp [Nat.mul_succ]
        have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
        omega
      rw [hM, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := pow_pos hp.pos j; omega)]
    have hm_lt : m % p ^ j < p ^ j := Nat.mod_lt m (pow_pos hp.pos j)
    rw [hMmod]
    have hpj_pos : 1 ≤ p ^ j := pow_pos hp.pos j
    omega
  · have hrj : r ≤ j := by omega
    have hpr_dvd_pj : p ^ r ∣ p ^ j := pow_dvd_pow p hrj
    have hMmod_r : M % p ^ r = p ^ r - 1 := by
      obtain ⟨t, ht⟩ := hpr_dvd
      have ht_pos : 0 < t := by
        by_contra h0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      have hM : M = p ^ r * (t - 1) + (p ^ r - 1) := by
        have h1 : p ^ r * t = p ^ r * (t - 1) + p ^ r := by
          cases t with
          | zero => omega
          | succ t' => simp [Nat.mul_succ]
        have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
        omega
      rw [hM, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := pow_pos hp.pos r; omega)]
    have hle : p ^ r - 1 ≤ M % p ^ j := by
      rw [← hMmod_r, ← Nat.mod_mod_of_dvd M hpr_dvd_pj]
      exact Nat.mod_le _ _
    have hm_mod : m % p ^ j ≤ m := Nat.mod_le m (p ^ j)
    omega

/-! ### Section 5: Verified infinite families and kernel-checked witnesses -/

/-- Erdős Problem 389 holds for $n = 1$ with every $k \ge 1$. -/
@[category textbook, AMS 11]
theorem erdos389_one (k : ℕ) : Erdos389Dvd 1 k := by
  have h := (erdos389Dvd_iff_choose_dvd 0 k).mpr (by simp)
  simpa using h

/-- Exact infinite parameterized family for $n = 2$ and $n = 3$:
for any primes $p, q$ with $3 \le p$, $3p < 2q$, and $q < 2p$,
$M = pq$ yields valid witnesses $k = pq - 1$ for $n = 2$ and $k = pq - 2$ for $n = 3$. -/
@[category textbook, AMS 11]
theorem erdos389_two_three_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (h1 : 3 * p < 2 * q) (h2 : q < 2 * p) :
    Erdos389Dvd 2 (p * q - 1) ∧ Erdos389Dvd 3 (p * q - 2) := by
  have hp_lt_q : p < q := by omega
  have hq3 : 3 ≤ q := by omega
  have hp_ne_2 : p ≠ 2 := by omega
  have hq_ne_2 : q ≠ 2 := by omega
  have hM_ge : 15 ≤ p * q := by nlinarith
  have hp2_lt : p ^ 2 < p * q := by nlinarith
  have h2p2_gt : p * q < 2 * p ^ 2 := by nlinarith
  have hcb_p : 1 ≤ (Nat.centralBinom (p * q)).factorization p := by
    have hlog : Nat.log p (2 * (p * q)) < Nat.log p (2 * (p * q)) + 1 := Nat.lt_succ_self _
    have hch := Nat.factorization_choose hp (n := 2 * (p * q)) (k := p * q) (by omega) hlog
    have hsub : 2 * (p * q) - p * q = p * q := by omega
    rw [Nat.centralBinom_eq_two_mul_choose, hch, hsub]
    refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩⟩
    · have hp2_le : p ^ 2 ≤ 2 * (p * q) := by nlinarith
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hp2_le)
    · have hmod : (p * q) % p ^ 2 = p * q - p ^ 2 := by
        have hlt2 : p * q - p ^ 2 < p ^ 2 := by omega
        have heq : p * q = p ^ 2 * 1 + (p * q - p ^ 2) := by omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have h3p2 : 3 * p ^ 2 < 2 * (p * q) := by nlinarith
      omega
  have hcb_q : 1 ≤ (Nat.centralBinom (p * q)).factorization q := by
    have hlog : Nat.log q (2 * (p * q)) < Nat.log q (2 * (p * q)) + 1 := Nat.lt_succ_self _
    have hch := Nat.factorization_choose hq (n := 2 * (p * q)) (k := p * q) (by omega) hlog
    have hsub : 2 * (p * q) - p * q = p * q := by omega
    rw [Nat.centralBinom_eq_two_mul_choose, hch, hsub]
    refine Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩⟩
    · have hq2_le : q ^ 2 ≤ 2 * (p * q) := by nlinarith
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq.one_lt hq2_le)
    · have hmod : (p * q) % q ^ 2 = p * q := Nat.mod_eq_of_lt (by nlinarith)
      rw [hmod]
      nlinarith
  have hfac_p : (p * q).factorization p = 1 := by
    have hndvd : ¬ p ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
      omega
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd]
  have hfac_q : (p * q).factorization q = 1 := by
    have hndvd : ¬ q ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      omega
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
  have hM_odd : p * q % 2 = 1 := by
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_2
    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq_ne_2
    rw [Nat.mul_mod, hp_odd, hq_odd]
  have hs2_ge2 : 2 ≤ (Nat.digits 2 (p * q)).sum := by
    have hdig : Nat.digits 2 (p * q) = 1 :: Nat.digits 2 (p * q / 2) := by
      rw [Nat.digits_def' (by omega) (by omega), hM_odd]
    rw [hdig, List.sum_cons]
    have hdiv_pos : 0 < p * q / 2 := by omega
    have hsum_pos : 0 < (Nat.digits 2 (p * q / 2)).sum := by
      have hne : Nat.digits 2 (p * q / 2) ≠ [] := by
        rw [Nat.digits_ne_nil_iff_ne_zero]; omega
      have hlast : (Nat.digits 2 (p * q / 2)).getLast hne ≠ 0 :=
        Nat.getLast_digit_ne_zero 2 (by omega)
      have hmem : (Nat.digits 2 (p * q / 2)).getLast hne ∈ Nat.digits 2 (p * q / 2) :=
        List.getLast_mem hne
      have hle : (Nat.digits 2 (p * q / 2)).getLast hne ≤ (Nat.digits 2 (p * q / 2)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
      omega
    omega
  have hodd : ∀ m ∈ ({1, 2} : Finset ℕ), ∀ r, r.Prime → r ≠ 2 →
      Erdos389AtPrime m (p * q - m) r := by
    intro m hm r hr hr2
    have hm12 : m = 1 ∨ m = 2 := by simpa using hm
    have hrm : m < r := by
      have := hr.two_le
      omega
    have hmk : m + (p * q - m) = p * q := by omega
    by_cases hrp : r = p
    · rw [hrp]
      have hiff := erdos389AtPrime_iff_centralBinom_of_dvd (m := m) (k := p * q - m) (d := 0)
        hp hp_ne_2 (by omega) (by omega) (by rw [hmk, Nat.sub_zero]; exact dvd_mul_right p q)
      rw [hiff, hmk, Nat.sub_zero, hfac_p]
      exact hcb_p
    · by_cases hrq : r = q
      · rw [hrq]
        have hiff := erdos389AtPrime_iff_centralBinom_of_dvd (m := m) (k := p * q - m) (d := 0)
          hq hq_ne_2 (by omega) (by omega) (by rw [hmk, Nat.sub_zero]; exact dvd_mul_left q p)
        rw [hiff, hmk, Nat.sub_zero, hfac_q]
        exact hcb_q
      · apply erdos389AtPrime_of_two_mul_mod_ge hr hrm
        rw [hmk]
        have hndvd : ¬ r ∣ p * q := by
          intro hdvd
          rcases hr.dvd_mul.mp hdvd with hdp | hdq
          · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdp)
          · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdq)
        have hpos : 0 < (p * q) % r := Nat.pos_of_ne_zero fun h0 =>
          hndvd (Nat.dvd_of_mod_eq_zero h0)
        omega
  constructor
  · rw [show (2 : ℕ) = 1 + 1 from rfl, erdos389Dvd_iff_forall_prime]
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2
      rw [erdos389AtPrime_iff_digits_sum Nat.prime_two]
      have h1_add : 1 + (p * q - 1) = p * q := by omega
      have h2_add : 1 + 2 * (p * q - 1) = 2 * (p * q) - 1 := by omega
      rw [h1_add, h2_add]
      set a := p * q / 2
      have hdigM : (Nat.digits 2 (p * q)).sum = 1 + (Nat.digits 2 a).sum := by
        rw [Nat.digits_def' (by omega) (by omega), hM_odd, List.sum_cons]
      have hdigTop : (Nat.digits 2 (2 * (p * q) - 1)).sum = 1 + (Nat.digits 2 a).sum := by
        rw [Nat.digits_def' (by omega) (by omega),
          show (2 * (p * q) - 1) % 2 = 1 by omega,
          show (2 * (p * q) - 1) / 2 = 2 * a by omega, List.sum_cons,
          Nat.digits_def' (by omega) (by omega),
          show (2 * a) % 2 = 0 by omega,
          show (2 * a) / 2 = a by omega, List.sum_cons, zero_add]
      have hdig1 : (Nat.digits 2 1).sum = 1 := by decide
      rw [hdigM, hdigTop, hdig1] at *
      omega
    · exact hodd 1 (by simp) r hr hr2
  · rw [show (3 : ℕ) = 2 + 1 from rfl, erdos389Dvd_iff_forall_prime]
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2
      rw [erdos389AtPrime_iff_digits_sum Nat.prime_two]
      have h1_add : 2 + (p * q - 2) = p * q := by omega
      have h2_add : 2 + 2 * (p * q - 2) = 2 * (p * q) - 2 := by omega
      rw [h1_add, h2_add]
      set a := p * q / 2
      have hdigM : (Nat.digits 2 (p * q)).sum = 1 + (Nat.digits 2 a).sum := by
        rw [Nat.digits_def' (by omega) (by omega), hM_odd, List.sum_cons]
      have hdigTop : (Nat.digits 2 (2 * (p * q) - 2)).sum = (Nat.digits 2 a).sum := by
        rw [Nat.digits_def' (by omega) (by omega),
          show (2 * (p * q) - 2) % 2 = 0 by omega,
          show (2 * (p * q) - 2) / 2 = 2 * a by omega, List.sum_cons, zero_add,
          Nat.digits_def' (by omega) (by omega),
          show (2 * a) % 2 = 0 by omega,
          show (2 * a) / 2 = a by omega, List.sum_cons, zero_add]
      have hdig2 : (Nat.digits 2 2).sum = 1 := by decide
      rw [hdigM, hdigTop, hdig2]
      omega
    · exact hodd 2 (by simp) r hr hr2

/-! ### Section 6: Fast kernel-checked certificate verifier (no `native_decide`) -/

/-- Structurally recursive Legendre sum $\sum_{j=1}^{f} \lfloor n / p^j \rfloor$. -/
def legendreFuel (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | f + 1 =>
    let q := n / p
    if Nat.beq q 0 then 0 else q + legendreFuel p q f

/-- `legendreFuel p n f` equals $\sum_{j=1}^{f} \lfloor n / p^j \rfloor$. -/
@[category API, AMS 11]
theorem legendreFuel_eq_sum (p n f : ℕ) :
    legendreFuel p n f = ∑ j ∈ Finset.Ico 1 (f + 1), n / p ^ j := by
  induction f generalizing n with
  | zero => simp [legendreFuel]
  | succ f ih =>
    simp only [legendreFuel, Nat.beq_eq]
    by_cases hq : n / p = 0
    · simp only [hq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [show j = 1 + (j - 1) by omega, pow_add, pow_one, ← Nat.div_div_eq_div_mul, hq]
      simp
    · simp only [hq, ↓reduceIte, ih (n / p)]
      have hsplit : Finset.Ico 1 (f + 2) = insert 1 (Finset.Ico 2 (f + 2)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_one]
      congr 1
      have hshift : ∑ j ∈ Finset.Ico 2 (f + 2), n / p ^ j =
          ∑ j ∈ Finset.Ico 1 (f + 1), n / p ^ (j + 1) := by
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
          dsimp only at hab
          omega
        · intro b hb; simp only [Finset.mem_coe, Finset.mem_Ico] at hb
          exact ⟨b + 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by simp⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          rw [Nat.sub_add_cancel (by omega)]
      rw [hshift]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.pow_succ', ← Nat.div_div_eq_div_mul]

/-- Fast structural trial-division composite detector: returns `true` only if `p` has a proper
divisor `d` with `2 ≤ d ≤ k + 1` (hence `p` is NOT prime). -/
def isCompositeUpTo (p : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 =>
    if Nat.blt (d + 1) 2 then false
    else if Nat.blt (d + 1) p && Nat.beq (p % (d + 1)) 0 then true
    else isCompositeUpTo p d

/-- A prime number is never flagged by `isCompositeUpTo`. -/
@[category API, AMS 11]
theorem isCompositeUpTo_eq_false_of_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    isCompositeUpTo p k = false := by
  induction k with
  | zero => rfl
  | succ d ih =>
    unfold isCompositeUpTo
    split_ifs with h1 h2
    · rfl
    · simp only [Nat.blt_eq, not_lt] at h1
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h2
      have hdvd : d + 1 ∣ p := Nat.dvd_of_mod_eq_zero h2.2
      rcases hp.eq_one_or_self_of_dvd (d + 1) hdvd with h | h <;> omega
    · exact ih

/-- Check Legendre valuation at all non-composite `p` in `2 .. B` using fuel `f`
(requiring `2 ^ f > m + 2 * k`) and composite trial-division bound `dMax`. -/
def checkRangeFuel (m k f dMax : ℕ) : ℕ → Bool
  | 0 => true
  | p + 1 =>
    if Nat.blt (p + 1) 2 then true
    else
      (isCompositeUpTo (p + 1) dMax ||
        Nat.ble (2 * legendreFuel (p + 1) (m + k) f)
          (legendreFuel (p + 1) (m + 2 * k) f + legendreFuel (p + 1) m f)) &&
      checkRangeFuel m k f dMax p

/-- Soundness of `checkRangeFuel`. -/
@[category API, AMS 11]
theorem erdos389AtPrime_of_checkRangeFuel {m k f dMax B : ℕ}
    (hf : m + 2 * k < 2 ^ f)
    (hchk : checkRangeFuel m k f dMax B = true) :
    ∀ p : ℕ, p.Prime → p ≤ B → Erdos389AtPrime m k p := by
  induction B with
  | zero => intro p hp hp0; have := hp.two_le; omega
  | succ B ih =>
    unfold checkRangeFuel at hchk
    split_ifs at hchk with hlt
    · simp only [Nat.blt_eq] at hlt
      intro p hp hpB; have := hp.two_le; omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hchk
      intro p hp hpB
      by_cases hpeq : p = B + 1
      · have hnc := isCompositeUpTo_eq_false_of_prime hp dMax
        have hineq : 2 * legendreFuel p (m + k) f ≤
            legendreFuel p (m + 2 * k) f + legendreFuel p m f := by
          rcases hchk.1 with hc | hok
          · rw [← hpeq, hnc] at hc; cases hc
          · rwa [← hpeq] at hok
        have hlog : Nat.log p (m + 2 * k) < f + 1 := by
          by_cases h0 : m + 2 * k = 0
          · simp [h0]
          · have hpf : m + 2 * k < p ^ f :=
              hf.trans_le (Nat.pow_le_pow_left hp.two_le f)
            exact (Nat.log_lt_of_lt_pow h0 hpf).trans (Nat.lt_succ_self f)
        rw [erdos389AtPrime_iff_floor_sum hp hlog]
        simpa only [legendreFuel_eq_sum] using hineq
      · exact ih hchk.2 p hp (by omega)

/-- If a prime divides the product of a list of natural numbers, it divides some element. -/
@[category API, AMS 11]
theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ x ∈ l, p ∣ x
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd h hp.not_dvd_one
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨x, hx, hpx⟩ := prime_dvd_list_prod hp hl
      exact ⟨x, by simp [hx], hpx⟩

/-- Decidable check for a list of smoothness certificates for $d = 0, \dots, (m+1)/2 - 1$. -/
def checkSmoothCerts (m k B : ℕ) (certs : List (List ℕ)) : Bool :=
  Nat.beq certs.length ((m + 1) / 2) &&
    (List.range ((m + 1) / 2)).all fun d =>
      match certs[d]? with
      | none => false
      | some fs => Nat.beq fs.prod ((m + k) - d) && fs.all (fun x => Nat.ble x B)

/-- Fast kernel-checkable certificate theorem for `Erdos389Dvd (m + 1) k` (pure kernel `decide`,
no `native_decide`). -/
@[category API, AMS 11]
theorem erdos389Dvd_of_certs {m k B f dMax : ℕ} {certs : List (List ℕ)}
    (hmB : m ≤ B)
    (hf : m + 2 * k < 2 ^ f)
    (h1 : checkRangeFuel m k f dMax B = true)
    (h2 : checkSmoothCerts m k B certs = true) :
    Erdos389Dvd (m + 1) k := by
  rw [erdos389Dvd_iff_forall_prime]
  intro p hp
  by_cases hpB : p ≤ B
  · exact erdos389AtPrime_of_checkRangeFuel hf h1 p hp hpB
  · have hmp : m < p := by omega
    apply erdos389AtPrime_of_two_mul_mod_ge hp hmp
    by_contra hlt
    set d := (m + k) % p
    have hd_lt : d < (m + 1) / 2 := by omega
    unfold checkSmoothCerts at h2
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h2
    have hd_all := h2.2 d (List.mem_range.mpr hd_lt)
    have hlen : d < certs.length := by omega
    rw [List.getElem?_eq_getElem hlen] at hd_all
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at hd_all
    set fs := certs[d]
    have hpdvd : p ∣ (m + k) - d := by
      have hdiv := Nat.div_add_mod (m + k) p
      exact ⟨(m + k) / p, by omega⟩
    rw [← hd_all.1] at hpdvd
    obtain ⟨g, hg_mem, hpg⟩ := prime_dvd_list_prod hp hpdvd
    have hg_le : g ≤ B := hd_all.2 g hg_mem
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have hprod0 : fs.prod = 0 := List.prod_eq_zero (hg0 ▸ hg_mem)
      rw [hd_all.1] at hprod0
      have hd_le_M : d ≤ m + k := Nat.mod_le _ _
      have : m + k = d := by omega
      omega
    have := Nat.le_of_dvd hg_pos hpg
    omega

/-- Kernel-checked witnesses for Erdős Problem 389 for all $1 \le n \le 11$ (no `native_decide`). -/
@[category textbook, AMS 11]
theorem erdos389_up_to_11 :
    ∀ n, 1 ≤ n → n ≤ 11 → ∃ k ≥ 1, Erdos389Dvd n k := by
  intro n hn1 hn11
  interval_cases n
  · exact ⟨1, by omega, erdos389_one 1⟩
  · exact ⟨5, by omega, erdos389Dvd_of_certs (m := 1) (k := 5) (B := 3) (f := 4) (dMax := 2)
      (certs := [[2, 3]]) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨4, by omega, erdos389Dvd_of_certs (m := 2) (k := 4) (B := 3) (f := 4) (dMax := 2)
      (certs := [[2, 3]]) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨207, by omega, erdos389Dvd_of_certs (m := 3) (k := 207) (B := 19) (f := 9) (dMax := 5)
      (certs := [[2, 3, 5, 7], [11, 19]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨206, by omega, erdos389Dvd_of_certs (m := 4) (k := 206) (B := 19) (f := 9) (dMax := 5)
      (certs := [[2, 3, 5, 7], [11, 19]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2475, by omega, erdos389Dvd_of_certs (m := 5) (k := 2475) (B := 67) (f := 13) (dMax := 9)
      (certs := [[16, 5, 31], [37, 67], [2, 3, 7, 59]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨984, by omega, erdos389Dvd_of_certs (m := 6) (k := 984) (B := 43) (f := 11) (dMax := 7)
      (certs := [[2, 9, 5, 11], [23, 43], [4, 13, 19]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨8171, by omega, erdos389Dvd_of_certs (m := 7) (k := 8171) (B := 109) (f := 14) (dMax := 11)
      (certs := [[2, 3, 29, 47], [13, 17, 37], [16, 7, 73], [3, 25, 109]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨8170, by omega, erdos389Dvd_of_certs (m := 8) (k := 8170) (B := 109) (f := 14) (dMax := 11)
      (certs := [[2, 3, 29, 47], [13, 17, 37], [16, 7, 73], [3, 25, 109]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨45144, by omega, erdos389Dvd_of_certs (m := 9) (k := 45144) (B := 277) (f := 17) (dMax := 17)
      (certs := [[3, 87, 173], [32, 17, 83], [163, 277], [2, 3, 25, 7, 43], [13, 23, 151]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨45143, by omega, erdos389Dvd_of_certs (m := 10) (k := 45143) (B := 277) (f := 17) (dMax := 17)
      (certs := [[3, 87, 173], [32, 17, 83], [163, 277], [2, 3, 25, 7, 43], [13, 23, 151]])
      (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ### Section 7: Chebyshev's $(x, \frac{4}{3}x]$ prime-gap theorem and infinitely many $k$ for $n = 2, 3$ -/

section ChebyshevFourThirds

open Chebyshev ArithmeticFunction

/-- Chebyshev's summatory function $T(x) = \log(\lfloor x \rfloor!)$. -/
private noncomputable def chebT (x : ℝ) : ℝ :=
  Real.log (⌊x⌋₊ ! : ℝ)

/-- Chebyshev's $30$-periodic combination $E(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)$. -/
private noncomputable def chebE (x : ℝ) : ℝ :=
  chebT x - chebT (x / 2) - chebT (x / 3) - chebT (x / 5) + chebT (x / 30)

/-- Chebyshev's constant $A = \frac{14 \log 2 + 9 \log 3 + 5 \log 5}{30} \approx 0.92129$. -/
private noncomputable def chebA : ℝ :=
  (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

/-- Partial sum of the $30$-periodic Chebyshev weights:
$C(m) = m - \lfloor m/2 \rfloor - \lfloor m/3 \rfloor - \lfloor m/5 \rfloor + \lfloor m/30 \rfloor$. -/
private def chebC (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

@[category API, AMS 11]
private lemma chebC_bounds (m : ℕ) : 0 ≤ chebC m ∧ chebC m ≤ 1 := by
  unfold chebC
  omega

@[category API, AMS 11]
private lemma chebC_small (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5) : chebC m = 1 := by
  unfold chebC
  omega

@[category API, AMS 11]
private lemma chebC_zero : chebC 0 = 0 := by
  unfold chebC
  omega

@[category API, AMS 11]
private lemma chebC_diff (k : ℕ) (hk : 1 ≤ k) :
    (chebC k - chebC (k - 1) : ℤ) =
      1 - (if 2 ∣ k then 1 else 0) - (if 3 ∣ k then 1 else 0) -
        (if 5 ∣ k then 1 else 0) + (if 30 ∣ k then 1 else 0) := by
  unfold chebC
  have hdiv : ∀ d : ℕ, 1 ≤ d →
      ((k / d : ℕ) : ℤ) - (((k - 1) / d : ℕ) : ℤ) = if d ∣ k then 1 else 0 := by
    intro d hd
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      have ht : 1 ≤ t := by
        by_contra h0
        have : t = 0 := by omega
        subst this
        omega
      have h1 : d * t / d = t := Nat.mul_div_right t (by omega)
      have h2 : (d * t - 1) / d = t - 1 := by
        have heq : d * t - 1 = d * (t - 1) + (d - 1) := by
          cases t with
          | zero => omega
          | succ t' => simp [Nat.mul_succ]; omega
        rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [h1, h2]
      omega
    · have hmod : 1 ≤ k % d :=
        Nat.pos_of_ne_zero fun hm => h (Nat.dvd_of_mod_eq_zero hm)
      have hdm := Nat.div_add_mod k d
      have heq : k - 1 = d * (k / d) + (k % d - 1) := by omega
      have hrem_lt : k % d - 1 < d := by
        have := Nat.mod_lt k (by omega : 0 < d)
        omega
      have h2 : (k - 1) / d = k / d := by
        rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, add_zero]
      rw [h2, sub_self]
  have h2 := hdiv 2 (by omega)
  have h3 := hdiv 3 (by omega)
  have h5 := hdiv 5 (by omega)
  have h30 := hdiv 30 (by omega)
  omega

/-- $\log(N!) = \sum_{m=1}^{N} \log m$. -/
@[category API, AMS 11]
private lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log (N ! : ℝ) = ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

/-- Chebyshev's fundamental identity: $\log(N!) = \sum_{k=1}^{N} \psi(N / k)$. -/
@[category API, AMS 11]
private lemma log_factorial_eq_sum_psi (N : ℕ) :
    Real.log (N ! : ℝ) = ∑ k ∈ Finset.Icc 1 N, ψ ((N : ℝ) / (k : ℝ)) := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, Λ d :=
    Finset.sum_congr rfl fun m _ => (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Ioc 0 (N / k), Λ d := by
    trans ∑ p ∈ (Finset.Icc 1 N).sigma (fun m => m.divisors), Λ p.2
    · rw [Finset.sum_sigma]
    trans ∑ p ∈ (Finset.Icc 1 N).sigma (fun k => Finset.Ioc 0 (N / k)), Λ p.2
    · refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨m, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, Finset.mem_Ioc] at hp ⊢
        obtain ⟨⟨hm1, hmN⟩, hdvd, hm0⟩ := hp
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
        have hq_le : m / d ≤ N := (Nat.div_le_self m d).trans hmN
        have hmul : (m / d) * d = m := Nat.div_mul_cancel hdvd
        have hd_le : d ≤ N / (m / d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; exact hmN)
        exact ⟨⟨hq_pos, hq_le⟩, ⟨hd_pos, hd_le⟩⟩
      · intro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hq, rfl⟩ := heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
        have h1' : m₁ / d₁ * d₁ = m₁ := Nat.div_mul_cancel hp₁.2.1
        have h2' : m₂ / d₁ * d₁ = m₂ := Nat.div_mul_cancel hp₂.2.1
        ext
        · dsimp only
          rw [← h1', ← h2', hq]
        · rfl
      · intro ⟨k, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp
        obtain ⟨⟨hk1, hkN⟩, ⟨hd1, hdle⟩⟩ := hp
        have hkd_le : k * d ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdle
          linarith [mul_comm d k]
        refine ⟨⟨k * d, d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, hkd_le⟩, dvd_mul_left d k, by nlinarith⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          exact Nat.mul_div_cancel k (by omega)
      · intro _ _; rfl
    · rw [Finset.sum_sigma]
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Chebyshev.psi
  rw [Nat.floor_div_eq_div]

/-- Floor of a real divided by a natural number: $\lfloor x / d \rfloor_+ = \lfloor x \rfloor_+ / d$. -/
@[category API, AMS 11]
theorem floor_div_nat {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  by_cases hd : d = 0
  · simp [hd]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_posR : (0 : ℝ) < (d : ℝ) := by positivity
    apply le_antisymm
    · rw [Nat.le_div_iff_mul_le hd_pos, Nat.le_floor_iff hx]
      have h1 : (⌊x / (d : ℝ)⌋₊ : ℝ) ≤ x / (d : ℝ) := Nat.floor_le (div_nonneg hx hd_posR.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hd_posR.le
      rw [div_mul_cancel₀ _ hd_posR.ne'] at h2
      exact_mod_cast h2
    · rw [Nat.le_floor_iff (div_nonneg hx hd_posR.le), le_div_iff₀ hd_posR]
      have h1 : (⌊x⌋₊ / d) * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
      have h2 : ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le hx)

/-- For $x \ge 0$ and any $M \ge \lfloor x \rfloor_+$, $T(x) = \sum_{k=1}^{M} \psi(x / k)$. -/
@[category API, AMS 11]
private lemma chebT_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    chebT x = ∑ k ∈ Finset.Icc 1 M, ψ (x / (k : ℝ)) := by
  unfold chebT
  rw [log_factorial_eq_sum_psi ⌊x⌋₊]
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hM
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Chebyshev.psi_eq_psi_coe_floor (x / k), Chebyshev.psi_eq_psi_coe_floor ((⌊x⌋₊ : ℝ) / k)]
    congr 2
    rw [floor_div_nat hx k, Nat.floor_div_eq_div]
  · intro k hk hnot
    simp only [Finset.mem_Icc] at hk hnot
    have hk_pos : 0 < k := by omega
    have hk_gt : ⌊x⌋₊ < k := by omega
    have hxk : x / (k : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ))]
      exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hk_gt)
    exact Chebyshev.psi_eq_zero_of_lt_two (by linarith)

/-- For $x \ge 0$, $d \ge 1$, and $M \ge \lfloor x \rfloor_+$,
$T(x / d) = \sum_{k=1}^{M} (\text{if } d \mid k \text{ then } 1 \text{ else } 0) \cdot \psi(x / k)$. -/
@[category API, AMS 11]
private lemma chebT_div_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {d M : ℕ} (hd : 1 ≤ d)
    (hM : ⌊x⌋₊ ≤ M) :
    chebT (x / (d : ℝ)) =
      ∑ k ∈ Finset.Icc 1 M, (if d ∣ k then (1 : ℝ) else 0) * ψ (x / (k : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hxd_le : ⌊x / (d : ℝ)⌋₊ ≤ M / d := by
    rw [floor_div_nat hx d]
    exact Nat.div_le_div_right hM
  rw [chebT_eq_sum_psi (div_nonneg hx hd_pos.le) hxd_le]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    have hdj_le : d * j ≤ M := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hj.2
      linarith [mul_comm d j]
    exact ⟨⟨by nlinarith, hdj_le⟩, dvd_mul_right d j⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkM⟩, ⟨j, rfl⟩⟩ := hk
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    have hj1 : 1 ≤ j := by
      by_contra h0
      have : j = 0 := by omega
      subst this; omega
    have hjle : j ≤ M / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith [mul_comm d j])
    exact ⟨hj1, hjle⟩
  · intro j _
    rw [div_div, Nat.cast_mul]

/-- Summation by parts on `Icc 1 M` when `f (M + 1) = 0` and `C 0 = 0`. -/
@[category API, AMS 11]
private lemma sum_by_parts (M : ℕ) (C : ℕ → ℝ) (f : ℕ → ℝ)
    (hC0 : C 0 = 0) (hfM : f (M + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 M, (C k - C (k - 1)) * f k =
      ∑ k ∈ Finset.Icc 1 M, C k * (f k - f (k + 1)) := by
  induction M generalizing f with
  | zero => simp
  | succ M ih =>
    have h1 : ∑ k ∈ Finset.Icc 1 (M + 1), (C k - C (k - 1)) * f k =
        (∑ k ∈ Finset.Icc 1 M, (C k - C (k - 1)) * f k) + (C (M + 1) - C M) * f (M + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp
    have h2 : ∑ k ∈ Finset.Icc 1 (M + 1), C k * (f k - f (k + 1)) =
        (∑ k ∈ Finset.Icc 1 M, C k * (f k - f (k + 1))) + C (M + 1) * (f (M + 1) - f (M + 2)) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [h1, h2, hfM, sub_zero]
    let g : ℕ → ℝ := fun k => if k ≤ M then f k else 0
    have hgM : g (M + 1) = 0 := by simp [g]
    have hih := ih g hgM
    have hL : ∑ k ∈ Finset.Icc 1 M, (C k - C (k - 1)) * g k =
        ∑ k ∈ Finset.Icc 1 M, (C k - C (k - 1)) * f k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
      simp [g, hkM]
    have hR : ∑ k ∈ Finset.Icc 1 M, C k * (g k - g (k + 1)) =
        (∑ k ∈ Finset.Icc 1 M, C k * (f k - f (k + 1))) + C M * f (M + 1) := by
      cases M with
      | zero => simp [hC0]
      | succ M' =>
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        have hcon : ∑ k ∈ Finset.Icc 1 M', C k * (g k - g (k + 1)) =
            ∑ k ∈ Finset.Icc 1 M', C k * (f k - f (k + 1)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkM : k ≤ M' := (Finset.mem_Icc.mp hk).2
          have h1' : k ≤ M' + 1 := by omega
          have h2' : k + 1 ≤ M' + 1 := by omega
          simp [g, h1', h2']
        rw [hcon]
        have hg1 : g (M' + 1) = f (M' + 1) := by simp [g]
        have hg2 : g (M' + 2) = 0 := by simp [g]
        rw [hg1, hg2]
        ring
    rw [hL, hR] at hih
    linarith

/-- Chebyshev's key sandwich: for every $x \ge 0$, $\psi(x) - \psi(x / 6) \le E(x) \le \psi(x)$. -/
@[category API, AMS 11]
private lemma psi_sub_le_chebE_le_psi {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) ≤ chebE x ∧ chebE x ≤ ψ x := by
  set M := max ⌊x⌋₊ 6
  have hM : ⌊x⌋₊ ≤ M := le_max_left _ _
  have hM6 : 6 ≤ M := le_max_right _ _
  have hE : chebE x =
      ∑ k ∈ Finset.Icc 1 M, ((chebC k : ℝ) - (chebC (k - 1) : ℝ)) * ψ (x / (k : ℝ)) := by
    unfold chebE
    have h2 : chebT (x / 2) =
        ∑ k ∈ Finset.Icc 1 M, (if 2 ∣ k then (1 : ℝ) else 0) * ψ (x / (k : ℝ)) := by
      simpa using chebT_div_eq_sum_psi hx (d := 2) (by omega) hM
    have h3 : chebT (x / 3) =
        ∑ k ∈ Finset.Icc 1 M, (if 3 ∣ k then (1 : ℝ) else 0) * ψ (x / (k : ℝ)) := by
      simpa using chebT_div_eq_sum_psi hx (d := 3) (by omega) hM
    have h5 : chebT (x / 5) =
        ∑ k ∈ Finset.Icc 1 M, (if 5 ∣ k then (1 : ℝ) else 0) * ψ (x / (k : ℝ)) := by
      simpa using chebT_div_eq_sum_psi hx (d := 5) (by omega) hM
    have h30 : chebT (x / 30) =
        ∑ k ∈ Finset.Icc 1 M, (if 30 ∣ k then (1 : ℝ) else 0) * ψ (x / (k : ℝ)) := by
      simpa using chebT_div_eq_sum_psi hx (d := 30) (by omega) hM
    rw [chebT_eq_sum_psi hx hM, h2, h3, h5, h30]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdiff := congrArg (Int.cast (R := ℝ)) (chebC_diff k hk1)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ite, Int.cast_zero] at hdiff
    rw [hdiff]
    ring
  have hfM : ψ (x / ((M + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hxk : x / ((M + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
      exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ M + 1 by omega))
    linarith
  have hC0 : (chebC 0 : ℝ) = 0 := by simp [chebC_zero]
  rw [hE, sum_by_parts M (fun k => (chebC k : ℝ)) (fun k => ψ (x / (k : ℝ))) hC0 hfM]
  have hnonneg : ∀ k ∈ Finset.Icc 1 M, 0 ≤ ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle : x / ((k + 1 : ℕ) : ℝ) ≤ x / (k : ℝ) :=
      div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast (Nat.le_succ k))
    linarith [Chebyshev.psi_mono hle]
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ))) =
        ψ x - ψ (x / ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp; norm_num
      | succ n' =>
        rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
        ring
  constructor
  · have hsplit : Finset.Icc 1 M = Finset.Icc 1 5 ∪ Finset.Icc 6 M := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 M) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (chebC k : ℝ) * (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ))) = ψ x - ψ (x / 6) := by
      have hcon : ∑ k ∈ Finset.Icc (1 : ℕ) 5,
          (chebC k : ℝ) * (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.Icc (1 : ℕ) 5, (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [chebC_small k hk.1 hk.2]; simp
      rw [hcon, htele 5 (by omega)]
      norm_num
    have hpart2 : 0 ≤ ∑ k ∈ Finset.Icc 6 M,
        (chebC k : ℝ) * (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_nonneg fun k hk => mul_nonneg ?_ (hnonneg k ?_)
      · exact_mod_cast (chebC_bounds k).1
      · simp only [Finset.mem_Icc] at hk ⊢; omega
    linarith
  · calc ∑ k ∈ Finset.Icc 1 M, (chebC k : ℝ) * (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ)))
        ≤ ∑ k ∈ Finset.Icc 1 M, 1 * (ψ (x / (k : ℝ)) - ψ (x / ((k + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hnonneg k hk)
          exact_mod_cast (chebC_bounds k).2
      _ = ψ x - ψ (x / ((M + 1 : ℕ) : ℝ)) := by
          simp only [one_mul]
          exact htele M (by omega)
      _ = ψ x := by rw [hfM, sub_zero]

/-- Stirling bounds for `chebT y = log (⌊y⌋₊!)` on `[1, ∞)`:
$y \log y - y - \log y \le T(y) \le y \log y - y + \log y + 1$. -/
@[category API, AMS 11]
private lemma chebT_bounds {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y - y - Real.log y ≤ chebT y ∧
      chebT y ≤ y * Real.log y - y + Real.log y + 1 := by
  unfold chebT
  set n := ⌊y⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff y).mpr hy
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log y := Real.log_le_log hn_pos hn_le
  -- Stirling lower bound on log (n!)
  have hst_lo : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n ! : ℝ) := by
    have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith
  -- Stirling upper bound on log (n!)
  have hst_hi : Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 + 1 := by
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
  -- Compare (n * log n - n) with (y * log y - y)
  have hcmp_lo : (y * Real.log y - y) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) ≤ Real.log y := by
    have hlog_div : Real.log y - Real.log (n : ℝ) ≤ (y - (n : ℝ)) / (n : ℝ) := by
      rw [← Real.log_div (by linarith) hn_pos.ne']
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < y) hn_pos)
      have heq : y / (n : ℝ) - 1 = (y - (n : ℝ)) / (n : ℝ) := by field_simp
      linarith
    have hmul : (n : ℝ) * (Real.log y - Real.log (n : ℝ)) ≤ y - (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_div hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hyn : (y - (n : ℝ)) * Real.log y ≤ 1 * Real.log y :=
      mul_le_mul_of_nonneg_right (by linarith) hlogy_nonneg
    nlinarith
  have hcmp_hi : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ y * Real.log y - y := by
    have hlog_div : Real.log (n : ℝ) - Real.log y ≤ ((n : ℝ) - y) / y := by
      rw [← Real.log_div hn_pos.ne' (by linarith)]
      have := Real.log_le_sub_one_of_pos (div_pos hn_pos (by linarith : (0 : ℝ) < y))
      have heq : (n : ℝ) / y - 1 = ((n : ℝ) - y) / y := by field_simp
      linarith
    have hmul : y * (Real.log (n : ℝ) - Real.log y) ≤ (n : ℝ) - y := by
      have := mul_le_mul_of_nonneg_left hlog_div (by linarith : (0 : ℝ) ≤ y)
      rwa [mul_div_cancel₀ _ (by linarith : y ≠ 0)] at this
    have hyn : (y - (n : ℝ)) * Real.log (n : ℝ) ≥ 0 :=
      mul_nonneg (by linarith) hlogn_nonneg
    nlinarith
  constructor <;> linarith

/-- Asymptotic estimate for Chebyshev's combination `chebE x` for $x \ge 30$:
$|E(x) - A x| \le 5 \log x + 5$. -/
@[category API, AMS 11]
private lemma chebE_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebA * x - (5 * Real.log x + 5) ≤ chebE x ∧
      chebE x ≤ chebA * x + (5 * Real.log x + 5) := by
  have hx0 : 0 < x := by linarith
  have h1 := chebT_bounds (y := x) (by linarith)
  have h2 := chebT_bounds (y := x / 2) (by linarith)
  have h3 := chebT_bounds (y := x / 3) (by linarith)
  have h5 := chebT_bounds (y := x / 5) (by linarith)
  have h30 := chebT_bounds (y := x / 30) (by linarith)
  have hlog2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  have hlog3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx0.ne' (by norm_num)
  have hlog5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx0.ne' (by norm_num)
  have hlog30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx0.ne' (by norm_num)
  have hlog30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hmain :
      (x * Real.log x - x) - (x / 2 * Real.log (x / 2) - x / 2) -
        (x / 3 * Real.log (x / 3) - x / 3) - (x / 5 * Real.log (x / 5) - x / 5) +
        (x / 30 * Real.log (x / 30) - x / 30) = chebA * x := by
    rw [hlog2, hlog3, hlog5, hlog30, hlog30_eq]
    unfold chebA
    ring
  have hle2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hle3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hle5 : Real.log (x / 5) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hle30 : Real.log (x / 30) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  unfold chebE
  constructor <;> linarith

/-- Elementary bound $\log x \le 2 \sqrt{x}$ for $x > 0$. -/
@[category API, AMS 11]
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- Chebyshev's sharp upper bound $\psi(x) \le \frac{6}{5} A x + C \sqrt{x}$ for all $x \ge 0$. -/
@[category API, AMS 11]
private lemma psi_le_six_fifths_chebA :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ψ x ≤ (6 / 5) * chebA * x + C * Real.sqrt x := by
  let C : ℝ := max 100 (ψ 30)
  have hC100 : 100 ≤ C := le_max_left _ _
  have hCpsi : ψ 30 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  have hA0 : 0 < chebA := by
    unfold chebA
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C, hC0, fun x hx => ?_⟩
  -- Prove by strong induction on ⌊x⌋₊
  suffices ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ ≤ n → ψ x ≤ (6 / 5) * chebA * x + C * Real.sqrt x from
    this ⌊x⌋₊ x hx le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hxn
    by_cases hx30 : x < 30
    · by_cases hx2 : x < 2
      · rw [Chebyshev.psi_eq_zero_of_lt_two hx2]
        positivity
      · have hsqrt1 : 1 ≤ Real.sqrt x := by
          rw [Real.one_le_sqrt]; linarith
        have h1 : ψ x ≤ ψ 30 := Chebyshev.psi_mono hx30.le
        have h2 : C ≤ C * Real.sqrt x := le_mul_of_one_le_right hC0 hsqrt1
        nlinarith
    · push Not at hx30
      have hdiv_lt : ⌊x / 6⌋₊ < n := by
        have hfloor_x6 : (⌊x / 6⌋₊ : ℝ) ≤ x / 6 := Nat.floor_le (by linarith)
        have hfloor_x : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hltR : (⌊x / 6⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
        exact (Nat.cast_lt.mp hltR).trans_le hxn
      have hrec := ih ⌊x / 6⌋₊ hdiv_lt (x / 6) (by linarith) le_rfl
      have hstep := (psi_sub_le_chebE_le_psi hx).1
      have hEhi := (chebE_bounds hx30).2
      have hlog : Real.log x ≤ 2 * Real.sqrt x := log_le_two_sqrt (by linarith)
      have hsqrt6 : 2 ≤ Real.sqrt 6 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsqrt_div : Real.sqrt (x / 6) ≤ Real.sqrt x / 2 := by
        rw [Real.sqrt_div hx]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num) hsqrt6
      have hsqrt_ge : 1 ≤ Real.sqrt x := by
        rw [Real.one_le_sqrt]; linarith
      nlinarith

/-- Chebyshev's $(x, \frac{4}{3} x]$ prime-gap theorem:
for all sufficiently large $x$, there is a prime $q$ with $x < q \le \frac{4}{3} x$. -/
@[category textbook, AMS 11]
theorem exists_prime_in_four_thirds_eventually :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ (4 / 3) * x := by
  obtain ⟨C, hC0, hpsi_hi⟩ := psi_le_six_fifths_chebA
  have hA0 : 0 < chebA := by
    unfold chebA
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    positivity
  -- Bound the error terms using x^(3/4): for x ≥ 30, every error term is ≤ K * x^(3/4)
  let K : ℝ := C + 50
  have hK0 : 0 < K := by linarith
  -- Choose X₀ large enough that (2/15) * chebA * x > K * x^(3/4)
  let R : ℝ := max 30 ((15 * K / (2 * chebA) + 1) ^ 4)
  refine ⟨R, fun x hx => ?_⟩
  have hx30 : 30 ≤ x := (le_max_left _ _).trans hx
  have hxR2 : (15 * K / (2 * chebA) + 1) ^ 4 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have h43x : 30 ≤ (4 / 3) * x := by linarith
  -- Lower bound on θ(4/3 * x)
  have hE_lo := (chebE_bounds h43x).1
  have hpsi_lo : chebA * ((4 / 3) * x) - (5 * Real.log ((4 / 3) * x) + 5) ≤ ψ ((4 / 3) * x) :=
    hE_lo.trans (psi_sub_le_chebE_le_psi (by linarith)).2
  have hpt_sub := Chebyshev.psi_sub_theta_le (x := (4 / 3) * x) (by linarith)
  -- Upper bound on θ(x)
  have htheta_hi : θ x ≤ (6 / 5) * chebA * x + C * Real.sqrt x :=
    (Chebyshev.theta_le_psi x).trans (hpsi_hi x hx0.le)
  -- Bound √((4/3)*x) * log((4/3)*x) and log((4/3)*x) in terms of x^(3/4)
  set y := x ^ ((1 : ℝ) / 4)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy_ge1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have hy4 : y ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy2 : y ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hlog_43x : Real.log ((4 / 3) * x) ≤ 4 * y := by
    have h1 : Real.log ((4 / 3) * x) = Real.log (4 / 3) + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    have hlog43 : Real.log (4 / 3) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith
    have hlogx : Real.log x ≤ 4 * (y - 1) := by
      have h := Real.log_le_sub_one_of_pos hy_pos
      have hly : Real.log y = (1 / 4) * Real.log x := by
        rw [Real.log_rpow hx0]
      linarith
    linarith
  have hsqrt_43x : Real.sqrt ((4 / 3) * x) ≤ 2 * y ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), hy2]
    have hsqrt43 : Real.sqrt (4 / 3) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg x]
  have hterm1 : 2 * Real.sqrt ((4 / 3) * x) * Real.log ((4 / 3) * x) ≤ 16 * y ^ 3 := by
    have hlog_nn : 0 ≤ Real.log ((4 / 3) * x) := Real.log_nonneg (by linarith)
    have hsq_nn : 0 ≤ Real.sqrt ((4 / 3) * x) := Real.sqrt_nonneg _
    nlinarith
  have hterm2 : 5 * Real.log ((4 / 3) * x) + 5 ≤ 25 * y ^ 3 := by
    have hy3 : y ≤ y ^ 3 := by nlinarith
    have h1y3 : 1 ≤ y ^ 3 := by nlinarith
    linarith
  have hterm3 : C * Real.sqrt x ≤ C * y ^ 3 := by
    rw [← hy2]
    have hy23 : y ^ 2 ≤ y ^ 3 := by nlinarith
    nlinarith
  have hy_big : 15 * K / (2 * chebA) + 1 ≤ y := by
    by_contra hlt
    push Not at hlt
    have h1 : y ^ 4 < (15 * K / (2 * chebA) + 1) ^ 4 :=
      pow_lt_pow_left₀ hlt hy_pos.le (by norm_num)
    linarith
  have hdiff_pos : 0 < θ ((4 / 3) * x) - θ x := by
    have hmain : (2 / 15) * chebA * y ^ 4 > K * y ^ 3 := by
      have hky : K < (2 / 15) * chebA * y := by
        have h1 : 15 * K / (2 * chebA) < y := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (2 / 15) * chebA)
        have heq : (2 / 15) * chebA * (15 * K / (2 * chebA)) = K := by field_simp
        linarith
      have hy3_pos : 0 < y ^ 3 := pow_pos hy_pos 3
      have := mul_lt_mul_of_pos_right hky hy3_pos
      linarith [show (2 / 15) * chebA * y * y ^ 3 = (2 / 15) * chebA * y ^ 4 by ring]
    have hK_eq : K = C + 50 := rfl
    have hy3_pos : 0 < y ^ 3 := pow_pos hy_pos 3
    nlinarith
  -- θ((4/3)*x) - θ(x) > 0 implies there is a prime q in (⌊x⌋₊, ⌊(4/3)*x⌋₊]
  have hsum_diff : θ ((4 / 3) * x) - θ x =
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊(4 / 3) * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊(4 / 3) * x⌋₊).filter Nat.Prime := by
      refine Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right ?_)
      exact Nat.floor_mono (by linarith)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    have hfl_le : ⌊x⌋₊ ≤ ⌊(4 / 3) * x⌋₊ := Nat.floor_mono (by linarith)
    constructor
    · rintro ⟨⟨⟨_, hp_hi⟩, hpp⟩, hnot⟩
      refine ⟨⟨?_, hp_hi⟩, hpp⟩
      by_contra hle
      exact hnot ⟨⟨hpp.pos, by omega⟩, hpp⟩
    · rintro ⟨⟨hp_lo, hp_hi⟩, hpp⟩
      exact ⟨⟨⟨hpp.pos, hp_hi⟩, hpp⟩, fun h => by omega⟩
  rw [hsum_diff] at hdiff_pos
  have hne : ((Finset.Ioc ⌊x⌋₊ ⌊(4 / 3) * x⌋₊).filter Nat.Prime).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hdiff_pos
    exact lt_irrefl 0 hdiff_pos
  obtain ⟨q, hq_mem⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hq_mem
  refine ⟨q, hq_mem.2, ?_, ?_⟩
  · exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hq_mem.1.1)
  · exact (Nat.cast_le.mpr hq_mem.1.2).trans (Nat.floor_le (by linarith))

/-- Unconditional theorem (Ulas–Schinzel 2013): there exist infinitely many valid $k$ for
Erdős Problem 389 at $n = 2$ (and simultaneously $k - 1$ for $n = 3$). -/
@[category textbook, AMS 11]
theorem erdos389_two_three_infinitely_many :
    ∀ N : ℕ, ∃ M ≥ N + 2, Erdos389Dvd 2 (M - 1) ∧ Erdos389Dvd 3 (M - 2) := by
  obtain ⟨X₀, hX₀⟩ := exists_prime_in_four_thirds_eventually
  intro N
  set B := max (max (N + 10) 10) (Nat.ceil X₀ + 1)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes B
  have hpN : N + 10 ≤ p := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hpB
  have hp3 : 3 ≤ p := by omega
  have hp10 : 10 ≤ p := by omega
  have h3p2 : X₀ ≤ (3 * (p : ℝ)) / 2 := by
    have h1 : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
    have h2 : (Nat.ceil X₀ + 1 : ℕ) ≤ p := (le_max_right _ _).trans hpB
    have h2R : (Nat.ceil X₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨q, hq, hq_lo, hq_hi⟩ := hX₀ ((3 * (p : ℝ)) / 2) h3p2
  have h1 : 3 * p < 2 * q := by
    have : (3 * (p : ℝ)) < 2 * (q : ℝ) := by linarith
    exact_mod_cast this
  have h2le : q ≤ 2 * p := by
    have : (q : ℝ) ≤ 2 * (p : ℝ) := by linarith
    exact_mod_cast this
  have h2 : q < 2 * p := by
    rcases lt_or_eq_of_le h2le with hlt | heq
    · exact hlt
    · exfalso
      have h2dvd : 2 ∣ q := ⟨p, heq⟩
      rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  have hM_ge : N + 2 ≤ p * q := by nlinarith
  exact ⟨p * q, hM_ge, erdos389_two_three_of_primes hp hq hp3 h1 h2⟩

/-- Corollary: Erdős Problem 389 has infinitely many solutions $k$ for $n = 2$. -/
@[category textbook, AMS 11]
theorem erdos389_two_infinitely_many :
    ∀ N : ℕ, ∃ k ≥ N, Erdos389Dvd 2 k := by
  intro N
  obtain ⟨M, hM, h2, _⟩ := erdos389_two_three_infinitely_many N
  exact ⟨M - 1, by omega, h2⟩

/-- Corollary: Erdős Problem 389 has infinitely many solutions $k$ for $n = 3$. -/
@[category textbook, AMS 11]
theorem erdos389_three_infinitely_many :
    ∀ N : ℕ, ∃ k ≥ N, Erdos389Dvd 3 k := by
  intro N
  obtain ⟨M, hM, _, h3⟩ := erdos389_two_three_infinitely_many N
  exact ⟨M - 2, by omega, h3⟩

end ChebyshevFourThirds

/-! ### Section 8: Master general-$n$ reduction and theory of $\mathcal{A} = \{N : N \mid \binom{2N}{N}\}$ -/

/-- The Pomerance–Ford–Konyagin set $\mathcal{A} = \{N \ge 1 \mid N \mid \binom{2N}{N}\}$
(OEIS A014847). -/
def CentralBinomDvdSet : Set ℕ :=
  { N | 1 ≤ N ∧ N ∣ Nat.centralBinom N }

/-- The $m$-relaxed set $\mathcal{A}_m = \{N \ge 1 \mid \forall p > m \text{ prime}, \;
v_p(N) \le v_p(\binom{2N}{N})\}$. -/
def CentralBinomDvdAbove (m : ℕ) : Set ℕ :=
  { N | 1 ≤ N ∧ ∀ p : ℕ, p.Prime → m < p →
      N.factorization p ≤ (Nat.centralBinom N).factorization p }

/-- $\mathcal{A} \subseteq \mathcal{A}_m$ for every $m$. -/
@[category API, AMS 11]
theorem centralBinomDvdSet_subset_above (m : ℕ) :
    CentralBinomDvdSet ⊆ CentralBinomDvdAbove m := by
  intro N ⟨hN1, hdvd⟩
  refine ⟨hN1, fun p _ _ => ?_⟩
  exact Nat.factorization_le_factorization_of_dvd_right hdvd (by omega)
    (Nat.centralBinom_pos N).ne'

/-- Master exact characterization of Erdős Problem 389 for all $m \ge 2$ ($n = m + 1 \ge 3$)
and $k \ge 1$: the divisibility holds if and only if all primes $p \le m$ satisfy
`Erdos389AtPrime m k p` AND all $\lceil m/2 \rceil$ consecutive integers
$(m + k) - d$ ($0 \le d < \lceil m/2 \rceil$) belong to $\mathcal{A}_m$. -/
@[category API, AMS 11]
theorem erdos389Dvd_iff_small_primes_and_consecutive_A {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    Erdos389Dvd (m + 1) k ↔
      (∀ p : ℕ, p.Prime → p ≤ m → Erdos389AtPrime m k p) ∧
      (∀ d < (m + 1) / 2, (m + k - d) ∈ CentralBinomDvdAbove m) := by
  rw [erdos389Dvd_iff_forall_prime]
  constructor
  · intro hall
    refine ⟨fun p hp _ => hall p hp, fun d hd => ?_⟩
    refine ⟨by omega, fun p hp hmp => ?_⟩
    by_cases hdvd : p ∣ m + k - d
    · have hp2 : p ≠ 2 := by omega
      exact (erdos389AtPrime_iff_centralBinom_of_dvd hp hp2 hmp (by omega) hdvd).mp (hall p hp)
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _
  · rintro ⟨hsmall, hA⟩ p hp
    by_cases hpm : p ≤ m
    · exact hsmall p hp hpm
    · have hmp : m < p := by omega
      have hp2 : p ≠ 2 := by omega
      by_cases hmod : m ≤ 2 * ((m + k) % p)
      · exact erdos389AtPrime_of_two_mul_mod_ge hp hmp hmod
      · set d := (m + k) % p
        have hd_lt : d < (m + 1) / 2 := by omega
        have hdvd : p ∣ m + k - d := by
          have hdm := Nat.div_add_mod (m + k) p
          exact ⟨(m + k) / p, by omega⟩
        rw [erdos389AtPrime_iff_centralBinom_of_dvd hp hp2 hmp (by omega) hdvd]
        exact (hA d hd_lt).2 p hp hmp

/-- Master sufficient reduction for all $n = m + 1 \ge 3$: there exists a modulus $D \ge 1$
such that any $M > m$ with $D \mid M + 1$ whose $\lceil m/2 \rceil$ consecutive predecessors
$M, M - 1, \dots, M - \lceil m/2 \rceil + 1$ all lie in $\mathcal{A}$ solves Erdős Problem 389
for $n = m + 1$. -/
@[category API, AMS 11]
theorem erdos389_of_consecutive_A_mod (m : ℕ) (hm : 2 ≤ m) :
    ∃ D ≥ 1, ∀ M > m, D ∣ M + 1 →
      (∀ d < (m + 1) / 2, M - d ∈ CentralBinomDvdSet) →
      Erdos389Dvd (m + 1) (M - m) := by
  obtain ⟨D, hD1, hD⟩ := exists_modulus_small_primes m
  refine ⟨D, hD1, fun M hMm hDM hA => ?_⟩
  rw [erdos389Dvd_iff_small_primes_and_consecutive_A hm (by omega)]
  refine ⟨hD M hMm hDM, fun d hd => ?_⟩
  have heq : m + (M - m) - d = M - d := by omega
  rw [heq]
  exact centralBinomDvdSet_subset_above m (hA d hd)

/-- Pairing theorem for $n = 2L$ and $n = 2L + 1$: because $m = 2L - 1$ and $m' = 2L$ have the
same run length $L = \lceil m/2 \rceil = \lceil m'/2 \rceil$, any witness $M > 2L$ for $n = 2L$
automatically passes all primes $p > 2L$ for $n = 2L + 1$ as well. -/
@[category API, AMS 11]
theorem erdos389_odd_of_even_and_small_primes {L M : ℕ} (hL : 1 ≤ L) (hM : 2 * L < M)
    (heven : Erdos389Dvd (2 * L) (M - (2 * L - 1)))
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2 * L → Erdos389AtPrime (2 * L) (M - 2 * L) p) :
    Erdos389Dvd (2 * L + 1) (M - 2 * L) := by
  rw [erdos389Dvd_iff_small_primes_and_consecutive_A (by omega) (by omega)]
  refine ⟨hsmall, fun d hd => ?_⟩
  have heq1 : 2 * L + (M - 2 * L) - d = M - d := by omega
  rw [heq1]
  refine ⟨by omega, fun p hp hp2L => ?_⟩
  by_cases hdvd : p ∣ M - d
  · have hp2 : p ≠ 2 := by omega
    have hmp : 2 * L - 1 < p := by omega
    have h2d : 2 * d < 2 * L - 1 := by omega
    have heq2 : (2 * L - 1) + (M - (2 * L - 1)) - d = M - d := by omega
    have heven' : Erdos389Dvd ((2 * L - 1) + 1) (M - (2 * L - 1)) := by
      rwa [Nat.sub_add_cancel (by omega)]
    have hat := (erdos389Dvd_iff_forall_prime _ _).mp heven' p hp
    have hiff := erdos389AtPrime_iff_centralBinom_of_dvd (m := 2 * L - 1) (k := M - (2 * L - 1))
      (d := d) hp hp2 hmp h2d (by rwa [heq2])
    rw [heq2] at hiff
    exact hiff.mp hat
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
    exact Nat.zero_le _

/-- No odd prime power $p^e$ ($p \ge 3$, $e \ge 1$) belongs to
$\mathcal{A} = \{N : N \mid \binom{2N}{N}\}$. -/
@[category textbook, AMS 11]
theorem not_odd_prime_pow_mem_centralBinomDvdSet {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) : p ^ e ∉ CentralBinomDvdSet := by
  rintro ⟨_, hdvd⟩
  have hle := Nat.factorization_le_factorization_of_dvd_right hdvd
    (pow_ne_zero e hp.ne_zero) (Nat.centralBinom_pos _).ne' (a := p)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hle
  have hcb0 : (Nat.centralBinom (p ^ e)).factorization p = 0 := by
    have hlog : Nat.log p (2 * p ^ e) < e + 1 := by
      apply Nat.log_lt_of_lt_pow (by positivity)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos e)
    rw [Nat.centralBinom_eq_two_mul_choose,
      Nat.factorization_choose hp (n := 2 * p ^ e) (k := p ^ e) (by omega) hlog]
    have hsub : 2 * p ^ e - p ^ e = p ^ e := by omega
    rw [hsub, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hje : j ≤ e := by omega
    have hmod : p ^ e % p ^ j = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow p hje)
    rw [hmod, add_zero]
    exact not_le_of_gt (pow_pos hp.pos j)
  omega

/-- No power of two $2^e$ with $e \ge 2$ belongs to
$\mathcal{A} = \{N : N \mid \binom{2N}{N}\}$ (since $v_2(\binom{2^{e+1}}{2^e}) = 1 < e$). -/
@[category textbook, AMS 11]
theorem not_two_pow_mem_centralBinomDvdSet {e : ℕ} (he : 2 ≤ e) :
    2 ^ e ∉ CentralBinomDvdSet := by
  rintro ⟨_, hdvd⟩
  have hle := Nat.factorization_le_factorization_of_dvd_right hdvd
    (pow_ne_zero e (by norm_num)) (Nat.centralBinom_pos _).ne' (a := 2)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
    mul_one] at hle
  have hcb1 : (Nat.centralBinom (2 ^ e)).factorization 2 ≤ 1 := by
    have hlog : Nat.log 2 (2 * 2 ^ e) < e + 2 := by
      apply Nat.log_lt_of_lt_pow (by positivity)
      rw [show e + 2 = (e + 1) + 1 by omega, pow_succ', pow_succ']
      nlinarith [pow_pos (by norm_num : 0 < 2) e]
    rw [Nat.centralBinom_eq_two_mul_choose,
      Nat.factorization_choose Nat.prime_two (n := 2 * 2 ^ e) (k := 2 ^ e) (by omega) hlog]
    have hsub : 2 * 2 ^ e - 2 ^ e = 2 ^ e := by omega
    rw [hsub]
    have hsub_sing : {i ∈ Finset.Ico 1 (e + 2) | 2 ^ i ≤ 2 ^ e % 2 ^ i + 2 ^ e % 2 ^ i} ⊆
        {e + 1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hi ⊢
      by_contra hne
      have hie : i ≤ e := by omega
      have hmod : 2 ^ e % 2 ^ i = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hie)
      rw [hmod, add_zero] at hi
      exact (not_le_of_gt (pow_pos (by norm_num : 0 < 2) i)) hi.2
    exact (Finset.card_le_card hsub_sing).trans (by simp)
  omega

/-- General safe-band criterion for $\mathcal{A}$: if $N \ge 1$ is squarefree and every prime
factor $p \mid N$ lies in a safe band $(2a + 1) p^j \le 2 N < 2(a + 1) p^j$ for some
$j \ge 1, a \ge 0$, then $N \in \mathcal{A}$ (i.e. $N \mid \binom{2N}{N}$). -/
@[category API, AMS 11]
theorem mem_centralBinomDvdSet_of_safe_bands {N : ℕ} (hN : 1 ≤ N)
    (hsqf : ∀ p : ℕ, p.Prime → N.factorization p ≤ 1)
    (hband : ∀ p : ℕ, p.Prime → p ∣ N →
      ∃ j ≥ 1, ∃ a : ℕ, (2 * a + 1) * p ^ j ≤ 2 * N ∧ 2 * N < 2 * (a + 1) * p ^ j) :
    N ∈ CentralBinomDvdSet := by
  refine ⟨hN, ?_⟩
  rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_pos N).ne', Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hdvd : p ∣ N
    · obtain ⟨j, hj1, a, hlo, hhi⟩ := hband p hp hdvd
      have hfac_le : N.factorization p ≤ 1 := hsqf p hp
      have hcb_ge : 1 ≤ (Nat.centralBinom N).factorization p := by
        have hlog : Nat.log p (2 * N) < max (Nat.log p (2 * N)) j + 1 := by omega
        rw [Nat.centralBinom_eq_two_mul_choose,
          Nat.factorization_choose hp (n := 2 * N) (k := N) (by omega) hlog]
        have hsub : 2 * N - N = N := by omega
        rw [hsub]
        refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩⟩
        have hdiv_ge : a * p ^ j ≤ N := by nlinarith [pow_pos hp.pos j]
        have hadd : a * p ^ j + (N - a * p ^ j) = N := Nat.add_sub_cancel' hdiv_ge
        have hrem_lt : N - a * p ^ j < p ^ j := by nlinarith [pow_pos hp.pos j]
        have hmod : N % p ^ j = N - a * p ^ j := by
          have heq : N = p ^ j * a + (N - a * p ^ j) := by
            rw [mul_comm]; omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        rw [hmod]
        nlinarith [pow_pos hp.pos j]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-! ### Section 9: Ultra-fast prime-factor certificate verifier and `erdos389_up_to_21` -/

/-- Structural lemma: if `isCompositeUpTo q dMax = false`, then `q` has no divisor `d`
with `2 ≤ d ≤ dMax` and `d < q`. -/
@[category API, AMS 11]
theorem not_dvd_of_isCompositeUpTo_false {q dMax : ℕ}
    (h : isCompositeUpTo q dMax = false) :
    ∀ d, 2 ≤ d → d ≤ dMax → d < q → ¬ d ∣ q := by
  induction dMax with
  | zero => intro d hd2 hd0; omega
  | succ k ih =>
    unfold isCompositeUpTo at h
    split_ifs at h with h1 h2
    · simp only [Nat.blt_eq] at h1
      intro d hd2 hdk; omega
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, not_and] at h2
      intro d hd2 hdk hdq hdvd
      by_cases hdeq : d = k + 1
      · subst hdeq
        exact h2 hdq (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h d hd2 (by omega) hdq hdvd

/-- Fast kernel-reducible primality checker: verifies `2 ≤ q`, `q < (dMax + 1)^2`, and
no proper divisor `2 ≤ d ≤ dMax`. -/
def isPrimeTrial (q dMax : ℕ) : Bool :=
  Nat.ble 2 q && Nat.blt q ((dMax + 1) * (dMax + 1)) && !isCompositeUpTo q dMax

/-- Soundness of `isPrimeTrial`: `isPrimeTrial q dMax = true → q.Prime`. -/
@[category API, AMS 11]
theorem prime_of_isPrimeTrial {q dMax : ℕ} (h : isPrimeTrial q dMax = true) :
    q.Prime := by
  unfold isPrimeTrial at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨hq2, hq_sq⟩, hnc⟩ := h
  by_contra hnotp
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ q := Nat.minFac_dvd q
  have hp_lt_q : p < q :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) fun heq => hnotp (heq ▸ hp)
  have hp_sq : p * p ≤ q := by
    have := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using this
  have hp_le_dMax : p ≤ dMax := by
    by_contra hgt
    push Not at hgt
    have : (dMax + 1) * (dMax + 1) ≤ p * p := by nlinarith
    omega
  exact not_dvd_of_isCompositeUpTo_false hnc p hp.two_le hp_le_dMax hp_lt_q hp_dvd

/-- Fast Legendre inequality check at a single prime `p` with fuel `f`. -/
def legendreOk (m k f p : ℕ) : Bool :=
  Nat.ble (2 * legendreFuel p (m + k) f)
    (legendreFuel p (m + 2 * k) f + legendreFuel p m f)

/-- Verify prime-factorization certificates for $M - d$ ($0 \le d < (m+1)/2$):
every factor is prime (via `isPrimeTrial`) and satisfies `legendreOk`. -/
def checkPrimeCerts (m k f dMax : ℕ) (certs : List (List ℕ)) : Bool :=
  Nat.beq certs.length ((m + 1) / 2) &&
    (List.range ((m + 1) / 2)).all fun d =>
      match certs[d]? with
      | none => false
      | some fs =>
        Nat.beq fs.prod ((m + k) - d) &&
          fs.all fun q => isPrimeTrial q dMax && legendreOk m k f q

/-- Ultra-fast kernel-checkable certificate theorem for `Erdos389Dvd (m + 1) k`:
checks only primes $p \le m$ plus the exact prime factors of $M, M-1, \dots, M - \lceil m/2 \rceil + 1$
(pure kernel `decide +kernel`, zero `native_decide`). -/
@[category API, AMS 11]
theorem erdos389Dvd_of_prime_certs {m k f dMax : ℕ} {certs : List (List ℕ)}
    (hf : m + 2 * k < 2 ^ f)
    (hsmall : checkRangeFuel m k f m m = true)
    (hcerts : checkPrimeCerts m k f dMax certs = true) :
    Erdos389Dvd (m + 1) k := by
  rw [erdos389Dvd_iff_forall_prime]
  intro p hp
  by_cases hpm : p ≤ m
  · exact erdos389AtPrime_of_checkRangeFuel hf hsmall p hp hpm
  · have hmp : m < p := by omega
    by_cases hmod : m ≤ 2 * ((m + k) % p)
    · exact erdos389AtPrime_of_two_mul_mod_ge hp hmp hmod
    · set d := (m + k) % p
      have hd_lt : d < (m + 1) / 2 := by omega
      unfold checkPrimeCerts at hcerts
      simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hcerts
      have hd_all := hcerts.2 d (List.mem_range.mpr hd_lt)
      have hlen : d < certs.length := by omega
      rw [List.getElem?_eq_getElem hlen] at hd_all
      simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hd_all
      have hpdvd : p ∣ (m + k) - d := by
        have hdiv := Nat.div_add_mod (m + k) p
        exact ⟨(m + k) / p, by omega⟩
      rw [← hd_all.1] at hpdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_list_prod hp hpdvd
      obtain ⟨hq_prime_b, hq_ok⟩ := hd_all.2 q hq_mem
      have hq_prime : q.Prime := prime_of_isPrimeTrial hq_prime_b
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
      subst hpeq
      unfold legendreOk at hq_ok
      simp only [Nat.ble_eq] at hq_ok
      have hlog : Nat.log p (m + 2 * k) < f + 1 := by
        by_cases h0 : m + 2 * k = 0
        · simp [h0]
        · have hpf : m + 2 * k < p ^ f :=
            hf.trans_le (Nat.pow_le_pow_left hp.two_le f)
          exact (Nat.log_lt_of_lt_pow h0 hpf).trans (Nat.lt_succ_self f)
      rw [erdos389AtPrime_iff_floor_sum hp hlog]
      simpa only [legendreFuel_eq_sum] using hq_ok

/-- Kernel-checked witnesses for Erdős Problem 389 for all $1 \le n \le 21$ (up to
$k = 1{,}019{,}547{,}825$, verified entirely in the Lean kernel without `native_decide`).
Even cases $n = 2L$ use `erdos389Dvd_of_prime_certs`; odd cases $n = 2L + 1$ reuse the even
witness via the pairing theorem `erdos389_odd_of_even_and_small_primes`. -/
@[category textbook, AMS 11]
theorem erdos389_up_to_21 :
    ∀ n, 1 ≤ n → n ≤ 21 → ∃ k ≥ 1, Erdos389Dvd n k := by
  have h12 : Erdos389Dvd 12 3648830 :=
    erdos389Dvd_of_prime_certs (m := 11) (k := 3648830) (f := 23) (dMax := 51)
      (certs := [
        [7, 383, 1361],
        [2, 2, 2, 3, 5, 13, 2339],
        [1427, 2557],
        [2, 29, 53, 1187],
        [3, 61, 127, 157],
        [2, 2, 19, 41, 1171]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 : Erdos389Dvd 14 7979077 :=
    erdos389Dvd_of_prime_certs (m := 13) (k := 7979077) (f := 24) (dMax := 63)
      (certs := [
        [2, 5, 7, 31, 3677],
        [29, 503, 547],
        [2, 2, 2, 2, 3, 13, 19, 673],
        [37, 379, 569],
        [2, 17, 331, 709],
        [3, 3, 5, 233, 761],
        [2, 2, 509, 3919]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h16 : Erdos389Dvd 16 58068862 :=
    erdos389Dvd_of_prime_certs (m := 15) (k := 58068862) (f := 27) (dMax := 93)
      (certs := [
        [43, 613, 2203],
        [2, 2, 3, 47, 149, 691],
        [5, 5, 5, 29, 83, 193],
        [2, 41, 239, 2963],
        [3, 3, 3, 37, 37, 1571],
        [2, 2, 2, 17, 73, 5849],
        [7, 7, 7, 79, 2143],
        [2, 3, 5, 227, 8527]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h18 : Erdos389Dvd 18 255278295 :=
    erdos389Dvd_of_prime_certs (m := 17) (k := 255278295) (f := 29) (dMax := 148)
      (certs := [
        [2, 2, 2, 1459, 21871],
        [23, 1787, 6211],
        [2, 3, 5, 7, 269, 4519],
        [11, 13, 59, 79, 383],
        [2, 2, 67, 101, 9431],
        [3, 17, 443, 11299],
        [2, 7417, 17209],
        [5, 2927, 17443],
        [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 31, 353]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h20 : Erdos389Dvd 20 1019547825 :=
    erdos389Dvd_of_prime_certs (m := 19) (k := 1019547825) (f := 31) (dMax := 208)
      (certs := [
        [2, 2, 7, 67, 199, 2731],
        [3, 15013, 22637],
        [2, 179, 1039, 2741],
        [13, 23, 181, 18839],
        [2, 2, 2, 2, 2, 2, 3, 5, 31, 34259],
        [37, 61, 557, 811],
        [2, 29, 409, 42979],
        [3, 3, 3, 7, 11, 653, 751],
        [2, 2, 13127, 19417],
        [5, 137, 1217, 1223]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n hn1 hn21
  by_cases h11 : n ≤ 11
  · exact erdos389_up_to_11 n hn1 h11
  interval_cases n
  · exact ⟨3648830, by omega, h12⟩
  · exact ⟨3648829, by omega, erdos389_odd_of_even_and_small_primes (L := 6) (M := 3648841)
      (by omega) (by omega) h12
      (erdos389AtPrime_of_checkRangeFuel (m := 12) (k := 3648829) (f := 23) (dMax := 12) (B := 12)
        (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨7979077, by omega, h14⟩
  · exact ⟨7979076, by omega, erdos389_odd_of_even_and_small_primes (L := 7) (M := 7979090)
      (by omega) (by omega) h14
      (erdos389AtPrime_of_checkRangeFuel (m := 14) (k := 7979076) (f := 24) (dMax := 14) (B := 14)
        (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨58068862, by omega, h16⟩
  · exact ⟨58068861, by omega, erdos389_odd_of_even_and_small_primes (L := 8) (M := 58068877)
      (by omega) (by omega) h16
      (erdos389AtPrime_of_checkRangeFuel (m := 16) (k := 58068861) (f := 27) (dMax := 16) (B := 16)
        (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨255278295, by omega, h18⟩
  · exact ⟨255278294, by omega, erdos389_odd_of_even_and_small_primes (L := 9) (M := 255278312)
      (by omega) (by omega) h18
      (erdos389AtPrime_of_checkRangeFuel (m := 18) (k := 255278294) (f := 29) (dMax := 18) (B := 18)
        (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨1019547825, by omega, h20⟩
  · exact ⟨1019547824, by omega, erdos389_odd_of_even_and_small_primes (L := 10) (M := 1019547844)
      (by omega) (by omega) h20
      (erdos389AtPrime_of_checkRangeFuel (m := 20) (k := 1019547824) (f := 31) (dMax := 20) (B := 20)
        (by decide +kernel) (by decide +kernel))⟩

end Erdos389Proofs
