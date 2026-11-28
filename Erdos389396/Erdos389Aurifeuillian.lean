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
public import Erdos389396.Erdos389Obstructions
public import Erdos389396.Erdos389Schinzel

/-!
# Erdős Problem #389: Full Conditional Proof from Schinzel's Hypothesis H Alone

This file discharges the extra hypothesis `CyclotomicCarryExponents` and proves
`SchinzelHypothesisH → Erdos389.erdos_389` (with infinitely many valid `k` for every `n ≥ 1`)
from Schinzel's Hypothesis H **alone**, using a non-cyclotomic Aurifeuillian Balog–Wooley family.

## Construction overview

For any run length $L \ge 1$:
1. Pick $P_L = 8 \prod_{3 \le r \le \max(L, 4)} r$, a prime $y > \max(L, 4)$, and a modulus
   $M_0 = P_L u > 4 y^4$ with $\gcd(y, M_0) = 1$ such that the inverse $x = y^{-4} \bmod M_0$
   places both fractional parts $\{2(y + 1) x / M_0\}$ and $\{-2(y - 1) x / M_0\}$ strictly inside
   $(\frac{1}{2}, 1)$. Let $a \equiv -y^{-2} \pmod{M_0}$ (automatically $a \equiv 3 \pmod 4$).
2. Apply `SchinzelHypothesisH` once to the $L$ linear polynomials $M_0 t + (M_0 j + a)$
   ($0 \le j < L$) to obtain $L$ distinct primes $p_j = K + M_0 j$ with $p_j \equiv 3 \pmod 4$,
   $p_j \equiv a \pmod{M_0}$, $p_j > M_0$, and $p_{L-1} < 2 p_0$.
3. For every prime $p \equiv 3 \pmod 4$, construct the Aurifeuillian factorization
   $$p^p Y^{2p} + 1 = (p Y^2 + 1) \cdot L_p(Y) \cdot M_p(Y)$$
   in $\mathbb{Z}[Y]$ purely algebraically via the quadratic Gauss sum in $\mathbb{Q}(\zeta_p)$,
   proving $\deg L_p = \deg M_p = p - 1$, irreducibility over $\mathbb{Q}$, $L_p(0) = \pm 1$, and
   the universal closed-form quadratic quotients
   $$Q_L(Y) = p Y^2 + 2 p Y + (2 p + 1), \qquad Q_M(Y) = p Y^2 - 2 p Y + (2 p + 1)$$
   satisfying $\deg((p^p Y^{2p} + 1) - Q_L L_p^2) < 2(p - 1)$ and
   $\deg((p^p Y^{2p} + 1) - Q_M M_p^2) < 2(p - 1)$.
4. Build the consecutive Balog–Wooley run
   $$N_j(w) = \frac{C (Q w + r_0)^{2 G} + K}{M_0} + j
            = p_j D_j \cdot P^*_{0, j}(w) \cdot L_{p_j}(Y_j(w)) \cdot M_{p_j}(Y_j(w)),$$
   where $G = \prod p_j$, $C = p_j^{p_j + 1} A_j^{2 p_j}$, $Y_j(w) = A_j (Q w + r_0)^{G/p_j} \equiv y \pmod{M_0}$,
   and $r_0$ is Hensel-lifted so that every prime $r \mid M_0$ clears carries and every $r \nmid M_0$
   avoids dividing all $3 L$ factors at $Q w + r_0 \equiv 0 \pmod r$.
5. Apply `SchinzelHypothesisH` a second time to the $3 L$ irreducible, admissible polynomials
   $\{P^*_{0, j}, L_{p_j}(Y_j), M_{p_j}(Y_j)\}_{0 \le j < L}$. All four prime types clear their
   Kummer carries:
   - $r \mid M_0$ via Hensel small-prime clearing,
   - $p_j$ via the $p_j$-adic expansion of $1/M_0 \pmod{p_j^2}$ (since $q_2 \equiv -y^4 \pmod{M_0}$
     forces $q_2 > M_0 / 2$),
   - $P^*_{0, j}(w)$ via the negative-LC remainder criterion at $j = 3$ from the binomial cubic
     decomposition of $(U - 1)^{p_j} + 1$,
   - $L_{p_j}(Y_j(w))$ and $M_{p_j}(Y_j(w))$ via the fractional-quotient carry criterion since
     $p_j Q_L(y) / M_0 \bmod 1$ and $p_j Q_M(y) / M_0 \bmod 1$ both lie in $(\frac{1}{2}, 1)$.
-/

@[expose] public section

namespace Erdos389Proofs

open scoped BigOperators

/-! ### Section 1: Elementary helpers (polynomial evaluation, Capelli, and carry bands) -/

@[category API, AMS 11]
private lemma eval_int_pos_eventually'' (f : Polynomial ℤ) (hpos : 0 < f.leadingCoeff) :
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
      have h1 : ∑ i ∈ Finset.range f.natDegree,
            (-(f.coeff i).natAbs : ℤ) * (z : ℤ) ^ (f.natDegree - 1) ≤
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
      have h2 : ∑ i ∈ Finset.range f.natDegree,
            (-(f.coeff i).natAbs : ℤ) * (z : ℤ) ^ (f.natDegree - 1) =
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

@[category API, AMS 11]
private lemma one_le_padicValNat_centralBinom_of_safe_band' {p N j a : ℕ}
    (hp : p.Prime) (hN : 0 < N) (hj : 1 ≤ j)
    (hlo : (2 * a + 1) * p ^ j ≤ 2 * N) (hhi : 2 * N < 2 * (a + 1) * p ^ j) :
    1 ≤ padicValNat p (Nat.centralBinom N) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [← Nat.factorization_def _ hp]
  have hlt_pow : 2 * N < p ^ (max (j + 1) (2 * N + 1)) := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 2 * N < 2 ^ (2 * N + 1) := by
      have : 2 * N < 2 ^ (2 * N) := Nat.lt_two_pow_self
      rw [pow_succ']; omega
    calc 2 * N < 2 ^ (2 * N + 1) := h1
      _ ≤ p ^ (2 * N + 1) := Nat.pow_le_pow_left hp2 _
      _ ≤ p ^ (max (j + 1) (2 * N + 1)) := Nat.pow_le_pow_right hp.pos (le_max_right _ _)
  have hlog : Nat.log p (2 * N) < max (j + 1) (2 * N + 1) :=
    Nat.log_lt_of_lt_pow (by omega) hlt_pow
  have hfac := Nat.factorization_choose hp (show N ≤ 2 * N by omega) hlog
  rw [hfac]
  have hj_mem : j ∈ Finset.Ico 1 (max (j + 1) (2 * N + 1)) :=
    Finset.mem_Ico.mpr ⟨hj, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)⟩
  have hcar : p ^ j ≤ N % p ^ j + (2 * N - N) % p ^ j := by
    have h2Nsub : 2 * N - N = N := by omega
    rw [h2Nsub]
    have hdiv : N / p ^ j = a := by
      have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      have hle : a * p ^ j ≤ N := by nlinarith
      have hlt : N < (a + 1) * p ^ j := by nlinarith
      exact Nat.div_eq_of_lt_le hle hlt
    have hmod : N % p ^ j = N - a * p ^ j := by
      have h := Nat.div_add_mod N (p ^ j)
      rw [hdiv, mul_comm] at h
      exact Nat.eq_sub_of_add_eq' h
    have h1 : p ^ j ≤ 2 * (N - a * p ^ j) := by
      have hle : a * p ^ j ≤ N := by nlinarith
      zify [hle] at hlo ⊢
      linarith
    rw [hmod]; omega
  exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hcar⟩⟩

/-- **Fractional-quotient base-$P(w)$ carry criterion:**
If $M_0 \cdot N(w) = Q_0(w) \cdot P(w)^2 + R_0(w)$ in $\mathbb{Z}[w]$ with $M_0 \ge 1$,
$\mathrm{lc}(P) > 0$, $\mathrm{lc}(Q_0) > 0$, $\deg R_0 < 2 \deg P$, and $Q_0(w) \equiv u \pmod{M_0}$
for all $w \in \mathbb{N}$ where $M_0 < 2 u < 2 M_0$, then for all sufficiently large $w \in \mathbb{N}$
with $P(w)$ prime we have $v_{P(w)}\binom{2 N(w)}{N(w)} \ge 1$. -/
@[category research solved, AMS 11]
theorem poly_frac_quot_base_carry_eventually
    (N P Q₀ R₀ : Polynomial ℤ) (M₀ u : ℕ)
    (hM₀ : 1 ≤ M₀) (hlo_u : M₀ < 2 * u) (hhi_u : u < M₀)
    (hP : 0 < P.leadingCoeff) (hQ₀ : 0 < Q₀.leadingCoeff)
    (hdeg : R₀.natDegree < 2 * P.natDegree)
    (heq : Polynomial.C (M₀ : ℤ) * N = Q₀ * P ^ 2 + R₀)
    (hmod : ∀ w : ℕ, Q₀.eval (w : ℤ) % (M₀ : ℤ) = (u : ℤ)) :
    ∃ W₀ : ℕ, ∀ w ≥ W₀,
      0 < P.eval (w : ℤ) ∧ 0 < N.eval (w : ℤ) ∧
      ((P.eval (w : ℤ)).natAbs.Prime →
        1 ≤ padicValNat (P.eval (w : ℤ)).natAbs (N.eval (w : ℤ)).natAbs.centralBinom) := by
  have hP2_lc : 0 < (P ^ 2).leadingCoeff := by
    rw [Polynomial.leadingCoeff_pow]; exact pow_pos hP 2
  have hP2_deg : (P ^ 2).natDegree = 2 * P.natDegree := by
    rw [Polynomial.natDegree_pow]
  have hdom1_lc : 0 < (Polynomial.C (2 * (u : ℤ) - (M₀ : ℤ)) * P ^ 2 + Polynomial.C 2 * R₀).leadingCoeff := by
    have hc1 : (0 : ℤ) < 2 * (u : ℤ) - (M₀ : ℤ) := by omega
    have hlead1 : 0 < (Polynomial.C (2 * (u : ℤ) - (M₀ : ℤ)) * P ^ 2).leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]; exact mul_pos hc1 hP2_lc
    have hdeg1 : (Polynomial.C (2 * (u : ℤ) - (M₀ : ℤ)) * P ^ 2).natDegree = 2 * P.natDegree := by
      rw [Polynomial.natDegree_C_mul hc1.ne', hP2_deg]
    by_cases hR0 : R₀ = 0
    · rw [hR0, mul_zero, add_zero]; exact hlead1
    · have hdegR : (Polynomial.C 2 * R₀).natDegree < (Polynomial.C (2 * (u : ℤ) - (M₀ : ℤ)) * P ^ 2).natDegree := by
        rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0), hdeg1]; exact hdeg
      rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hdegR)]
      exact hlead1
  have hdom2_lc : 0 < (Polynomial.C (2 * (M₀ : ℤ) - 2 * (u : ℤ)) * P ^ 2 - Polynomial.C 2 * R₀).leadingCoeff := by
    have hc2 : (0 : ℤ) < 2 * (M₀ : ℤ) - 2 * (u : ℤ) := by omega
    have hlead2 : 0 < (Polynomial.C (2 * (M₀ : ℤ) - 2 * (u : ℤ)) * P ^ 2).leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]; exact mul_pos hc2 hP2_lc
    have hdeg2 : (Polynomial.C (2 * (M₀ : ℤ) - 2 * (u : ℤ)) * P ^ 2).natDegree = 2 * P.natDegree := by
      rw [Polynomial.natDegree_C_mul hc2.ne', hP2_deg]
    by_cases hR0 : R₀ = 0
    · rw [hR0, mul_zero, sub_zero]; exact hlead2
    · have hdegR : (- (Polynomial.C 2 * R₀)).natDegree <
          (Polynomial.C (2 * (M₀ : ℤ) - 2 * (u : ℤ)) * P ^ 2).natDegree := by
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0), hdeg2]
        exact hdeg
      rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hdegR)]
      exact hlead2
  obtain ⟨W₁, hW₁⟩ := eval_int_pos_eventually'' P hP
  obtain ⟨W₂, hW₂⟩ := eval_int_pos_eventually'' Q₀ hQ₀
  obtain ⟨W₃, hW₃⟩ := eval_int_pos_eventually''
    (Polynomial.C (2 * (u : ℤ) - (M₀ : ℤ)) * P ^ 2 + Polynomial.C 2 * R₀) hdom1_lc
  obtain ⟨W₄, hW₄⟩ := eval_int_pos_eventually''
    (Polynomial.C (2 * (M₀ : ℤ) - 2 * (u : ℤ)) * P ^ 2 - Polynomial.C 2 * R₀) hdom2_lc
  refine ⟨max (max W₁ W₂) (max W₃ W₄), fun w hw => ?_⟩
  have hPw : 0 < P.eval (w : ℤ) := hW₁ w (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw)
  have hQw : 0 < Q₀.eval (w : ℤ) := hW₂ w (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw)
  have hd1 : 0 < (2 * (u : ℤ) - (M₀ : ℤ)) * (P.eval (w : ℤ)) ^ 2 + 2 * R₀.eval (w : ℤ) := by
    have := hW₃ w (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw)
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using this
  have hd2 : 0 < (2 * (M₀ : ℤ) - 2 * (u : ℤ)) * (P.eval (w : ℤ)) ^ 2 - 2 * R₀.eval (w : ℤ) := by
    have := hW₄ w (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw)
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using this
  have hev : (M₀ : ℤ) * N.eval (w : ℤ) = Q₀.eval (w : ℤ) * (P.eval (w : ℤ)) ^ 2 + R₀.eval (w : ℤ) := by
    have := congrArg (Polynomial.eval (w : ℤ)) heq
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using this
  let q_int : ℤ := Q₀.eval (w : ℤ) / (M₀ : ℤ)
  have hQ_decomp : Q₀.eval (w : ℤ) = (M₀ : ℤ) * q_int + (u : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv (Q₀.eval (w : ℤ)) (M₀ : ℤ)
    rw [hmod w, add_comm] at hdiv
    exact hdiv.symm
  have hq_nn : 0 ≤ q_int := Int.ediv_nonneg hQw.le (by omega)
  have hlo_int : (2 * q_int + 1) * (P.eval (w : ℤ)) ^ 2 ≤ 2 * N.eval (w : ℤ) := by
    have hMpos : (0 : ℤ) < (M₀ : ℤ) := by omega
    have hmul : (M₀ : ℤ) * ((2 * q_int + 1) * (P.eval (w : ℤ)) ^ 2) ≤ (M₀ : ℤ) * (2 * N.eval (w : ℤ)) := by
      have : (M₀ : ℤ) * (2 * N.eval (w : ℤ)) = 2 * ((M₀ : ℤ) * N.eval (w : ℤ)) := by ring
      rw [this, hev, hQ_decomp]
      nlinarith
    nlinarith
  have hhi_int : 2 * N.eval (w : ℤ) < 2 * (q_int + 1) * (P.eval (w : ℤ)) ^ 2 := by
    have hMpos : (0 : ℤ) < (M₀ : ℤ) := by omega
    have hmul : (M₀ : ℤ) * (2 * N.eval (w : ℤ)) < (M₀ : ℤ) * (2 * (q_int + 1) * (P.eval (w : ℤ)) ^ 2) := by
      have : (M₀ : ℤ) * (2 * N.eval (w : ℤ)) = 2 * ((M₀ : ℤ) * N.eval (w : ℤ)) := by ring
      rw [this, hev, hQ_decomp]
      nlinarith
    nlinarith
  have hNw : 0 < N.eval (w : ℤ) := by
    have : (0 : ℤ) < (P.eval (w : ℤ)) ^ 2 := pow_pos hPw 2
    nlinarith
  refine ⟨hPw, hNw, fun hPpr => ?_⟩
  apply one_le_padicValNat_centralBinom_of_safe_band' hPpr (by omega) (by omega : 1 ≤ 2) (a := q_int.natAbs)
  · zify
    rw [abs_of_nonneg hq_nn, abs_of_pos hPw, abs_of_pos hNw]
    exact hlo_int
  · zify
    rw [abs_of_nonneg hq_nn, abs_of_pos hPw, abs_of_pos hNw]
    exact hhi_int

/-! ### Section 2: Aurifeuillian factorization of $p^p Y^{2p} + 1$ for every prime $p \equiv 3 \pmod 4$ -/

/-- Helper: coefficients of `∏ i ∈ s, (X - C (r i))` at degrees `card s`, `card s - 1`, `card s - 2`. -/
@[category API, AMS 11]
private lemma prod_X_sub_C_top_coeffs {F : Type*} [Field F] [CharZero F]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → F) :
    let P : Polynomial F := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    P.Monic ∧ P.natDegree = s.card ∧
    (1 ≤ s.card → P.coeff (s.card - 1) = - ∑ i ∈ s, r i) ∧
    (2 ≤ s.card → 2 * P.coeff (s.card - 2) = (∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2) := by
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    obtain ⟨hm, hd, hc1, hc2⟩ := ih
    let P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    let Q := (Polynomial.X - Polynomial.C (r a)) * P
    have hQeq : (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r i))) = Q := by
      rw [Finset.prod_insert ha]
    rw [hQeq, Finset.card_insert_of_notMem ha]
    have hlin_monic : (Polynomial.X - Polynomial.C (r a)).Monic := Polynomial.monic_X_sub_C (r a)
    have hlin_deg : (Polynomial.X - Polynomial.C (r a)).natDegree = 1 := Polynomial.natDegree_X_sub_C (r a)
    have hQm : Q.Monic := hlin_monic.mul hm
    have hQd : Q.natDegree = s.card + 1 := by
      rw [Polynomial.Monic.natDegree_mul hlin_monic hm, hlin_deg, hd]; ring
    have hQcoeff : ∀ k, Q.coeff (k + 1) = P.coeff k - r a * P.coeff (k + 1) := by
      intro k
      simp only [Q, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    refine ⟨hQm, hQd, ?_, ?_⟩
    · intro _
      rw [Nat.add_sub_cancel, Finset.sum_insert ha]
      rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
      · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs0
        subst hs_emp
        simp [Q, P]
      · have hPtop : P.coeff s.card = 1 := by rw [← hd]; exact hm.leadingCoeff
        have hPprev : P.coeff (s.card - 1) = - ∑ i ∈ s, r i := hc1 hspos
        have hstep := hQcoeff (s.card - 1)
        rw [Nat.sub_add_cancel hspos] at hstep
        rw [hstep, hPtop, hPprev]
        ring
    · intro hcard2
      have hs1 : 1 ≤ s.card := by omega
      rw [show s.card + 1 - 2 = s.card - 1 by omega, Finset.sum_insert ha, Finset.sum_insert ha]
      rcases Nat.eq_or_lt_of_le hs1 with hs_eq1 | hs_ge2
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hs_eq1.symm
        subst hb
        simp only [Finset.card_singleton, Nat.sub_self, Finset.sum_singleton]
        have hQ0 : Q.coeff 0 = r a * r b := by
          simp [Q, P, Polynomial.coeff_zero_eq_eval_zero]
        rw [hQ0]; ring
      · have hPprev : P.coeff (s.card - 1) = - ∑ i ∈ s, r i := hc1 hs1
        have hPprev2 : 2 * P.coeff (s.card - 2) = (∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, r i ^ 2 := hc2 hs_ge2
        have hstep := hQcoeff (s.card - 2)
        rw [show s.card - 2 + 1 = s.card - 1 by omega] at hstep
        rw [hstep, hPprev]
        linear_combination hPprev2

/-- Helper: product of `(T + C (ζ^a))` over `a : ZMod p` equals `T^p + 1` for odd prime `p`. -/
@[category API, AMS 11]
private lemma prod_add_zmodChar_eq_pow_add_one {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] (hp : p.Prime) (hp_odd : Odd p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (T : Polynomial K) :
    ∏ a : ZMod p, (T + Polynomial.C (AddChar.zmodChar p hζ.pow_eq_one a)) = T ^ p + 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let ψ : AddChar (ZMod p) K := AddChar.zmodChar p hζ.pow_eq_one
  have hXp : (∏ a : ZMod p, (Polynomial.X - Polynomial.C (ψ a))) = Polynomial.X ^ p - 1 := by
    have hdvd : (∏ a : ZMod p, (Polynomial.X - Polynomial.C (ψ a))) ∣ Polynomial.X ^ p - 1 := by
      apply Finset.prod_dvd_of_coprime
      · intro a _ b _ hab
        apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        apply isUnit_iff_ne_zero.mpr
        intro hsub
        have heq := sub_eq_zero.mp hsub
        simp only [ψ, AddChar.zmodChar_apply] at heq
        exact hab ((ZMod.val_injective p) (hζ.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt b))) heq))
      · intro a _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        simp only [ψ, AddChar.zmodChar_apply]
        rw [← pow_mul, mul_comm a.val p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hPm : (∏ a : ZMod p, (Polynomial.X - Polynomial.C (ψ a))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)
    have hPd : (∏ a : ZMod p, (Polynomial.X - Polynomial.C (ψ a))).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
      simp [ZMod.card p]
    have hXpm : (Polynomial.X ^ p - 1 : Polynomial K).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
    have hXpd : (Polynomial.X ^ p - 1 : Polynomial K).natDegree = p :=
      Polynomial.natDegree_X_pow_sub_C
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hXpm.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hXpd, Polynomial.Monic.natDegree_mul' hPm hq_ne, hPd] at this; omega
    have hq_m : q.Monic := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [hXpm.leadingCoeff, Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul] at this
      exact this.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_m hq_deg, mul_one]
  have hcomp := congrArg (fun f => f.comp (-T)) hXp
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.one_comp] at hcomp
  have hlhs : ∏ a : ZMod p, (-T - Polynomial.C (ψ a)) =
      -(∏ a : ZMod p, (T + Polynomial.C (ψ a))) := by
    have hrew : ∀ a : ZMod p, (-T - Polynomial.C (ψ a)) = (-1 : Polynomial K) * (T + Polynomial.C (ψ a)) := by
      intro a; ring
    simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card p,
      hp_odd.neg_one_pow, neg_one_mul]
  rw [hlhs, hp_odd.neg_pow] at hcomp
  linear_combination -hcomp

/-- Helper: coefficients of `P.comp (-X)` are `(-1)^k * P.coeff k`. -/
@[category API, AMS 11]
private lemma coeff_comp_neg_X (P : Polynomial ℤ) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℤ) ^ k * P.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ x ∈ P.support, (Polynomial.C (P.coeff x) * (-Polynomial.X) ^ x).coeff k =
      if x = k then (-1 : ℤ) ^ x * P.coeff x else 0 := by
    intro x _
    have hnegX : (-Polynomial.X : Polynomial ℤ) ^ x = Polynomial.C ((-1 : ℤ) ^ x) * Polynomial.X ^ x := by
      rw [show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow]
    rw [hnegX, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hxk : x = k
    · subst hxk; simp [mul_comm]
    · simp [hxk, Ne.symm hxk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hk : k ∈ P.support
  · simp [hk]
  · simp only [hk, ↓reduceIte, Polynomial.notMem_support_iff.mp hk, mul_zero]

/-- Helper: remainder degree drop for an integer polynomial `S` with the Aurifeuillian top 3 coefficients. -/
@[category API, AMS 11]
private lemma aurifeuillian_rem_deg_lt {p : ℕ} (hp3 : p % 4 = 3)
    (S : Polynomial ℤ) (ε : ℤ) (hε : ε ^ 2 = 1)
    (hSd : S.natDegree = p - 1)
    (hS0 : S.coeff (p - 1) = (p : ℤ) ^ ((p - 1) / 2))
    (hS1 : S.coeff (p - 2) = ε * (p : ℤ) ^ ((p - 1) / 2))
    (hS2 : S.coeff (p - 3) = (((p - 1) / 2 : ℕ) : ℤ) * (p : ℤ) ^ ((p - 3) / 2)) :
    ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
      (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * ε * (p : ℤ)) * Polynomial.X +
        Polynomial.C (2 * (p : ℤ) + 1)) * S ^ 2).natDegree < 2 * (p - 1) := by
  have hp3_ge : 3 ≤ p := by omega
  let Q := Polynomial.C (p : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * ε * (p : ℤ)) * Polynomial.X +
    Polynomial.C (2 * (p : ℤ) + 1)
  let R := (Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) - Q * S ^ 2
  have hS_zero : ∀ k, p - 1 < k → S.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hS2_zero : ∀ k, 2 * p - 2 < k → (S ^ 2).coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (S ^ 2).natDegree ≤ 2 * S.natDegree := Polynomial.natDegree_pow_le
      _ = 2 * (p - 1) := by rw [hSd]
      _ < k := by omega
  have hS2_0 : (S ^ 2).coeff (2 * p - 2) = (p : ℤ) ^ (p - 1) := by
    rw [sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single ((p - 1, p - 1) : ℕ × ℕ)]
    · rw [hS0, ← pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = 2 * p - 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h1 : p - 1 < ab.1
      · rw [hS_zero ab.1 h1, zero_mul]
      · have h2 : p - 1 < ab.2 := by
          rcases ab with ⟨a, b⟩
          simp only [ne_eq, Prod.mk.injEq] at hne
          omega
        rw [hS_zero ab.2 h2, mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show (p - 1) + (p - 1) = 2 * p - 2 by omega)) hnot
  have hS2_1 : (S ^ 2).coeff (2 * p - 3) = 2 * ε * (p : ℤ) ^ (p - 1) := by
    rw [sq, Polynomial.coeff_mul]
    have hsub : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * p - 3),
        ab ≠ (p - 1, p - 2) → ab ≠ (p - 2, p - 1) → S.coeff ab.1 * S.coeff ab.2 = 0 := by
      intro ab hab h1 h2
      have hsum : ab.1 + ab.2 = 2 * p - 3 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rcases ab with ⟨a, b⟩
      simp only [ne_eq, Prod.mk.injEq] at h1 h2
      by_cases ha : p - 1 < a
      · rw [hS_zero a ha, zero_mul]
      · have hb : p - 1 < b := by omega
        rw [hS_zero b hb, mul_zero]
    have hpair : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * p - 3), S.coeff ab.1 * S.coeff ab.2 =
        ∑ ab ∈ ({(p - 1, p - 2), (p - 2, p - 1)} : Finset (ℕ × ℕ)), S.coeff ab.1 * S.coeff ab.2 := by
      symm
      apply Finset.sum_subset
      · intro ab hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hab
        rcases hab with rfl | rfl <;> exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      · intro ab hab hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hsub ab hab hnot.1 hnot.2
    rw [hpair, Finset.sum_pair (by intro h; simp only [Prod.mk.injEq] at h; omega), hS0, hS1]
    have hpow : (p : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ ((p - 1) / 2) = (p : ℤ) ^ (p - 1) := by
      rw [← pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega]
    linear_combination 2 * ε * hpow
  have hS2_2 : (S ^ 2).coeff (2 * p - 4) = (2 * (p : ℤ) - 1) * (p : ℤ) ^ (p - 2) := by
    rw [sq, Polynomial.coeff_mul]
    have hsub : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * p - 4),
        ab ≠ (p - 1, p - 3) → ab ≠ (p - 2, p - 2) → ab ≠ (p - 3, p - 1) →
        S.coeff ab.1 * S.coeff ab.2 = 0 := by
      intro ab hab h1 h2 h3
      have hsum : ab.1 + ab.2 = 2 * p - 4 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rcases ab with ⟨a, b⟩
      simp only [ne_eq, Prod.mk.injEq] at h1 h2 h3
      by_cases ha : p - 1 < a
      · rw [hS_zero a ha, zero_mul]
      · have hb : p - 1 < b := by omega
        rw [hS_zero b hb, mul_zero]
    have htri : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * p - 4), S.coeff ab.1 * S.coeff ab.2 =
        ∑ ab ∈ ({(p - 1, p - 3), (p - 2, p - 2), (p - 3, p - 1)} : Finset (ℕ × ℕ)),
          S.coeff ab.1 * S.coeff ab.2 := by
      symm
      apply Finset.sum_subset
      · intro ab hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hab
        rcases hab with rfl | rfl | rfl <;> exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      · intro ab hab hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hsub ab hab hnot.1 hnot.2.1 hnot.2.2
    rw [htri, Finset.sum_insert (by simp; omega), Finset.sum_pair (by simp; omega), hS0, hS1, hS2]
    have hpow1 : (p : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ ((p - 3) / 2) = (p : ℤ) ^ (p - 2) := by
      rw [← pow_add, show (p - 1) / 2 + (p - 3) / 2 = p - 2 by omega]
    have hpow2 : (p : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ ((p - 1) / 2) = (p : ℤ) * (p : ℤ) ^ (p - 2) := by
      rw [← pow_add, ← pow_succ', show (p - 1) / 2 + (p - 1) / 2 = p - 2 + 1 by omega]
    have h2half : 2 * (((p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    calc (p : ℤ) ^ ((p - 1) / 2) * ((((p - 1) / 2 : ℕ) : ℤ) * (p : ℤ) ^ ((p - 3) / 2)) +
          (ε * (p : ℤ) ^ ((p - 1) / 2) * (ε * (p : ℤ) ^ ((p - 1) / 2)) +
            (((p - 1) / 2 : ℕ) : ℤ) * (p : ℤ) ^ ((p - 3) / 2) * (p : ℤ) ^ ((p - 1) / 2))
        = 2 * (((p - 1) / 2 : ℕ) : ℤ) * ((p : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ ((p - 3) / 2)) +
          ε ^ 2 * ((p : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ ((p - 1) / 2)) := by ring
      _ = ((p : ℤ) - 1) * (p : ℤ) ^ (p - 2) + 1 * ((p : ℤ) * (p : ℤ) ^ (p - 2)) := by
            rw [h2half, hpow1, hε, hpow2]
      _ = (2 * (p : ℤ) - 1) * (p : ℤ) ^ (p - 2) := by ring
  have hR_zero : ∀ k, 2 * (p - 1) ≤ k → R.coeff k = 0 := by
    intro k hk
    have hQ_coeff : (Q * S ^ 2).coeff k =
        (p : ℤ) * (S ^ 2).coeff (k - 2) - (2 * ε * (p : ℤ)) * (S ^ 2).coeff (k - 1) +
          (2 * (p : ℤ) + 1) * (S ^ 2).coeff k := by
      have hk1 : k = (k - 1) + 1 := by omega
      simp only [Q, add_mul, sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      have h1 : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 * S ^ 2).coeff k =
          (p : ℤ) * (S ^ 2).coeff (k - 2) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp [show 2 ≤ k by omega]
      have h2 : (Polynomial.C (2 * ε * (p : ℤ)) * Polynomial.X * S ^ 2).coeff k =
          2 * ε * (p : ℤ) * (S ^ 2).coeff (k - 1) := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        conv_lhs => rw [hk1]
        rw [Polynomial.coeff_X_mul]
      rw [h1, h2]
    have hLHS_coeff : (Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1).coeff k =
        if k = 2 * p then (p : ℤ) ^ p else 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    rw [show R.coeff k = (Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1).coeff k -
        (Q * S ^ 2).coeff k from Polynomial.coeff_sub _ _ k, hLHS_coeff, hQ_coeff]
    by_cases hgt : 2 * p < k
    · simp [show k ≠ 2 * p by omega, hS2_zero (k - 2) (by omega),
        hS2_zero (k - 1) (by omega), hS2_zero k (by omega)]
    · have hcases : k = 2 * p ∨ k = 2 * p - 1 ∨ k = 2 * p - 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp only [↓reduceIte, hS2_0, hS2_zero (2 * p - 1) (by omega),
          hS2_zero (2 * p) (by omega), mul_zero, sub_zero, add_zero]
        rw [← pow_succ', show p - 1 + 1 = p by omega, sub_self]
      · simp only [show 2 * p - 1 ≠ 2 * p by omega, ↓reduceIte,
          show 2 * p - 1 - 2 = 2 * p - 3 by omega,
          show 2 * p - 1 - 1 = 2 * p - 2 by omega,
          hS2_1, hS2_0, hS2_zero (2 * p - 1) (by omega), mul_zero, add_zero]
        ring
      · simp only [show 2 * p - 2 ≠ 2 * p by omega, ↓reduceIte,
          show 2 * p - 2 - 2 = 2 * p - 4 by omega,
          show 2 * p - 2 - 1 = 2 * p - 3 by omega,
          hS2_2, hS2_1, hS2_0]
        have hp_pow : (p : ℤ) ^ (p - 1) = (p : ℤ) * (p : ℤ) ^ (p - 2) := by
          rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
        rw [hp_pow]
        linear_combination 4 * (p : ℤ) ^ 2 * (p : ℤ) ^ (p - 2) * hε
  change R.natDegree < 2 * (p - 1)
  by_cases hR0 : R = 0
  · rw [hR0, Polynomial.natDegree_zero]; omega
  · by_contra hge
    push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hR0 (hR_zero R.natDegree hge)

/-- **Aurifeuillian factorization of $p^p Y^{2p} + 1$ for every prime $p \equiv 3 \pmod 4$:**
There exist integer polynomials $L_p, M_p \in \mathbb{Z}[Y]$ such that:
1. $(p Y^2 + 1) \cdot L_p(Y) \cdot M_p(Y) = p^p Y^{2p} + 1$ in $\mathbb{Z}[Y]$,
2. $\deg L_p = \deg M_p = p - 1$ and $\mathrm{lc}(L_p) = \mathrm{lc}(M_p) = p^{(p-1)/2} > 0$,
3. $M_p(Y) = L_p(-Y)$, $L_p(0) = M_p(0)$, and $L_p(0)^2 = 1$,
4. Both $L_p$ and $M_p$ are irreducible in $\mathbb{Q}[Y]$,
5. With $Q_L(Y) = p Y^2 + 2 p Y + (2 p + 1)$ and $Q_M(Y) = p Y^2 - 2 p Y + (2 p + 1)$,
   $\deg((p^p Y^{2p} + 1) - Q_L \cdot L_p^2) < 2(p - 1)$ and
   $\deg((p^p Y^{2p} + 1) - Q_M \cdot M_p^2) < 2(p - 1)$. -/
@[category research solved, AMS 11]
theorem exists_aurifeuillian_factors {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∃ L_p M_p : Polynomial ℤ,
      (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + 1) * L_p * M_p =
        Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1 ∧
      L_p.natDegree = p - 1 ∧ M_p.natDegree = p - 1 ∧
      L_p.leadingCoeff = (p : ℤ) ^ ((p - 1) / 2) ∧ M_p.leadingCoeff = (p : ℤ) ^ ((p - 1) / 2) ∧
      M_p = L_p.comp (-Polynomial.X) ∧
      L_p.eval 0 ^ 2 = 1 ∧
      Irreducible (L_p.map (Int.castRingHom ℚ)) ∧
      Irreducible (M_p.map (Int.castRingHom ℚ)) ∧
      ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
        (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
          Polynomial.C (2 * (p : ℤ) + 1)) * L_p ^ 2).natDegree < 2 * (p - 1) ∧
      ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
        (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
          Polynomial.C (2 * (p : ℤ) + 1)) * M_p ^ 2).natDegree < 2 * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3_ge : 3 ≤ p := by omega
  have hp_ne2 : p ≠ 2 := by omega
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hcyc_irr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hch_zmod : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp_ne2
  let χ₀ : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)
  let χ : MulChar (ZMod p) K := χ₀.ringHomComp (Int.castRingHom K)
  let ψ : AddChar (ZMod p) K := AddChar.zmodChar p hζ.pow_eq_one
  have hχ₀_neg1 : χ₀ (-1 : ZMod p) = -1 := by
    change quadraticChar (ZMod p) (-1) = -1
    rw [quadraticChar_neg_one hch_zmod, ZMod.card p, ZMod.χ₄_nat_eq_if_mod_four]
    have : p % 2 = 1 := by omega
    simp [this, hp3]
  have hχ_neg1 : χ (-1 : ZMod p) = -1 := by
    simp [χ, MulChar.ringHomComp_apply, hχ₀_neg1]
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hval := congrArg (fun f : MulChar (ZMod p) K => f (-1)) h1
    rw [hχ_neg1, MulChar.one_apply (isUnit_one.neg)] at hval
    have : (2 : K) = 0 := by linear_combination -hval
    exact (by norm_num : (2 : K) ≠ 0) this
  have hχ_quad : χ.IsQuadratic := by
    intro a
    rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h
    · left; simp [χ, χ₀, MulChar.ringHomComp_apply, h]
    · right; left; simp [χ, χ₀, MulChar.ringHomComp_apply, h]
    · right; right; simp [χ, χ₀, MulChar.ringHomComp_apply, h]
  have hψ_prim : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  let g : K := gaussSum χ ψ
  have hg_sq : g ^ 2 = -(p : K) := by
    have hsq := gaussSum_sq hχ_ne1 hχ_quad hψ_prim
    rw [hχ_neg1, ZMod.card p, neg_one_mul] at hsq
    exact hsq
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hg_sq
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact hpK (neg_eq_zero.mp hg_sq.symm)
  let σ : (ZMod p)ˣ → (K ≃ₐ[ℚ] K) := fun u => (IsCyclotomicExtension.autEquivPow K hcyc_irr).symm u
  have hσ_ζ : ∀ u : (ZMod p)ˣ, σ u ζ = ζ ^ (u : ZMod p).val := by
    intro u
    have h1 := (IsCyclotomicExtension.autEquivPow K hcyc_irr).apply_symm_apply u
    have h2 : ζ ^ ((hζ.autToPow ℚ (σ u) : (ZMod p)ˣ) : ZMod p).val = σ u ζ :=
      hζ.autToPow_spec ℚ (σ u)
    have h3 : ((hζ.autToPow ℚ (σ u) : (ZMod p)ˣ) : ZMod p) = (u : ZMod p) :=
      congrArg Units.val h1
    rw [← h3]
    exact h2.symm
  have hσ_ψ : ∀ (u : (ZMod p)ˣ) (a : ZMod p), σ u (ψ a) = ψ ((u : ZMod p) * a) := by
    intro u a
    simp only [ψ, AddChar.zmodChar_apply, map_pow, hσ_ζ u, ← pow_mul]
    rw [← AddChar.zmodChar_apply' hζ.pow_eq_one, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, AddChar.zmodChar_apply]
  have hσ_χ : ∀ (u : (ZMod p)ˣ) (a : ZMod p), σ u (χ a) = χ a := by
    intro u a
    simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom, map_intCast]
  have hχ_unit_sq : ∀ u : (ZMod p)ˣ, χ (u : ZMod p) ^ 2 = 1 := by
    intro u
    have hu : (u : ZMod p) ≠ 0 := u.ne_zero
    have h0 : χ₀ (u : ZMod p) ^ 2 = 1 := quadraticChar_sq_one hu
    calc χ (u : ZMod p) ^ 2 = ((χ₀ (u : ZMod p) ^ 2 : ℤ) : K) := by
          simp [χ, MulChar.ringHomComp_apply]
      _ = 1 := by rw [h0]; simp
  have hσ_g : ∀ u : (ZMod p)ˣ, σ u g = χ (u : ZMod p) * g := by
    intro u
    have hsum : σ u g = gaussSum χ (ψ.mulShift (u : ZMod p)) := by
      simp only [g, gaussSum, map_sum, map_mul, hσ_χ, hσ_ψ, AddChar.mulShift_apply]
    rw [hsum, gaussSum_mulShift_eq χ ψ u, hχ_quad.inv]
  let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hdvd; omega)
  have hhalf_eq : (((p + 1) / 2 : ℕ) : ZMod p) = ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) := by
    have h1 : (u2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
      change (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1
      norm_cast
      rw [show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have h2 : (u2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = (u2 : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.mul_inv]; exact h1
    exact mul_left_cancel₀ u2.ne_zero h2
  let α : K := χ (2 : ZMod p) * ζ ^ ((p + 1) / 2) / g
  have hα_sq : α ^ 2 = - ζ / (p : K) := by
    have hχ2_sq : χ (2 : ZMod p) ^ 2 = 1 := hχ_unit_sq u2
    have hpow : (ζ ^ ((p + 1) / 2)) ^ 2 = ζ := by
      rw [← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
    rw [show α = χ (2 : ZMod p) * ζ ^ ((p + 1) / 2) / g from rfl, div_pow, mul_pow,
      hχ2_sq, one_mul, hpow, hg_sq, div_neg, neg_div]
  have hσ_α : ∀ u : (ZMod p)ˣ,
      σ u α = χ (2 : ZMod p) * χ (u : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) / g := by
    intro u
    have hζ_half : ζ ^ ((p + 1) / 2) = ψ ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      rw [← hhalf_eq, AddChar.zmodChar_apply' hζ.pow_eq_one]
    have hσ_half : σ u (ζ ^ ((p + 1) / 2)) = ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      rw [hζ_half, hσ_ψ u]
    have hχu_sq : χ (u : ZMod p) ^ 2 = 1 := hχ_unit_sq u
    have hχu_ne : χ (u : ZMod p) ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hχu_sq; exact zero_ne_one hχu_sq
    simp only [α, map_div₀, map_mul, hσ_χ, hσ_half, hσ_g]
    have h1 : χ (2 : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) / (χ (u : ZMod p) * g) =
        χ (2 : ZMod p) * χ (u : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) / g := by
      rw [div_eq_div_iff (mul_ne_zero hχu_ne hg_ne) hg_ne]
      calc χ (2 : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) * g
          = χ (2 : ZMod p) * (χ (u : ZMod p) ^ 2) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) * g := by
              rw [hχu_sq, mul_one]
        _ = χ (2 : ZMod p) * χ (u : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) * (χ (u : ZMod p) * g) := by
              ring
    exact h1
  have hsum_α : ∑ u : (ZMod p)ˣ, σ u α = 1 := by
    have hrew : ∑ u : (ZMod p)ˣ, σ u α =
        (χ (2 : ZMod p) / g) * ∑ u : (ZMod p)ˣ, χ (u : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [hσ_α u]; ring
    rw [hrew]
    have hsum_all : ∑ u : (ZMod p)ˣ, χ (u : ZMod p) * ψ ((u : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) =
        gaussSum χ (ψ.mulShift ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      rw [gaussSum]
      have h0 : χ (0 : ZMod p) * ψ.mulShift ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) 0 = 0 := by
        rw [MulChar.map_zero, zero_mul]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), h0, add_zero]
      refine Finset.sum_nbij (fun u : (ZMod p)ˣ => (u : ZMod p)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h; exact Units.ext h
      · intro a ha
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        exact ⟨Units.mk0 a ha0, Finset.mem_univ _, rfl⟩
      · intro u _; rw [AddChar.mulShift_apply, mul_comm (u : ZMod p)]
    rw [hsum_all, gaussSum_mulShift_eq χ ψ u2⁻¹, hχ_quad.inv]
    have hχ2_inv : χ ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) = χ (2 : ZMod p) := by
      have hmul : χ (2 : ZMod p) * χ ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        change χ (u2 : ZMod p) * χ ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
        rw [← map_mul, Units.mul_inv, map_one]
      have hsq := hχ_unit_sq u2
      change χ (2 : ZMod p) ^ 2 = 1 at hsq
      linear_combination χ (2 : ZMod p) * hmul - χ ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) * hsq
    rw [hχ2_inv]
    have hχ2_sq : χ (2 : ZMod p) ^ 2 = 1 := hχ_unit_sq u2
    change χ (2 : ZMod p) / g * (χ (2 : ZMod p) * g) = 1
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hg_ne, ← sq]
    exact hχ2_sq
  have hsum_α_sq : ∑ u : (ZMod p)ˣ, (σ u α) ^ 2 = 1 / (p : K) := by
    have hterm : ∀ u : (ZMod p)ˣ, (σ u α) ^ 2 = - (ψ (u : ZMod p)) / (p : K) := by
      intro u
      rw [← map_pow, hα_sq, map_div₀, map_neg, map_natCast, hσ_ζ u, AddChar.zmodChar_apply]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_neg_distrib]
    have hψ_ne1 : ψ ≠ 1 := by
      have h1 := hψ_prim (one_ne_zero : (1 : ZMod p) ≠ 0)
      simpa [AddChar.mulShift_one] using h1
    have hψ_sum : ∑ u : (ZMod p)ˣ, ψ (u : ZMod p) = -1 := by
      have hall : ∑ a : ZMod p, ψ a = 0 := AddChar.sum_eq_zero_of_ne_one hψ_ne1
      have hsplit : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ψ a + ψ 0 = 0 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]; exact hall
      have h0 : ψ 0 = 1 := AddChar.map_zero_eq_one ψ
      have hbij : ∑ u : (ZMod p)ˣ, ψ (u : ZMod p) = ∑ a ∈ Finset.univ.erase (0 : ZMod p), ψ a := by
        refine Finset.sum_nbij (fun u : (ZMod p)ˣ => (u : ZMod p)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro a ha
          exact ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij]; linear_combination hsplit - h0
    rw [hψ_sum, neg_neg]
  have hσ_α_inj : Function.Injective (fun u : (ZMod p)ˣ => σ u α) := by
    intro u v huv
    dsimp only at huv
    have hsq := congrArg (fun x : K => -(p : K) * x ^ 2) huv
    have h1 : ∀ w : (ZMod p)ˣ, -(p : K) * (σ w α) ^ 2 = σ w ζ := by
      intro w
      rw [← map_pow, hα_sq, map_div₀, map_neg, map_natCast]
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [mul_div_assoc', neg_mul_neg, mul_div_cancel_left₀ _ hpK]
    rw [h1 u, h1 v] at hsq
    have hpow : ζ ^ (u : ZMod p).val = ζ ^ (v : ZMod p).val := by
      rw [← hσ_ζ u, ← hσ_ζ v]; exact hsq
    have hmod := hζ.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (u : ZMod p))))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (v : ZMod p)))) hpow
    exact Units.ext ((ZMod.val_injective p) hmod)
  have hα_int : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  let f_monic : Polynomial ℚ := minpoly ℚ α
  have hf_monic : f_monic.Monic := minpoly.monic hα_int
  have hf_irr : Irreducible f_monic := minpoly.irreducible hα_int
  let P_K : Polynomial K := ∏ u : (ZMod p)ˣ, (Polynomial.X - Polynomial.C (σ u α))
  have hPK_top := prod_X_sub_C_top_coeffs (Finset.univ : Finset (ZMod p)ˣ) (fun u => σ u α)
  have hcard_units : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hPK_dvd : P_K ∣ f_monic.map (algebraMap ℚ K) := by
    apply Finset.prod_dvd_of_coprime
    · intro u _ v _ huv
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => huv (hσ_α_inj h))))
    · intro u _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      have h1 : Polynomial.aeval ((σ u).toAlgHom α) f_monic = (σ u).toAlgHom (Polynomial.aeval α f_monic) :=
        Polynomial.aeval_algHom_apply (σ u).toAlgHom α f_monic
      change Polynomial.aeval ((σ u).toAlgHom α) f_monic = 0
      rw [h1, minpoly.aeval, map_zero]
  have hf_deg_ge : p - 1 ≤ f_monic.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hPK_dvd (Polynomial.map_monic_ne_zero hf_monic)
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hPK_top.2.1, hcard_units] at hle
    exact hle
  have hf_deg_le : f_monic.natDegree ≤ p - 1 := by
    let hpb := hζ.powerBasis ℚ
    have hmin_ζ : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
      (IsPrimitiveRoot.minpoly_eq_cyclotomic_of_irreducible hζ hcyc_irr).symm
    have hfin : Module.finrank ℚ K = p - 1 := by
      rw [hpb.finrank, IsPrimitiveRoot.powerBasis_dim, hmin_ζ,
        Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    calc f_monic.natDegree = Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) :=
          (IntermediateField.adjoin.finrank hα_int).symm
      _ ≤ Module.finrank ℚ K := Submodule.finrank_le (IntermediateField.adjoin ℚ ({α} : Set K)).toSubmodule
      _ = p - 1 := hfin
  have hf_deg : f_monic.natDegree = p - 1 := le_antisymm hf_deg_le hf_deg_ge
  have hf_map_eq : f_monic.map (algebraMap ℚ K) = P_K := by
    obtain ⟨q, hq⟩ := hPK_dvd
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact Polynomial.map_monic_ne_zero hf_monic hq
    have hq_deg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hf_deg,
        Polynomial.Monic.natDegree_mul' hPK_top.1 hq_ne, hPK_top.2.1, hcard_units] at h1
      omega
    have hq_monic : q.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hq
      rw [Polynomial.Monic.leadingCoeff (hf_monic.map _), Polynomial.leadingCoeff_mul,
        hPK_top.1.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq1, mul_one]
  -- Integrality of p^((p-1)/2) * f_monic:
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, by simp [hζ.pow_eq_one]⟩
  have hχ_int : ∀ a : ZMod p, IsIntegral ℤ (χ a) := by
    intro a
    simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
    exact isIntegral_intCast (χ₀ a)
  have hg_int : IsIntegral ℤ g := by
    apply IsIntegral.sum
    intro a _
    have hψ_int : IsIntegral ℤ (ψ a) := by
      simp only [ψ, AddChar.zmodChar_apply]
      exact hζ_int.pow _
    exact (hχ_int a).mul hψ_int
  have hL_scaled_eq :
      Polynomial.C (-((p : K) ^ ((p - 1) / 2))) * P_K =
        ∏ u : (ZMod p)ˣ, (Polynomial.C g * Polynomial.X - Polynomial.C (g * σ u α)) := by
    have hg_pow : g ^ (p - 1) = -((p : K) ^ ((p - 1) / 2)) := by
      have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
      conv_lhs => rw [h2]
      rw [pow_mul, hg_sq, neg_pow]
      have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
      rw [hodd.neg_one_pow, neg_one_mul]
    rw [← hg_pow, ← hcard_units, ← Finset.prod_const, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    rw [mul_sub, ← map_mul]
  have hprod_coeffs_int : ∀ i : ℕ,
      IsIntegral ℤ ((∏ u : (ZMod p)ˣ, (Polynomial.C g * Polynomial.X - Polynomial.C (g * σ u α))).coeff i) := by
    have hmul_int : ∀ s : Finset (ZMod p)ˣ, ∀ i : ℕ,
        IsIntegral ℤ ((∏ u ∈ s, (Polynomial.C g * Polynomial.X - Polynomial.C (g * σ u α))).coeff i) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro i
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
      | @insert a s ha ih =>
        intro i
        rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        apply IsIntegral.sum
        intro jk _
        have hga_int : IsIntegral ℤ (g * σ a α) := by
          rw [hσ_α a, mul_div_cancel₀ _ hg_ne]
          have h3 : IsIntegral ℤ (ψ ((a : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
            simp only [ψ, AddChar.zmodChar_apply]; exact hζ_int.pow _
          exact ((hχ_int 2).mul (hχ_int (a : ZMod p))).mul h3
        have hlin_int : IsIntegral ℤ ((Polynomial.C g * Polynomial.X - Polynomial.C (g * σ a α)).coeff jk.1) := by
          rcases jk.1 with _ | _ | k
          · simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero, zero_sub]
            exact hga_int.neg
          · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ, sub_zero]
            exact hg_int
          · simp [Polynomial.coeff_sub, Polynomial.coeff_C_succ]
            exact isIntegral_zero
        exact hlin_int.mul (ih jk.2)
    exact hmul_int Finset.univ
  have hcoeff_Z : ∀ i : ℕ, ∃ z : ℤ,
      (z : ℚ) = (p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff i := by
    intro i
    have hint_K : IsIntegral ℤ (algebraMap ℚ K (-((p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff i))) := by
      have h1 := hprod_coeffs_int i
      rw [← hL_scaled_eq, ← hf_map_eq, Polynomial.coeff_C_mul, Polynomial.coeff_map] at h1
      convert h1 using 1
      simp; ring
    have hint_Q : IsIntegral ℤ (-((p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff i)) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hint_K
    obtain ⟨z₀, hz₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
    refine ⟨-z₀, ?_⟩
    have hz₀' : (z₀ : ℚ) = -((p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff i) := hz₀
    push_cast; linarith
  let cZ : ℕ → ℤ := fun i => if i ≤ p - 1 then (hcoeff_Z i).choose else 0
  have hcZ_spec : ∀ i, (cZ i : ℚ) = (p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff i := by
    intro i
    by_cases hi : i ≤ p - 1
    · simp only [cZ, if_pos hi]; exact (hcoeff_Z i).choose_spec
    · simp only [cZ, if_neg hi, Int.cast_zero]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f_monic.natDegree < i), mul_zero]
  let L_p : Polynomial ℤ := ∑ i ∈ Finset.range p, Polynomial.C (cZ i) * Polynomial.X ^ i
  have hLp_coeff : ∀ i, L_p.coeff i = cZ i := by
    intro i
    simp only [L_p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < p
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · rw [Finset.sum_eq_zero]
      · symm; simp [cZ, show ¬(i ≤ p - 1) by omega]
      · intro b hb
        have hne : i ≠ b := by have := Finset.mem_range.mp hb; omega
        simp [hne]
  have hLp_map_Q : L_p.map (Int.castRingHom ℚ) =
      Polynomial.C ((p : ℚ) ^ ((p - 1) / 2)) * f_monic := by
    ext i
    rw [Polynomial.coeff_map, hLp_coeff, Polynomial.coeff_C_mul]
    exact hcZ_spec i
  let M_p : Polynomial ℤ := L_p.comp (-Polynomial.X)
  have hMp_map_Q : M_p.map (Int.castRingHom ℚ) =
      (L_p.map (Int.castRingHom ℚ)).comp (-Polynomial.X) := by
    simp [M_p, Polynomial.map_comp]
  have hLp_deg : L_p.natDegree = p - 1 := by
    have h1 := congrArg Polynomial.natDegree hLp_map_Q
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)), hf_deg] at h1
    exact h1
  have hLp_lc : L_p.leadingCoeff = (p : ℤ) ^ ((p - 1) / 2) := by
    have h1 : (L_p.leadingCoeff : ℚ) = ((p : ℤ) ^ ((p - 1) / 2) : ℤ) := by
      rw [← Polynomial.coeff_natDegree, hLp_deg, hLp_coeff, hcZ_spec (p - 1), ← hf_deg,
        Polynomial.coeff_natDegree, hf_monic.leadingCoeff, mul_one]
      norm_cast
    exact Int.cast_injective h1
  have hMp_deg : M_p.natDegree = p - 1 := by
    simp only [M_p, Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
      mul_one, hLp_deg]
  have hMp_lc : M_p.leadingCoeff = (p : ℤ) ^ ((p - 1) / 2) := by
    have hev : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    rw [show M_p = L_p.comp (-Polynomial.X) from rfl, ← Polynomial.coeff_natDegree, hMp_deg,
      coeff_comp_neg_X, hev.neg_one_pow, one_mul]
    conv_lhs => rw [← hLp_deg]
    rw [Polynomial.coeff_natDegree, hLp_lc]
  have hLp_irr : Irreducible (L_p.map (Int.castRingHom ℚ)) := by
    rw [hLp_map_Q]
    have hu : IsUnit (Polynomial.C ((p : ℚ) ^ ((p - 1) / 2))) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)))
    exact (associated_unit_mul_left f_monic _ hu).symm.irreducible hf_irr
  have hMp_irr : Irreducible (M_p.map (Int.castRingHom ℚ)) := by
    rw [hMp_map_Q]
    let e : Polynomial ℚ ≃+* Polynomial ℚ :=
      { toFun := fun P => P.comp (-Polynomial.X)
        invFun := fun P => P.comp (-Polynomial.X)
        left_inv := fun P => by dsimp; rw [Polynomial.comp_assoc]; simp
        right_inv := fun P => by dsimp; rw [Polynomial.comp_assoc]; simp
        map_mul' := fun P Q => by simp [Polynomial.mul_comp]
        map_add' := fun P Q => by simp [Polynomial.add_comp] }
    change Irreducible (e (L_p.map (Int.castRingHom ℚ)))
    refine ⟨fun hu => hLp_irr.1 ?_, fun a b hab => ?_⟩
    · have : e.symm (e (L_p.map (Int.castRingHom ℚ))) = L_p.map (Int.castRingHom ℚ) := e.symm_apply_apply _
      rw [← this]; exact hu.map e.symm.toRingHom
    · have hab' : L_p.map (Int.castRingHom ℚ) = e.symm a * e.symm b := by
        have := congrArg e.symm hab
        rw [e.symm_apply_apply, map_mul] at this; exact this
      rcases hLp_irr.isUnit_or_isUnit hab' with ha | hb
      · left; rw [← e.apply_symm_apply a]; exact ha.map e.toRingHom
      · right; rw [← e.apply_symm_apply b]; exact hb.map e.toRingHom
  -- Factorization identity (p Y^2 + 1) * L_p * M_p = p^p Y^(2p) + 1 in ℤ[Y]!
  have hfac_Z : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + 1) * L_p * M_p =
      Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1 := by
    apply Polynomial.map_injective (algebraMap ℤ K)
      (by intro a b h; exact Int.cast_injective ((algebraMap ℚ K).injective (by simpa using h)))
    have hmap_comp : (algebraMap ℤ K) = (algebraMap ℚ K).comp (Int.castRingHom ℚ) := by
      ext; simp
    have hL_K : L_p.map (algebraMap ℤ K) = Polynomial.C ((p : K) ^ ((p - 1) / 2)) * P_K := by
      rw [hmap_comp, ← Polynomial.map_map, hLp_map_Q, Polynomial.map_mul, Polynomial.map_C, hf_map_eq]
      simp
    have hM_K : M_p.map (algebraMap ℤ K) =
        Polynomial.C ((p : K) ^ ((p - 1) / 2)) * ∏ u : (ZMod p)ˣ, (Polynomial.X + Polynomial.C (σ u α)) := by
      have hM_K1 : M_p.map (algebraMap ℤ K) = (L_p.map (algebraMap ℤ K)).comp (-Polynomial.X) := by
        simp [M_p, Polynomial.map_comp]
      rw [hM_K1, hL_K, Polynomial.mul_comp, Polynomial.C_comp]
      congr 1
      simp only [P_K, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hsign : ∀ u : (ZMod p)ˣ,
          (-Polynomial.X - Polynomial.C (σ u α)) = (-1 : Polynomial K) * (Polynomial.X + Polynomial.C (σ u α)) := by
        intro u; ring
      simp_rw [hsign, Finset.prod_mul_distrib, Finset.prod_const, hcard_units]
      have hev : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
      rw [hev.neg_one_pow, one_mul]
    have hLM_K : (L_p * M_p).map (algebraMap ℤ K) =
        ∏ u : (ZMod p)ˣ, (Polynomial.C (p : K) * Polynomial.X ^ 2 + Polynomial.C (ψ (u : ZMod p))) := by
      rw [Polynomial.map_mul, hL_K, hM_K]
      have hpp : (Polynomial.C ((p : K) ^ ((p - 1) / 2))) * (Polynomial.C ((p : K) ^ ((p - 1) / 2))) =
          Polynomial.C ((p : K) ^ (p - 1)) := by
        rw [← map_mul, ← pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega]
      have hstep1 : Polynomial.C ((p : K) ^ ((p - 1) / 2)) * P_K *
          (Polynomial.C ((p : K) ^ ((p - 1) / 2)) * ∏ u : (ZMod p)ˣ, (Polynomial.X + Polynomial.C (σ u α))) =
          (∏ _u : (ZMod p)ˣ, Polynomial.C (p : K)) *
          ∏ u : (ZMod p)ˣ, ((Polynomial.X - Polynomial.C (σ u α)) * (Polynomial.X + Polynomial.C (σ u α))) := by
        calc Polynomial.C ((p : K) ^ ((p - 1) / 2)) * P_K *
              (Polynomial.C ((p : K) ^ ((p - 1) / 2)) * ∏ u : (ZMod p)ˣ, (Polynomial.X + Polynomial.C (σ u α)))
            = (Polynomial.C ((p : K) ^ ((p - 1) / 2)) * Polynomial.C ((p : K) ^ ((p - 1) / 2))) *
              (P_K * ∏ u : (ZMod p)ˣ, (Polynomial.X + Polynomial.C (σ u α))) := by ring
          _ = Polynomial.C ((p : K) ^ (p - 1)) *
              ∏ u : (ZMod p)ˣ, ((Polynomial.X - Polynomial.C (σ u α)) * (Polynomial.X + Polynomial.C (σ u α))) := by
              rw [hpp, ← Finset.prod_mul_distrib]
          _ = (∏ _u : (ZMod p)ˣ, Polynomial.C (p : K)) *
              ∏ u : (ZMod p)ˣ, ((Polynomial.X - Polynomial.C (σ u α)) * (Polynomial.X + Polynomial.C (σ u α))) := by
              rw [Finset.prod_const, hcard_units, map_pow]
      rw [hstep1, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro u _
      have hsq : (σ u α) ^ 2 = - (ψ (u : ZMod p)) / (p : K) := by
        rw [← map_pow, hα_sq, map_div₀, map_neg, map_natCast, hσ_ζ u, AddChar.zmodChar_apply]
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hmul_sq : (p : K) * (σ u α) ^ 2 = -(ψ (u : ZMod p)) := by
        rw [hsq, mul_div_assoc', mul_div_cancel_left₀ _ hpK]
      have hC : Polynomial.C (p : K) * (Polynomial.C (σ u α)) ^ 2 = - Polynomial.C (ψ (u : ZMod p)) := by
        rw [← map_pow, ← map_mul, hmul_sq, map_neg]
      calc Polynomial.C (p : K) * ((Polynomial.X - Polynomial.C (σ u α)) * (Polynomial.X + Polynomial.C (σ u α)))
          = Polynomial.C (p : K) * Polynomial.X ^ 2 - Polynomial.C (p : K) * (Polynomial.C (σ u α)) ^ 2 := by ring
        _ = Polynomial.C (p : K) * Polynomial.X ^ 2 + Polynomial.C (ψ (u : ZMod p)) := by
            rw [hC, sub_neg_eq_add]
    have hprod_all : (Polynomial.C (p : K) * Polynomial.X ^ 2 + 1) *
        ∏ u : (ZMod p)ˣ, (Polynomial.C (p : K) * Polynomial.X ^ 2 + Polynomial.C (ψ (u : ZMod p))) =
        ∏ a : ZMod p, (Polynomial.C (p : K) * Polynomial.X ^ 2 + Polynomial.C (ψ a)) := by
      have h0 : Polynomial.C (p : K) * Polynomial.X ^ 2 + Polynomial.C (ψ 0) =
          Polynomial.C (p : K) * Polynomial.X ^ 2 + 1 := by
        rw [AddChar.map_zero_eq_one ψ, map_one]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : ZMod p)), h0, mul_comm]
      congr 1
      refine Finset.prod_nbij (fun u : (ZMod p)ˣ => (u : ZMod p)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h; exact Units.ext h
      · intro a ha; exact ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hLHS_rew : ((Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + 1) * L_p * M_p).map (algebraMap ℤ K) =
        (Polynomial.C (p : K) * Polynomial.X ^ 2 + 1) * (L_p * M_p).map (algebraMap ℤ K) := by
      rw [mul_assoc, Polynomial.map_mul]; simp
    rw [hLHS_rew, hLM_K, hprod_all,
      prod_add_zmodChar_eq_pow_add_one hp (hp.odd_of_ne_two hp_ne2) hζ (Polynomial.C (p : K) * Polynomial.X ^ 2)]
    simp [mul_pow, ← pow_mul, mul_comm 2 p]
  have hLp0_sq : L_p.eval 0 ^ 2 = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hfac_Z
    have hM0 : M_p.eval 0 = L_p.eval 0 := by simp [M_p, Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, zero_pow (by omega : 2 ≠ 0),
      zero_pow (by omega : 2 * p ≠ 0), mul_zero, zero_add, one_mul, hM0] at h0
    rw [sq]; exact h0
  have hLp_c1 : L_p.coeff (p - 2) = -((p : ℤ) ^ ((p - 1) / 2)) := by
    have h1 : (L_p.coeff (p - 2) : K) = -((p : K) ^ ((p - 1) / 2)) := by
      have hQ : (L_p.coeff (p - 2) : ℚ) = (p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff (p - 2) := by
        rw [hLp_coeff]; exact hcZ_spec (p - 2)
      have hK := congrArg (algebraMap ℚ K) hQ
      rw [map_mul, map_pow, map_natCast, ← Polynomial.coeff_map, hf_map_eq] at hK
      have hPK1 := hPK_top.2.2.1 (by omega)
      rw [hcard_units, show p - 1 - 1 = p - 2 by omega, hsum_α] at hPK1
      rw [hPK1, mul_neg, mul_one] at hK
      simpa using hK
    exact Int.cast_injective ((algebraMap ℚ K).injective (by simpa using h1))
  have hLp_c2 : L_p.coeff (p - 3) = (((p - 1) / 2 : ℕ) : ℤ) * (p : ℤ) ^ ((p - 3) / 2) := by
    have h1 : (2 : K) * (L_p.coeff (p - 3) : K) =
        (2 : K) * ((((p - 1) / 2 : ℕ) : K) * (p : K) ^ ((p - 3) / 2)) := by
      have hQ : (L_p.coeff (p - 3) : ℚ) = (p : ℚ) ^ ((p - 1) / 2) * f_monic.coeff (p - 3) := by
        rw [hLp_coeff]; exact hcZ_spec (p - 3)
      have hK := congrArg (algebraMap ℚ K) hQ
      rw [map_mul, map_pow, map_natCast, ← Polynomial.coeff_map, hf_map_eq] at hK
      have hPK2 := hPK_top.2.2.2 (by omega)
      rw [hcard_units, show p - 1 - 2 = p - 3 by omega, hsum_α, hsum_α_sq] at hPK2
      have hpow_split : (p : K) ^ ((p - 1) / 2) = (p : K) * (p : K) ^ ((p - 3) / 2) := by
        rw [← pow_succ', show (p - 3) / 2 + 1 = (p - 1) / 2 by omega]
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h2half : (2 : K) * (((p - 1) / 2 : ℕ) : K) = (p : K) - 1 := by
        have hnat : 2 * ((p - 1) / 2) + 1 = p := by omega
        have hKnat : ((2 : ℕ) : K) * (((p - 1) / 2 : ℕ) : K) + ((1 : ℕ) : K) = (p : K) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, hnat]
        norm_num at hKnat
        linear_combination hKnat
      calc (2 : K) * (L_p.coeff (p - 3) : K)
          = (p : K) ^ ((p - 1) / 2) * (2 * P_K.coeff (p - 3)) := by
              have hK' : (L_p.coeff (p - 3) : K) = (p : K) ^ ((p - 1) / 2) * P_K.coeff (p - 3) := by
                simpa using hK
              rw [hK']; ring
        _ = (p : K) * (p : K) ^ ((p - 3) / 2) * (1 ^ 2 - 1 / (p : K)) := by rw [hPK2, hpow_split]
        _ = ((p : K) - 1) * (p : K) ^ ((p - 3) / 2) := by
              rw [one_pow, mul_sub, mul_one, mul_comm (p : K), mul_assoc, mul_one_div_cancel hpK, mul_one]
              ring
        _ = (2 : K) * ((((p - 1) / 2 : ℕ) : K) * (p : K) ^ ((p - 3) / 2)) := by rw [← h2half]; ring
    have h2 : (L_p.coeff (p - 3) : K) = (((p - 1) / 2 : ℕ) : K) * (p : K) ^ ((p - 3) / 2) :=
      mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h1
    have h2Q : algebraMap ℚ K (L_p.coeff (p - 3) : ℚ) =
        algebraMap ℚ K ((((((p - 1) / 2 : ℕ) : ℤ) * (p : ℤ) ^ ((p - 3) / 2) : ℤ) : ℚ)) := by
      simp only [map_intCast, map_mul, map_pow, map_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      exact h2
    exact Int.cast_injective ((algebraMap ℚ K).injective h2Q)
  have hMp_c1 : M_p.coeff (p - 2) = (p : ℤ) ^ ((p - 1) / 2) := by
    rw [show M_p = L_p.comp (-Polynomial.X) from rfl, coeff_comp_neg_X,
      (show Odd (p - 2) from ⟨(p - 3) / 2, by omega⟩).neg_one_pow, hLp_c1]; ring
  have hMp_c2 : M_p.coeff (p - 3) = (((p - 1) / 2 : ℕ) : ℤ) * (p : ℤ) ^ ((p - 3) / 2) := by
    rw [show M_p = L_p.comp (-Polynomial.X) from rfl, coeff_comp_neg_X,
      (show Even (p - 3) from ⟨(p - 3) / 2, by omega⟩).neg_one_pow, one_mul, hLp_c2]
  have hL_drop := aurifeuillian_rem_deg_lt hp3 L_p (-1) (by norm_num) hLp_deg
    (by conv_lhs => rw [← hLp_deg]; rw [Polynomial.coeff_natDegree, hLp_lc])
    (by rw [hLp_c1]; ring) hLp_c2
  have hM_drop := aurifeuillian_rem_deg_lt hp3 M_p 1 (by norm_num) hMp_deg
    (by conv_lhs => rw [← hMp_deg]; rw [Polynomial.coeff_natDegree, hMp_lc])
    (by rw [hMp_c1]; ring) hMp_c2
  refine ⟨L_p, M_p, hfac_Z, hLp_deg, hMp_deg, hLp_lc, hMp_lc, rfl, hLp0_sq, hLp_irr, hMp_irr, ?_, ?_⟩
  · convert hL_drop using 2
    simp only [map_mul, map_neg, map_one]; ring
  · convert hM_drop using 2
    simp only [map_mul, map_one]; ring

/-! ### Section 3: Irreducibility of $L_p(A X^k)$, $M_p(A X^k)$, and $p A^2 X^{2k} + 1$ over $\mathbb{Q}$ -/

/-- Helper: Capelli composition criterion via `AdjoinRoot` (for monic irreducible `f ∈ F[X]`). -/
@[category API, AMS 11]
private lemma irreducible_comp_C_mul_X_pow_of_adjoinRoot' {F : Type*} [Field F]
    {f : Polynomial F} [hf_irr : Fact (Irreducible f)] (hf_monic : f.Monic)
    {a : F} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hXk_irr : Irreducible (Polynomial.X ^ k - Polynomial.C (AdjoinRoot.root f / algebraMap F (AdjoinRoot f) a))) :
    Irreducible (f.comp (Polynomial.C a * Polynomial.X ^ k)) := by
  let K := AdjoinRoot f
  let α : K := AdjoinRoot.root f
  let aK : K := algebraMap F K a
  let P : Polynomial F := f.comp (Polynomial.C a * Polynomial.X ^ k)
  let qK : Polynomial K := Polynomial.X ^ k - Polynomial.C (α / aK)
  have : Fact (Irreducible qK) := ⟨hXk_irr⟩
  let E := AdjoinRoot qK
  let β : E := AdjoinRoot.root qK
  have hf_pos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic hd0
    exact hf_irr.out.1 (hf1 ▸ isUnit_one)
  have hP_deg : P.natDegree = f.natDegree * k := by
    have h1 : (Polynomial.C a * Polynomial.X ^ k).natDegree = k := Polynomial.natDegree_C_mul_X_pow k a ha
    rw [Polynomial.natDegree_comp, h1]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hd := congrArg Polynomial.natDegree h0
    rw [hP_deg, Polynomial.natDegree_zero] at hd
    have : 0 < f.natDegree * k := Nat.mul_pos hf_pos (by omega)
    omega
  have haK_ne : aK ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr ha
  have hβ_pow : β ^ k = algebraMap K E (α / aK) := by
    have h0 : Polynomial.aeval β qK = 0 := by
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    simp only [qK, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hβ_root : Polynomial.aeval β P = 0 := by
    have hmap : algebraMap F E a * β ^ k = algebraMap K E α := by
      rw [hβ_pow, IsScalarTower.algebraMap_apply F K E a, ← map_mul]
      congr 1
      exact mul_div_cancel₀ α haK_ne
    simp only [P, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hmap]
    have h1 : Polynomial.aeval (IsScalarTower.toAlgHom F K E α) f =
        IsScalarTower.toAlgHom F K E (Polynomial.aeval α f) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F K E) α f
    change Polynomial.aeval (IsScalarTower.toAlgHom F K E α) f = 0
    have hα0 : Polynomial.aeval α f = 0 := by
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    rw [h1, hα0, map_zero]
  have hfin_K : Module.finrank F K = f.natDegree := by
    let hpb := AdjoinRoot.powerBasis hf_monic.ne_zero
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim]
  have hqK_monic : qK.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hqK_deg : qK.natDegree = k := Polynomial.natDegree_X_pow_sub_C
  have hfin_E_K : Module.finrank K E = k := by
    let hpb := AdjoinRoot.powerBasis hqK_monic.ne_zero
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hqK_deg]
  have hfin_E_F : Module.finrank F E = f.natDegree * k := by
    rw [← Module.finrank_mul_finrank F K E, hfin_K, hfin_E_K]
  have h_top : IntermediateField.adjoin F ({β} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hβ_mem : β ∈ IntermediateField.adjoin F ({β} : Set E) :=
      IntermediateField.subset_adjoin F {β} (Set.mem_singleton β)
    have hα_mem : algebraMap K E α ∈ IntermediateField.adjoin F ({β} : Set E) := by
      have hmap : algebraMap K E α = algebraMap F E a * β ^ k := by
        rw [hβ_pow, IsScalarTower.algebraMap_apply F K E a, ← map_mul]
        congr 1; exact (mul_div_cancel₀ α haK_ne).symm
      rw [hmap]
      exact mul_mem (algebraMap_mem _ a) (pow_mem hβ_mem k)
    have hK_mem : ∀ y : K, algebraMap K E y ∈ IntermediateField.adjoin F ({β} : Set E) := by
      intro y
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
      have hmk : AdjoinRoot.mk f g = Polynomial.aeval α g := (AdjoinRoot.aeval_eq g).symm
      rw [hmk]
      have h1 : algebraMap K E (Polynomial.aeval α g) = Polynomial.aeval (algebraMap K E α) g := by
        change IsScalarTower.toAlgHom F K E (Polynomial.aeval α g) =
          Polynomial.aeval (IsScalarTower.toAlgHom F K E α) g
        exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F K E) α g).symm
      rw [h1, Polynomial.aeval_eq_sum_range]
      apply sum_mem
      intro i _
      rw [Algebra.smul_def]
      exact mul_mem (algebraMap_mem _ _) (pow_mem hα_mem i)
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
    have hmk : AdjoinRoot.mk qK h = Polynomial.aeval β h := (AdjoinRoot.aeval_eq h).symm
    rw [hmk, Polynomial.aeval_eq_sum_range]
    apply sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem (hK_mem _) (pow_mem hβ_mem i)
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by
    rw [hfin_E_F]; exact Nat.mul_pos hf_pos (by omega))
  have hβ_int : IsIntegral F β := IsIntegral.of_finite F β
  have hmin_deg : (minpoly F β).natDegree = f.natDegree * k := by
    rw [← IntermediateField.adjoin.finrank hβ_int, h_top,
      LinearEquiv.finrank_eq (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv, hfin_E_F]
  have hdvd : minpoly F β ∣ P := minpoly.dvd F β hβ_root
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hP_ne hc
  have hc_deg : c.natDegree = 0 := by
    have hdeg_eq := congrArg Polynomial.natDegree hc
    rw [hP_deg, Polynomial.natDegree_mul (minpoly.ne_zero hβ_int) hc_ne, hmin_deg] at hdeg_eq
    omega
  have hc_unit : IsUnit c := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0; apply hc_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, h0, map_zero]))
  change Irreducible P
  rw [hc]
  exact (associated_mul_unit_right (minpoly F β) c hc_unit).irreducible (minpoly.irreducible hβ_int)

/-- Irreducibility of $L_p(A X^k)$ and $M_p(A X^k)$ over $\mathbb{Q}$ when $k$ is odd and every
prime $r \mid k$ satisfies $r \neq p$, $r \nmid (p - 1)$, and $r \nmid v_r(A)$. -/
@[category research solved, AMS 11]
theorem irreducible_aurifeuillian_comp_mul_X_pow
    {p k A : ℕ} (hp : p.Prime) (hk_odd : Odd k) (hA : 1 ≤ A)
    {S : Polynomial ℤ}
    (hS_irr : Irreducible (S.map (Int.castRingHom ℚ)))
    (hS_deg : S.natDegree = p - 1)
    (hS_lc : S.leadingCoeff = (p : ℤ) ^ ((p - 1) / 2))
    (hS_dvd : S ∣ Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1)
    (hr_cond : ∀ r : ℕ, r.Prime → r ∣ k → r ≠ p ∧ ¬ (r ∣ p - 1) ∧ ¬ (r ∣ padicValNat r A)) :
    Irreducible ((S.map (Int.castRingHom ℚ)).comp (Polynomial.C (A : ℚ) * Polynomial.X ^ k)) := by
  have hk_pos : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk_odd; omega
  let SQ : Polynomial ℚ := S.map (Int.castRingHom ℚ)
  have hlc_ne : SQ.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hS_lc]
    simp [hp.ne_zero]
  let f : Polynomial ℚ := Polynomial.C SQ.leadingCoeff⁻¹ * SQ
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hf_irr : Irreducible f := by
    have hu : IsUnit (Polynomial.C SQ.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
    exact (associated_unit_mul_left SQ _ hu).symm.irreducible hS_irr
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  have hcomp_eq : SQ.comp (Polynomial.C (A : ℚ) * Polynomial.X ^ k) =
      Polynomial.C SQ.leadingCoeff * f.comp (Polynomial.C (A : ℚ) * Polynomial.X ^ k) := by
    simp only [f, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hlc_ne, map_one, one_mul]
  change Irreducible (SQ.comp (Polynomial.C (A : ℚ) * Polynomial.X ^ k))
  rw [hcomp_eq]
  have hu2 : IsUnit (Polynomial.C SQ.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc_ne)
  apply (associated_unit_mul_left _ _ hu2).symm.irreducible
  have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  apply irreducible_comp_C_mul_X_pow_of_adjoinRoot' hf_monic hA_ne hk_pos
  apply irreducible_X_pow_sub_C_of_odd k hk_pos hk_odd
  intro r hr hrk γ hγ
  obtain ⟨hr_nep, hr_phi, hr_vA⟩ := hr_cond r hr hrk
  let K := AdjoinRoot f
  let α : K := AdjoinRoot.root f
  have hfin : Module.finrank ℚ K = p - 1 := by
    let hpb := AdjoinRoot.powerBasis hf_monic.ne_zero
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim]
    have hf_deg : f.natDegree = SQ.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
    rw [hf_deg, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hS_deg]
  have hα_pow : ((algebraMap ℚ K (p : ℚ)) * α ^ 2) ^ p = -1 := by
    obtain ⟨T, hT⟩ := hS_dvd
    have hTQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hT
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one] at hTQ
    have hf_aeval : Polynomial.aeval α f = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    have hSQ_aeval : Polynomial.aeval α SQ = 0 := by
      have : Polynomial.aeval α f = algebraMap ℚ K SQ.leadingCoeff⁻¹ * Polynomial.aeval α SQ := by
        simp [f, map_mul]
      rw [this] at hf_aeval
      exact (mul_eq_zero.mp hf_aeval).resolve_left
        ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (inv_ne_zero hlc_ne))
    have h0 := congrArg (Polynomial.aeval α) hTQ
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
      show S.map (Int.castRingHom ℚ) = SQ from rfl, hSQ_aeval, zero_mul] at h0
    have hrew : (algebraMap ℚ K (p : ℚ) * α ^ 2) ^ p =
        (algebraMap ℚ K ((p : ℤ) : ℚ)) ^ p * α ^ (2 * p) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 p]; simp
    rw [hrew]
    have h0' : (algebraMap ℚ K ((p : ℤ) : ℚ)) ^ p * α ^ (2 * p) + 1 = 0 := by
      simpa [map_pow] using h0
    exact eq_neg_of_add_eq_zero_left h0'
  have hnorm_pα2 : |Algebra.norm ℚ (algebraMap ℚ K (p : ℚ) * α ^ 2)| = 1 := by
    have hnorm_neg1 : |Algebra.norm ℚ (-1 : K)| = 1 := by
      have hneg : (-1 : K) = algebraMap ℚ K (-1) := by simp
      rw [hneg, Algebra.norm_algebraMap, hfin, abs_pow, abs_neg, abs_one, one_pow]
    have hpow_abs : |Algebra.norm ℚ (algebraMap ℚ K (p : ℚ) * α ^ 2)| ^ p = 1 := by
      rw [← abs_pow, ← map_pow, hα_pow, hnorm_neg1]
    have hnn : (0 : ℚ) ≤ |Algebra.norm ℚ (algebraMap ℚ K (p : ℚ) * α ^ 2)| := abs_nonneg _
    rcases lt_trichotomy |Algebra.norm ℚ (algebraMap ℚ K (p : ℚ) * α ^ 2)| 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_pow_left₀ hlt hnn hp.ne_zero
      rw [one_pow, hpow_abs] at this; linarith
    · exact heq
    · exfalso
      have := pow_lt_pow_left₀ hgt zero_le_one hp.ne_zero
      rw [one_pow, hpow_abs] at this; linarith
  have hnorm_α_sq : (p : ℚ) ^ (p - 1) * |Algebra.norm ℚ α| ^ 2 = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, hfin, abs_mul, abs_pow,
      abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) p)] at hnorm_pα2
    exact hnorm_pα2
  have hAK_ne : algebraMap ℚ K (A : ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hA_ne
  have hγ_mul : γ ^ r * algebraMap ℚ K (A : ℚ) = α := by
    have hγ' : γ ^ r = α / algebraMap ℚ K (A : ℚ) := hγ
    rw [hγ', div_mul_cancel₀ _ hAK_ne]
  have hnorm_γ := congrArg (fun z => |Algebra.norm ℚ z| ^ 2) hγ_mul
  rw [map_mul, map_pow, Algebra.norm_algebraMap, hfin, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℚ) A)] at hnorm_γ
  set x : ℚ := Algebra.norm ℚ γ
  have hx_eq : |x| ^ (2 * r) * ((p : ℚ) ^ (p - 1) * (A : ℚ) ^ (2 * (p - 1))) = 1 := by
    have h1 : (p : ℚ) ^ (p - 1) * ((|x| ^ r * (A : ℚ) ^ (p - 1)) ^ 2) = 1 := by
      rw [hnorm_γ]; exact hnorm_α_sq
    calc |x| ^ (2 * r) * ((p : ℚ) ^ (p - 1) * (A : ℚ) ^ (2 * (p - 1)))
        = (p : ℚ) ^ (p - 1) * ((|x| ^ r * (A : ℚ) ^ (p - 1)) ^ 2) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm (p - 1) 2]; ring
      _ = 1 := h1
  have hmul_Q : |(x.num : ℚ)| ^ (2 * r) * ((p : ℚ) ^ (p - 1) * (A : ℚ) ^ (2 * (p - 1))) =
      (x.den : ℚ) ^ (2 * r) := by
    have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
    have hxa : |x| = |(x.num : ℚ)| / (x.den : ℚ) := by
      conv_lhs => rw [← x.num_div_den]
      rw [abs_div, abs_of_pos hden_pos]
    rw [hxa, div_pow] at hx_eq
    have hden_ne : ((x.den : ℚ) ^ (2 * r)) ≠ 0 := pow_ne_zero _ hden_pos.ne'
    field_simp [hden_ne] at hx_eq
    linarith
  have hnat_eq : x.num.natAbs ^ (2 * r) * (p ^ (p - 1) * A ^ (2 * (p - 1))) = x.den ^ (2 * r) := by
    have hcast : (((x.num.natAbs ^ (2 * r) * (p ^ (p - 1) * A ^ (2 * (p - 1))) : ℕ) : ℚ)) =
        ((x.den ^ (2 * r) : ℕ) : ℚ) := by
      push_cast
      have hnum : ((x.num.natAbs : ℚ)) = |(x.num : ℚ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hnum]; exact hmul_Q
    exact_mod_cast hcast
  have : Fact r.Prime := ⟨hr⟩
  have hnum_ne : x.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have := hr.ne_zero; omega), zero_mul] at hnat_eq
    exact pow_ne_zero _ x.den_pos.ne' hnat_eq.symm
  have hv := congrArg (padicValNat r) hnat_eq
  rw [padicValNat.mul (pow_ne_zero _ hnum_ne)
        (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ (by omega))),
      padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ (by omega)),
      padicValNat.pow, padicValNat.pow, padicValNat.pow, padicValNat.pow] at hv
  have hvr_p : padicValNat r p = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => hr_nep ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd))
  rw [hvr_p, mul_zero, zero_add] at hv
  have hrdvd : r ∣ 2 * (p - 1) * padicValNat r A := by
    have hsub : 2 * (p - 1) * padicValNat r A =
        r * (2 * (padicValNat r x.den - padicValNat r x.num.natAbs)) := by
      have hle : padicValNat r x.num.natAbs ≤ padicValNat r x.den :=
        Nat.le_of_mul_le_mul_left (by omega : 2 * r * padicValNat r x.num.natAbs ≤ 2 * r * padicValNat r x.den)
          (by have := hr.pos; omega)
      zify [hle] at hv ⊢
      linarith
    exact ⟨2 * (padicValNat r x.den - padicValNat r x.num.natAbs), hsub⟩
  have hr_odd : r ≠ 2 := by
    intro h2; subst h2
    obtain ⟨m, rfl⟩ := hk_odd
    omega
  rcases hr.dvd_mul.mp hrdvd with h1 | h2
  · rcases hr.dvd_mul.mp h1 with h1a | h1b
    · exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h1a)
    · exact hr_phi h1b
  · exact hr_vA h2

/-- Irreducibility of $p A^2 X^{2 k} + 1$ over $\mathbb{Q}$ when $k$ is odd and every
prime $r \mid k$ satisfies $r \neq p$ and $r \nmid v_r(A)$. -/
@[category research solved, AMS 11]
theorem irreducible_p_A_sq_X_pow_two_mul_add_one
    {p k A : ℕ} (hp : p.Prime) (hk_odd : Odd k) (hA : 1 ≤ A)
    (hr_cond : ∀ r : ℕ, r.Prime → r ∣ k → r ≠ p ∧ ¬ (r ∣ padicValNat r A)) :
    Irreducible (Polynomial.C ((p : ℚ) * (A : ℚ) ^ 2) * Polynomial.X ^ (2 * k) + 1) := by
  have hk_pos : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk_odd; omega
  have hpA2_pos : (0 : ℚ) < (p : ℚ) * (A : ℚ) ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hp.pos) (pow_pos (by exact_mod_cast (by omega : 0 < A)) 2)
  have hpA2_ne : (p : ℚ) * (A : ℚ) ^ 2 ≠ 0 := hpA2_pos.ne'
  let c : ℚ := ((p : ℚ) * (A : ℚ) ^ 2)⁻¹
  have hc_pos : (0 : ℚ) < c := inv_pos.mpr hpA2_pos
  let f : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C c
  have hf_monic : f.Monic := by
    have : f = Polynomial.X ^ 2 - Polynomial.C (-c) := by simp [f, sub_eq_add_neg]
    rw [this]; exact Polynomial.monic_X_pow_sub_C (-c) (by norm_num)
  have hf_deg : f.natDegree = 2 := by
    have : f = Polynomial.X ^ 2 - Polynomial.C (-c) := by simp [f, sub_eq_add_neg]
    rw [this]; exact Polynomial.natDegree_X_pow_sub_C
  have hf_irr : Irreducible f := by
    refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · by_contra hboth
      push Not at hboth
      have hg_ne : g ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgh; exact hf_monic.ne_zero hgh
      have hh_ne : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hgh; exact hf_monic.ne_zero hgh
      have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 => by
        apply hboth.1
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc0; apply hg_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero]
      have hh_pos : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 => by
        apply hboth.2
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc0; apply hh_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero]
      have hsum : g.natDegree + h.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hf_deg]
      have hg1 : g.natDegree = 1 := by omega
      let x0 : ℚ := -(g.coeff 0) / g.leadingCoeff
      have hglc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      have hg_eval : g.eval x0 = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_C]
        have hlc1 : g.coeff 1 = g.leadingCoeff := by rw [← hg1, Polynomial.coeff_natDegree]
        rw [hlc1]; simp only [x0]; field_simp [hglc]; ring
      have hf_eval : f.eval x0 = 0 := by rw [hgh, Polynomial.eval_mul, hg_eval, zero_mul]
      simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hf_eval
      nlinarith [sq_nonneg x0]
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  have hrew : Polynomial.C ((p : ℚ) * (A : ℚ) ^ 2) * Polynomial.X ^ (2 * k) + 1 =
      Polynomial.C ((p : ℚ) * (A : ℚ) ^ 2) * f.comp (Polynomial.C (1 : ℚ) * Polynomial.X ^ k) := by
    simp only [f, map_one, one_mul, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.C_comp, ← pow_mul, mul_comm k 2, mul_add, ← map_mul, c,
      mul_inv_cancel₀ hpA2_ne]
  rw [hrew]
  have hu : IsUnit (Polynomial.C ((p : ℚ) * (A : ℚ) ^ 2)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpA2_ne)
  apply (associated_unit_mul_left _ _ hu).symm.irreducible
  apply irreducible_comp_C_mul_X_pow_of_adjoinRoot' hf_monic one_ne_zero hk_pos
  simp only [map_one, div_one]
  apply irreducible_X_pow_sub_C_of_odd k hk_pos hk_odd
  intro r hr hrk γ hγ
  obtain ⟨hr_nep, hr_vA⟩ := hr_cond r hr hrk
  let K := AdjoinRoot f
  let β : K := AdjoinRoot.root f
  have hfin : Module.finrank ℚ K = 2 := by
    let hpb := AdjoinRoot.powerBasis hf_monic.ne_zero
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  have hβ_sq : β ^ 2 = algebraMap ℚ K (-c) := by
    have h0 : Polynomial.aeval β f = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    simp only [f, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h0
  have hnorm_β2 : |Algebra.norm ℚ β| ^ 2 = c ^ 2 := by
    have h1 := congrArg (fun z => |Algebra.norm ℚ z|) hβ_sq
    rw [map_pow, Algebra.norm_algebraMap, hfin, abs_pow, abs_pow, abs_neg,
      abs_of_pos hc_pos] at h1
    exact h1
  have hnorm_γ := congrArg (fun z => |Algebra.norm ℚ z| ^ 2) hγ
  simp only [map_pow, abs_pow] at hnorm_γ
  set x : ℚ := Algebra.norm ℚ γ
  have hx_eq : |x| ^ (2 * r) * ((p : ℚ) ^ 2 * (A : ℚ) ^ 4) = 1 := by
    have h1 : |x| ^ (2 * r) = c ^ 2 := by
      rw [← hnorm_β2, ← hnorm_γ, ← pow_mul, mul_comm r 2]
    rw [h1]
    simp only [c, inv_pow, mul_pow]
    have h2 : ((p : ℚ) ^ 2 * ((A : ℚ) ^ 2) ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
        (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (by omega : A ≠ 0))))
    rw [show (A : ℚ) ^ 4 = ((A : ℚ) ^ 2) ^ 2 by ring]
    exact inv_mul_cancel₀ h2
  have hmul_Q : |(x.num : ℚ)| ^ (2 * r) * ((p : ℚ) ^ 2 * (A : ℚ) ^ 4) = (x.den : ℚ) ^ (2 * r) := by
    have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
    have hxa : |x| = |(x.num : ℚ)| / (x.den : ℚ) := by
      conv_lhs => rw [← x.num_div_den]
      rw [abs_div, abs_of_pos hden_pos]
    rw [hxa, div_pow] at hx_eq
    have hden_ne : ((x.den : ℚ) ^ (2 * r)) ≠ 0 := pow_ne_zero _ hden_pos.ne'
    field_simp [hden_ne] at hx_eq
    linarith
  have hnat_eq : x.num.natAbs ^ (2 * r) * (p ^ 2 * A ^ 4) = x.den ^ (2 * r) := by
    have hcast : (((x.num.natAbs ^ (2 * r) * (p ^ 2 * A ^ 4) : ℕ) : ℚ)) = ((x.den ^ (2 * r) : ℕ) : ℚ) := by
      push_cast
      have hnum : ((x.num.natAbs : ℚ)) = |(x.num : ℚ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hnum]; exact hmul_Q
    exact_mod_cast hcast
  have : Fact r.Prime := ⟨hr⟩
  have hnum_ne : x.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have := hr.ne_zero; omega), zero_mul] at hnat_eq
    exact pow_ne_zero _ x.den_pos.ne' hnat_eq.symm
  have hv := congrArg (padicValNat r) hnat_eq
  rw [padicValNat.mul (pow_ne_zero _ hnum_ne)
        (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ (by omega))),
      padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ (by omega)),
      padicValNat.pow, padicValNat.pow, padicValNat.pow, padicValNat.pow] at hv
  have hvr_p : padicValNat r p = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => hr_nep ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd))
  rw [hvr_p, mul_zero, zero_add] at hv
  have hrdvd : r ∣ 4 * padicValNat r A := by
    have hsub : 4 * padicValNat r A =
        r * (2 * (padicValNat r x.den - padicValNat r x.num.natAbs)) := by
      have hle : padicValNat r x.num.natAbs ≤ padicValNat r x.den :=
        Nat.le_of_mul_le_mul_left (by omega : 2 * r * padicValNat r x.num.natAbs ≤ 2 * r * padicValNat r x.den)
          (by have := hr.pos; omega)
      zify [hle] at hv ⊢
      linarith
    exact ⟨2 * (padicValNat r x.den - padicValNat r x.num.natAbs), hsub⟩
  have hr_ne2 : r ≠ 2 := by
    intro h2; subst h2
    obtain ⟨m, rfl⟩ := hk_odd; omega
  rcases hr.dvd_mul.mp hrdvd with h1 | h2
  · have h4 : r ∣ 2 ^ 2 := h1
    exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h4))
  · exact hr_vA h2

/-! ### Section 4: Hensel lifting and base-$p_j$ carry clearing -/

/-- Helper: multiplying a congruence `a ≡ b [MOD m]` by `c` scales the modulus to `m * c`. -/
@[category API, AMS 11]
private lemma nat_modEq_mul_right_mod {a b m c : ℕ} (h : a ≡ b [MOD m]) :
    a * c ≡ b * c [MOD m * c] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h]

/-- Helper: first-order binomial expansion `(x + d)^m ≡ x^m + m * x^(m-1) * d` mod `M`
whenever `M ∣ d^2`. -/
@[category API, AMS 11]
private lemma pow_add_first_order_modEq {x d m M : ℕ} (hm : 1 ≤ m) (hd2 : M ∣ d ^ 2) :
    (x + d) ^ m ≡ x ^ m + m * x ^ (m - 1) * d [MOD M] := by
  rw [add_comm x d, add_pow]
  simp only [Nat.cast_id]
  have hsplit : ∑ i ∈ Finset.range (m + 1), d ^ i * x ^ (m - i) * m.choose i =
      x ^ m + m * x ^ (m - 1) * d +
      ∑ i ∈ Finset.range (m - 1), d ^ (i + 2) * x ^ (m - (i + 2)) * m.choose (i + 2) := by
    have h1 : m + 1 = (m - 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, mul_one, one_mul, Nat.sub_zero,
      zero_add, pow_one, Nat.choose_one_right]
    ring
  rw [hsplit]
  have hrest : ∑ i ∈ Finset.range (m - 1), d ^ (i + 2) * x ^ (m - (i + 2)) * m.choose (i + 2) ≡ 0 [MOD M] := by
    rw [Nat.modEq_zero_iff_dvd]
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [pow_add]
    exact dvd_mul_of_dvd_right hd2 _
  calc x ^ m + m * x ^ (m - 1) * d +
        ∑ i ∈ Finset.range (m - 1), d ^ (i + 2) * x ^ (m - (i + 2)) * m.choose (i + 2)
      ≡ x ^ m + m * x ^ (m - 1) * d + 0 [MOD M] := Nat.ModEq.add_left _ hrest
    _ = x ^ m + m * x ^ (m - 1) * d := add_zero _

/-- Hensel lifting for $C x^{2 G} \equiv R \pmod{r^N}$ at an odd prime $r \nmid G C x_0$. -/
@[category API, AMS 11]
private lemma hensel_lift_pow_odd {r C G x₀ R : ℕ} (hr : r.Prime) (hr_odd : r ≠ 2)
    (hG : ¬ r ∣ G) (hC : ¬ r ∣ C) (hx₀ : ¬ r ∣ x₀) :
    ∀ e N : ℕ, 1 ≤ e → e ≤ N →
      C * x₀ ^ (2 * G) ≡ R [MOD r ^ e] →
      ∃ x : ℕ, x ≡ x₀ [MOD r ^ e] ∧ C * x ^ (2 * G) ≡ R [MOD r ^ N] := by
  intro e N he hle hbase
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hne : e = n + 1
    · subst hne; exact ⟨x₀, Nat.ModEq.rfl, hbase⟩
    · have hle' : e ≤ n := by omega
      obtain ⟨x, hx_mod, hx_sol⟩ := ih hle'
      have hx_ndvd : ¬ r ∣ x := by
        intro hrx
        have hr_dvd_re : r ∣ r ^ e := dvd_pow_self r (by omega)
        have h1 : x ≡ x₀ [MOD r] := hx_mod.of_dvd hr_dvd_re
        exact hx₀ (Nat.dvd_of_mod_eq_zero (by rw [← h1, Nat.mod_eq_zero_of_dvd hrx]))
      have hderiv_cop : Nat.Coprime (2 * G * C * x ^ (2 * G - 1)) r := by
        apply Nat.Coprime.symm
        apply hr.coprime_iff_not_dvd.mpr
        intro hd
        rcases hr.dvd_mul.mp hd with h1 | h2
        · rcases hr.dvd_mul.mp h1 with h1a | h1b
          · rcases hr.dvd_mul.mp h1a with h2d | hGd
            · exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2d)
            · exact hG hGd
          · exact hC h1b
        · exact hx_ndvd (hr.dvd_of_dvd_pow h2)
      have hdiff_dvd : r ^ n ∣ (R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) := by
        have h1 : C * x ^ (2 * G) % r ^ (n + 1) ≡ C * x ^ (2 * G) [MOD r ^ n] :=
          (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow r (Nat.le_succ n))
        have h2 : C * x ^ (2 * G) % r ^ (n + 1) ≡ R [MOD r ^ n] := h1.trans hx_sol
        have h3 : (C * x ^ (2 * G) % r ^ (n + 1)) % r ^ n = R % r ^ n := h2
        have hlt : C * x ^ (2 * G) % r ^ (n + 1) < r ^ (n + 1) :=
          Nat.mod_lt _ (pow_pos hr.pos _)
        have h4 : (R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) +
            C * x ^ (2 * G) % r ^ (n + 1) = R + r ^ (n + 1) := by omega
        have h5 : (R + r ^ (n + 1)) % r ^ n = R % r ^ n := by
          rw [pow_succ, Nat.add_mul_mod_self_left]
        exact Nat.dvd_of_mod_eq_zero (by
          have := congrArg (· % r ^ n) h4
          rw [Nat.add_mod, h3, h5] at this
          have hlt2 := Nat.mod_lt (R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) (pow_pos hr.pos n)
          have hlt3 := Nat.mod_lt R (pow_pos hr.pos n)
          by_cases hsum : (R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) % r ^ n + R % r ^ n < r ^ n
          · rw [Nat.mod_eq_of_lt hsum] at this; omega
          · have h6 : ((R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) % r ^ n + R % r ^ n) % r ^ n =
                (R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) % r ^ n + R % r ^ n - r ^ n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h6] at this; omega)
      let d_val : ℕ := (R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1)) / r ^ n
      have : NeZero r := ⟨hr.ne_zero⟩
      let u_deriv : (ZMod r)ˣ := ZMod.unitOfCoprime (2 * G * C * x ^ (2 * G - 1)) hderiv_cop
      let inv_d : ℕ := ((u_deriv⁻¹ : (ZMod r)ˣ) : ZMod r).val
      let t : ℕ := (d_val * inv_d) % r
      have ht_mod : (2 * G * C * x ^ (2 * G - 1)) * t ≡ d_val [MOD r] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        have hinv : ((2 * G * C * x ^ (2 * G - 1) : ℕ) : ZMod r) * (inv_d : ZMod r) = 1 := by
          have h1 : (inv_d : ZMod r) = ((u_deriv⁻¹ : (ZMod r)ˣ) : ZMod r) := ZMod.natCast_zmod_val _
          have h2 : ((2 * G * C * x ^ (2 * G - 1) : ℕ) : ZMod r) = (u_deriv : ZMod r) := rfl
          rw [h1, h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        have ht_cast : (t : ZMod r) = (d_val : ZMod r) * (inv_d : ZMod r) := by
          simp only [t, ZMod.natCast_mod, Nat.cast_mul]
        rw [Nat.cast_mul, ht_cast]
        calc ((2 * G * C * x ^ (2 * G - 1) : ℕ) : ZMod r) * ((d_val : ZMod r) * (inv_d : ZMod r))
            = (d_val : ZMod r) * (((2 * G * C * x ^ (2 * G - 1) : ℕ) : ZMod r) * (inv_d : ZMod r)) := by ring
          _ = (d_val : ZMod r) := by rw [hinv, mul_one]
      refine ⟨x + t * r ^ n, ?_, ?_⟩
      · have hdvd_e : r ^ e ∣ t * r ^ n := dvd_mul_of_dvd_right (pow_dvd_pow r hle') t
        calc x + t * r ^ n ≡ x + 0 [MOD r ^ e] :=
              Nat.ModEq.add_left x (Nat.modEq_zero_iff_dvd.mpr hdvd_e)
          _ = x := add_zero x
          _ ≡ x₀ [MOD r ^ e] := hx_mod
      · have h2G_pos : 1 ≤ 2 * G := by
          have : G ≠ 0 := fun h0 => hG (h0 ▸ dvd_zero r); omega
        have hd2 : r ^ (n + 1) ∣ (t * r ^ n) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _
        have hstep := (pow_add_first_order_modEq (x := x) h2G_pos hd2).mul_left C
        have hterm : C * (2 * G * x ^ (2 * G - 1) * (t * r ^ n)) ≡
            d_val * r ^ n [MOD r ^ (n + 1)] := by
          have h1 : C * (2 * G * x ^ (2 * G - 1) * (t * r ^ n)) =
              ((2 * G * C * x ^ (2 * G - 1)) * t) * r ^ n := by ring
          rw [h1, pow_succ']
          exact nat_modEq_mul_right_mod ht_mod
        have hd_eq : d_val * r ^ n = R + r ^ (n + 1) - C * x ^ (2 * G) % r ^ (n + 1) :=
          Nat.div_mul_cancel hdiff_dvd
        have hlt : C * x ^ (2 * G) % r ^ (n + 1) < r ^ (n + 1) :=
          Nat.mod_lt _ (pow_pos hr.pos _)
        calc C * (x + t * r ^ n) ^ (2 * G)
            ≡ C * x ^ (2 * G) + C * (2 * G * x ^ (2 * G - 1) * (t * r ^ n)) [MOD r ^ (n + 1)] := by
              rw [← mul_add]; exact hstep
          _ ≡ C * x ^ (2 * G) % r ^ (n + 1) + d_val * r ^ n [MOD r ^ (n + 1)] :=
              (Nat.mod_modEq _ _).symm.add hterm
          _ = R + r ^ (n + 1) := by rw [hd_eq]; omega
          _ ≡ R [MOD r ^ (n + 1)] := by rw [Nat.ModEq, Nat.add_mod_right]

/-- Hensel lifting at $r = 2$: if $e \ge 2$, $2 \nmid G C x_0$, and $C x_0^{2 G} \equiv R \pmod{2^{e+1}}$,
then for every $N \ge e + 1$ there exists $x \equiv x_0 \pmod{2^e}$ with $C x^{2 G} \equiv R \pmod{2^N}$. -/
@[category API, AMS 11]
private lemma hensel_lift_pow_two {C G x₀ R : ℕ}
    (hG : Odd G) (hC : Odd C) (hx₀ : Odd x₀) :
    ∀ e N : ℕ, 2 ≤ e → e + 1 ≤ N →
      C * x₀ ^ (2 * G) ≡ R [MOD 2 ^ (e + 1)] →
      ∃ x : ℕ, x ≡ x₀ [MOD 2 ^ e] ∧ C * x ^ (2 * G) ≡ R [MOD 2 ^ N] := by
  intro e N he hle hbase
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hne : e = n
    · subst hne; exact ⟨x₀, Nat.ModEq.rfl, hbase⟩
    · have hle' : e + 1 ≤ n := by omega
      obtain ⟨x, hx_mod, hx_sol⟩ := ih hle'
      have hx_odd : Odd x := by
        have h1 : x ≡ x₀ [MOD 2] := hx_mod.of_dvd (dvd_pow_self 2 (by omega))
        rw [Nat.odd_iff] at hx₀ ⊢
        rw [h1]; exact hx₀
      have hn2 : 2 ≤ n - 1 := by omega
      have hdiff_mod : C * (x + 2 ^ (n - 1)) ^ (2 * G) ≡
          C * x ^ (2 * G) + 2 ^ n [MOD 2 ^ (n + 1)] := by
        have h2G_pos : 1 ≤ 2 * G := by obtain ⟨m, rfl⟩ := hG; omega
        have hd2 : 2 ^ (n + 1) ∣ (2 ^ (n - 1)) ^ 2 := by
          rw [← pow_mul]; exact pow_dvd_pow 2 (by omega)
        have hstep := (pow_add_first_order_modEq (x := x) h2G_pos hd2).mul_left C
        have hodd_prod : Odd (C * G * x ^ (2 * G - 1)) := (hC.mul hG).mul (hx_odd.pow)
        have hodd_mod2 : C * G * x ^ (2 * G - 1) ≡ 1 [MOD 2] := by
          rw [Nat.ModEq, Nat.odd_iff.mp hodd_prod]
        have hterm : C * (2 * G * x ^ (2 * G - 1) * 2 ^ (n - 1)) ≡ 2 ^ n [MOD 2 ^ (n + 1)] := by
          have h1 : C * (2 * G * x ^ (2 * G - 1) * 2 ^ (n - 1)) =
              (C * G * x ^ (2 * G - 1)) * 2 ^ n := by
            have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            calc C * (2 * G * x ^ (2 * G - 1) * 2 ^ (n - 1))
                = (C * G * x ^ (2 * G - 1)) * (2 * 2 ^ (n - 1)) := by ring
              _ = (C * G * x ^ (2 * G - 1)) * 2 ^ n := by rw [hpow]
          rw [h1, pow_succ']
          simpa [one_mul] using nat_modEq_mul_right_mod (c := 2 ^ n) hodd_mod2
        calc C * (x + 2 ^ (n - 1)) ^ (2 * G)
            ≡ C * x ^ (2 * G) + C * (2 * G * x ^ (2 * G - 1) * 2 ^ (n - 1)) [MOD 2 ^ (n + 1)] := by
              rw [← mul_add]; exact hstep
          _ ≡ C * x ^ (2 * G) + 2 ^ n [MOD 2 ^ (n + 1)] := hterm.add_left _
      by_cases hok : C * x ^ (2 * G) ≡ R [MOD 2 ^ (n + 1)]
      · exact ⟨x, hx_mod, hok⟩
      · refine ⟨x + 2 ^ (n - 1), ?_, ?_⟩
        · have hdvd : 2 ^ e ∣ 2 ^ (n - 1) := pow_dvd_pow 2 (by omega)
          calc x + 2 ^ (n - 1) ≡ x + 0 [MOD 2 ^ e] :=
                Nat.ModEq.add_left x (Nat.modEq_zero_iff_dvd.mpr hdvd)
            _ = x := add_zero x
            _ ≡ x₀ [MOD 2 ^ e] := hx_mod
        · have hstep2 : C * x ^ (2 * G) + 2 ^ n ≡ R [MOD 2 ^ (n + 1)] := by
            have hbit : ∀ a : ℕ, a % 2 ^ (n + 1) = a % 2 ^ n + (a / 2 ^ n % 2) * 2 ^ n := by
              intro a
              rw [pow_succ, Nat.mod_mul, mul_comm (2 ^ n)]
            have hA := hbit (C * x ^ (2 * G))
            have hB := hbit R
            have hmod_n : C * x ^ (2 * G) % 2 ^ n = R % 2 ^ n := hx_sol
            have hlt_R : R % 2 ^ n < 2 ^ n := Nat.mod_lt R (pow_pos (by norm_num) n)
            have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
            rcases Nat.mod_two_eq_zero_or_one (C * x ^ (2 * G) / 2 ^ n) with ha | ha <;>
              rcases Nat.mod_two_eq_zero_or_one (R / 2 ^ n) with hb | hb
            · exfalso; apply hok; change _ = _; rw [hA, hB, ha, hb, hmod_n]
            · rw [Nat.ModEq, Nat.add_mod, hA, ha, zero_mul, add_zero, hmod_n, hB, hb, one_mul]
              rw [Nat.mod_eq_of_lt (by omega : 2 ^ n < 2 ^ (n + 1)),
                  Nat.mod_eq_of_lt (by omega : R % 2 ^ n + 2 ^ n < 2 ^ (n + 1))]
            · rw [Nat.ModEq, Nat.add_mod, hA, ha, one_mul, hmod_n, hB, hb, zero_mul, add_zero]
              rw [Nat.mod_eq_of_lt (by omega : 2 ^ n < 2 ^ (n + 1)),
                  show R % 2 ^ n + 2 ^ n + 2 ^ n = R % 2 ^ n + 2 ^ (n + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : R % 2 ^ n < 2 ^ (n + 1))]
            · exfalso; apply hok; change _ = _; rw [hA, hB, ha, hb, hmod_n]
          exact hdiff_mod.trans hstep2

/-- **Base-$p_j$ carry lemma from $M_0 N \equiv p_j \pmod{p_j^3}$:**
If $p$ is an odd prime, $M_0 > 4 y^4$, $p y^2 \equiv -1 \pmod{M_0}$, and $M_0 N \equiv p \pmod{p^3}$,
then $v_p\binom{2 N}{N} \ge 1$ (either the $p^1$-digit or the $p^2$-digit of $N$ is $\ge p/2$). -/
@[category research solved, AMS 11]
theorem base_p_carry_of_mul_mod_cube {p M₀ y N : ℕ}
    (hp : p.Prime) (_hp_odd : p ≠ 2) (hN : 0 < N)
    (hy : 1 ≤ y) (hM₀ : 4 * y ^ 4 < M₀)
    (hp_mod : (p * y ^ 2 + 1) % M₀ = 0)
    (hMN : M₀ * N ≡ p [MOD p ^ 3]) :
    1 ≤ padicValNat p (Nat.centralBinom N) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hcop : Nat.Coprime M₀ p := by
    apply Nat.coprime_of_dvd
    intro r hr hrM hrp
    have hr_dvd1 : r ∣ p * y ^ 2 + 1 := dvd_trans hrM (Nat.dvd_of_mod_eq_zero hp_mod)
    have hr_dvd2 : r ∣ p * y ^ 2 := dvd_mul_of_dvd_left hrp (y ^ 2)
    have hr1 : r ∣ 1 := (Nat.dvd_add_right hr_dvd2).mp hr_dvd1
    exact hr.not_dvd_one hr1
  have hp_dvd_N : p ∣ N := by
    have h1 : p ∣ M₀ * N := by
      have hmod : M₀ * N ≡ p [MOD p] := hMN.of_dvd (dvd_pow_self p (by norm_num))
      exact Nat.dvd_of_mod_eq_zero (by rw [hmod, Nat.mod_self])
    exact hcop.symm.dvd_of_dvd_mul_left h1
  let N₁ : ℕ := N / p
  have hN_eq : N = p * N₁ := (Nat.mul_div_cancel' hp_dvd_N).symm
  have hMN1 : M₀ * N₁ ≡ 1 [MOD p ^ 2] := by
    have h1 : (p * (M₀ * N₁)) % (p * p ^ 2) = (p * 1) % (p * p ^ 2) := by
      rw [show p * (M₀ * N₁) = M₀ * (p * N₁) by ring, ← hN_eq, mul_one, ← pow_succ']
      exact hMN
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hp_pos h1
  set r₂ : ℕ := N₁ % p ^ 2
  have hr₂_lt : r₂ < p ^ 2 := Nat.mod_lt N₁ (pow_pos hp_pos 2)
  have hMr₂ : M₀ * r₂ ≡ 1 [MOD p ^ 2] :=
    ((Nat.mod_modEq N₁ (p ^ 2)).mul_left M₀).trans hMN1
  have hr₂_pos : 1 ≤ r₂ := by
    by_contra h0
    have hr0 : r₂ = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hr0, mul_zero] at hMr₂
    have h1 : 0 = 1 % p ^ 2 := hMr₂
    rw [Nat.mod_eq_of_lt (by nlinarith : 1 < p ^ 2)] at h1
    omega
  have hM0_ge2 : 2 ≤ M₀ := by
    have : 1 ≤ y ^ 4 := one_le_pow₀ hy; omega
  have hMr₂_ge1 : 1 ≤ M₀ * r₂ := by nlinarith
  have hdvd_p2 : p ^ 2 ∣ M₀ * r₂ - 1 := by
    have h1 : (M₀ * r₂) % p ^ 2 = 1 % p ^ 2 := hMr₂
    rw [Nat.mod_eq_of_lt (by nlinarith : 1 < p ^ 2)] at h1
    exact Nat.dvd_of_mod_eq_zero (by
      have h2 := Nat.div_add_mod (M₀ * r₂) (p ^ 2)
      rw [h1] at h2
      have h3 : M₀ * r₂ - 1 = p ^ 2 * (M₀ * r₂ / p ^ 2) := by omega
      rw [h3, Nat.mul_mod_right])
  set q₂ : ℕ := (M₀ * r₂ - 1) / p ^ 2
  have hq₂_eq : M₀ * r₂ = 1 + q₂ * p ^ 2 := by
    have hmul : q₂ * p ^ 2 = M₀ * r₂ - 1 := Nat.div_mul_cancel hdvd_p2
    omega
  have hpy4 : p ^ 2 * y ^ 4 ≡ 1 [MOD M₀] := by
    have hdvd : M₀ ∣ p * y ^ 2 + 1 := Nat.dvd_of_mod_eq_zero hp_mod
    have hprod : M₀ ∣ (p * y ^ 2 + 1) * (p * y ^ 2 - 1) := dvd_mul_of_dvd_left hdvd _
    have h1le : 1 ≤ p * y ^ 2 := by
      have : 1 ≤ y ^ 2 := one_le_pow₀ hy; nlinarith
    have hsq : (p * y ^ 2 + 1) * (p * y ^ 2 - 1) + 1 = p ^ 2 * y ^ 4 := by
      zify [h1le]; ring
    obtain ⟨t, ht⟩ := hprod
    rw [ht] at hsq
    rw [Nat.ModEq, ← hsq, Nat.mul_add_mod]
  have hq₂_mod : M₀ ∣ q₂ + y ^ 4 := by
    have h1 : M₀ ∣ 1 + q₂ * p ^ 2 := ⟨r₂, hq₂_eq.symm⟩
    have h2 : (1 + q₂ * p ^ 2) * y ^ 4 ≡ 0 [MOD M₀] := by
      rw [Nat.modEq_zero_iff_dvd]; exact dvd_mul_of_dvd_left h1 _
    have h3 : (1 + q₂ * p ^ 2) * y ^ 4 ≡ y ^ 4 + q₂ [MOD M₀] := by
      have : (1 + q₂ * p ^ 2) * y ^ 4 = y ^ 4 + q₂ * (p ^ 2 * y ^ 4) := by ring
      rw [this]
      simpa [mul_one] using (hpy4.mul_left q₂).add_left (y ^ 4)
    conv_rhs at h3 => rw [add_comm]
    exact Nat.modEq_zero_iff_dvd.mp (h3.symm.trans h2)
  have hq₂_pos : 1 ≤ q₂ := by
    by_contra h0
    have hq0 : q₂ = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hq0, zero_mul, add_zero] at hq₂_eq
    nlinarith
  have hq₂_ge : M₀ - y ^ 4 ≤ q₂ := by
    obtain ⟨k, hk⟩ := hq₂_mod
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have : M₀ ≤ M₀ * k := Nat.le_mul_of_pos_right M₀ hk_pos
    omega
  have hr₂_big : p ^ 2 ≤ 2 * r₂ := by
    by_contra hlt
    push Not at hlt
    have h2r : 2 * r₂ ≤ p ^ 2 - 1 := by omega
    have h2q : M₀ < 2 * q₂ := by omega
    have h1 : 2 * (1 + q₂ * p ^ 2) = 2 * M₀ * r₂ := by
      have := congrArg (2 * ·) hq₂_eq
      linarith
    have h2 : M₀ * (2 * r₂) ≤ M₀ * (p ^ 2 - 1) := Nat.mul_le_mul_left M₀ h2r
    have h3 : (M₀ + 1) * p ^ 2 ≤ 2 * q₂ * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) h2q
    have hp2_ge1 : 1 ≤ p ^ 2 := by nlinarith
    zify [hp2_ge1] at h1 h2 h3
    nlinarith
  apply one_le_padicValNat_centralBinom_of_safe_band' hp hN (by norm_num : 1 ≤ 3) (a := N / p ^ 3)
  · have hdiv : N / p ^ 3 = N₁ / p ^ 2 := by
      rw [hN_eq, pow_succ', Nat.mul_div_mul_left _ _ hp_pos]
    have hrem : N = (N₁ / p ^ 2) * p ^ 3 + p * r₂ := by
      have := Nat.div_add_mod N₁ (p ^ 2)
      rw [hN_eq]; calc p * N₁ = p * (p ^ 2 * (N₁ / p ^ 2) + r₂) := by rw [this]
        _ = (N₁ / p ^ 2) * p ^ 3 + p * r₂ := by rw [pow_succ']; ring
    rw [hdiv, hrem, pow_succ']
    nlinarith
  · have hdiv : N / p ^ 3 = N₁ / p ^ 2 := by
      rw [hN_eq, pow_succ', Nat.mul_div_mul_left _ _ hp_pos]
    have hrem : N = (N₁ / p ^ 2) * p ^ 3 + p * r₂ := by
      have := Nat.div_add_mod N₁ (p ^ 2)
      rw [hN_eq]; calc p * N₁ = p * (p ^ 2 * (N₁ / p ^ 2) + r₂) := by rw [this]
        _ = (N₁ / p ^ 2) * p ^ 3 + p * r₂ := by rw [pow_succ']; ring
    rw [hdiv, hrem, pow_succ']
    nlinarith

/-! ### Section 5: Complete proof of `SchinzelHypothesisH → Erdos389.erdos_389` -/

/-- Helper: $N \mid \binom{2N}{N}$ iff $v_p(N) \le v_p\binom{2N}{N}$ for every prime $p$. -/
@[category API, AMS 11]
private lemma centralBinomDvd_iff_padicVal_le' {N : ℕ} (hN : 0 < N) :
    N ∣ Nat.centralBinom N ↔
      ∀ p : ℕ, p.Prime → padicValNat p N ≤ padicValNat p (Nat.centralBinom N) := by
  rw [← Nat.factorization_le_iff_dvd hN.ne' (Nat.centralBinom_pos N).ne', Finsupp.le_def]
  constructor
  · intro h p hp
    have := h p
    rwa [Nat.factorization_def N hp, Nat.factorization_def (Nat.centralBinom N) hp] at this
  · intro h p
    by_cases hp : p.Prime
    · rw [Nat.factorization_def N hp, Nat.factorization_def (Nat.centralBinom N) hp]
      exact h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- Helper: Kummer carry count formula for `padicValNat p (Nat.centralBinom N)`. -/
@[category API, AMS 11]
private lemma padicValNat_centralBinom_eq_count' {p N K : ℕ} (hp : p.Prime)
    (hN : 0 < N) (hK : 2 * N < p ^ K) :
    padicValNat p (Nat.centralBinom N) =
      ((Finset.Ico 1 K).filter (fun j => p ^ j ≤ 2 * (N % p ^ j))).card := by
  rw [← Nat.factorization_def (Nat.centralBinom N) hp, Nat.centralBinom_eq_two_mul_choose]
  have hlog : Nat.log p (2 * N) < K := Nat.log_lt_of_lt_pow (by omega) hK
  rw [Nat.factorization_choose hp (n := 2 * N) (k := N) (by omega) hlog]
  have hsub : 2 * N - N = N := by omega
  rw [hsub]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor <;> rintro ⟨hj, h2⟩ <;> exact ⟨hj, by omega⟩

/-- Helper: small-prime carry clearing lemma. If $p^{E + B} \mid M + p^E$ and $0 < c < p^E / 2$,
then $v_p\binom{2(M+c)}{M+c} \ge B$ and $v_p(M + c) = v_p(c)$. -/
@[category API, AMS 11]
private lemma small_prime_carry_of_mod_eq' {p E B M c : ℕ}
    (hp : p.Prime) (hE : 2 * c < p ^ E) (hc : 0 < c)
    (hM : p ^ (E + B) ∣ M + p ^ E) :
    B ≤ padicValNat p (Nat.centralBinom (M + c)) ∧ padicValNat p (M + c) = padicValNat p c := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hMc_pos : 0 < M + c := by omega
  constructor
  · have hK_lt : 2 * (M + c) < p ^ (max (E + B + 1) (M + c + 1)) := by
      have h1 : 2 * (M + c) < 2 ^ (M + c + 1) := by
        have hlt : M + c < 2 ^ (M + c) := Nat.lt_two_pow_self
        rw [pow_succ']; omega
      calc 2 * (M + c) < 2 ^ (M + c + 1) := h1
        _ ≤ p ^ (M + c + 1) := Nat.pow_le_pow_left hp2 _
        _ ≤ p ^ (max (E + B + 1) (M + c + 1)) := Nat.pow_le_pow_right hp.pos (le_max_right _ _)
    rw [padicValNat_centralBinom_eq_count' hp hMc_pos hK_lt]
    have hsub : Finset.Ico (E + 1) (E + B + 1) ⊆
        (Finset.Ico 1 (max (E + B + 1) (M + c + 1))).filter
          (fun j => p ^ j ≤ 2 * ((M + c) % p ^ j)) := by
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢
      refine ⟨⟨by omega, lt_of_lt_of_le hj.2 (le_max_left _ _)⟩, ?_⟩
      have hdvd_j : p ^ j ∣ M + p ^ E :=
        dvd_trans (Nat.pow_dvd_pow p (by omega)) hM
      obtain ⟨q, hq⟩ := hdvd_j
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        have : 0 < p ^ E := pow_pos hp.pos E
        omega
      have hEj : p ^ E * 2 ≤ p ^ j := by
        calc p ^ E * 2 ≤ p ^ E * p := Nat.mul_le_mul_left _ hp2
          _ = p ^ (E + 1) := (pow_succ p E).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hdecomp : M + c = (p ^ j - p ^ E + c) + p ^ j * (q - 1) := by
        have hq1 : p ^ j * q = p ^ j + p ^ j * (q - 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ, add_comm]
        omega
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hcard
    omega
  · have hM_dvd : p ^ E ∣ M := by
      have h1 : p ^ E ∣ M + p ^ E := dvd_trans (Nat.pow_dvd_pow p (by omega)) hM
      exact (Nat.dvd_add_left (dvd_refl (p ^ E))).mp h1
    have hvc_lt : padicValNat p c < E := by
      have hle : p ^ padicValNat p c ≤ c := Nat.le_of_dvd hc pow_padicValNat_dvd
      by_contra hge
      push Not at hge
      have : p ^ E ≤ p ^ padicValNat p c := Nat.pow_le_pow_right hp.pos hge
      omega
    have hpow_dvd_Mc : p ^ padicValNat p c ∣ M + c :=
      dvd_add (dvd_trans (Nat.pow_dvd_pow p hvc_lt.le) hM_dvd) pow_padicValNat_dvd
    have hpow_ndvd_Mc : ¬ (p ^ (padicValNat p c + 1) ∣ M + c) := by
      intro hdvd
      have hc_dvd : p ^ (padicValNat p c + 1) ∣ c :=
        (Nat.dvd_add_right (dvd_trans (Nat.pow_dvd_pow p (by omega)) hM_dvd)).mp hdvd
      exact pow_succ_padicValNat_not_dvd hc.ne' hc_dvd
    have hle1 : padicValNat p c ≤ padicValNat p (M + c) :=
      (padicValNat_dvd_iff_le hMc_pos.ne').mp hpow_dvd_Mc
    have hlt2 : padicValNat p (M + c) < padicValNat p c + 1 := by
      by_contra hge
      push Not at hge
      exact hpow_ndvd_Mc (dvd_trans (Nat.pow_dvd_pow p hge) pow_padicValNat_dvd)
    omega

/-- Helper: affine linear substitution $X \mapsto Q X + r_0$ ($Q \neq 0$) preserves
irreducibility over $\mathbb{Q}$. -/
@[category API, AMS 11 12]
private lemma irreducible_comp_linear_rat' {P : Polynomial ℚ} (hP : Irreducible P)
    {Q r₀ : ℚ} (hQ : Q ≠ 0) :
    Irreducible (P.comp (Polynomial.C Q * Polynomial.X + Polynomial.C r₀)) := by
  let f : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C Q * Polynomial.X + Polynomial.C r₀)
  let g : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C Q⁻¹ * Polynomial.X - Polynomial.C (r₀ / Q))
  have hfg : ∀ p : Polynomial ℚ, f (g p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n a =>
      have hX : f (Polynomial.C Q⁻¹ * Polynomial.X - Polynomial.C (r₀ / Q)) = Polynomial.X := by
        simp only [f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hQ, map_one, one_mul,
          ← map_mul, show Q⁻¹ * r₀ = r₀ / Q by ring, add_sub_cancel_right]
      have hg_m : g (Polynomial.monomial n a) =
          Polynomial.C a * (Polynomial.C Q⁻¹ * Polynomial.X - Polynomial.C (r₀ / Q)) ^ n := by
        simp [g, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      rw [hg_m, map_mul, map_pow, hX]
      have hf_C : f (Polynomial.C a) = Polynomial.C a := by
        simp [f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [hf_C, Polynomial.C_mul_X_pow_eq_monomial]
  have hgf : ∀ p : Polynomial ℚ, g (f p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n a =>
      have hX : g (Polynomial.C Q * Polynomial.X + Polynomial.C r₀) = Polynomial.X := by
        simp only [g, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hQ, map_one, one_mul,
          ← map_mul, show Q * (r₀ / Q) = r₀ by field_simp [hQ], sub_add_cancel]
      have hf_m : f (Polynomial.monomial n a) =
          Polynomial.C a * (Polynomial.C Q * Polynomial.X + Polynomial.C r₀) ^ n := by
        simp [f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      rw [hf_m, map_mul, map_pow, hX]
      have hg_C : g (Polynomial.C a) = Polynomial.C a := by
        simp [g, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [hg_C, Polynomial.C_mul_X_pow_eq_monomial]
  let e : Polynomial ℚ ≃+* Polynomial ℚ :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      map_mul' := f.map_mul, map_add' := f.map_add }
  have he_eq : e P = P.comp (Polynomial.C Q * Polynomial.X + Polynomial.C r₀) := rfl
  rw [← he_eq]
  refine ⟨fun hu => hP.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map e.symm.toMonoidHom
    simpa [RingEquiv.symm_apply_apply] using this
  · have hmul : P = e.symm a * e.symm b := by
      have := congrArg e.symm hab
      simpa [map_mul, RingEquiv.symm_apply_apply] using this
    rcases hP.isUnit_or_isUnit hmul with ha | hb
    · left; have := ha.map e.toMonoidHom; simpa [RingEquiv.apply_symm_apply] using this
    · right; have := hb.map e.toMonoidHom; simpa [RingEquiv.apply_symm_apply] using this

/-- Helper: if $P \in \mathbb{Z}[X]$ has no fixed prime divisor, then $P$ is primitive. -/
@[category API, AMS 11]
private lemma isPrimitive_of_no_fixed_prime_divisor' {P : Polynomial ℤ}
    (hadm : ∀ p : ℕ, p.Prime → ∃ w : ℤ, ¬ ((p : ℤ) ∣ P.eval w)) :
    P.IsPrimitive := by
  intro r hr
  by_contra hnotu
  have hr_ne0 : r ≠ 0 := by
    intro h0; subst h0
    rw [map_zero, zero_dvd_iff] at hr
    obtain ⟨w, hw⟩ := hadm 2 Nat.prime_two
    rw [hr, Polynomial.eval_zero] at hw
    exact hw (dvd_zero _)
  have hr_na_ne1 : r.natAbs ≠ 1 := by
    intro h1; apply hnotu; rw [Int.isUnit_iff_natAbs_eq]; exact h1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hr_na_ne1
  have hp_dvd_r : (p : ℤ) ∣ r := Int.natCast_dvd.mpr hpdvd
  obtain ⟨Q, hQ⟩ := hr
  obtain ⟨w, hw⟩ := hadm p hp
  apply hw
  rw [hQ, Polynomial.eval_mul, Polynomial.eval_C]
  exact dvd_mul_of_dvd_left hp_dvd_r _

/-- Helper: distinct polynomials $P_1, P_2 \in \mathbb{Z}[X]$ with positive leading coefficients
eventually have distinct positive evaluations. -/
@[category API, AMS 11]
private lemma distinct_irred_polys_eventually_ne_eval' {P₁ P₂ : Polynomial ℤ}
    (hlc1 : 0 < P₁.leadingCoeff) (hlc2 : 0 < P₂.leadingCoeff) (hne : P₁ ≠ P₂) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀, (P₁.eval (z : ℤ)).natAbs ≠ (P₂.eval (z : ℤ)).natAbs := by
  obtain ⟨Z₁, hZ₁⟩ := eval_int_pos_eventually'' P₁ hlc1
  obtain ⟨Z₂, hZ₂⟩ := eval_int_pos_eventually'' P₂ hlc2
  have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hZ_diff : ∃ Z₃ : ℕ, ∀ z ≥ Z₃, P₁.eval (z : ℤ) ≠ P₂.eval (z : ℤ) := by
    by_cases hpos : 0 < (P₁ - P₂).leadingCoeff
    · obtain ⟨Z₃, hZ₃⟩ := eval_int_pos_eventually'' (P₁ - P₂) hpos
      exact ⟨Z₃, fun z hz heq => by have := hZ₃ z hz; simp [heq] at this⟩
    · have hneg : 0 < (P₂ - P₁).leadingCoeff := by
        have hlc_ne : (P₁ - P₂).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne
        have hrew : P₂ - P₁ = -(P₁ - P₂) := by ring
        rw [hrew, Polynomial.leadingCoeff_neg]; omega
      obtain ⟨Z₃, hZ₃⟩ := eval_int_pos_eventually'' (P₂ - P₁) hneg
      exact ⟨Z₃, fun z hz heq => by have := hZ₃ z hz; simp [heq] at this⟩
  obtain ⟨Z₃, hZ₃⟩ := hZ_diff
  refine ⟨max (max Z₁ Z₂) Z₃, fun z hz heq => ?_⟩
  have hp1 : 0 < P₁.eval (z : ℤ) := hZ₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz)
  have hp2 : 0 < P₂.eval (z : ℤ) := hZ₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz)
  exact hZ₃ z (le_trans (le_max_right _ _) hz) (by omega)

/-- Helper: binomial cubic decomposition of $(U - 1)^p + 1$ for odd $p \ge 3$. -/
@[category API, AMS 11]
private lemma odd_pow_sub_one_add_one_decomp {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (U : Polynomial ℤ) :
    ∃ H : Polynomial ℤ,
      (U - 1) ^ p + 1 = H * U ^ 3 +
        (Polynomial.C (p : ℤ) * U - Polynomial.C ((p.choose 2 : ℕ) : ℤ) * U ^ 2) ∧
      (0 < U.leadingCoeff → 1 ≤ U.natDegree → 0 < H.leadingCoeff) := by
  let H : Polynomial ℤ := ∑ k ∈ Finset.Ico 3 (p + 1),
    Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ (k - 3)
  refine ⟨H, ?_, ?_⟩
  · have hadd : (U - 1) ^ p = ∑ k ∈ Finset.range (p + 1),
        Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ k := by
      rw [sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hadd, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ p + 1)]
    have h03 : ∑ k ∈ Finset.Ico 0 3,
        Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ k =
        -1 + Polynomial.C (p : ℤ) * U - Polynomial.C ((p.choose 2 : ℕ) : ℤ) * U ^ 2 := by
      have hset : Finset.Ico 0 3 = {0, 1, 2} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hodd0 : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
      have heven1 : (-1 : ℤ) ^ (p - 1) = 1 :=
        (show Even (p - 1) from by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t, by omega⟩).neg_one_pow
      have hodd2 : (-1 : ℤ) ^ (p - 2) = -1 :=
        (show Odd (p - 2) from by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t - 1, by omega⟩).neg_one_pow
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
        pow_zero, pow_one, mul_one, hodd0, heven1, hodd2, one_mul, neg_mul, map_neg, map_one]
      ring
    have htail : ∑ k ∈ Finset.Ico 3 (p + 1),
        Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ k = H * U ^ 3 := by
      simp only [H, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [mul_assoc, ← pow_add, show k - 3 + 3 = k by omega]
    rw [h03, htail]; ring
  · intro hUlc hUdeg
    have hH_split : H = (∑ k ∈ Finset.Ico 3 p,
        Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ (k - 3)) + U ^ (p - 3) := by
      simp only [H]
      rw [Finset.sum_Ico_succ_top (by omega : 3 ≤ p)]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one, one_mul]
    rw [hH_split]
    have htop_lc : (U ^ (p - 3)).leadingCoeff = U.leadingCoeff ^ (p - 3) :=
      Polynomial.leadingCoeff_pow U (p - 3)
    have htop_pos : 0 < (U ^ (p - 3)).leadingCoeff := by
      rw [htop_lc]; exact pow_pos hUlc _
    have htop_deg : (U ^ (p - 3)).natDegree = (p - 3) * U.natDegree := by
      rw [Polynomial.natDegree_pow' (by rw [← Polynomial.leadingCoeff_pow]; exact htop_pos.ne')]
    by_cases hp3_eq : p = 3
    · subst hp3_eq; simp
    · have hsum_lt : (∑ k ∈ Finset.Ico 3 p,
          Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ (k - 3)).degree <
          (U ^ (p - 3)).degree := by
        have htop_ne : U ^ (p - 3) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp htop_pos.ne'
        rw [Polynomial.degree_eq_natDegree htop_ne, htop_deg]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro k hk
        simp only [Finset.mem_Ico] at hk
        by_cases h0 : Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ (k - 3) = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0]
          have hle : (Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ)) * U ^ (k - 3)).natDegree ≤
              (k - 3) * U.natDegree := by
            calc _ ≤ (Polynomial.C ((-1 : ℤ) ^ (p - k) * (p.choose k : ℤ))).natDegree + (U ^ (k - 3)).natDegree := Polynomial.natDegree_mul_le
              _ = (U ^ (k - 3)).natDegree := by rw [Polynomial.natDegree_C, zero_add]
              _ ≤ (k - 3) * U.natDegree := Polynomial.natDegree_pow_le
          have hlt : (k - 3) * U.natDegree < (p - 3) * U.natDegree :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hle hlt)
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt' hsum_lt]
      exact htop_pos

/-- Helper: construct the modulus $M_0$, odd prime $y$, residue $a \equiv 3 \pmod 4$, and
fractional-quotient residues $u_L, u_M \in (M_0/2, M_0)$ for a run of length $L \ge 1$. -/
@[category API, AMS 11]
private lemma exists_aurifeuillian_modulus (L : ℕ) :
    ∃ M₀ y a uL uM : ℕ,
      8 ∣ M₀ ∧
      (∀ r : ℕ, r.Prime → r ≤ max L 4 → r ∣ M₀) ∧
      5 ≤ y ∧ Odd y ∧ Nat.Coprime y M₀ ∧
      4 * y ^ 4 < M₀ ∧
      1 ≤ a ∧ a < M₀ ∧ a % 4 = 3 ∧ Nat.Coprime a M₀ ∧ (a * y ^ 2 + 1) % M₀ = 0 ∧
      M₀ < 2 * uL ∧ uL < M₀ ∧
      (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 + 2 * (a : ℤ) * (y : ℤ) +
        (2 * (a : ℤ) + 1)) - (uL : ℤ)) ∧
      M₀ < 2 * uM ∧ uM < M₀ ∧
      (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 - 2 * (a : ℤ) * (y : ℤ) +
        (2 * (a : ℤ) + 1)) - (uM : ℤ)) := by
  let B : ℕ := max L 4
  let PL : ℕ := 8 * ∏ r ∈ (Finset.range (B + 1)).filter Nat.Prime, r
  have hPL_pos : 0 < PL := by
    apply Nat.mul_pos (by norm_num)
    exact Finset.prod_pos (fun r hr => (Finset.mem_filter.mp hr).2.pos)
  obtain ⟨y, hy_gt, hy_pr⟩ := Nat.exists_infinite_primes (B + 1)
  have hy5 : 5 ≤ y := by omega
  have hy_odd : Odd y := by
    rcases hy_pr.eq_two_or_odd with h2 | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have hcop_y_PL : Nat.Coprime y PL := by
    apply hy_pr.coprime_iff_not_dvd.mpr
    intro hdvd
    rcases hy_pr.dvd_mul.mp hdvd with h8 | hprod
    · have : y ≤ 8 := Nat.le_of_dvd (by norm_num) h8
      have h2 : y ∣ 2 ^ 3 := h8
      have := (Nat.prime_dvd_prime_iff_eq hy_pr Nat.prime_two).mp (hy_pr.dvd_of_dvd_pow h2)
      omega
    · obtain ⟨r, hr, hyr⟩ := hy_pr.prime.exists_mem_finset_dvd hprod
      have hr_mem := Finset.mem_filter.mp hr
      have hr_le : r ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
      have := (Nat.prime_dvd_prime_iff_eq hy_pr hr_mem.2).mp hyr
      omega
  let r_rem : ℕ := y ^ 3 % 4
  have hr_rem_val : r_rem = 1 ∨ r_rem = 3 := by
    have hodd3 : Odd (y ^ 3) := hy_odd.pow
    have : y ^ 3 % 2 = 1 := Nat.odd_iff.mp hodd3
    omega
  have hr_rem_le : r_rem ≤ 3 := by omega
  have hr_rem_ge : 1 ≤ r_rem := by omega
  let c : ℕ := (y ^ 3 - r_rem) / 4
  have hc_eq : 4 * c + r_rem = y ^ 3 := by
    have h1 := Nat.div_add_mod (y ^ 3) 4
    have h2 : (y ^ 3 - r_rem) / 4 = y ^ 3 / 4 := by
      have : y ^ 3 - r_rem = 4 * (y ^ 3 / 4) := by omega
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    simp only [c, h2]; omega
  have hcop_c_y : Nat.Coprime c y := by
    apply (hy_pr.coprime_iff_not_dvd.mpr ?_).symm
    intro hyc
    have hyr : y ∣ r_rem := by
      have hy3 : y ∣ y ^ 3 := dvd_pow_self y (by norm_num)
      have h4c : y ∣ 4 * c := dvd_mul_of_dvd_right hyc 4
      rw [← hc_eq] at hy3
      exact (Nat.dvd_add_right h4c).mp hy3
    have : y ≤ r_rem := Nat.le_of_dvd (by omega) hyr
    omega
  have hcop_cPL_y4 : Nat.Coprime (c * PL) (y ^ 4) :=
    (hcop_c_y.mul_left hcop_y_PL.symm).pow_right 4
  have hy4_pos : 0 < y ^ 4 := pow_pos hy_pr.pos 4
  have : NeZero (y ^ 4) := ⟨hy4_pos.ne'⟩
  let v : (ZMod (y ^ 4))ˣ := (ZMod.unitOfCoprime (c * PL) hcop_cPL_y4)⁻¹
  let u₀ : ℕ := ((-(v : ZMod (y ^ 4))) : ZMod (y ^ 4)).val
  let u : ℕ := u₀ + (4 * y ^ 4 + 1) * y ^ 4
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℕ, M₀ = PL * u := ⟨PL * u, rfl⟩
  have hM₀_gt : 4 * y ^ 4 < M₀ := by
    have hu_gt : 4 * y ^ 4 < u := by
      have : 1 ≤ y ^ 4 := hy4_pos
      dsimp only [u]; nlinarith
    have : 1 ≤ PL := hPL_pos
    rw [hM₀_def]; nlinarith
  have hy4_dvd : y ^ 4 ∣ c * M₀ + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hu_cast : (u : ZMod (y ^ 4)) = -(v : ZMod (y ^ 4)) := by
      simp only [u, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, u₀,
        ZMod.natCast_zmod_val]
    have hcPL_cast : ((c * PL : ℕ) : ZMod (y ^ 4)) =
        (ZMod.unitOfCoprime (c * PL) hcop_cPL_y4 : ZMod (y ^ 4)) :=
      (ZMod.coe_unitOfCoprime (c * PL) hcop_cPL_y4).symm
    have hmul : (c * M₀ + 1 : ℕ) = (c * PL) * u + 1 := by rw [hM₀_def]; ring
    rw [hmul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hcPL_cast, hu_cast, mul_neg]
    have hv_inv : (ZMod.unitOfCoprime (c * PL) hcop_cPL_y4 : ZMod (y ^ 4)) * (v : ZMod (y ^ 4)) = 1 := by
      rw [← Units.val_mul]; simp [v]
    rw [hv_inv, neg_add_cancel]
  obtain ⟨x, hx_def⟩ : ∃ x : ℕ, x = (c * M₀ + 1) / y ^ 4 := ⟨_, rfl⟩
  have hx_eq : y ^ 4 * x = c * M₀ + 1 := by rw [hx_def]; exact Nat.mul_div_cancel' hy4_dvd
  have hcop_y_M₀ : Nat.Coprime y M₀ := by
    apply hy_pr.coprime_iff_not_dvd.mpr
    intro hyM
    have hy_dvd : y ∣ c * M₀ + 1 := dvd_trans (dvd_pow_self y (by norm_num)) hy4_dvd
    have hy1 : y ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hyM c)).mp hy_dvd
    exact hy_pr.not_dvd_one hy1
  have hM₀_pos : 0 < M₀ := by omega
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have hcop_y2_M₀ : Nat.Coprime (y ^ 2) M₀ := hcop_y_M₀.pow_left 2
  let uy2 : (ZMod M₀)ˣ := ZMod.unitOfCoprime (y ^ 2) hcop_y2_M₀
  let a : ℕ := ((-(uy2⁻¹ : (ZMod M₀)ˣ) : ZMod M₀)).val
  have ha_lt : a < M₀ := ZMod.val_lt _
  have ha_mod : (a * y ^ 2 + 1) % M₀ = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    have ha_cast : (a : ZMod M₀) = -((uy2⁻¹ : (ZMod M₀)ˣ) : ZMod M₀) := ZMod.natCast_zmod_val _
    have hy2_cast : ((y ^ 2 : ℕ) : ZMod M₀) = (uy2 : ZMod M₀) :=
      (ZMod.coe_unitOfCoprime (y ^ 2) hcop_y2_M₀).symm
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ha_cast, hy2_cast, neg_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, neg_add_cancel]
  have ha_ge1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul, zero_add] at ha_mod
    have hM2 : 1 < M₀ := by
      have : 1 ≤ y ^ 4 := hy4_pos; omega
    rw [Nat.mod_eq_of_lt hM2] at ha_mod; omega
  have h8_M₀ : 8 ∣ M₀ := by rw [hM₀_def]; exact dvd_mul_of_dvd_left ⟨_, rfl⟩ u
  have ha_mod4 : a % 4 = 3 := by
    have h4_dvd : 4 ∣ a * y ^ 2 + 1 := dvd_trans (dvd_trans (by norm_num : 4 ∣ 8) h8_M₀) (Nat.dvd_of_mod_eq_zero ha_mod)
    have hy2_mod4 : y ^ 2 % 4 = 1 := by
      obtain ⟨t, rfl⟩ := hy_odd
      have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
      rw [this, Nat.mul_add_mod]
    have hmod4 : (a * y ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4_dvd
    rw [Nat.add_mod, Nat.mul_mod, hy2_mod4] at hmod4
    omega
  have hcop_a_M₀ : Nat.Coprime a M₀ := by
    apply Nat.coprime_of_dvd
    intro r hr hra hrM
    have hr1 : r ∣ a * y ^ 2 + 1 := dvd_trans hrM (Nat.dvd_of_mod_eq_zero ha_mod)
    have hr2 : r ∣ a * y ^ 2 := dvd_mul_of_dvd_left hra _
    exact hr.not_dvd_one ((Nat.dvd_add_right hr2).mp hr1)
  have h4x : 4 * y ^ 4 * x = (y ^ 3 - r_rem) * M₀ + 4 := by
    have h1 : 4 * (y ^ 4 * x) = 4 * (c * M₀ + 1) := congrArg (4 * ·) hx_eq
    have h2 : 4 * c = y ^ 3 - r_rem := by omega
    calc 4 * y ^ 4 * x = 4 * (y ^ 4 * x) := by ring
      _ = (4 * c) * M₀ + 4 := by linarith
      _ = (y ^ 3 - r_rem) * M₀ + 4 := by rw [h2]
  let uL : ℕ := 2 * (y + 1) * x
  let uM : ℕ := M₀ - 2 * (y - 1) * x
  have huL_lo : M₀ < 2 * uL := by
    apply Nat.lt_of_mul_lt_mul_right (a := y ^ 4)
    have hcalc : 2 * uL * y ^ 4 = (y + 1) * (4 * y ^ 4 * x) := by simp only [uL]; ring
    rw [hcalc, h4x]
    have hy3_ge : r_rem ≤ y ^ 3 :=
      le_trans hr_rem_le (le_trans (by norm_num : 3 ≤ 5 ^ 3) (Nat.pow_le_pow_left hy5 3))
    have hsub_ge : y ^ 4 + 1 ≤ (y + 1) * (y ^ 3 - r_rem) := by
      have h1 : (y + 1) * (y ^ 3 - r_rem) + (y + 1) * r_rem = (y + 1) * y ^ 3 := by
        rw [← mul_add, Nat.sub_add_cancel hy3_ge]
      have h2 : (y + 1) * y ^ 3 = y ^ 4 + y ^ 3 := by ring
      have h3 : (y + 1) * r_rem + 1 ≤ y ^ 3 := by
        have hy2 : 25 ≤ y ^ 2 := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_left hy5 2)
        have h3y : 3 * (y + 1) + 1 ≤ 25 * y := by omega
        have h25y : 25 * y ≤ y ^ 3 := by
          rw [show y ^ 3 = y ^ 2 * y by ring]; exact Nat.mul_le_mul_right y hy2
        have hr3 : (y + 1) * r_rem ≤ (y + 1) * 3 := Nat.mul_le_mul_left _ hr_rem_le
        omega
      omega
    have hmul : M₀ * (y ^ 4 + 1) ≤ M₀ * ((y + 1) * (y ^ 3 - r_rem)) := Nat.mul_le_mul_left M₀ hsub_ge
    have h1 : M₀ * y ^ 4 < M₀ * (y ^ 4 + 1) := by rw [mul_add, mul_one]; omega
    have h2 : M₀ * ((y + 1) * (y ^ 3 - r_rem)) = (y + 1) * ((y ^ 3 - r_rem) * M₀) := by ring
    have h3 : (y + 1) * ((y ^ 3 - r_rem) * M₀) ≤ (y + 1) * ((y ^ 3 - r_rem) * M₀ + 4) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  have huL_hi : uL < M₀ := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 * y ^ 4)
    have hcalc : uL * (2 * y ^ 4) = (y + 1) * (4 * y ^ 4 * x) := by simp only [uL]; ring
    rw [hcalc, h4x]
    have hy3_ge : r_rem ≤ y ^ 3 :=
      le_trans hr_rem_le (le_trans (by norm_num : 3 ≤ 5 ^ 3) (Nat.pow_le_pow_left hy5 3))
    have hsub_le : (y + 1) * (y ^ 3 - r_rem) + 1 ≤ 2 * y ^ 4 := by
      have h1 : (y + 1) * (y ^ 3 - r_rem) + (y + 1) * r_rem = (y + 1) * y ^ 3 := by
        rw [← mul_add, Nat.sub_add_cancel hy3_ge]
      have h2 : (y + 1) * y ^ 3 = y ^ 4 + y ^ 3 := by ring
      have h3 : y ^ 3 ≤ y ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have h4 : 1 ≤ (y + 1) * r_rem := Nat.mul_pos (by omega) hr_rem_ge
      omega
    have h1 : (y + 1) * (y ^ 3 - r_rem) * M₀ + M₀ ≤ 2 * y ^ 4 * M₀ := by
      have := Nat.mul_le_mul_right M₀ hsub_le
      linarith
    have h2 : (y + 1) * 4 < M₀ := by
      have hy3 : 2 ≤ y ^ 3 := le_trans (by norm_num : 2 ≤ 5 ^ 3) (Nat.pow_le_pow_left hy5 3)
      have hy4_ge : 2 * y ≤ y ^ 4 := by
        rw [pow_succ', mul_comm y (y ^ 3)]; exact Nat.mul_le_mul_right y hy3
      have hylt : y + 1 ≤ y ^ 4 := by omega
      have := Nat.mul_le_mul_left 4 hylt
      omega
    calc (y + 1) * ((y ^ 3 - r_rem) * M₀ + 4)
        = (y + 1) * (y ^ 3 - r_rem) * M₀ + (y + 1) * 4 := by ring
      _ < (y + 1) * (y ^ 3 - r_rem) * M₀ + M₀ := by omega
      _ ≤ 2 * y ^ 4 * M₀ := h1
      _ = M₀ * (2 * y ^ 4) := by ring
  have h4ym1_lt : 4 * (y - 1) * x < M₀ := by
    apply Nat.lt_of_mul_lt_mul_right (a := y ^ 4)
    have hcalc : 4 * (y - 1) * x * y ^ 4 = (y - 1) * (4 * y ^ 4 * x) := by ring
    rw [hcalc, h4x]
    have hy3_ge : r_rem ≤ y ^ 3 :=
      le_trans hr_rem_le (le_trans (by norm_num : 3 ≤ 5 ^ 3) (Nat.pow_le_pow_left hy5 3))
    have hsub_le : (y - 1) * (y ^ 3 - r_rem) + 1 ≤ y ^ 4 := by
      have h1 : (y - 1) * (y ^ 3 - r_rem) + (y - 1) * r_rem = (y - 1) * y ^ 3 := by
        rw [← mul_add, Nat.sub_add_cancel hy3_ge]
      have h2 : (y - 1) * y ^ 3 + y ^ 3 = y ^ 4 := by
        have h1y : (y - 1) * y ^ 3 + 1 * y ^ 3 = y ^ 4 := by
          rw [← add_mul, Nat.sub_add_cancel (by omega : 1 ≤ y)]; ring
        simpa only [one_mul] using h1y
      have h3 : 1 ≤ (y - 1) * r_rem := Nat.mul_pos (by omega) hr_rem_ge
      omega
    have h1 : (y - 1) * (y ^ 3 - r_rem) * M₀ + M₀ ≤ y ^ 4 * M₀ := by
      have := Nat.mul_le_mul_right M₀ hsub_le
      linarith
    have h2 : (y - 1) * 4 < M₀ := by
      have hy3 : 2 ≤ y ^ 3 := le_trans (by norm_num : 2 ≤ 5 ^ 3) (Nat.pow_le_pow_left hy5 3)
      have hy4_ge : 2 * y ≤ y ^ 4 := by
        rw [pow_succ', mul_comm y (y ^ 3)]; exact Nat.mul_le_mul_right y hy3
      have hylt : y - 1 ≤ y ^ 4 := by omega
      have := Nat.mul_le_mul_left 4 hylt
      omega
    calc (y - 1) * ((y ^ 3 - r_rem) * M₀ + 4)
        = (y - 1) * (y ^ 3 - r_rem) * M₀ + (y - 1) * 4 := by ring
      _ < (y - 1) * (y ^ 3 - r_rem) * M₀ + M₀ := by omega
      _ ≤ y ^ 4 * M₀ := h1
      _ = M₀ * y ^ 4 := by ring
  have hx_pos : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hx0, mul_zero] at hx_eq; omega
  have h2ym1_eq : 2 * (2 * (y - 1) * x) = 4 * (y - 1) * x := by ring
  have huM_lo : M₀ < 2 * uM := by simp only [uM]; omega
  have huM_hi : uM < M₀ := by
    simp only [uM]
    have : 1 ≤ 2 * (y - 1) * x := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hx_pos
    omega
  have hy4_cop_Z : IsCoprime ((y ^ 4 : ℕ) : ℤ) (M₀ : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (hcop_y_M₀.pow_left 4))
  have hay2_dvd_Z : (M₀ : ℤ) ∣ (a : ℤ) * (y : ℤ) ^ 2 + 1 := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero ha_mod
  have hx_dvd_Z : (M₀ : ℤ) ∣ (y : ℤ) ^ 4 * (x : ℤ) - 1 := by
    refine ⟨(c : ℤ), ?_⟩
    have : ((y ^ 4 * x : ℕ) : ℤ) = ((c * M₀ + 1 : ℕ) : ℤ) := congrArg Nat.cast hx_eq
    push_cast at this; linarith
  have huL_dvd : (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 + 2 * (a : ℤ) * (y : ℤ) +
      (2 * (a : ℤ) + 1)) - (uL : ℤ)) := by
    apply hy4_cop_Z.symm.dvd_of_dvd_mul_left
    have hid : ((y ^ 4 : ℕ) : ℤ) * ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 + 2 * (a : ℤ) * (y : ℤ) +
        (2 * (a : ℤ) + 1)) - (uL : ℤ)) =
        ((a : ℤ) * (y : ℤ) ^ 4 + 2 * ((a : ℤ) * (y : ℤ) ^ 2 - 1) * ((y : ℤ) + 1)) *
          ((a : ℤ) * (y : ℤ) ^ 2 + 1) -
        2 * ((y : ℤ) + 1) * ((y : ℤ) ^ 4 * (x : ℤ) - 1) := by
      simp only [uL]; push_cast; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hay2_dvd_Z _) (dvd_mul_of_dvd_right hx_dvd_Z _)
  have huM_dvd : (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 - 2 * (a : ℤ) * (y : ℤ) +
      (2 * (a : ℤ) + 1)) - (uM : ℤ)) := by
    apply hy4_cop_Z.symm.dvd_of_dvd_mul_left
    have h2ym1_le : 2 * (y - 1) * x ≤ M₀ := by omega
    have huM_cast : (uM : ℤ) = (M₀ : ℤ) - 2 * ((y : ℤ) - 1) * (x : ℤ) := by
      simp only [uM]
      zify [h2ym1_le, show 1 ≤ y by omega]
    have hid : ((y ^ 4 : ℕ) : ℤ) * ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 - 2 * (a : ℤ) * (y : ℤ) +
        (2 * (a : ℤ) + 1)) - (uM : ℤ)) =
        ((a : ℤ) * (y : ℤ) ^ 4 - 2 * ((a : ℤ) * (y : ℤ) ^ 2 - 1) * ((y : ℤ) - 1)) *
          ((a : ℤ) * (y : ℤ) ^ 2 + 1) +
        2 * ((y : ℤ) - 1) * ((y : ℤ) ^ 4 * (x : ℤ) - 1) -
        (y : ℤ) ^ 4 * (M₀ : ℤ) := by
      rw [huM_cast]; push_cast; ring
    rw [hid]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hay2_dvd_Z _) (dvd_mul_of_dvd_right hx_dvd_Z _))
      (dvd_mul_left (M₀ : ℤ) _)
  refine ⟨M₀, y, a, uL, uM, h8_M₀, ?_, hy5, hy_odd, hcop_y_M₀, hM₀_gt,
    ha_ge1, ha_lt, ha_mod4, hcop_a_M₀, ha_mod, huL_lo, huL_hi, huL_dvd,
    huM_lo, huM_hi, huM_dvd⟩
  intro r hr hle
  have hr_mem : r ∈ (Finset.range (B + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
  have hr_PL : r ∣ PL := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hr_mem) 8
  rw [hM₀_def]; exact dvd_mul_of_dvd_left hr_PL u

/-- Helper: construct the arithmetic progression of $L$ primes $p_j = K + M_0 j \equiv 3 \pmod 4$,
Balog–Wooley exponents $(G, k_j, C, A_j)$, Hensel-lifted modulus and residue $(Q, r_0)$, parity bit
$\beta$, and small-prime denominators $D_j$ for the Aurifeuillian family. -/
@[category API, AMS 11]
private lemma exists_aurifeuillian_bw_setup (hH : SchinzelHypothesisH)
    {L M₀ y a : ℕ} (hL1 : 1 ≤ L) (h8_M₀ : 8 ∣ M₀)
    (hpr_dvd_M₀ : ∀ r : ℕ, r.Prime → r ≤ max L 4 → r ∣ M₀)
    (hcop_y_M₀ : Nat.Coprime y M₀) (hM₀_pos : 0 < M₀)
    (ha_mod4 : a % 4 = 3) (hcop_a_M₀ : Nat.Coprime a M₀) (ha_mod : (a * y ^ 2 + 1) % M₀ = 0) :
    ∃ (K G C Q r₀ β : ℕ) (p_ap k_exp A_bw D_bw : Fin L → ℕ),
      (∀ j : Fin L, p_ap j = K + M₀ * j.val) ∧
      (∀ j : Fin L, (p_ap j).Prime) ∧
      (∀ j : Fin L, M₀ < p_ap j) ∧
      (∀ j : Fin L, p_ap j ≡ a [MOD M₀]) ∧
      (∀ j : Fin L, p_ap j % 4 = 3) ∧
      Function.Injective p_ap ∧
      (∀ i j : Fin L, i ≠ j → ¬ (p_ap i ∣ p_ap j - 1)) ∧
      1 ≤ G ∧ 0 < C ∧ 0 < Q ∧ M₀ ∣ Q ∧
      (∀ j : Fin L, k_exp j * p_ap j = G) ∧
      (∀ j : Fin L, k_exp j = ∏ i ∈ Finset.univ.erase j, p_ap i) ∧
      (∀ j : Fin L, Odd (k_exp j)) ∧
      (∀ j : Fin L, 0 < A_bw j) ∧
      (∀ j : Fin L, p_ap j ^ (p_ap j + 1) * A_bw j ^ (2 * p_ap j) = C) ∧
      (∀ j : Fin L, p_ap j ^ 3 ∣ C) ∧
      (∀ i j : Fin L, i ≠ j → ¬ (p_ap i ∣ padicValNat (p_ap i) (A_bw j))) ∧
      (∀ j : Fin L, A_bw j * r₀ ^ k_exp j ≡ y [MOD M₀]) ∧
      (∀ j : Fin L, 0 < D_bw j) ∧
      (∀ j : Fin L, M₀ * D_bw j ∣ Q) ∧
      (∀ r : ℕ, r.Prime → r ∣ Q → r ∣ M₀) ∧
      (∀ (j : Fin L) (r : ℕ), r.Prime → r ∣ D_bw j → r ∣ M₀) ∧
      (∀ (j : Fin L) (r : ℕ), r.Prime →
        padicValNat r (D_bw j) = if r ∣ M₀ then padicValNat r (L + 1 + β + j.val) else 0) ∧
      (∀ w : ℕ, M₀ ∣ C * (Q * w + r₀) ^ (2 * G) + K) ∧
      (∀ w : ℕ, L + 1 + β ≤ (C * (Q * w + r₀) ^ (2 * G) + K) / M₀) ∧
      β ≤ 1 ∧
      (∀ (w : ℕ) (j : Fin L) (r : ℕ), r.Prime → r ∣ M₀ →
        2 * L + 4 ≤
          padicValNat r (Nat.centralBinom ((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val)) ∧
        padicValNat r ((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val) =
          padicValNat r (L + 1 + β + j.val)) := by
  have hM₀_ge8 : 8 ≤ M₀ := Nat.le_of_dvd hM₀_pos h8_M₀
  -- First application of SchinzelHypothesisH to obtain an AP of L primes p_j = K + M₀ * j
  let linPolys : List (Polynomial ℤ) :=
    (List.finRange L).map (fun j => Polynomial.C (M₀ : ℤ) * Polynomial.X +
      Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ))
  have hlin_irr : ∀ P ∈ linPolys, Irreducible P ∧ 0 < P.leadingCoeff := by
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨j, _, rfl⟩ := hP
    have hM₀_neZ : (M₀ : ℤ) ≠ 0 := by exact_mod_cast hM₀_pos.ne'
    have hdeg1 : (Polynomial.C (M₀ : ℤ) * Polynomial.X + Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ)).natDegree = 1 := by
      have h1 : (Polynomial.C (M₀ : ℤ) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ hM₀_neZ
      have hlt : (Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ)).natDegree <
          (Polynomial.C (M₀ : ℤ) * Polynomial.X).natDegree := by rw [Polynomial.natDegree_C, h1]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
    have hlc_eq : (Polynomial.C (M₀ : ℤ) * Polynomial.X +
        Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ)).leadingCoeff = (M₀ : ℤ) := by
      have h1 : (Polynomial.C (M₀ : ℤ) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ hM₀_neZ
      have hlt : (Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ)).degree <
          (Polynomial.C (M₀ : ℤ) * Polynomial.X).degree :=
        Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_C, h1]; omega)
      rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_C_mul_X]
    refine ⟨?_, by rw [hlc_eq]; exact_mod_cast hM₀_pos⟩
    have hprim : (Polynomial.C (M₀ : ℤ) * Polynomial.X +
        Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ)).IsPrimitive := by
      intro r hr
      obtain ⟨Q, hQ⟩ := hr
      have hc1 : r ∣ (M₀ : ℤ) := by
        have h1 := congrArg (fun f : Polynomial ℤ => f.coeff 1) hQ
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at h1
        exact ⟨Q.coeff 1, h1⟩
      have hc0 : r ∣ ((M₀ * j.val + a : ℕ) : ℤ) := by
        have h0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) hQ
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
          zero_add, Polynomial.coeff_C, ↓reduceIte] at h0
        exact ⟨Q.coeff 0, h0⟩
      have hca : r ∣ (a : ℤ) := by
        have : ((M₀ * j.val + a : ℕ) : ℤ) = (M₀ : ℤ) * (j.val : ℤ) + (a : ℤ) := by push_cast; ring
        rw [this] at hc0
        exact (dvd_add_right (dvd_mul_of_dvd_left hc1 _)).mp hc0
      have hcop_Z : IsCoprime (a : ℤ) (M₀ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_a_M₀
      obtain ⟨u, v, huv⟩ := hcop_Z
      have hr1 : r ∣ (1 : ℤ) := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hca u) (dvd_mul_of_dvd_right hc1 v)
      exact isUnit_of_dvd_one hr1
    rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim]
    apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      have := congrArg (fun f : Polynomial ℚ => f.coeff 1) h0
      simp [hM₀_pos.ne'] at this)]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg1]
    rfl
  have hlin_adm : ∀ r : ℕ, r.Prime → ∃ z : ℤ, ¬ ((r : ℤ) ∣ (linPolys.map (fun P => P.eval z)).prod) := by
    intro r hr
    have : Fact r.Prime := ⟨hr⟩
    by_cases hrM : r ∣ M₀
    · refine ⟨0, ?_⟩
      intro hdvd
      have h1 : (r : ℤ) ∣ ((List.finRange L).map (fun j : Fin L => ((M₀ * j.val + a : ℕ) : ℤ))).prod := by
        simpa [linPolys, List.map_map, Function.comp_def] using hdvd
      have hprimeZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
      have hmem_dvd : ∀ l : List (Fin L),
          (r : ℤ) ∣ (l.map (fun j : Fin L => ((M₀ * j.val + a : ℕ) : ℤ))).prod →
          ∃ j ∈ l, (r : ℤ) ∣ ((M₀ * j.val + a : ℕ) : ℤ) := by
        intro l
        induction l with
        | nil =>
          intro h; exfalso; exact hr.not_dvd_one (Int.ofNat_dvd.mp h)
        | cons j tl ih =>
          intro h
          simp only [List.map_cons, List.prod_cons] at h
          rcases hprimeZ.dvd_or_dvd h with h1 | h2
          · exact ⟨j, List.mem_cons_self, h1⟩
          · obtain ⟨j', hj', hd⟩ := ih h2
            exact ⟨j', List.mem_cons_of_mem j hj', hd⟩
      obtain ⟨j, _, hj_dvd⟩ := hmem_dvd (List.finRange L) h1
      have hnat : r ∣ M₀ * j.val + a := Int.ofNat_dvd.mp hj_dvd
      have hra : r ∣ a := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrM _)).mp hnat
      exact hr.not_dvd_one (hcop_a_M₀.gcd_eq_one ▸ Nat.dvd_gcd hra hrM)
    · have hr_gt : max L 4 < r := by
        by_contra hle; push Not at hle
        exact hrM (hpr_dvd_M₀ r hr hle)
      have hM₀_ne0 : (M₀ : ZMod r) ≠ 0 := by
        intro h0; exact hrM ((ZMod.natCast_eq_zero_iff M₀ r).mp h0)
      let bad : Finset (ZMod r) :=
        Finset.univ.image (fun j : Fin L => -((a : ZMod r) * (M₀ : ZMod r)⁻¹ + (j.val : ZMod r)))
      have hcard_lt : bad.card < Fintype.card (ZMod r) := by
        calc bad.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
          _ = L := Finset.card_fin L
          _ < r := by omega
          _ = Fintype.card (ZMod r) := (ZMod.card r).symm
      have hnot_univ : bad ≠ Finset.univ := fun h => by
        rw [h, Finset.card_univ] at hcard_lt; exact lt_irrefl _ hcard_lt
      obtain ⟨z_mod, hz_not⟩ : ∃ z : ZMod r, z ∉ bad := by
        by_contra hall; push Not at hall
        exact hnot_univ (Finset.eq_univ_of_forall hall)
      refine ⟨(z_mod.val : ℤ), ?_⟩
      intro hdvd
      have h1 : (r : ℤ) ∣ ((List.finRange L).map
          (fun j : Fin L => (M₀ : ℤ) * (z_mod.val : ℤ) + ((M₀ * j.val + a : ℕ) : ℤ))).prod := by
        simpa [linPolys, List.map_map, Function.comp_def] using hdvd
      have hprimeZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
      have hmem_dvd : ∀ l : List (Fin L),
          (r : ℤ) ∣ (l.map (fun j : Fin L => (M₀ : ℤ) * (z_mod.val : ℤ) + ((M₀ * j.val + a : ℕ) : ℤ))).prod →
          ∃ j ∈ l, (r : ℤ) ∣ (M₀ : ℤ) * (z_mod.val : ℤ) + ((M₀ * j.val + a : ℕ) : ℤ) := by
        intro l
        induction l with
        | nil => intro h; exfalso; exact hr.not_dvd_one (Int.ofNat_dvd.mp h)
        | cons j tl ih =>
          intro h
          simp only [List.map_cons, List.prod_cons] at h
          rcases hprimeZ.dvd_or_dvd h with h1 | h2
          · exact ⟨j, List.mem_cons_self, h1⟩
          · obtain ⟨j', hj', hd⟩ := ih h2
            exact ⟨j', List.mem_cons_of_mem j hj', hd⟩
      obtain ⟨j, _, hj_dvd⟩ := hmem_dvd (List.finRange L) h1
      have h0 : ((M₀ : ZMod r) * z_mod + ((M₀ : ZMod r) * (j.val : ZMod r) + (a : ZMod r))) = 0 := by
        have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hj_dvd
        push_cast at hcast
        rw [ZMod.natCast_zmod_val] at hcast
        exact hcast
      apply hz_not
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      have hmul : (M₀ : ZMod r) * (z_mod + ((a : ZMod r) * (M₀ : ZMod r)⁻¹ + (j.val : ZMod r))) = 0 := by
        rw [mul_add, mul_add, ← mul_assoc, mul_comm (M₀ : ZMod r) (a : ZMod r), mul_assoc,
          mul_inv_cancel₀ hM₀_ne0, mul_one]
        linear_combination h0
      have hsum0 := (mul_eq_zero.mp hmul).resolve_left hM₀_ne0
      exact (eq_neg_of_add_eq_zero_left hsum0).symm
  obtain ⟨t_ap, ht_ap, hlin_pr⟩ := hH linPolys hlin_irr hlin_adm (L + M₀ + 2)
  let K : ℕ := M₀ * t_ap + a
  let p_ap : Fin L → ℕ := fun j => K + M₀ * j.val
  have hp_pr : ∀ j : Fin L, (p_ap j).Prime := by
    intro j
    have hmem : Polynomial.C (M₀ : ℤ) * Polynomial.X + Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ) ∈ linPolys :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hpr := (hlin_pr _ hmem).2
    have heval : ((Polynomial.C (M₀ : ℤ) * Polynomial.X +
        Polynomial.C ((M₀ * j.val + a : ℕ) : ℤ)).eval (t_ap : ℤ)).natAbs = p_ap j := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, p_ap, K]
      have : (M₀ : ℤ) * (t_ap : ℤ) + ((M₀ * j.val + a : ℕ) : ℤ) = ((M₀ * t_ap + a + M₀ * j.val : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.natAbs_natCast]
    rwa [heval] at hpr
  have hp_gt_M₀ : ∀ j : Fin L, M₀ < p_ap j := by
    intro j; simp only [p_ap, K]; nlinarith
  have hp_mod_a : ∀ j : Fin L, p_ap j ≡ a [MOD M₀] := by
    intro j
    show (M₀ * t_ap + a + M₀ * j.val) % M₀ = a % M₀
    rw [show M₀ * t_ap + a + M₀ * j.val = a + M₀ * (t_ap + j.val) by ring, Nat.add_mul_mod_self_left]
  have hp_mod4 : ∀ j : Fin L, p_ap j % 4 = 3 := by
    intro j
    have h4 : 4 ∣ M₀ := dvd_trans (by norm_num : 4 ∣ 8) h8_M₀
    have hmod : p_ap j ≡ a [MOD 4] := (hp_mod_a j).of_dvd h4
    exact Eq.trans hmod ha_mod4
  have hp_odd : ∀ j : Fin L, Odd (p_ap j) := fun j =>
    Nat.odd_iff.mpr (by have := hp_mod4 j; omega)
  have hp_inj : Function.Injective p_ap := by
    intro i j hij
    have : M₀ * i.val = M₀ * j.val := by simp only [p_ap] at hij; omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hM₀_pos this)
  have hp_lt_two : ∀ i j : Fin L, p_ap j < 2 * p_ap i := by
    intro i j
    have hjlt : j.val < L := j.isLt
    simp only [p_ap, K]
    nlinarith
  have hp_ndvd_sub1 : ∀ i j : Fin L, i ≠ j → ¬ (p_ap i ∣ p_ap j - 1) := by
    intro i j hij hdvd
    obtain ⟨m, hm⟩ := hdvd
    have hpj_ge3 : 3 ≤ p_ap j := by have := hp_mod4 j; omega
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm; omega
    have hm_ne1 : m ≠ 1 := by
      intro hm1; rw [hm1, mul_one] at hm
      have h1 := hp_mod4 i; have h2 := hp_mod4 j; omega
    have hm_ge2 : 2 ≤ m := by omega
    have h2le : 2 * p_ap i ≤ p_ap j - 1 := by nlinarith
    have hlt := hp_lt_two i j
    omega
  -- Balog–Wooley exponents G, k_j, E_i, C, sqrtC, A_j
  let G : ℕ := ∏ j : Fin L, p_ap j
  have hG_pos : 1 ≤ G := Finset.one_le_prod' (fun j _ => (hp_pr j).pos)
  have hG_odd : Odd G := by
    have : ∀ s : Finset (Fin L), Odd (∏ j ∈ s, p_ap j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih => rw [Finset.prod_cons]; exact (hp_odd a).mul ih
    exact this Finset.univ
  let k_exp : Fin L → ℕ := fun j => G / p_ap j
  have hk_mul : ∀ j : Fin L, k_exp j * p_ap j = G := fun j =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hk_eq_erase : ∀ j : Fin L, k_exp j = ∏ i ∈ Finset.univ.erase j, p_ap i := by
    intro j
    have h1 := Finset.mul_prod_erase Finset.univ p_ap (Finset.mem_univ j)
    have h2 : p_ap j * k_exp j = G := by rw [mul_comm, hk_mul j]
    exact Nat.mul_left_cancel (hp_pr j).pos (h2.trans h1.symm)
  have hk_odd : ∀ j : Fin L, Odd (k_exp j) := fun j => by
    have h := hG_odd; rw [← hk_mul j] at h; exact (Nat.odd_mul.mp h).1
  have hk_pos : ∀ j : Fin L, 1 ≤ k_exp j := fun j => by obtain ⟨m, hm⟩ := hk_odd j; omega
  have hcop_k_p : ∀ i : Fin L, Nat.Coprime (k_exp i) (p_ap i) := by
    intro i; rw [hk_eq_erase i]
    exact Nat.Coprime.prod_left (fun l hl =>
      (Nat.coprime_primes (hp_pr l) (hp_pr i)).mpr (fun h => Finset.ne_of_mem_erase hl (hp_inj h)))
  have hm_exists : ∀ i : Fin L, ∃ m : ℕ, k_exp i * m ≡ (p_ap i + 1) / 2 [MOD p_ap i] := by
    intro i
    have : NeZero (p_ap i) := ⟨(hp_pr i).ne_zero⟩
    let uk : (ZMod (p_ap i))ˣ := ZMod.unitOfCoprime (k_exp i) (hcop_k_p i)
    let m : ℕ := (((uk⁻¹ : (ZMod (p_ap i))ˣ) : ZMod (p_ap i)) * (((p_ap i + 1) / 2 : ℕ) : ZMod (p_ap i))).val
    refine ⟨m, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hk_cast : (k_exp i : ZMod (p_ap i)) = (uk : ZMod (p_ap i)) :=
      (ZMod.coe_unitOfCoprime (k_exp i) (hcop_k_p i)).symm
    have hm_cast : (m : ZMod (p_ap i)) =
        ((uk⁻¹ : (ZMod (p_ap i))ˣ) : ZMod (p_ap i)) * (((p_ap i + 1) / 2 : ℕ) : ZMod (p_ap i)) :=
      ZMod.natCast_zmod_val _
    rw [hk_cast, hm_cast, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  choose m_bw hm_bw using hm_exists
  let E_bw : Fin L → ℕ := fun i => 2 * k_exp i * m_bw i + 2 * G
  have hE_ge : ∀ i : Fin L, p_ap i + 1 ≤ E_bw i := by
    intro i
    have hpi_le_G : p_ap i ≤ G := Nat.le_of_dvd hG_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have := (hp_pr i).two_le
    simp only [E_bw]; omega
  have hE_self_dvd : ∀ i : Fin L, 2 * p_ap i ∣ E_bw i - (p_ap i + 1) := by
    intro i
    have hpi_dvd_G : p_ap i ∣ G := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hhalf_eq : 2 * ((p_ap i + 1) / 2) = p_ap i + 1 := by have := hp_mod4 i; omega
    have hmod_i : k_exp i * m_bw i + G ≡ (p_ap i + 1) / 2 [MOD p_ap i] := by
      have h1 : k_exp i * m_bw i + G ≡ k_exp i * m_bw i + 0 [MOD p_ap i] :=
        Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hpi_dvd_G)
      rw [add_zero] at h1
      exact h1.trans (hm_bw i)
    have hge_half : (p_ap i + 1) / 2 ≤ k_exp i * m_bw i + G := by
      have hpi_le_G : p_ap i ≤ G := Nat.le_of_dvd hG_pos hpi_dvd_G; omega
    have hdvd_i : p_ap i ∣ k_exp i * m_bw i + G - (p_ap i + 1) / 2 := by
      have h1 : (k_exp i * m_bw i + G) % p_ap i = ((p_ap i + 1) / 2) % p_ap i := hmod_i
      have h2 := Nat.div_add_mod (k_exp i * m_bw i + G) (p_ap i)
      have h3 := Nat.div_add_mod ((p_ap i + 1) / 2) (p_ap i)
      refine ⟨(k_exp i * m_bw i + G) / p_ap i - ((p_ap i + 1) / 2) / p_ap i, ?_⟩
      rw [Nat.mul_sub]; omega
    have h2mul := mul_dvd_mul_left 2 hdvd_i
    rw [Nat.mul_sub, hhalf_eq] at h2mul
    simpa [E_bw, mul_add, mul_assoc] using h2mul
  have hE_other_dvd : ∀ i j : Fin L, i ≠ j → 2 * p_ap j ∣ E_bw i := by
    intro i j hij
    have hpj_k : p_ap j ∣ k_exp i := by
      rw [hk_eq_erase i]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hpj_G : p_ap j ∣ G := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    simp only [E_bw]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul_left 2 hpj_k) _) (mul_dvd_mul_left 2 hpj_G)
  have hE_mod_self : ∀ i : Fin L, E_bw i ≡ 1 [MOD p_ap i] := by
    intro i
    obtain ⟨q, hq⟩ := hE_self_dvd i
    have hge := hE_ge i
    have heq : E_bw i = p_ap i * (2 * q + 1) + 1 := by
      have h1 := Nat.sub_add_cancel hge
      rw [hq] at h1
      linarith
    rw [heq, Nat.ModEq, Nat.mul_add_mod]
  let C : ℕ := ∏ i : Fin L, p_ap i ^ E_bw i
  let sqrtC : ℕ := ∏ i : Fin L, p_ap i ^ (E_bw i / 2)
  have hsqrtC_sq : sqrtC ^ 2 = C := by
    simp only [sqrtC, C, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul]
    congr 1
    have h2 : E_bw i = 2 * (k_exp i * m_bw i + G) := by simp only [E_bw]; ring
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num), mul_comm]
  have hC_pos : 0 < C := Finset.prod_pos (fun i _ => pow_pos (hp_pr i).pos _)
  have hsqrtC_pos : 0 < sqrtC := Finset.prod_pos (fun i _ => pow_pos (hp_pr i).pos _)
  have hC_odd : Odd C := by
    have : ∀ s : Finset (Fin L), Odd (∏ i ∈ s, p_ap i ^ E_bw i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b s' hb ih => rw [Finset.prod_cons]; exact (hp_odd b).pow.mul ih
    exact this Finset.univ
  let A_bw : Fin L → ℕ := fun j =>
    p_ap j ^ ((E_bw j - (p_ap j + 1)) / (2 * p_ap j)) *
      ∏ i ∈ Finset.univ.erase j, p_ap i ^ (E_bw i / (2 * p_ap j))
  have hA_pos : ∀ j : Fin L, 0 < A_bw j := fun j =>
    Nat.mul_pos (pow_pos (hp_pr j).pos _)
      (Finset.prod_pos (fun i _ => pow_pos (hp_pr i).pos _))
  have hC_eq_A : ∀ j : Fin L, p_ap j ^ (p_ap j + 1) * A_bw j ^ (2 * p_ap j) = C := by
    intro j
    simp only [A_bw, mul_pow, ← pow_mul, ← Finset.prod_pow]
    rw [← mul_assoc, ← pow_add]
    have hself : p_ap j + 1 + (E_bw j - (p_ap j + 1)) / (2 * p_ap j) * (2 * p_ap j) = E_bw j := by
      rw [Nat.div_mul_cancel (hE_self_dvd j)]
      have := hE_ge j; omega
    rw [hself]
    have hprod_eq : ∏ i ∈ Finset.univ.erase j, p_ap i ^ (E_bw i / (2 * p_ap j) * (2 * p_ap j)) =
        ∏ i ∈ Finset.univ.erase j, p_ap i ^ E_bw i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.div_mul_cancel (hE_other_dvd i j (Finset.ne_of_mem_erase hi))]
    rw [hprod_eq]
    exact Finset.mul_prod_erase Finset.univ (fun i => p_ap i ^ E_bw i) (Finset.mem_univ j)
  have hsqrtC_eq_A : ∀ j : Fin L, p_ap j ^ ((p_ap j + 1) / 2) * A_bw j ^ p_ap j = sqrtC := by
    intro j
    apply Nat.pow_left_injective (by norm_num : 2 ≠ 0)
    dsimp only
    rw [hsqrtC_sq, mul_pow, ← pow_mul, ← pow_mul, mul_comm (p_ap j) 2,
      show (p_ap j + 1) / 2 * 2 = p_ap j + 1 by have := hp_mod4 j; omega]
    exact hC_eq_A j
  have hv_A_other : ∀ i j : Fin L, i ≠ j → ¬ (p_ap i ∣ padicValNat (p_ap i) (A_bw j)) := by
    intro i j hij
    have : Fact (p_ap i).Prime := ⟨hp_pr i⟩
    have hv_eq : padicValNat (p_ap i) (A_bw j) = E_bw i / (2 * p_ap j) := by
      have hne_prod : (∏ l ∈ Finset.univ.erase j, p_ap l ^ (E_bw l / (2 * p_ap j))) ≠ 0 :=
        (Finset.prod_pos (fun l _ => pow_pos (hp_pr l).pos _)).ne'
      simp only [A_bw]
      rw [padicValNat.mul (pow_ne_zero _ (hp_pr j).ne_zero) hne_prod, padicValNat.pow]
      have h0j : padicValNat (p_ap i) (p_ap j) = 0 :=
        padicValNat.eq_zero_of_not_dvd (fun hd => hij (hp_inj ((Nat.prime_dvd_prime_iff_eq (hp_pr i) (hp_pr j)).mp hd)))
      rw [h0j, mul_zero, zero_add]
      have hval_prod : ∀ s : Finset (Fin L),
          padicValNat (p_ap i) (∏ l ∈ s, p_ap l ^ (E_bw l / (2 * p_ap j))) =
            if i ∈ s then E_bw i / (2 * p_ap j) else 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s' hb ih =>
          have hne' : (∏ l ∈ s', p_ap l ^ (E_bw l / (2 * p_ap j))) ≠ 0 :=
            (Finset.prod_pos (fun l _ => pow_pos (hp_pr l).pos _)).ne'
          rw [Finset.prod_cons, padicValNat.mul (pow_ne_zero _ (hp_pr b).ne_zero) hne',
            padicValNat.pow, ih]
          by_cases hib : i = b
          · subst hib; simp [hb]
          · have h0 : padicValNat (p_ap i) (p_ap b) = 0 :=
              padicValNat.eq_zero_of_not_dvd (fun hd => hib (hp_inj ((Nat.prime_dvd_prime_iff_eq (hp_pr i) (hp_pr b)).mp hd)))
            simp [h0, hib]
      rw [hval_prod]
      simp [Finset.mem_erase, hij]
    rw [hv_eq]
    intro hdvd
    have hmul_dvd : p_ap i ∣ E_bw i := by
      have h1 := dvd_mul_of_dvd_left hdvd (2 * p_ap j)
      rwa [Nat.div_mul_cancel (hE_other_dvd i j hij)] at h1
    have hmod1 : E_bw i % p_ap i = 1 := by
      have h := hE_mod_self i
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (hp_pr i).one_lt] at h
    have hmod0 : E_bw i % p_ap i = 0 := Nat.mod_eq_zero_of_dvd hmul_dvd
    omega
  -- Step 5: Construct base residue r₀0 mod M₀ and Hensel-lifted r₀ mod Q
  have hcop_G_tot : Nat.Coprime G M₀.totient := by
    apply Nat.coprime_of_dvd
    intro r hr hrG hrtot
    obtain ⟨j, _, hrj⟩ := hr.prime.exists_mem_finset_dvd hrG
    have hreq : r = p_ap j := (Nat.prime_dvd_prime_iff_eq hr (hp_pr j)).mp hrj
    have hle : r ≤ M₀.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hM₀_pos) hrtot
    have htot_le : M₀.totient ≤ M₀ := Nat.totient_le M₀
    have hgt := hp_gt_M₀ j
    omega
  have hcop_sqrtC_M₀ : Nat.Coprime sqrtC M₀ := by
    apply Nat.coprime_of_dvd
    intro r hr hrC hrM
    obtain ⟨j, _, hrj⟩ := hr.prime.exists_mem_finset_dvd hrC
    have hreq : r = p_ap j := (Nat.prime_dvd_prime_iff_eq hr (hp_pr j)).mp (hr.dvd_of_dvd_pow hrj)
    have hle : r ≤ M₀ := Nat.le_of_dvd hM₀_pos hrM
    have hgt := hp_gt_M₀ j
    omega
  have hcop_C_M₀ : Nat.Coprime C M₀ := by
    rw [← hsqrtC_sq]; exact hcop_sqrtC_M₀.pow_left 2
  have hcop_A_M₀ : ∀ j : Fin L, Nat.Coprime (A_bw j) M₀ := by
    intro j
    have hdvd : A_bw j ∣ C := by
      have h1 : A_bw j ^ (2 * p_ap j) ∣ C := ⟨p_ap j ^ (p_ap j + 1), by rw [mul_comm, hC_eq_A j]⟩
      exact dvd_trans (dvd_pow_self _ (by have := (hp_pr j).ne_zero; omega)) h1
    exact Nat.Coprime.coprime_dvd_left hdvd hcop_C_M₀
  have hcop_p_M₀ : ∀ j : Fin L, Nat.Coprime (p_ap j) M₀ := fun j =>
    (hp_pr j).coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hM₀_pos hd; have := hp_gt_M₀ j; omega)
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have htot_pos : 0 < M₀.totient := Nat.totient_pos.mpr hM₀_pos
  have : NeZero M₀.totient := ⟨htot_pos.ne'⟩
  let u_sy : (ZMod M₀)ˣ := ZMod.unitOfCoprime (sqrtC * y) (hcop_sqrtC_M₀.mul_left hcop_y_M₀)
  let d_G : ℕ := (((ZMod.unitOfCoprime G hcop_G_tot)⁻¹ : (ZMod M₀.totient)ˣ) : ZMod M₀.totient).val
  have hGd_mod : G * d_G ≡ 1 [MOD M₀.totient] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [(ZMod.coe_unitOfCoprime G hcop_G_tot).symm, ZMod.natCast_zmod_val,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let ur0 : (ZMod M₀)ˣ := (u_sy⁻¹) ^ d_G
  let r₀0 : ℕ := (ur0 : ZMod M₀).val
  have hr₀0_cast : (r₀0 : ZMod M₀) = (ur0 : ZMod M₀) := ZMod.natCast_zmod_val _
  have hcop_r₀0_M₀ : Nat.Coprime r₀0 M₀ := by
    have h1 : IsUnit (r₀0 : ZMod M₀) := by rw [hr₀0_cast]; exact ur0.isUnit
    exact (ZMod.isUnit_iff_coprime r₀0 M₀).mp h1
  have hr₀0_sy : sqrtC * r₀0 ^ G * y ≡ 1 [MOD M₀] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hpow_ur0 : ur0 ^ G = u_sy⁻¹ := by
      simp only [ur0, ← pow_mul, mul_comm d_G G]
      have htot_ge2 : 1 < M₀.totient := by
        have h4 : 4 ∣ M₀ := dvd_trans (by norm_num : 4 ∣ 8) h8_M₀
        have : Nat.totient 4 ∣ M₀.totient := Nat.totient_dvd_of_dvd h4
        have h4t : Nat.totient 4 = 2 := by decide
        rw [h4t] at this
        have := Nat.le_of_dvd htot_pos this
        omega
      have hdiv : G * d_G = M₀.totient * (G * d_G / M₀.totient) + 1 := by
        have h1 := Nat.div_add_mod (G * d_G) M₀.totient
        have h2 : (G * d_G) % M₀.totient = 1 := by rw [hGd_mod, Nat.mod_eq_of_lt htot_ge2]
        omega
      have hcard : Fintype.card (ZMod M₀)ˣ = M₀.totient := ZMod.card_units_eq_totient M₀
      rw [hdiv, pow_add, pow_mul, ← hcard, pow_card_eq_one, one_pow, one_mul, pow_one]
    have hsy_cast : ((sqrtC * y : ℕ) : ZMod M₀) = (u_sy : ZMod M₀) :=
      (ZMod.coe_unitOfCoprime _ _).symm
    calc (sqrtC : ZMod M₀) * (r₀0 : ZMod M₀) ^ G * (y : ZMod M₀)
        = ((sqrtC * y : ℕ) : ZMod M₀) * (r₀0 : ZMod M₀) ^ G := by push_cast; ring
      _ = (u_sy : ZMod M₀) * ((ur0 ^ G : (ZMod M₀)ˣ) : ZMod M₀) := by
            rw [hsy_cast, hr₀0_cast, ← Units.val_pow_eq_pow_val]
      _ = (u_sy : ZMod M₀) * ((u_sy⁻¹ : (ZMod M₀)ˣ) : ZMod M₀) := by rw [hpow_ur0]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hr₀0_Y : ∀ j : Fin L, A_bw j * r₀0 ^ k_exp j ≡ y [MOD M₀] := by
    intro j
    have hcop_lhs : Nat.Coprime (A_bw j * r₀0 ^ k_exp j) M₀ :=
      (hcop_A_M₀ j).mul_left (hcop_r₀0_M₀.pow_left _)
    let uLhs : (ZMod M₀)ˣ := ZMod.unitOfCoprime (A_bw j * r₀0 ^ k_exp j) hcop_lhs
    let uy : (ZMod M₀)ˣ := ZMod.unitOfCoprime y hcop_y_M₀
    have hpow_eq : uLhs ^ p_ap j = uy ^ p_ap j := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
      have hpy2 : (p_ap j : ZMod M₀) * (y : ZMod M₀) ^ 2 = -1 := by
        have h1 : p_ap j * y ^ 2 + 1 ≡ a * y ^ 2 + 1 [MOD M₀] :=
          ((hp_mod_a j).mul_right (y ^ 2)).add_right 1
        have h2 : M₀ ∣ p_ap j * y ^ 2 + 1 :=
          Nat.dvd_of_mod_eq_zero (by rw [h1, ha_mod])
        have h3 := (ZMod.natCast_eq_zero_iff _ M₀).mpr h2
        push_cast at h3
        exact eq_neg_of_add_eq_zero_left h3
      have heven : Even ((p_ap j + 1) / 2) := by
        have := hp_mod4 j; exact ⟨(p_ap j + 1) / 4, by omega⟩
      have hpow_neg1 : ((p_ap j : ZMod M₀) * (y : ZMod M₀) ^ 2) ^ ((p_ap j + 1) / 2) = 1 := by
        rw [hpy2, heven.neg_one_pow]
      have hsqrt_Z : ((p_ap j : ZMod M₀) ^ ((p_ap j + 1) / 2)) * ((A_bw j : ZMod M₀) ^ p_ap j) =
          (sqrtC : ZMod M₀) := by
        have h := congrArg (Nat.cast (R := ZMod M₀)) (hsqrtC_eq_A j)
        simpa only [Nat.cast_mul, Nat.cast_pow] using h
      have hsy_Z : (sqrtC : ZMod M₀) * (r₀0 : ZMod M₀) ^ G * (y : ZMod M₀) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff _ _ M₀).mpr hr₀0_sy
        simpa using this
      calc (((A_bw j * r₀0 ^ k_exp j : ℕ) : ZMod M₀)) ^ p_ap j
          = 1 * (((A_bw j : ZMod M₀) ^ p_ap j) * ((r₀0 : ZMod M₀) ^ G)) := by
              push_cast; rw [mul_pow, ← pow_mul, hk_mul j, one_mul]
        _ = ((p_ap j : ZMod M₀) * (y : ZMod M₀) ^ 2) ^ ((p_ap j + 1) / 2) *
              (((A_bw j : ZMod M₀) ^ p_ap j) * ((r₀0 : ZMod M₀) ^ G)) := by rw [hpow_neg1]
        _ = ((p_ap j : ZMod M₀) ^ ((p_ap j + 1) / 2) * (A_bw j : ZMod M₀) ^ p_ap j) *
              (r₀0 : ZMod M₀) ^ G * (y : ZMod M₀) * (y : ZMod M₀) ^ p_ap j := by
              rw [mul_pow, ← pow_mul, show 2 * ((p_ap j + 1) / 2) = p_ap j + 1 by have := hp_mod4 j; omega,
                pow_succ']
              ring
        _ = (sqrtC : ZMod M₀) * (r₀0 : ZMod M₀) ^ G * (y : ZMod M₀) * (y : ZMod M₀) ^ p_ap j := by
              rw [hsqrt_Z]
        _ = (y : ZMod M₀) ^ p_ap j := by rw [hsy_Z, one_mul]
    have hcop_pj_tot : Nat.Coprime (p_ap j) M₀.totient :=
      Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hcop_G_tot
    let dp : ℕ := (((ZMod.unitOfCoprime (p_ap j) hcop_pj_tot)⁻¹ : (ZMod M₀.totient)ˣ) : ZMod M₀.totient).val
    have hpdp : p_ap j * dp ≡ 1 [MOD M₀.totient] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast
      simp only [dp]
      rw [(ZMod.coe_unitOfCoprime (p_ap j) hcop_pj_tot).symm, ZMod.natCast_zmod_val,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have htot_ge2 : 1 < M₀.totient := by
      have h4 : 4 ∣ M₀ := dvd_trans (by norm_num : 4 ∣ 8) h8_M₀
      have : Nat.totient 4 ∣ M₀.totient := Nat.totient_dvd_of_dvd h4
      have h4t : Nat.totient 4 = 2 := by decide
      rw [h4t] at this
      have := Nat.le_of_dvd htot_pos this; omega
    have hdiv : p_ap j * dp = M₀.totient * (p_ap j * dp / M₀.totient) + 1 := by
      have h1 := Nat.div_add_mod (p_ap j * dp) M₀.totient
      have h2 : (p_ap j * dp) % M₀.totient = 1 := by rw [hpdp, Nat.mod_eq_of_lt htot_ge2]
      omega
    have hcard : Fintype.card (ZMod M₀)ˣ = M₀.totient := ZMod.card_units_eq_totient M₀
    have hunit_eq : uLhs = uy := by
      have h1 := congrArg (· ^ dp) hpow_eq
      rw [← pow_mul, ← pow_mul, hdiv, pow_add, pow_mul, pow_add, pow_mul, ← hcard,
        pow_card_eq_one, pow_card_eq_one, one_pow, one_mul, pow_one] at h1
      simpa only [one_mul, pow_one] using h1
    rw [← ZMod.natCast_eq_natCast_iff]
    have := congrArg Units.val hunit_eq
    simpa [uLhs, uy, ZMod.coe_unitOfCoprime] using this
  have hM₀_dvd_base : M₀ ∣ C * r₀0 ^ (2 * G) + K := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hK_a : (K : ZMod M₀) = (a : ZMod M₀) := by
      simp only [K, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have hsy_Z : (sqrtC : ZMod M₀) * (r₀0 : ZMod M₀) ^ G * (y : ZMod M₀) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ M₀).mpr hr₀0_sy
      simpa using this
    have hay2 : (a : ZMod M₀) * (y : ZMod M₀) ^ 2 = -1 := by
      have h := (ZMod.natCast_eq_zero_iff _ M₀).mpr (Nat.dvd_of_mod_eq_zero ha_mod)
      push_cast at h; exact eq_neg_of_add_eq_zero_left h
    have hC_Z : (C : ZMod M₀) = (sqrtC : ZMod M₀) ^ 2 := by
      have h := congrArg (Nat.cast (R := ZMod M₀)) hsqrtC_sq.symm
      simpa only [Nat.cast_pow] using h
    let uy2 : (ZMod M₀)ˣ := ZMod.unitOfCoprime (y ^ 2) (hcop_y_M₀.pow_left 2)
    have hy2_u : (y : ZMod M₀) ^ 2 = (uy2 : ZMod M₀) := by
      have h := (ZMod.coe_unitOfCoprime (y ^ 2) (hcop_y_M₀.pow_left 2)).symm
      simpa only [Nat.cast_pow] using h
    have hmul0 : ((C * r₀0 ^ (2 * G) + K : ℕ) : ZMod M₀) * (uy2 : ZMod M₀) = 0 := by
      rw [← hy2_u]
      push_cast
      rw [hC_Z, hK_a, add_mul, hay2]
      have hsq : (sqrtC : ZMod M₀) ^ 2 * (r₀0 : ZMod M₀) ^ (2 * G) * (y : ZMod M₀) ^ 2 =
          ((sqrtC : ZMod M₀) * (r₀0 : ZMod M₀) ^ G * (y : ZMod M₀)) ^ 2 := by
        rw [mul_comm 2 G, pow_mul]; ring
      rw [hsq, hsy_Z, one_pow, add_neg_cancel]
    have := congrArg (· * ((uy2⁻¹ : (ZMod M₀)ˣ) : ZMod M₀)) hmul0
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] at this
    exact this
  -- Step 6: Hensel lift r₀0 at every prime r ∣ M₀ to enforce small-prime carries
  let S_M0 : Finset ℕ := (Finset.range (M₀ + 1)).filter (fun r => r.Prime ∧ r ∣ M₀)
  let e_M0 : ℕ → ℕ := fun r => padicValNat r M₀
  have h2_mem : 2 ∈ S_M0 := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, dvd_trans (by norm_num : 2 ∣ 8) h8_M₀⟩
  have he2_ge3 : 3 ≤ e_M0 2 := by
    have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le hM₀_pos.ne').mp h8_M₀
  have he_ge1 : ∀ r ∈ S_M0, 1 ≤ e_M0 r := by
    intro r hr
    have hrm := (Finset.mem_filter.mp hr).2
    have : Fact r.Prime := ⟨hrm.1⟩
    exact one_le_padicValNat_of_dvd hM₀_pos.ne' hrm.2
  let E_sm : ℕ := 2 * L + 4
  have hE_sm_bound : ∀ r : ℕ, r.Prime → 2 * (2 * L + 2) < r ^ E_sm := by
    intro r hr
    have h2lt : 2 * (2 * L + 2) < 2 ^ E_sm := by
      have h1 : 2 * L + 3 < 2 ^ (2 * L + 3) := Nat.lt_two_pow_self
      have h2 : 2 ^ E_sm = 2 * 2 ^ (2 * L + 3) := by simp only [E_sm, pow_succ']
      omega
    exact lt_of_lt_of_le h2lt (Nat.pow_le_pow_left hr.two_le E_sm)
  -- Parity bit β ∈ {0, 1} for r = 2 Hensel lifting
  have h2e_dvd_base : 2 ^ e_M0 2 ∣ C * r₀0 ^ (2 * G) + K :=
    dvd_trans (pow_padicValNat_dvd (p := 2) (n := M₀)) hM₀_dvd_base
  let q2_base : ℕ := (C * r₀0 ^ (2 * G) + K) / 2 ^ e_M0 2
  let β : ℕ := if (q2_base + L + 1) % 2 = 0 then 0 else 1
  have hβ_le1 : β ≤ 1 := by simp only [β]; split_ifs <;> omega
  have hβ_parity : q2_base ≡ L + 1 + β [MOD 2] := by
    simp only [β]; split_ifs with h <;> rw [Nat.ModEq] <;> omega
  let target : ℕ → ℕ := fun r =>
    M₀ * (r ^ (2 * E_sm) + L + 1 + β - r ^ E_sm) +
      (r ^ (e_M0 r + 2 * E_sm) - K % r ^ (e_M0 r + 2 * E_sm))
  have htarget_spec : ∀ r ∈ S_M0,
      target r + K + M₀ * r ^ E_sm ≡ M₀ * (L + 1 + β) [MOD r ^ (e_M0 r + 2 * E_sm)] := by
    intro r hr
    have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2.1
    have hre_dvd : r ^ e_M0 r ∣ M₀ := pow_padicValNat_dvd
    have hrE_le : r ^ E_sm ≤ r ^ (2 * E_sm) := Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hKmod_lt : K % r ^ (e_M0 r + 2 * E_sm) < r ^ (e_M0 r + 2 * E_sm) :=
      Nat.mod_lt K (pow_pos hr_pr.pos _)
    have h1 : target r + K + M₀ * r ^ E_sm =
        M₀ * (L + 1 + β) + M₀ * r ^ (2 * E_sm) +
          r ^ (e_M0 r + 2 * E_sm) * (K / r ^ (e_M0 r + 2 * E_sm) + 1) := by
      have hKdiv := Nat.div_add_mod K (r ^ (e_M0 r + 2 * E_sm))
      simp only [target]
      have hmul_sub : M₀ * (r ^ (2 * E_sm) + L + 1 + β - r ^ E_sm) + M₀ * r ^ E_sm =
          M₀ * (L + 1 + β) + M₀ * r ^ (2 * E_sm) := by
        rw [← mul_add, show r ^ (2 * E_sm) + L + 1 + β - r ^ E_sm + r ^ E_sm =
          L + 1 + β + r ^ (2 * E_sm) by omega, mul_add]
      have hK_add : (r ^ (e_M0 r + 2 * E_sm) - K % r ^ (e_M0 r + 2 * E_sm)) + K =
          r ^ (e_M0 r + 2 * E_sm) * (K / r ^ (e_M0 r + 2 * E_sm) + 1) := by
        have hmul1 : r ^ (e_M0 r + 2 * E_sm) * (K / r ^ (e_M0 r + 2 * E_sm) + 1) =
            r ^ (e_M0 r + 2 * E_sm) * (K / r ^ (e_M0 r + 2 * E_sm)) + r ^ (e_M0 r + 2 * E_sm) := by ring
        omega
      linarith
    rw [h1]
    have hdvd1 : r ^ (e_M0 r + 2 * E_sm) ∣ M₀ * r ^ (2 * E_sm) := by
      rw [pow_add]; exact mul_dvd_mul_right hre_dvd _
    have hdvd2 : r ^ (e_M0 r + 2 * E_sm) ∣
        r ^ (e_M0 r + 2 * E_sm) * (K / r ^ (e_M0 r + 2 * E_sm) + 1) := dvd_mul_right _ _
    obtain ⟨t1, ht1⟩ := hdvd1
    obtain ⟨t2, ht2⟩ := hdvd2
    show (M₀ * (L + 1 + β) + M₀ * r ^ (2 * E_sm) +
        r ^ (e_M0 r + 2 * E_sm) * (K / r ^ (e_M0 r + 2 * E_sm) + 1)) % r ^ (e_M0 r + 2 * E_sm) =
        (M₀ * (L + 1 + β)) % r ^ (e_M0 r + 2 * E_sm)
    rw [ht1, ht2, add_assoc, ← mul_add, Nat.add_mul_mod_self_left]
  have hlift_each : ∀ r ∈ S_M0,
      ∃ x : ℕ, x ≡ r₀0 [MOD r ^ e_M0 r] ∧
        C * x ^ (2 * G) ≡ target r [MOD r ^ (e_M0 r + 2 * E_sm)] := by
    intro r hr
    have hrm := (Finset.mem_filter.mp hr).2
    have hr_pr : r.Prime := hrm.1
    have hr_M₀ : r ∣ M₀ := hrm.2
    have hre_dvd : r ^ e_M0 r ∣ M₀ := pow_padicValNat_dvd
    have hre_pos : 1 ≤ e_M0 r := he_ge1 r hr
    have hr_ndvd_G : ¬ (r ∣ G) := fun h => by
      obtain ⟨j, _, hrj⟩ := hr_pr.prime.exists_mem_finset_dvd h
      have hreq := (Nat.prime_dvd_prime_iff_eq hr_pr (hp_pr j)).mp hrj
      have := Nat.le_of_dvd hM₀_pos hr_M₀; have := hp_gt_M₀ j; omega
    have hr_ndvd_C : ¬ (r ∣ C) := fun h =>
      hr_pr.not_dvd_one (hcop_C_M₀.gcd_eq_one ▸ Nat.dvd_gcd h hr_M₀)
    have hr_ndvd_r0 : ¬ (r ∣ r₀0) := fun h =>
      hr_pr.not_dvd_one (hcop_r₀0_M₀.gcd_eq_one ▸ Nat.dvd_gcd h hr_M₀)
    by_cases hr2 : r = 2
    · subst hr2
      have hr₀0_odd : Odd r₀0 := by
        rw [Nat.odd_iff]; by_contra h0; exact hr_ndvd_r0 (Nat.dvd_of_mod_eq_zero (by omega))
      have hbase2 : C * r₀0 ^ (2 * G) ≡ target 2 [MOD 2 ^ (e_M0 2 + 1)] := by
        have hM_odd : Odd (M₀ / 2 ^ e_M0 2) := by
          have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
          rw [Nat.odd_iff]; by_contra h0
          have h2d : 2 ∣ M₀ / 2 ^ e_M0 2 := Nat.dvd_of_mod_eq_zero (by omega)
          have hpow1 : 2 ^ (e_M0 2 + 1) ∣ M₀ := by
            obtain ⟨t, ht⟩ := h2d
            refine ⟨t, ?_⟩
            have hmul := Nat.mul_div_cancel' hre_dvd
            rw [ht] at hmul; rw [pow_succ]; linarith
          exact pow_succ_padicValNat_not_dvd hM₀_pos.ne' hpow1
        have ht_spec2 := (htarget_spec 2 h2_mem).of_dvd (Nat.pow_dvd_pow 2 (by omega : e_M0 2 + 1 ≤ e_M0 2 + 2 * E_sm))
        have h2E_even : 2 ∣ 2 ^ E_sm := dvd_pow_self 2 (by simp only [E_sm]; omega)
        have hM_2E : 2 ^ (e_M0 2 + 1) ∣ M₀ * 2 ^ E_sm := by
          rw [pow_succ]; exact mul_dvd_mul hre_dvd h2E_even
        have ht_K : target 2 + K ≡ M₀ * (L + 1 + β) [MOD 2 ^ (e_M0 2 + 1)] := by
          have h1 : target 2 + K + M₀ * 2 ^ E_sm ≡ target 2 + K [MOD 2 ^ (e_M0 2 + 1)] := by
            obtain ⟨t, ht⟩ := hM_2E
            show (target 2 + K + M₀ * 2 ^ E_sm) % 2 ^ (e_M0 2 + 1) = (target 2 + K) % 2 ^ (e_M0 2 + 1)
            rw [ht, Nat.add_mul_mod_self_left]
          exact h1.symm.trans ht_spec2
        have hbase_K : C * r₀0 ^ (2 * G) + K ≡ M₀ * (L + 1 + β) [MOD 2 ^ (e_M0 2 + 1)] := by
          have h1 : C * r₀0 ^ (2 * G) + K = q2_base * 2 ^ e_M0 2 := by
            rw [mul_comm q2_base]; exact (Nat.mul_div_cancel' h2e_dvd_base).symm
          have h2 : M₀ * (L + 1 + β) = ((M₀ / 2 ^ e_M0 2) * (L + 1 + β)) * 2 ^ e_M0 2 := by
            have := Nat.mul_div_cancel' hre_dvd
            calc M₀ * (L + 1 + β) = (2 ^ e_M0 2 * (M₀ / 2 ^ e_M0 2)) * (L + 1 + β) := by rw [this]
              _ = ((M₀ / 2 ^ e_M0 2) * (L + 1 + β)) * 2 ^ e_M0 2 := by ring
          have hmod2 : q2_base ≡ (M₀ / 2 ^ e_M0 2) * (L + 1 + β) [MOD 2] := by
            have hM1 : M₀ / 2 ^ e_M0 2 ≡ 1 [MOD 2] := by rw [Nat.ModEq, Nat.odd_iff.mp hM_odd]
            have hmul := hM1.mul_right (L + 1 + β)
            rw [one_mul] at hmul
            exact hβ_parity.trans hmul.symm
          rw [h1, h2, pow_succ']
          exact nat_modEq_mul_right_mod hmod2
        exact Nat.ModEq.add_right_cancel' K (hbase_K.trans ht_K.symm)
      exact hensel_lift_pow_two hG_odd hC_odd hr₀0_odd (e_M0 2) (e_M0 2 + 2 * E_sm) (by omega) (by omega) hbase2
    · have hbase_odd : C * r₀0 ^ (2 * G) ≡ target r [MOD r ^ e_M0 r] := by
        have ht_spec := (htarget_spec r hr).of_dvd (Nat.pow_dvd_pow r (by omega : e_M0 r ≤ e_M0 r + 2 * E_sm))
        have hdvd1 : r ^ e_M0 r ∣ M₀ * r ^ E_sm := dvd_mul_of_dvd_left hre_dvd _
        have hdvd2 : r ^ e_M0 r ∣ M₀ * (L + 1 + β) := dvd_mul_of_dvd_left hre_dvd _
        have ht_K0 : target r + K ≡ 0 [MOD r ^ e_M0 r] := by
          have h1 : target r + K + M₀ * r ^ E_sm ≡ target r + K [MOD r ^ e_M0 r] := by
            obtain ⟨t, ht⟩ := hdvd1
            show (target r + K + M₀ * r ^ E_sm) % r ^ e_M0 r = (target r + K) % r ^ e_M0 r
            rw [ht, Nat.add_mul_mod_self_left]
          exact (h1.symm.trans ht_spec).trans (Nat.modEq_zero_iff_dvd.mpr hdvd2)
        have hbase_K0 : C * r₀0 ^ (2 * G) + K ≡ 0 [MOD r ^ e_M0 r] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_trans hre_dvd hM₀_dvd_base)
        exact Nat.ModEq.add_right_cancel' K (hbase_K0.trans ht_K0.symm)
      exact hensel_lift_pow_odd hr_pr hr2 hr_ndvd_G hr_ndvd_C hr_ndvd_r0 (e_M0 r) (e_M0 r + 2 * E_sm) hre_pos (by omega) hbase_odd
  let x_loc : ℕ → ℕ := fun r => if hr : r ∈ S_M0 then (hlift_each r hr).choose else 0
  have hx_loc : ∀ r (hr : r ∈ S_M0),
      x_loc r ≡ r₀0 [MOD r ^ e_M0 r] ∧ C * (x_loc r) ^ (2 * G) ≡ target r [MOD r ^ (e_M0 r + 2 * E_sm)] := by
    intro r hr; simp only [x_loc, dif_pos hr]; exact (hlift_each r hr).choose_spec
  let Q_mod : ℕ → ℕ := fun r => r ^ (e_M0 r + 2 * E_sm)
  have hSM_pw : List.Pairwise (Function.onFun Nat.Coprime Q_mod) S_M0.toList := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Function.onFun, Q_mod]
    have hnd := S_M0.nodup_toList
    have hne : S_M0.toList[i] ≠ S_M0.toList[j] := fun h =>
      hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (show (fun idx : Fin S_M0.toList.length => S_M0.toList[idx.val]) ⟨i, hi⟩ =
          (fun idx : Fin S_M0.toList.length => S_M0.toList[idx.val]) ⟨j, hj⟩ from h)))
    have hi_pr : S_M0.toList[i].Prime := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi))).2.1
    have hj_pr : S_M0.toList[j].Prime := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj))).2.1
    exact ((Nat.coprime_primes hi_pr hj_pr).mpr hne).pow _ _
  obtain ⟨r₀, hr₀_crt⟩ := Nat.chineseRemainderOfList x_loc Q_mod S_M0.toList hSM_pw
  let Q : ℕ := ∏ r ∈ S_M0, Q_mod r
  have hQ_pos : 0 < Q := Finset.prod_pos (fun r hr => pow_pos (Finset.mem_filter.mp hr).2.1.pos _)
  have hM₀_eq_prod : M₀ = ∏ r ∈ S_M0, r ^ e_M0 r := by
    apply Nat.eq_of_factorization_eq hM₀_pos.ne'
      (Finset.prod_pos (fun r hr => pow_pos (Finset.mem_filter.mp hr).2.1.pos _)).ne'
    intro r
    by_cases hr : r.Prime
    · have : Fact r.Prime := ⟨hr⟩
      have hval_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
          padicValNat r (∏ q ∈ s, q ^ e_M0 q) = if r ∈ s then e_M0 r else 0 := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s' hb ih =>
          have hb_pr := hs b (Finset.mem_cons_self b s')
          have hs'_pr : ∀ q ∈ s', q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
          have hne' : (∏ q ∈ s', q ^ e_M0 q) ≠ 0 := (Finset.prod_pos (fun q hq => pow_pos (hs'_pr q hq).pos _)).ne'
          rw [Finset.prod_cons, padicValNat.mul (pow_ne_zero _ hb_pr.ne_zero) hne', padicValNat.pow, ih hs'_pr]
          by_cases hrb : r = b
          · subst hrb; simp [hb]
          · have h0 : padicValNat r b = 0 :=
              padicValNat.eq_zero_of_not_dvd (fun hd => hrb ((Nat.prime_dvd_prime_iff_eq hr hb_pr).mp hd))
            simp [h0, hrb]
      rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr,
        hval_prod S_M0 (fun q hq => (Finset.mem_filter.mp hq).2.1)]
      by_cases hrM : r ∣ M₀
      · have hmem : r ∈ S_M0 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hM₀_pos hrM; omega), hr, hrM⟩
        simp [hmem, e_M0]
      · have hnot : r ∉ S_M0 := fun h => hrM (Finset.mem_filter.mp h).2.2
        simp [hnot, padicValNat.eq_zero_of_not_dvd hrM]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have hM₀_dvd_Q : M₀ ∣ Q := by
    rw [hM₀_eq_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun r _ => Nat.pow_dvd_pow r (by omega))
  have hr₀_mod_M₀ : r₀ ≡ r₀0 [MOD M₀] := by
    rw [hM₀_eq_prod]
    have hEach : ∀ r ∈ S_M0, r₀ ≡ r₀0 [MOD r ^ e_M0 r] := fun r hr =>
      ((hr₀_crt r (Finset.mem_toList.mpr hr)).of_dvd (Nat.pow_dvd_pow r (by omega))).trans (hx_loc r hr).1
    have hprod_mod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ∈ S_M0) →
        r₀ ≡ r₀0 [MOD ∏ q ∈ s, q ^ e_M0 q] := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp [Nat.ModEq, Nat.mod_one]
      | cons b s' hb ih =>
        rw [Finset.prod_cons]
        have hb_spec := hs b (Finset.mem_cons_self b s')
        have hs'_spec : ∀ q ∈ s', q.Prime ∧ q ∈ S_M0 := fun q hq => hs q (Finset.mem_cons_of_mem hq)
        have hcop_bs : Nat.Coprime (b ^ e_M0 b) (∏ q ∈ s', q ^ e_M0 q) :=
          Nat.Coprime.prod_right (fun q hq =>
            ((Nat.coprime_primes hb_spec.1 (hs'_spec q hq).1).mpr (fun heq => hb (heq ▸ hq))).pow _ _)
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_bs).mp ⟨hEach b hb_spec.2, ih hs'_spec⟩
    exact hprod_mod S_M0 (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, hq⟩)
  have hr₀_Y : ∀ j : Fin L, A_bw j * r₀ ^ k_exp j ≡ y [MOD M₀] := fun j =>
    ((hr₀_mod_M₀.pow (k_exp j)).mul_left (A_bw j)).trans (hr₀0_Y j)
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    have hcop0 : Nat.Coprime 0 M₀ := by
      have : r₀ ≡ r₀0 [MOD M₀] := hr₀_mod_M₀
      rw [hr0] at this
      have hM_dvd_r00 : M₀ ∣ r₀0 := Nat.dvd_of_mod_eq_zero (by rw [← this]; simp)
      have := Nat.dvd_gcd hM_dvd_r00 (dvd_refl M₀)
      rw [hcop_r₀0_M₀.gcd_eq_one] at this
      have := Nat.le_of_dvd (by norm_num) this; omega
    simp at hcop0; omega
  have hr₀_target : ∀ r ∈ S_M0,
      C * r₀ ^ (2 * G) + K + M₀ * r ^ E_sm ≡ M₀ * (L + 1 + β) [MOD Q_mod r] := by
    intro r hr
    have h1 : r₀ ≡ x_loc r [MOD Q_mod r] := hr₀_crt r (Finset.mem_toList.mpr hr)
    have h2 : C * r₀ ^ (2 * G) ≡ C * (x_loc r) ^ (2 * G) [MOD Q_mod r] := (h1.pow (2 * G)).mul_left C
    have h3 : C * r₀ ^ (2 * G) ≡ target r [MOD Q_mod r] := h2.trans (hx_loc r hr).2
    exact ((h3.add_right K).add_right (M₀ * r ^ E_sm)).trans (htarget_spec r hr)
  -- Step 7: Define D_j, polynomial N_j, and exact integer polynomial P*_{0, j}
  let D_bw : Fin L → ℕ := fun j => ∏ r ∈ S_M0, r ^ padicValNat r (L + 1 + β + j.val)
  have hD_pos : ∀ j : Fin L, 0 < D_bw j := fun j =>
    Finset.prod_pos (fun r hr => pow_pos (Finset.mem_filter.mp hr).2.1.pos _)
  have hv_D : ∀ (j : Fin L) (r : ℕ), r.Prime →
      padicValNat r (D_bw j) = if r ∈ S_M0 then padicValNat r (L + 1 + β + j.val) else 0 := by
    intro j r hr
    have : Fact r.Prime := ⟨hr⟩
    have hval_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
        padicValNat r (∏ q ∈ s, q ^ padicValNat q (L + 1 + β + j.val)) =
          if r ∈ s then padicValNat r (L + 1 + β + j.val) else 0 := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b s' hb ih =>
        have hb_pr := hs b (Finset.mem_cons_self b s')
        have hs'_pr : ∀ q ∈ s', q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
        have hne' : (∏ q ∈ s', q ^ padicValNat q (L + 1 + β + j.val)) ≠ 0 :=
          (Finset.prod_pos (fun q hq => pow_pos (hs'_pr q hq).pos _)).ne'
        rw [Finset.prod_cons, padicValNat.mul (pow_ne_zero _ hb_pr.ne_zero) hne', padicValNat.pow, ih hs'_pr]
        by_cases hrb : r = b
        · subst hrb; simp [hb]
        · have h0 : padicValNat r b = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun hd => hrb ((Nat.prime_dvd_prime_iff_eq hr hb_pr).mp hd))
          simp [h0, hrb]
    exact hval_prod S_M0 (fun q hq => (Finset.mem_filter.mp hq).2.1)
  have hMD_dvd_Q : ∀ j : Fin L, M₀ * D_bw j ∣ Q := by
    intro j
    rw [hM₀_eq_prod]
    simp only [D_bw, Q, Q_mod, ← Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    rw [← pow_add]
    have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2.1
    have : Fact r.Prime := ⟨hr_pr⟩
    have hv_lt : padicValNat r (L + 1 + β + j.val) < E_sm := by
      have hle : r ^ padicValNat r (L + 1 + β + j.val) ≤ L + 1 + β + j.val :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have hlt : L + 1 + β + j.val < r ^ E_sm := by
        have := hE_sm_bound r hr_pr; have := j.isLt; omega
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right hr_pr.pos hge; omega
    exact Nat.pow_dvd_pow r (by omega)
  -- Small-prime valuation and carry property for EVERY w : ℕ!
  have hM₀_dvd_num : ∀ w : ℕ, M₀ ∣ C * (Q * w + r₀) ^ (2 * G) + K := by
    intro w
    have hQw : Q * w + r₀ ≡ r₀0 [MOD M₀] := by
      have h1 : Q * w + r₀ ≡ r₀ [MOD M₀] := by
        obtain ⟨t, ht⟩ := hM₀_dvd_Q
        show (Q * w + r₀) % M₀ = r₀ % M₀
        rw [ht, mul_assoc, Nat.mul_add_mod_self_left]
      exact h1.trans hr₀_mod_M₀
    have h2 : C * (Q * w + r₀) ^ (2 * G) + K ≡ C * r₀0 ^ (2 * G) + K [MOD M₀] :=
      ((hQw.pow (2 * G)).mul_left C).add_right K
    exact Nat.dvd_of_mod_eq_zero (by rw [h2, Nat.mod_eq_zero_of_dvd hM₀_dvd_base])
  have hN0_ge : ∀ w : ℕ, L + 1 + β ≤ (C * (Q * w + r₀) ^ (2 * G) + K) / M₀ := by
    intro w
    have hK_ge : M₀ * (L + M₀ + 2) ≤ K := by
      dsimp only [K]; exact le_trans (Nat.mul_le_mul_left M₀ ht_ap) (Nat.le_add_right _ _)
    have hmul_le : M₀ * (L + 1 + β) ≤ C * (Q * w + r₀) ^ (2 * G) + K :=
      le_trans (Nat.mul_le_mul_left M₀ (by omega : L + 1 + β ≤ L + M₀ + 2))
        (le_trans hK_ge (Nat.le_add_left _ _))
    exact (Nat.le_div_iff_mul_le hM₀_pos).mpr (by linarith)
  have hsmall_carry : ∀ (w : ℕ) (j : Fin L) (r : ℕ), r ∈ S_M0 →
      E_sm ≤ padicValNat r (Nat.centralBinom ((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val)) ∧
      padicValNat r ((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val) =
        padicValNat r (L + 1 + β + j.val) := by
    intro w j r hr
    have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2.1
    have hQw : Q * w + r₀ ≡ r₀ [MOD Q_mod r] := by
      have hdvd : Q_mod r ∣ Q := Finset.dvd_prod_of_mem _ hr
      obtain ⟨t, ht⟩ := hdvd
      show (Q * w + r₀) % Q_mod r = r₀ % Q_mod r
      rw [ht, mul_assoc, Nat.mul_add_mod_self_left]
    have hnum_mod : C * (Q * w + r₀) ^ (2 * G) + K + M₀ * r ^ E_sm ≡
        M₀ * (L + 1 + β) [MOD Q_mod r] :=
      ((((hQw.pow (2 * G)).mul_left C).add_right K).add_right (M₀ * r ^ E_sm)).trans (hr₀_target r hr)
    let N0 : ℕ := (C * (Q * w + r₀) ^ (2 * G) + K) / M₀
    have hM0N0 : M₀ * N0 = C * (Q * w + r₀) ^ (2 * G) + K := Nat.mul_div_cancel' (hM₀_dvd_num w)
    have hN0_ge' : L + 1 + β ≤ N0 := hN0_ge w
    let M_base : ℕ := N0 - (L + 1 + β)
    have hN_split : N0 + j.val = M_base + (L + 1 + β + j.val) := by omega
    have hM_dvd : r ^ (E_sm + E_sm) ∣ M_base + r ^ E_sm := by
      have h1 : Q_mod r ∣ M₀ * (M_base + r ^ E_sm) := by
        have heq : M₀ * (M_base + r ^ E_sm) + M₀ * (L + 1 + β) =
            C * (Q * w + r₀) ^ (2 * G) + K + M₀ * r ^ E_sm := by
          rw [← hM0N0]; have : M_base + (L + 1 + β) = N0 := by omega
          calc M₀ * (M_base + r ^ E_sm) + M₀ * (L + 1 + β)
              = M₀ * (M_base + (L + 1 + β)) + M₀ * r ^ E_sm := by ring
            _ = M₀ * N0 + M₀ * r ^ E_sm := by rw [this]
        have hmod0 : M₀ * (M_base + r ^ E_sm) + M₀ * (L + 1 + β) ≡ 0 + M₀ * (L + 1 + β) [MOD Q_mod r] := by
          rw [heq, zero_add]; exact hnum_mod
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (M₀ * (L + 1 + β)) hmod0)
      have hre_dvd : r ^ e_M0 r ∣ M₀ := pow_padicValNat_dvd
      have hM_cop : Nat.Coprime (M₀ / r ^ e_M0 r) (r ^ (E_sm + E_sm)) := by
        apply Nat.Coprime.pow_right
        apply (hr_pr.coprime_iff_not_dvd.mpr ?_).symm
        intro hrd
        have : Fact r.Prime := ⟨hr_pr⟩
        have hpow1 : r ^ (e_M0 r + 1) ∣ M₀ := by
          obtain ⟨t, ht⟩ := hrd
          refine ⟨t, ?_⟩
          have hmul := Nat.mul_div_cancel' hre_dvd
          rw [← hmul, ht, pow_succ, mul_assoc]
        exact pow_succ_padicValNat_not_dvd hM₀_pos.ne' hpow1
      have h2 : r ^ e_M0 r * r ^ (E_sm + E_sm) ∣ r ^ e_M0 r * ((M₀ / r ^ e_M0 r) * (M_base + r ^ E_sm)) := by
        rw [← pow_add, show E_sm + E_sm = 2 * E_sm by omega, ← mul_assoc, Nat.mul_div_cancel' hre_dvd]
        exact h1
      have h3 : r ^ (E_sm + E_sm) ∣ (M₀ / r ^ e_M0 r) * (M_base + r ^ E_sm) :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ hr_pr.ne_zero)).mp h2
      exact hM_cop.symm.dvd_of_dvd_mul_left h3
    rw [hN_split]
    have hbound : 2 * (L + 1 + β + j.val) < r ^ E_sm := by
      have := hE_sm_bound r hr_pr; have := j.isLt; omega
    exact small_prime_carry_of_mod_eq' hr_pr hbound (by omega) hM_dvd
  refine ⟨K, G, C, Q, r₀, β, p_ap, k_exp, A_bw, D_bw,
    fun _ => rfl, hp_pr, hp_gt_M₀, hp_mod_a, hp_mod4, hp_inj, hp_ndvd_sub1,
    hG_pos, hC_pos, hQ_pos, hM₀_dvd_Q, hk_mul, hk_eq_erase, hk_odd, hA_pos, hC_eq_A,
    ?_, hv_A_other, hr₀_Y, hD_pos, hMD_dvd_Q, ?_, ?_, ?_, hM₀_dvd_num, hN0_ge, hβ_le1, ?_⟩
  · intro j
    have h1 : p_ap j ^ E_bw j ∣ C := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact dvd_trans (Nat.pow_dvd_pow _ (by have := hE_ge j; have := hp_mod4 j; omega)) h1
  · intro r hr hrQ
    obtain ⟨s, hs, hrs⟩ := hr.prime.exists_mem_finset_dvd hrQ
    have hs_m := (Finset.mem_filter.mp hs).2
    have hreq := (Nat.prime_dvd_prime_iff_eq hr hs_m.1).mp (hr.dvd_of_dvd_pow hrs)
    exact hreq ▸ hs_m.2
  · intro j r hr hrD
    obtain ⟨s, hs, hrs⟩ := hr.prime.exists_mem_finset_dvd hrD
    have hs_m := (Finset.mem_filter.mp hs).2
    have hreq := (Nat.prime_dvd_prime_iff_eq hr hs_m.1).mp (hr.dvd_of_dvd_pow hrs)
    exact hreq ▸ hs_m.2
  · intro j r hr
    rw [hv_D j r hr]
    by_cases hrM : r ∣ M₀
    · have hmem : r ∈ S_M0 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hM₀_pos hrM; omega), hr, hrM⟩
      simp [hmem, hrM]
    · have hnot : r ∉ S_M0 := fun h => hrM (Finset.mem_filter.mp h).2.2
      simp [hnot, hrM]
  · intro w j r hr hrM
    have hr_mem : r ∈ S_M0 := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hM₀_pos hrM; omega), hr, hrM⟩
    exact hsmall_carry w j r hr_mem

/-- Helper (a) for a single member of the Aurifeuillian run: base-$P^*_0(w)$ Kummer carry via
`poly_neg_lc_base_carry_eventually` at exponent $3$. -/
@[category API, AMS 11]
private lemma aurifeuillian_member_P0_carry
    {M₀ p k D : ℕ} {Lf Mf Np P0 Yp : Polynomial ℤ}
    (hM₀_pos : 0 < M₀) (hp_pr : p.Prime) (hp_mod4 : p % 4 = 3) (hp_odd : Odd p)
    (hk_pos : 1 ≤ k) (hD_pos : 0 < D)
    (hAur_fac : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + 1) * Lf * Mf =
      Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1)
    (hN_aur : Polynomial.C (M₀ : ℤ) * Np =
      Polynomial.C (p : ℤ) * ((Polynomial.C (p : ℤ) * Yp ^ 2 + 1) * Lf.comp Yp * Mf.comp Yp))
    (hP0_eq : Polynomial.C ((M₀ * D : ℕ) : ℤ) * P0 = Polynomial.C (p : ℤ) * Yp ^ 2 + 1)
    (hP0_deg : P0.natDegree = 2 * k) (hP0_lc : 0 < P0.leadingCoeff) :
    ∃ W_p0 : ℕ, ∀ w ≥ W_p0,
      (P0.eval (w : ℤ)).natAbs.Prime → 0 < (Np.eval (w : ℤ)).natAbs →
      1 ≤ padicValNat (P0.eval (w : ℤ)).natAbs (Nat.centralBinom (Np.eval (w : ℤ)).natAbs) := by
  let U_j : Polynomial ℤ := Polynomial.C (p : ℤ) * Yp ^ 2 + 1
  have hU_j_eq : U_j = Polynomial.C ((M₀ * D : ℕ) : ℤ) * P0 := hP0_eq.symm
  have hU_j_lc : 0 < U_j.leadingCoeff := by
    rw [hU_j_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact mul_pos (by exact_mod_cast Nat.mul_pos hM₀_pos hD_pos) hP0_lc
  have hU_j_deg : 1 ≤ U_j.natDegree := by
    rw [hU_j_eq, Polynomial.natDegree_C_mul (by exact_mod_cast (mul_ne_zero hM₀_pos.ne' hD_pos.ne')),
      hP0_deg]
    omega
  obtain ⟨H3, hH3_eq, hH3_lc⟩ := odd_pow_sub_one_add_one_decomp (by omega) hp_odd U_j
  let A_p0 : Polynomial ℤ := Polynomial.C ((p : ℤ) * (M₀ : ℤ) ^ 2 * (D : ℤ) ^ 3) * H3
  let R_p0 : Polynomial ℤ :=
    Polynomial.C ((p : ℤ) ^ 2 * (D : ℤ)) * P0 -
      Polynomial.C ((p : ℤ) * (M₀ : ℤ) * (D : ℤ) ^ 2 * ((p.choose 2 : ℕ) : ℤ)) * P0 ^ 2
  have hN_p0_eq : Np = A_p0 * P0 ^ 3 + R_p0 := by
    apply mul_left_cancel₀ (a := Polynomial.C (M₀ : ℤ))
      (Polynomial.C_ne_zero.mpr (by exact_mod_cast hM₀_pos.ne' : (M₀ : ℤ) ≠ 0))
    have h1 : Polynomial.C (M₀ : ℤ) * Np = Polynomial.C (p : ℤ) * ((U_j - 1) ^ p + 1) := by
      rw [hN_aur]
      have hcomp := congrArg (fun f : Polynomial ℤ => f.comp Yp) hAur_fac
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.C_comp,
        Polynomial.X_comp, Polynomial.one_comp] at hcomp
      rw [hcomp]
      congr 1
      simp only [U_j, add_sub_cancel_right, mul_pow, ← map_pow, ← pow_mul, mul_comm 2 p]
    rw [h1, hH3_eq, hU_j_eq]
    simp only [A_p0, R_p0, Nat.cast_mul, map_mul, map_pow, map_natCast]
    ring
  have hA_p0_lc : 0 < A_p0.leadingCoeff := by
    simp only [A_p0]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact mul_pos (mul_pos (mul_pos (by exact_mod_cast hp_pr.pos)
      (pow_pos (by exact_mod_cast hM₀_pos) 2)) (pow_pos (by exact_mod_cast hD_pos) 3))
      (hH3_lc hU_j_lc hU_j_deg)
  have hch2_pos : 0 < p.choose 2 := by
    rw [Nat.choose_two_right]
    have hp3 : 3 ≤ p := by omega
    have : 2 ≤ p * (p - 1) := le_trans (by norm_num : 2 ≤ 3 * 2) (Nat.mul_le_mul hp3 (by omega))
    omega
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pr.pos
  have hMZ_pos : (0 : ℤ) < (M₀ : ℤ) := by exact_mod_cast hM₀_pos
  have hDZ_pos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
  have hchZ_pos : (0 : ℤ) < ((p.choose 2 : ℕ) : ℤ) := by exact_mod_cast hch2_pos
  have hc_pos : (0 : ℤ) < (p : ℤ) * (M₀ : ℤ) * (D : ℤ) ^ 2 * ((p.choose 2 : ℕ) : ℤ) := by positivity
  have hdeg2 : (Polynomial.C ((p : ℤ) * (M₀ : ℤ) * (D : ℤ) ^ 2 * ((p.choose 2 : ℕ) : ℤ)) * P0 ^ 2).natDegree =
      2 * P0.natDegree := by
    rw [Polynomial.natDegree_C_mul hc_pos.ne', Polynomial.natDegree_pow' (pow_pos hP0_lc 2).ne']
  have hdeg1 : (Polynomial.C ((p : ℤ) ^ 2 * (D : ℤ)) * P0).natDegree = P0.natDegree :=
    Polynomial.natDegree_C_mul (by positivity)
  have hP0_dpos : 1 ≤ P0.natDegree := by rw [hP0_deg]; omega
  have hR_p0_deg : R_p0.natDegree < 3 * P0.natDegree := by
    simp only [R_p0]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by
      rw [Polynomial.natDegree_neg, hdeg2, hdeg1]; omega), Polynomial.natDegree_neg, hdeg2]
    omega
  have hR_p0_lc : R_p0.leadingCoeff < 0 := by
    simp only [R_p0]
    rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt'
      (Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_neg, hdeg2, hdeg1]; omega)),
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_pow]
    have := mul_pos hc_pos (pow_pos hP0_lc 2)
    linarith
  obtain ⟨W_p0, hW_p0⟩ := poly_neg_lc_base_carry_eventually Np P0 A_p0 R_p0 3
    (by norm_num) hP0_lc hA_p0_lc hR_p0_lc hR_p0_deg hN_p0_eq
  refine ⟨W_p0, fun w hw hq0_pr hN_pos => ?_⟩
  obtain ⟨_, _, a_band, hlo, hhi⟩ := hW_p0 w hw
  exact one_le_padicValNat_centralBinom_of_safe_band' hq0_pr hN_pos (by norm_num) hlo hhi

/-- Helper (b) for a single member of the Aurifeuillian run: base-$L_p(Y(w))$ and base-$M_p(Y(w))$
Kummer carries via `poly_frac_quot_base_carry_eventually`, plus eventual pairwise distinctness and
lower bounds $> p + M_0 + D$ for the three polynomial factors. -/
@[category API, AMS 11]
private lemma aurifeuillian_member_LM_carries
    {M₀ y a uL uM Q r₀ p k A D : ℕ} {Lf Mf Np P0 Yp : Polynomial ℤ}
    (h8_M₀ : 8 ∣ M₀)
    (huL_lo : M₀ < 2 * uL) (huL_hi : uL < M₀)
    (huL_dvd : (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 + 2 * (a : ℤ) * (y : ℤ) +
      (2 * (a : ℤ) + 1)) - (uL : ℤ)))
    (huM_lo : M₀ < 2 * uM) (huM_hi : uM < M₀)
    (huM_dvd : (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 - 2 * (a : ℤ) * (y : ℤ) +
      (2 * (a : ℤ) + 1)) - (uM : ℤ)))
    (hM₀_pos : 0 < M₀) (hM₀_dvd_Q : M₀ ∣ Q)
    (hp_pr : p.Prime) (hp_gt_M₀ : M₀ < p) (hp_mod_a : p ≡ a [MOD M₀])
    (hk_pos : 1 ≤ k) (hr₀_Y : A * r₀ ^ k ≡ y [MOD M₀])
    (hAur_fac : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + 1) * Lf * Mf =
      Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1)
    (hAur_QL : ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
      (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
        Polynomial.C (2 * (p : ℤ) + 1)) * Lf ^ 2).natDegree < 2 * (p - 1))
    (hAur_QM : ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
      (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
        Polynomial.C (2 * (p : ℤ) + 1)) * Mf ^ 2).natDegree < 2 * (p - 1))
    (hY_deg : Yp.natDegree = k) (hY_lc : 0 < Yp.leadingCoeff)
    (hY_eval : ∀ w : ℕ, Yp.eval (w : ℤ) = ((A * (Q * w + r₀) ^ k : ℕ) : ℤ))
    (hN_aur : Polynomial.C (M₀ : ℤ) * Np =
      Polynomial.C (p : ℤ) * ((Polynomial.C (p : ℤ) * Yp ^ 2 + 1) * Lf.comp Yp * Mf.comp Yp))
    (hP0_deg : P0.natDegree = 2 * k) (hP0_lc : 0 < P0.leadingCoeff)
    (hL_lc : 0 < (Lf.comp Yp).leadingCoeff) (hM_lc : 0 < (Mf.comp Yp).leadingCoeff)
    (hL_deg : (Lf.comp Yp).natDegree = (p - 1) * k)
    (hM_deg : (Mf.comp Yp).natDegree = (p - 1) * k) :
    ∃ W_LM : ℕ, ∀ w ≥ W_LM,
      (((Lf.comp Yp).eval (w : ℤ)).natAbs.Prime →
        1 ≤ padicValNat ((Lf.comp Yp).eval (w : ℤ)).natAbs (Nat.centralBinom (Np.eval (w : ℤ)).natAbs)) ∧
      (((Mf.comp Yp).eval (w : ℤ)).natAbs.Prime →
        1 ≤ padicValNat ((Mf.comp Yp).eval (w : ℤ)).natAbs (Nat.centralBinom (Np.eval (w : ℤ)).natAbs)) ∧
      (P0.eval (w : ℤ)).natAbs ≠ ((Lf.comp Yp).eval (w : ℤ)).natAbs ∧
      (P0.eval (w : ℤ)).natAbs ≠ ((Mf.comp Yp).eval (w : ℤ)).natAbs ∧
      ((Lf.comp Yp).eval (w : ℤ)).natAbs ≠ ((Mf.comp Yp).eval (w : ℤ)).natAbs ∧
      p + M₀ + D < (P0.eval (w : ℤ)).natAbs ∧
      p + M₀ + D < ((Lf.comp Yp).eval (w : ℤ)).natAbs ∧
      p + M₀ + D < ((Mf.comp Yp).eval (w : ℤ)).natAbs := by
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pr.pos
  let QL_y : Polynomial ℤ :=
    Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
      Polynomial.C (2 * (p : ℤ) + 1)
  let QM_y : Polynomial ℤ :=
    Polynomial.C (p : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
      Polynomial.C (2 * (p : ℤ) + 1)
  let RL_y : Polynomial ℤ :=
    (Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) - QL_y * Lf ^ 2
  let RM_y : Polynomial ℤ :=
    (Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) - QM_y * Mf ^ 2
  have hQL_lc : 0 < (Polynomial.C (p : ℤ) * QL_y.comp Yp).leadingCoeff := by
    have hQL_deg : QL_y.natDegree = 2 ∧ QL_y.leadingCoeff = (p : ℤ) := by
      have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      have hd2 : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul hpne, Polynomial.natDegree_X_pow]
      have hd1 : (Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
          Polynomial.C (2 * (p : ℤ) + 1)).natDegree < 2 := by
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (by omega)]; norm_num
      have hrew : QL_y = Polynomial.C (p : ℤ) * Polynomial.X ^ 2 +
          (Polynomial.C (2 * (p : ℤ)) * Polynomial.X + Polynomial.C (2 * (p : ℤ) + 1)) := by
        simp only [QL_y]; ring
      rw [hrew]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hd2]; exact hd1), hd2]
      · rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree (by rw [hd2]; exact hd1)),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow, mul_one]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hY_deg]; omega), hQL_deg.2]
    exact mul_pos hpZ_pos (mul_pos hpZ_pos (pow_pos hY_lc _))
  have hQM_lc : 0 < (Polynomial.C (p : ℤ) * QM_y.comp Yp).leadingCoeff := by
    have hQM_deg : QM_y.natDegree = 2 ∧ QM_y.leadingCoeff = (p : ℤ) := by
      have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      have hd2 : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul hpne, Polynomial.natDegree_X_pow]
      have hd1 : (-Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
          Polynomial.C (2 * (p : ℤ) + 1)).natDegree < 2 := by
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
        rw [Polynomial.natDegree_C, neg_mul, Polynomial.natDegree_neg,
          Polynomial.natDegree_C_mul_X _ (by omega)]; norm_num
      have hrew : QM_y = Polynomial.C (p : ℤ) * Polynomial.X ^ 2 +
          (-Polynomial.C (2 * (p : ℤ)) * Polynomial.X + Polynomial.C (2 * (p : ℤ) + 1)) := by
        simp only [QM_y]; ring
      rw [hrew]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hd2]; exact hd1), hd2]
      · rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree (by rw [hd2]; exact hd1)),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow, mul_one]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hY_deg]; omega), hQM_deg.2]
    exact mul_pos hpZ_pos (mul_pos hpZ_pos (pow_pos hY_lc _))
  have hY_mod_y : ∀ w : ℕ, Yp.eval (w : ℤ) ≡ (y : ℤ) [ZMOD (M₀ : ℤ)] := by
    intro w
    have hQw : Q * w + r₀ ≡ r₀ [MOD M₀] := by
      obtain ⟨t, ht⟩ := hM₀_dvd_Q
      show (Q * w + r₀) % M₀ = r₀ % M₀
      rw [ht, mul_assoc, Nat.mul_add_mod_self_left]
    have hnat : A * (Q * w + r₀) ^ k ≡ y [MOD M₀] := ((hQw.pow k).mul_left A).trans hr₀_Y
    rw [hY_eval w]
    exact Int.natCast_modEq_iff.mpr hnat
  have hp_mod_a_Z : (p : ℤ) ≡ (a : ℤ) [ZMOD (M₀ : ℤ)] := Int.natCast_modEq_iff.mpr hp_mod_a
  have hcomp_fac : (Polynomial.C (p : ℤ) * Yp ^ 2 + 1) * Lf.comp Yp * Mf.comp Yp =
      Polynomial.C ((p : ℤ) ^ p) * Yp ^ (2 * p) + 1 := by
    have hcomp := congrArg (fun f : Polynomial ℤ => f.comp Yp) hAur_fac
    simpa only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.one_comp] using hcomp
  have hQL_eq : Polynomial.C (M₀ : ℤ) * Np =
      (Polynomial.C (p : ℤ) * QL_y.comp Yp) * (Lf.comp Yp) ^ 2 + Polynomial.C (p : ℤ) * RL_y.comp Yp := by
    have h1 : Polynomial.C ((p : ℤ) ^ p) * Yp ^ (2 * p) + 1 =
        QL_y.comp Yp * (Lf.comp Yp) ^ 2 + RL_y.comp Yp := by
      have h0 : Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1 = QL_y * Lf ^ 2 + RL_y := by
        simp only [RL_y]; ring
      have hc := congrArg (fun f : Polynomial ℤ => f.comp Yp) h0
      simpa only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp] using hc
    rw [hN_aur, hcomp_fac, h1]; ring
  have hQM_eq : Polynomial.C (M₀ : ℤ) * Np =
      (Polynomial.C (p : ℤ) * QM_y.comp Yp) * (Mf.comp Yp) ^ 2 + Polynomial.C (p : ℤ) * RM_y.comp Yp := by
    have h1 : Polynomial.C ((p : ℤ) ^ p) * Yp ^ (2 * p) + 1 =
        QM_y.comp Yp * (Mf.comp Yp) ^ 2 + RM_y.comp Yp := by
      have h0 : Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1 = QM_y * Mf ^ 2 + RM_y := by
        simp only [RM_y]; ring
      have hc := congrArg (fun f : Polynomial ℤ => f.comp Yp) h0
      simpa only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp] using hc
    rw [hN_aur, hcomp_fac, h1]; ring
  have hRL_deg : (Polynomial.C (p : ℤ) * RL_y.comp Yp).natDegree < 2 * (Lf.comp Yp).natDegree := by
    rw [Polynomial.natDegree_C_mul (by exact_mod_cast hp_pr.ne_zero), Polynomial.natDegree_comp,
      hY_deg, hL_deg]
    have h2 := Nat.mul_lt_mul_of_pos_right hAur_QL hk_pos
    linarith
  have hRM_deg : (Polynomial.C (p : ℤ) * RM_y.comp Yp).natDegree < 2 * (Mf.comp Yp).natDegree := by
    rw [Polynomial.natDegree_C_mul (by exact_mod_cast hp_pr.ne_zero), Polynomial.natDegree_comp,
      hY_deg, hM_deg]
    have h2 := Nat.mul_lt_mul_of_pos_right hAur_QM hk_pos
    linarith
  obtain ⟨W_L, hW_L⟩ := poly_frac_quot_base_carry_eventually Np (Lf.comp Yp)
    (Polynomial.C (p : ℤ) * QL_y.comp Yp) (Polynomial.C (p : ℤ) * RL_y.comp Yp) M₀ uL
    hM₀_pos huL_lo huL_hi hL_lc hQL_lc hRL_deg hQL_eq (fun w => by
      have hY := hY_mod_y w
      have hmod : (Polynomial.C (p : ℤ) * QL_y.comp Yp).eval (w : ℤ) ≡ (uL : ℤ) [ZMOD (M₀ : ℤ)] := by
        simp only [QL_y, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (p : ℤ) * ((p : ℤ) * Yp.eval (w : ℤ) ^ 2 +
            2 * (p : ℤ) * Yp.eval (w : ℤ) + (2 * (p : ℤ) + 1)) ≡
            (a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 + 2 * (a : ℤ) * (y : ℤ) + (2 * (a : ℤ) + 1)) [ZMOD (M₀ : ℤ)] :=
          hp_mod_a_Z.mul (((hp_mod_a_Z.mul (hY.pow 2)).add ((hp_mod_a_Z.mul_left 2).mul hY)).add
            ((hp_mod_a_Z.mul_left 2).add_right 1))
        exact h1.trans (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr huL_dvd))
      rw [hmod, Int.emod_eq_of_lt (Int.natCast_nonneg uL) (by exact_mod_cast huL_hi)])
  obtain ⟨W_M, hW_M⟩ := poly_frac_quot_base_carry_eventually Np (Mf.comp Yp)
    (Polynomial.C (p : ℤ) * QM_y.comp Yp) (Polynomial.C (p : ℤ) * RM_y.comp Yp) M₀ uM
    hM₀_pos huM_lo huM_hi hM_lc hQM_lc hRM_deg hQM_eq (fun w => by
      have hY := hY_mod_y w
      have hmod : (Polynomial.C (p : ℤ) * QM_y.comp Yp).eval (w : ℤ) ≡ (uM : ℤ) [ZMOD (M₀ : ℤ)] := by
        simp only [QM_y, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : (p : ℤ) * ((p : ℤ) * Yp.eval (w : ℤ) ^ 2 -
            2 * (p : ℤ) * Yp.eval (w : ℤ) + (2 * (p : ℤ) + 1)) ≡
            (a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 - 2 * (a : ℤ) * (y : ℤ) + (2 * (a : ℤ) + 1)) [ZMOD (M₀ : ℤ)] :=
          hp_mod_a_Z.mul (((hp_mod_a_Z.mul (hY.pow 2)).sub ((hp_mod_a_Z.mul_left 2).mul hY)).add
            ((hp_mod_a_Z.mul_left 2).add_right 1))
        exact h1.trans (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr huM_dvd))
      rw [hmod, Int.emod_eq_of_lt (Int.natCast_nonneg uM) (by exact_mod_cast huM_hi)])
  have hp_sub1_ge4 : 4 ≤ p - 1 := by have := Nat.le_of_dvd hM₀_pos h8_M₀; omega
  have hP0_ne_L : P0 ≠ Lf.comp Yp := by
    intro heq
    have hd := congrArg Polynomial.natDegree heq
    rw [hP0_deg, hL_deg] at hd
    have hlt : 2 * k < (p - 1) * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
    omega
  have hP0_ne_M : P0 ≠ Mf.comp Yp := by
    intro heq
    have hd := congrArg Polynomial.natDegree heq
    rw [hP0_deg, hM_deg] at hd
    have hlt : 2 * k < (p - 1) * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
    omega
  have hL_ne_M : Lf.comp Yp ≠ Mf.comp Yp := by
    intro heq
    have hdiff_deg : ((Polynomial.C (p : ℤ) * (QL_y - QM_y).comp Yp) * (Lf.comp Yp) ^ 2).natDegree <
        2 * (Lf.comp Yp).natDegree := by
      have hsub : (Polynomial.C (p : ℤ) * (QL_y - QM_y).comp Yp) * (Lf.comp Yp) ^ 2 =
          Polynomial.C (p : ℤ) * RM_y.comp Yp - Polynomial.C (p : ℤ) * RL_y.comp Yp := by
        rw [Polynomial.sub_comp, mul_sub, sub_mul]
        rw [← heq] at hQM_eq
        linear_combination hQM_eq - hQL_eq
      rw [hsub, sub_eq_add_neg]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      rw [Polynomial.natDegree_neg, max_lt_iff]
      exact ⟨by rwa [← heq] at hRM_deg, hRL_deg⟩
    have hQL_sub_QM : QL_y - QM_y = Polynomial.C (4 * (p : ℤ)) * Polynomial.X := by
      simp only [QL_y, QM_y, map_mul, map_ofNat]; ring
    have hlhs_deg : ((Polynomial.C (p : ℤ) * (QL_y - QM_y).comp Yp) * (Lf.comp Yp) ^ 2).natDegree =
        k + 2 * (Lf.comp Yp).natDegree := by
      rw [hQL_sub_QM, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul]
      have hc_ne : (p : ℤ) * (4 * (p : ℤ)) ≠ 0 := by positivity
      have h1_ne : Polynomial.C ((p : ℤ) * (4 * (p : ℤ))) * Yp ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (Polynomial.leadingCoeff_ne_zero.mp hY_lc.ne')
      have h2_ne : (Lf.comp Yp) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mp hL_lc.ne')
      rw [Polynomial.natDegree_mul h1_ne h2_ne, Polynomial.natDegree_C_mul hc_ne, hY_deg,
        Polynomial.natDegree_pow' (pow_pos hL_lc 2).ne']
    omega
  obtain ⟨W_d1, hW_d1⟩ := distinct_irred_polys_eventually_ne_eval' hP0_lc hL_lc hP0_ne_L
  obtain ⟨W_d2, hW_d2⟩ := distinct_irred_polys_eventually_ne_eval' hP0_lc hM_lc hP0_ne_M
  obtain ⟨W_d3, hW_d3⟩ := distinct_irred_polys_eventually_ne_eval' hL_lc hM_lc hL_ne_M
  let B_big : ℕ := p + M₀ + D
  have hbig_ev : ∀ P : Polynomial ℤ, 0 < P.leadingCoeff → 1 ≤ P.natDegree →
      ∃ W : ℕ, ∀ w ≥ W, B_big < (P.eval (w : ℤ)).natAbs := by
    intro P hPlc hPdeg
    have hsub_lc : 0 < (P - Polynomial.C (B_big : ℤ)).leadingCoeff := by
      rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt'
        (Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]; omega))]
      exact hPlc
    obtain ⟨W, hW⟩ := eval_int_pos_eventually'' _ hsub_lc
    exact ⟨W, fun w hw => by
      have := hW w hw; simp only [Polynomial.eval_sub, Polynomial.eval_C] at this; omega⟩
  obtain ⟨W_b1, hW_b1⟩ := hbig_ev P0 hP0_lc (by rw [hP0_deg]; omega)
  obtain ⟨W_b2, hW_b2⟩ := hbig_ev (Lf.comp Yp) hL_lc (by rw [hL_deg]; exact Nat.mul_pos (by omega) hk_pos)
  obtain ⟨W_b3, hW_b3⟩ := hbig_ev (Mf.comp Yp) hM_lc (by rw [hM_deg]; exact Nat.mul_pos (by omega) hk_pos)
  refine ⟨max (max (max W_L W_M) (max W_d1 W_d2)) (max (max W_d3 W_b1) (max W_b2 W_b3)), fun w hw => ?_⟩
  exact ⟨(hW_L w (by omega)).2.2, (hW_M w (by omega)).2.2,
    hW_d1 w (by omega), hW_d2 w (by omega), hW_d3 w (by omega),
    hW_b1 w (by omega), hW_b2 w (by omega), hW_b3 w (by omega)⟩

/-- Helper (c): for a single member $j$ of the Aurifeuillian Balog–Wooley run, all four prime types
($r \mid M_0$, $p$, $P^*_0(w)$, $L_p(Y(w))$, $M_p(Y(w))$) clear their Kummer carries for all
sufficiently large $w$ at which the 3 polynomial factors are prime. -/
@[category API, AMS 11]
private lemma aurifeuillian_member_eventually_mem_A
    {M₀ y a uL uM K G C Q r₀ p k A D jval : ℕ}
    {Lf Mf Np P0 Yp : Polynomial ℤ}
    (h8_M₀ : 8 ∣ M₀) (hy5 : 5 ≤ y) (hM₀_gt : 4 * y ^ 4 < M₀)
    (ha_mod : (a * y ^ 2 + 1) % M₀ = 0)
    (huL_lo : M₀ < 2 * uL) (huL_hi : uL < M₀)
    (huL_dvd : (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 + 2 * (a : ℤ) * (y : ℤ) +
      (2 * (a : ℤ) + 1)) - (uL : ℤ)))
    (huM_lo : M₀ < 2 * uM) (huM_hi : uM < M₀)
    (huM_dvd : (M₀ : ℤ) ∣ ((a : ℤ) * ((a : ℤ) * (y : ℤ) ^ 2 - 2 * (a : ℤ) * (y : ℤ) +
      (2 * (a : ℤ) + 1)) - (uM : ℤ)))
    (hM₀_pos : 0 < M₀) (hM₀_dvd_Q : M₀ ∣ Q)
    (hp_def : p = K + M₀ * jval) (hp_pr : p.Prime) (hp_gt_M₀ : M₀ < p)
    (hp_mod_a : p ≡ a [MOD M₀]) (hp_mod4 : p % 4 = 3) (hp_odd : Odd p)
    (hk_pos : 1 ≤ k) (hp3_dvd_C : p ^ 3 ∣ C) (hr₀_Y : A * r₀ ^ k ≡ y [MOD M₀])
    (hD_pos : 0 < D) (hD_primes : ∀ r : ℕ, r.Prime → r ∣ D → r ∣ M₀)
    (hM₀_dvd_num : ∀ w : ℕ, M₀ ∣ C * (Q * w + r₀) ^ (2 * G) + K)
    (hN0_ge : ∀ w : ℕ, 1 ≤ (C * (Q * w + r₀) ^ (2 * G) + K) / M₀)
    (hsmall_carry : ∀ (w r : ℕ), r.Prime → r ∣ M₀ →
      padicValNat r ((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + jval) ≤
        padicValNat r (Nat.centralBinom ((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + jval)))
    (hAur_fac : (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + 1) * Lf * Mf =
      Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1)
    (hAur_QL : ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
      (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 + Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
        Polynomial.C (2 * (p : ℤ) + 1)) * Lf ^ 2).natDegree < 2 * (p - 1))
    (hAur_QM : ((Polynomial.C ((p : ℤ) ^ p) * Polynomial.X ^ (2 * p) + 1) -
      (Polynomial.C (p : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * (p : ℤ)) * Polynomial.X +
        Polynomial.C (2 * (p : ℤ) + 1)) * Mf ^ 2).natDegree < 2 * (p - 1))
    (hY_deg : Yp.natDegree = k) (hY_lc : 0 < Yp.leadingCoeff)
    (hY_eval : ∀ w : ℕ, Yp.eval (w : ℤ) = ((A * (Q * w + r₀) ^ k : ℕ) : ℤ))
    (hN_poly_eval : ∀ w : ℕ, Np.eval (w : ℤ) = (((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + jval : ℕ) : ℤ))
    (hN_aur : Polynomial.C (M₀ : ℤ) * Np =
      Polynomial.C (p : ℤ) * ((Polynomial.C (p : ℤ) * Yp ^ 2 + 1) * Lf.comp Yp * Mf.comp Yp))
    (hP0_eq : Polynomial.C ((M₀ * D : ℕ) : ℤ) * P0 = Polynomial.C (p : ℤ) * Yp ^ 2 + 1)
    (hP0_deg : P0.natDegree = 2 * k) (hP0_lc : 0 < P0.leadingCoeff)
    (hL_lc : 0 < (Lf.comp Yp).leadingCoeff) (hM_lc : 0 < (Mf.comp Yp).leadingCoeff)
    (hL_deg : (Lf.comp Yp).natDegree = (p - 1) * k)
    (hM_deg : (Mf.comp Yp).natDegree = (p - 1) * k) :
    ∃ Wj : ℕ, ∀ w ≥ Wj,
      (∀ P ∈ [P0, Lf.comp Yp, Mf.comp Yp],
        0 < P.eval (w : ℤ) ∧ (P.eval (w : ℤ)).natAbs.Prime) →
      (C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + jval ∈ CentralBinomDvdSet := by
  obtain ⟨W_p0, hW_p0⟩ := aurifeuillian_member_P0_carry hM₀_pos hp_pr hp_mod4 hp_odd hk_pos
    hD_pos hAur_fac hN_aur hP0_eq hP0_deg hP0_lc
  obtain ⟨W_LM, hW_LM⟩ := aurifeuillian_member_LM_carries (D := D) h8_M₀ huL_lo huL_hi huL_dvd
    huM_lo huM_hi huM_dvd hM₀_pos hM₀_dvd_Q hp_pr hp_gt_M₀ hp_mod_a hk_pos hr₀_Y
    hAur_fac hAur_QL hAur_QM hY_deg hY_lc hY_eval hN_aur hP0_deg hP0_lc hL_lc hM_lc hL_deg hM_deg
  refine ⟨max W_p0 W_LM, fun w hw hpr_j => ?_⟩
  obtain ⟨hcarry_L, hcarry_M, hq_dist1, hq_dist2, hq_dist3, hq0_big, hqL_big, hqM_big⟩ :=
    hW_LM w (le_trans (le_max_right _ _) hw)
  set N_val : ℕ := (C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + jval
  have hN_pos : 0 < N_val := by have := hN0_ge w; omega
  have hN_eval : Np.eval (w : ℤ) = (N_val : ℤ) := hN_poly_eval w
  have hN_na : (Np.eval (w : ℤ)).natAbs = N_val := by rw [hN_eval, Int.natAbs_natCast]
  set q0 : ℕ := (P0.eval (w : ℤ)).natAbs
  set qL : ℕ := ((Lf.comp Yp).eval (w : ℤ)).natAbs
  set qM : ℕ := ((Mf.comp Yp).eval (w : ℤ)).natAbs
  have hq0_pr : q0.Prime := (hpr_j _ (by simp)).2
  have hqL_pr : qL.Prime := (hpr_j _ (by simp)).2
  have hqM_pr : qM.Prime := (hpr_j _ (by simp)).2
  have hN_fac : N_val = p * D * q0 * qL * qM := by
    have h1 := congrArg (Polynomial.eval (w : ℤ)) hN_aur
    have h2 := congrArg (Polynomial.eval (w : ℤ)) hP0_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1 h2
    rw [← h2, hN_eval] at h1
    have h3 : (M₀ : ℤ) * (N_val : ℤ) =
        (M₀ : ℤ) * ((p : ℤ) * (D : ℤ) * P0.eval (w : ℤ) *
          (Lf.comp Yp).eval (w : ℤ) * (Mf.comp Yp).eval (w : ℤ)) := by
      rw [h1]; push_cast; ring
    have h4 := mul_left_cancel₀ (by exact_mod_cast hM₀_pos.ne' : (M₀ : ℤ) ≠ 0) h3
    have h5 := congrArg Int.natAbs h4
    simpa [q0, qL, qM, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] using h5
  refine ⟨hN_pos, (centralBinomDvd_iff_padicVal_le' hN_pos).mpr ?_⟩
  intro r hr
  have : Fact r.Prime := ⟨hr⟩
  by_cases hrdvd : r ∣ N_val
  · by_cases hrM : r ∣ M₀
    · exact hsmall_carry w r hr hrM
    · have hr_ndvd_D : ¬ (r ∣ D) := fun hd => hrM (hD_primes r hr hd)
      have hr_cases : r = p ∨ r = q0 ∨ r = qL ∨ r = qM := by
        rw [hN_fac] at hrdvd
        rcases hr.dvd_mul.mp hrdvd with h1 | hqM_d
        · rcases hr.dvd_mul.mp h1 with h2 | hqL_d
          · rcases hr.dvd_mul.mp h2 with h3 | hq0_d
            · rcases hr.dvd_mul.mp h3 with hp_d | hD_d
              · left; exact (Nat.prime_dvd_prime_iff_eq hr hp_pr).mp hp_d
              · exact absurd hD_d hr_ndvd_D
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hr hq0_pr).mp hq0_d
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr hqL_pr).mp hqL_d
        · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hr hqM_pr).mp hqM_d
      have hv_fac : padicValNat r N_val =
          padicValNat r p + padicValNat r q0 + padicValNat r qL + padicValNat r qM := by
        rw [hN_fac,
          padicValNat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hp_pr.ne_zero hD_pos.ne') hq0_pr.ne_zero) hqL_pr.ne_zero) hqM_pr.ne_zero,
          padicValNat.mul (mul_ne_zero (mul_ne_zero hp_pr.ne_zero hD_pos.ne') hq0_pr.ne_zero) hqL_pr.ne_zero,
          padicValNat.mul (mul_ne_zero hp_pr.ne_zero hD_pos.ne') hq0_pr.ne_zero,
          padicValNat.mul hp_pr.ne_zero hD_pos.ne',
          padicValNat.eq_zero_of_not_dvd hr_ndvd_D, add_zero]
      have hv_diff : ∀ s : ℕ, s.Prime → r ≠ s → padicValNat r s = 0 := fun s hs hne =>
        padicValNat.eq_zero_of_not_dvd (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp hd))
      rcases hr_cases with rfl | rfl | rfl | rfl
      · have hv1 : padicValNat r N_val = 1 := by
          rw [hv_fac, padicValNat.self hp_pr.one_lt,
            hv_diff q0 hq0_pr (by omega), hv_diff qL hqL_pr (by omega), hv_diff qM hqM_pr (by omega)]
        rw [hv1]
        have hp_mod_y2 : (r * y ^ 2 + 1) % M₀ = 0 := by
          have h1 : r * y ^ 2 + 1 ≡ a * y ^ 2 + 1 [MOD M₀] :=
            (hp_mod_a.mul_right (y ^ 2)).add_right 1
          rw [h1, ha_mod]
        have hMN_mod : M₀ * N_val ≡ r [MOD r ^ 3] := by
          have hMN_eq : M₀ * N_val = C * (Q * w + r₀) ^ (2 * G) + r := by
            have h1 := Nat.mul_div_cancel' (hM₀_dvd_num w)
            simp only [N_val, mul_add]
            rw [hp_def]; omega
          obtain ⟨t, ht⟩ := hp3_dvd_C
          rw [hMN_eq, ht, mul_assoc]
          show (r ^ 3 * (t * (Q * w + r₀) ^ (2 * G)) + r) % r ^ 3 = r % r ^ 3
          rw [Nat.mul_add_mod_self_left]
        exact base_p_carry_of_mul_mod_cube hp_pr (by omega) hN_pos (by omega) hM₀_gt hp_mod_y2 hMN_mod
      · have hv1 : padicValNat q0 N_val = 1 := by
          rw [hv_fac, padicValNat.self hq0_pr.one_lt,
            hv_diff p hp_pr (by omega), hv_diff qL hqL_pr hq_dist1, hv_diff qM hqM_pr hq_dist2]
        rw [hv1]
        have hres := hW_p0 w (le_trans (le_max_left _ _) hw) hq0_pr (by rw [hN_na]; exact hN_pos)
        rwa [hN_na] at hres
      · have hv1 : padicValNat qL N_val = 1 := by
          rw [hv_fac, padicValNat.self hqL_pr.one_lt,
            hv_diff p hp_pr (by omega), hv_diff q0 hq0_pr hq_dist1.symm, hv_diff qM hqM_pr hq_dist3]
        rw [hv1]
        have hres := hcarry_L hqL_pr
        rwa [hN_na] at hres
      · have hv1 : padicValNat qM N_val = 1 := by
          rw [hv_fac, padicValNat.self hqM_pr.one_lt,
            hv_diff p hp_pr (by omega), hv_diff q0 hq0_pr hq_dist2.symm, hv_diff qL hqL_pr hq_dist3.symm]
        rw [hv1]
        have hres := hcarry_M hqM_pr
        rwa [hN_na] at hres
  · rw [padicValNat.eq_zero_of_not_dvd hrdvd]; exact Nat.zero_le _

/-- **Arbitrarily long consecutive runs in $\mathcal{A}$ with small-prime carry blocks from
Schinzel's Hypothesis H:** Assuming ONLY `SchinzelHypothesisH`, for every run length $L$ and
threshold $N_0$ there exist $N \ge N_0$ and $\beta \le 1$ such that:
1. $N + j \in \mathcal{A}$ for every $0 \le j < L$, and
2. for every $0 \le j < L$ and every prime $r \le L$,
   $2 L + 4 \le v_r\binom{2(N + j)}{N + j}$ and $v_r(N + j) = v_r(L + 1 + \beta + j)$. -/
@[category research solved, AMS 11 12]
theorem infinitely_many_runs_in_A_with_small_primes_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ L N₀ : ℕ, ∃ N ≥ N₀, ∃ β ≤ 1,
      (∀ j < L, N + j ∈ CentralBinomDvdSet) ∧
      (∀ j < L, ∀ r : ℕ, r.Prime → r ≤ L →
        2 * L + 4 ≤ padicValNat r (Nat.centralBinom (N + j)) ∧
        padicValNat r (N + j) = padicValNat r (L + 1 + β + j)) := by
  intro L N₀
  by_cases hL0 : L = 0
  · subst hL0; exact ⟨N₀, le_refl _, 0, by omega, fun j hj => by omega, fun j hj => by omega⟩
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
  -- Step 1: Choose modulus M₀, odd prime y ≥ 5, residue a ≡ 3 (mod 4), and uL, uM ∈ (M₀/2, M₀)
  obtain ⟨M₀, y, a, uL, uM, h8_M₀, hpr_dvd_M₀, hy5, _, hcop_y_M₀, hM₀_gt,
    _, _, ha_mod4, hcop_a_M₀, ha_mod, huL_lo, huL_hi, huL_dvd,
    huM_lo, huM_hi, huM_dvd⟩ := exists_aurifeuillian_modulus L
  have hM₀_pos : 0 < M₀ := by have : 1 ≤ y ^ 4 := one_le_pow₀ (by omega); omega
  -- Step 2: Construct AP of L primes p_j ≡ 3 (mod 4), Balog–Wooley exponents, and Hensel lift
  obtain ⟨K, G, C, Q, r₀, β, p_ap, k_exp, A_bw, D_bw,
    hp_def, hp_pr, hp_gt_M₀, hp_mod_a, hp_mod4, hp_inj, hp_ndvd_sub1,
    hG_pos, hC_pos, hQ_pos, hM₀_dvd_Q, hk_mul, hk_eq_erase, hk_odd, hA_pos, hC_eq_A,
    hp3_dvd_C, hv_A_other, hr₀_Y, hD_pos, hMD_dvd_Q, hQ_primes, hD_primes, hv_D,
    hM₀_dvd_num, hN0_ge, hβ_le1, hsmall_carry⟩ :=
    exists_aurifeuillian_bw_setup hH hL1 h8_M₀ hpr_dvd_M₀ hcop_y_M₀ hM₀_pos ha_mod4 hcop_a_M₀ ha_mod
  have hp_odd : ∀ j : Fin L, Odd (p_ap j) := fun j =>
    Nat.odd_iff.mpr (by have := hp_mod4 j; omega)
  have hk_pos : ∀ j : Fin L, 1 ≤ k_exp j := fun j => by obtain ⟨m, hm⟩ := hk_odd j; omega
  -- Step 3: Aurifeuillian factors (L_j, M_j) for each p_ap j
  have hAur_all : ∀ j : Fin L, ∃ L_p M_p : Polynomial ℤ,
      (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1) * L_p * M_p =
        Polynomial.C ((p_ap j : ℤ) ^ (p_ap j)) * Polynomial.X ^ (2 * p_ap j) + 1 ∧
      L_p.natDegree = p_ap j - 1 ∧ M_p.natDegree = p_ap j - 1 ∧
      L_p.leadingCoeff = (p_ap j : ℤ) ^ ((p_ap j - 1) / 2) ∧
      M_p.leadingCoeff = (p_ap j : ℤ) ^ ((p_ap j - 1) / 2) ∧
      M_p = L_p.comp (-Polynomial.X) ∧
      L_p.eval 0 ^ 2 = 1 ∧
      Irreducible (L_p.map (Int.castRingHom ℚ)) ∧
      Irreducible (M_p.map (Int.castRingHom ℚ)) ∧
      ((Polynomial.C ((p_ap j : ℤ) ^ (p_ap j)) * Polynomial.X ^ (2 * p_ap j) + 1) -
        (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + Polynomial.C (2 * (p_ap j : ℤ)) * Polynomial.X +
          Polynomial.C (2 * (p_ap j : ℤ) + 1)) * L_p ^ 2).natDegree < 2 * (p_ap j - 1) ∧
      ((Polynomial.C ((p_ap j : ℤ) ^ (p_ap j)) * Polynomial.X ^ (2 * p_ap j) + 1) -
        (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 - Polynomial.C (2 * (p_ap j : ℤ)) * Polynomial.X +
          Polynomial.C (2 * (p_ap j : ℤ) + 1)) * M_p ^ 2).natDegree < 2 * (p_ap j - 1) :=
    fun j => exists_aurifeuillian_factors (hp_pr j) (hp_mod4 j)
  choose L_fac M_fac hAur_spec using hAur_all
  -- Algebraic factorization of N_j and exact integer polynomial P*_{0,j}
  let linSub : Polynomial ℤ := Polynomial.C (Q : ℤ) * Polynomial.X + Polynomial.C (r₀ : ℤ)
  have hlin_deg : linSub.natDegree = 1 := by
    have hQne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have h1 := Polynomial.natDegree_C_mul_X (Q : ℤ) hQne
    have hlt : (Polynomial.C (r₀ : ℤ)).natDegree < (Polynomial.C (Q : ℤ) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    simp only [linSub]; rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
  have hlin_lc : linSub.leadingCoeff = (Q : ℤ) := by
    have hQne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have h1 := Polynomial.natDegree_C_mul_X (Q : ℤ) hQne
    have hlt : (Polynomial.C (r₀ : ℤ)).degree < (Polynomial.C (Q : ℤ) * Polynomial.X).degree :=
      Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_C, h1]; omega)
    simp only [linSub]; rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_C_mul_X]
  let Y_poly : Fin L → Polynomial ℤ := fun j => Polynomial.C (A_bw j : ℤ) * linSub ^ k_exp j
  have hY_deg : ∀ j : Fin L, (Y_poly j).natDegree = k_exp j := by
    intro j
    have hAne : (A_bw j : ℤ) ≠ 0 := by exact_mod_cast (hA_pos j).ne'
    have hQne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have hpow : (linSub ^ k_exp j).natDegree = k_exp j := by
      rw [Polynomial.natDegree_pow' (by rw [hlin_lc]; exact pow_ne_zero _ hQne), hlin_deg, mul_one]
    simp only [Y_poly]; rw [Polynomial.natDegree_C_mul hAne, hpow]
  have hY_lc : ∀ j : Fin L, 0 < (Y_poly j).leadingCoeff := by
    intro j
    simp only [Y_poly]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, hlin_lc]
    exact mul_pos (by exact_mod_cast hA_pos j) (pow_pos (by exact_mod_cast hQ_pos) _)
  -- Existence of N_poly j ∈ ℤ[w] with C M₀ * N_poly j = C C * linSub^(2*G) + C (p_ap j)
  have hN_poly_ex : ∀ j : Fin L, ∃ Np : Polynomial ℤ,
      Polynomial.C (M₀ : ℤ) * Np =
        Polynomial.C (C : ℤ) * linSub ^ (2 * G) + Polynomial.C (p_ap j : ℤ) := by
    intro j
    have hsub_dvd : Polynomial.C (Q : ℤ) ∣ linSub ^ (2 * G) - Polynomial.C ((r₀ : ℤ) ^ (2 * G)) := by
      have h1 : linSub - Polynomial.C (r₀ : ℤ) ∣ linSub ^ (2 * G) - Polynomial.C (r₀ : ℤ) ^ (2 * G) :=
        sub_dvd_pow_sub_pow _ _ _
      rw [map_pow]
      refine dvd_trans ?_ h1
      refine ⟨Polynomial.X, ?_⟩
      simp only [linSub]; ring
    obtain ⟨H, hH_eq⟩ := hsub_dvd
    have hconst_dvd : (M₀ : ℤ) ∣ (C : ℤ) * (r₀ : ℤ) ^ (2 * G) + (p_ap j : ℤ) := by
      have h0 : M₀ ∣ C * r₀ ^ (2 * G) + K := by simpa using hM₀_dvd_num 0
      have h1 : M₀ ∣ C * r₀ ^ (2 * G) + p_ap j := by
        rw [hp_def j, ← add_assoc]; exact dvd_add h0 (dvd_mul_right M₀ j.val)
      exact_mod_cast h1
    obtain ⟨c0, hc0⟩ := hconst_dvd
    obtain ⟨qM, hqM⟩ := hM₀_dvd_Q
    refine ⟨Polynomial.C (C : ℤ) * Polynomial.C (qM : ℤ) * H + Polynomial.C c0, ?_⟩
    have hlin_rew : linSub ^ (2 * G) = Polynomial.C ((r₀ : ℤ) ^ (2 * G)) + Polynomial.C (Q : ℤ) * H := by
      linear_combination hH_eq
    have hQ_cast : (Q : ℤ) = (M₀ : ℤ) * (qM : ℤ) := by exact_mod_cast hqM
    rw [hlin_rew, mul_add, mul_add, ← map_mul Polynomial.C (M₀ : ℤ) c0, ← hc0, hQ_cast]
    simp only [map_add, map_mul]
    ring
  choose N_poly hN_poly using hN_poly_ex
  have hN_poly_eval : ∀ (j : Fin L) (w : ℕ),
      (N_poly j).eval (w : ℤ) = (((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val : ℕ) : ℤ) := by
    intro j w
    have h1 := congrArg (Polynomial.eval (w : ℤ)) (hN_poly j)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
      linSub, Polynomial.eval_X] at h1
    have hM0_div : ((M₀ : ℤ) * (((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ : ℕ) : ℤ)) =
        ((C * (Q * w + r₀) ^ (2 * G) + K : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (hM₀_dvd_num w)
    have h2 : (M₀ : ℤ) * (N_poly j).eval (w : ℤ) =
        (M₀ : ℤ) * (((C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val : ℕ) : ℤ) := by
      rw [h1, hp_def j]
      push_cast at hM0_div ⊢
      linear_combination -hM0_div
    exact mul_left_cancel₀ (by exact_mod_cast hM₀_pos.ne' : (M₀ : ℤ) ≠ 0) h2
  -- Relate N_poly j to Aurifeuillian factorization
  have hN_aur : ∀ j : Fin L,
      Polynomial.C (M₀ : ℤ) * N_poly j =
        Polynomial.C (p_ap j : ℤ) *
          ((Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1) *
            (L_fac j).comp (Y_poly j) * (M_fac j).comp (Y_poly j)) := by
    intro j
    have h1 := congrArg (fun f : Polynomial ℤ => f.comp (Y_poly j)) (hAur_spec j).1
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.one_comp] at h1
    rw [h1, hN_poly j]
    have hY_pow : (Y_poly j) ^ (2 * p_ap j) =
        Polynomial.C ((A_bw j : ℤ) ^ (2 * p_ap j)) * linSub ^ (2 * G) := by
      simp only [Y_poly, mul_pow, ← map_pow, ← pow_mul]
      rw [show k_exp j * (2 * p_ap j) = 2 * (k_exp j * p_ap j) by ring, hk_mul j]
    rw [hY_pow, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    have hC_cast : ((p_ap j : ℤ) * (p_ap j : ℤ) ^ (p_ap j) * (A_bw j : ℤ) ^ (2 * p_ap j)) = (C : ℤ) := by
      rw [← pow_succ']
      exact_mod_cast hC_eq_A j
    rw [hC_cast]
  -- Exact divisibility of p_ap j * Y_poly j ^ 2 + 1 by M₀ * D_bw j in ℤ[w], and coprimality at w = 0
  have hLM_mod_U : ∀ j : Fin L, ∃ H_LM : Polynomial ℤ,
      L_fac j * M_fac j = Polynomial.C (p_ap j : ℤ) +
        (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1) * H_LM := by
    intro j
    let U : Polynomial ℤ := Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1
    obtain ⟨H3, hH3, _⟩ := odd_pow_sub_one_add_one_decomp (by have := hp_mod4 j; omega) (hp_odd j) U
    have hpow : (U - 1) ^ (p_ap j) + 1 =
        Polynomial.C ((p_ap j : ℤ) ^ (p_ap j)) * Polynomial.X ^ (2 * p_ap j) + 1 := by
      simp only [U, add_sub_cancel_right, mul_pow, ← map_pow, ← pow_mul, mul_comm 2 (p_ap j)]
    have hmul : U * (L_fac j * M_fac j) =
        U * (Polynomial.C (p_ap j : ℤ) + U * (H3 * U - Polynomial.C (((p_ap j).choose 2 : ℕ) : ℤ))) := by
      rw [← mul_assoc, (hAur_spec j).1, ← hpow, hH3]; ring
    have hU_ne : U ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp [U] at this
    exact ⟨H3 * U - Polynomial.C (((p_ap j).choose 2 : ℕ) : ℤ), mul_left_cancel₀ hU_ne hmul⟩
  have hP0_ex : ∀ j : Fin L, ∃ P0 : Polynomial ℤ,
      Polynomial.C ((M₀ * D_bw j : ℕ) : ℤ) * P0 = Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ M₀ → ¬ ((r : ℤ) ∣ P0.eval 0) := by
    intro j
    -- Step A: Show (M₀ * D_bw j) ∣ p_ap j * (A_bw j * r₀ ^ k_exp j)^2 + 1 and exact r-valuations
    set U0 : ℕ := p_ap j * (A_bw j * r₀ ^ k_exp j) ^ 2 + 1
    have hU0_pos : 0 < U0 := by positivity
    have hU0_eval : (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1).eval 0 = (U0 : ℤ) := by
      simp only [Y_poly, linSub, U0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      push_cast; ring
    have hM₀_dvd_U0 : M₀ ∣ U0 := by
      have h1 : p_ap j * (A_bw j * r₀ ^ k_exp j) ^ 2 + 1 ≡ a * y ^ 2 + 1 [MOD M₀] :=
        ((hp_mod_a j).mul ((hr₀_Y j).pow 2)).add_right 1
      exact Nat.dvd_of_mod_eq_zero (by rw [h1, ha_mod])
    have hv_U0 : ∀ r : ℕ, r.Prime → r ∣ M₀ →
        padicValNat r U0 = padicValNat r M₀ + padicValNat r (L + 1 + β + j.val) := by
      intro r hr_pr hr_M₀
      have : Fact r.Prime := ⟨hr_pr⟩
      have hfac0 := congrArg (Polynomial.eval 0) (hN_aur j)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp] at hfac0
      have hN0_ev := hN_poly_eval j 0
      simp only [Nat.cast_zero] at hN0_ev
      rw [hN0_ev, hU0_eval] at hfac0
      have hLM_ne0 : ((L_fac j).eval ((Y_poly j).eval 0) * (M_fac j).eval ((Y_poly j).eval 0)).natAbs ≠ 0 := by
        intro h0
        have h0' : (L_fac j).eval ((Y_poly j).eval 0) * (M_fac j).eval ((Y_poly j).eval 0) = 0 :=
          Int.natAbs_eq_zero.mp h0
        rw [mul_assoc, h0', mul_zero, mul_zero] at hfac0
        have hN_pos : 0 < (C * (Q * 0 + r₀) ^ (2 * G) + K) / M₀ + j.val := by
          have := hN0_ge 0; omega
        have : (0 : ℤ) < (M₀ : ℤ) * (((C * (Q * 0 + r₀) ^ (2 * G) + K) / M₀ + j.val : ℕ) : ℤ) :=
          mul_pos (by exact_mod_cast hM₀_pos) (by exact_mod_cast hN_pos)
        simp only [mul_zero] at this
        linarith
      have hr_ndvd_LM : ¬ (r ∣ ((L_fac j).eval ((Y_poly j).eval 0) * (M_fac j).eval ((Y_poly j).eval 0)).natAbs) := by
        intro hrd
        obtain ⟨H_LM, hH_LM⟩ := hLM_mod_U j
        set y0 : ℤ := (Y_poly j).eval 0
        have hev := congrArg (Polynomial.eval y0) hH_LM
        rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul] at hev
        have hU0_ev' : (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1).eval y0 = (U0 : ℤ) := by
          rw [← hU0_eval]
          simp [y0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hU0_ev'] at hev
        have hr_dvd_Z : (r : ℤ) ∣ (L_fac j).eval y0 * (M_fac j).eval y0 :=
          Int.natCast_dvd.mpr hrd
        have hr_dvd_U0 : (r : ℤ) ∣ (U0 : ℤ) := Int.ofNat_dvd.mpr (dvd_trans hr_M₀ hM₀_dvd_U0)
        rw [hev] at hr_dvd_Z
        have hr_pj : r ∣ p_ap j :=
          Int.ofNat_dvd.mp ((dvd_add_left (dvd_mul_of_dvd_left hr_dvd_U0 (H_LM.eval y0))).mp hr_dvd_Z)
        have hreq := (Nat.prime_dvd_prime_iff_eq hr_pr (hp_pr j)).mp hr_pj
        have := Nat.le_of_dvd hM₀_pos hr_M₀; have := hp_gt_M₀ j; omega
      have hr_ndvd_pj : ¬ (r ∣ p_ap j) := fun hd => by
        have hreq := (Nat.prime_dvd_prime_iff_eq hr_pr (hp_pr j)).mp hd
        have := Nat.le_of_dvd hM₀_pos hr_M₀; have := hp_gt_M₀ j; omega
      have hnat_eq : M₀ * ((C * (Q * 0 + r₀) ^ (2 * G) + K) / M₀ + j.val) =
          p_ap j * U0 * ((L_fac j).eval ((Y_poly j).eval 0) * (M_fac j).eval ((Y_poly j).eval 0)).natAbs := by
        have h1 := congrArg Int.natAbs hfac0
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          show (p_ap j : ℤ) * ((U0 : ℤ) * (L_fac j).eval ((Y_poly j).eval 0) *
              (M_fac j).eval ((Y_poly j).eval 0)) =
            ((p_ap j * U0 : ℕ) : ℤ) * ((L_fac j).eval ((Y_poly j).eval 0) *
              (M_fac j).eval ((Y_poly j).eval 0)) by push_cast; ring,
          Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact h1
      have hN0_pos : 0 < (C * (Q * 0 + r₀) ^ (2 * G) + K) / M₀ + j.val := by
        have := hN0_ge 0; omega
      have hv := congrArg (padicValNat r) hnat_eq
      rw [padicValNat.mul hM₀_pos.ne' hN0_pos.ne',
        padicValNat.mul (mul_ne_zero (hp_pr j).ne_zero hU0_pos.ne') hLM_ne0,
        padicValNat.mul (hp_pr j).ne_zero hU0_pos.ne',
        padicValNat.eq_zero_of_not_dvd hr_ndvd_pj,
        padicValNat.eq_zero_of_not_dvd hr_ndvd_LM, zero_add, add_zero,
        (hsmall_carry 0 j r hr_pr hr_M₀).2] at hv
      exact hv.symm
    have hMD_dvd_U0 : M₀ * D_bw j ∣ U0 := by
      rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hM₀_pos.ne' (hD_pos j).ne') hU0_pos.ne', Finsupp.le_def]
      intro r
      by_cases hr : r.Prime
      · have : Fact r.Prime := ⟨hr⟩
        rw [Nat.factorization_mul hM₀_pos.ne' (hD_pos j).ne', Finsupp.add_apply,
          Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr,
          hv_D j r hr]
        by_cases hrM : r ∣ M₀
        · simp only [hrM, ↓reduceIte, hv_U0 r hr hrM]; exact le_refl _
        · simp [hrM, padicValNat.eq_zero_of_not_dvd hrM]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
    -- Construct P0 ∈ ℤ[w] by dividing constant term U0 and non-constant terms (divisible by Q) by M₀ * D_bw j
    have hsub_dvd : Polynomial.C (Q : ℤ) ∣ linSub ^ (2 * k_exp j) - Polynomial.C ((r₀ : ℤ) ^ (2 * k_exp j)) := by
      have h1 : linSub - Polynomial.C (r₀ : ℤ) ∣
          linSub ^ (2 * k_exp j) - Polynomial.C (r₀ : ℤ) ^ (2 * k_exp j) :=
        sub_dvd_pow_sub_pow _ _ _
      rw [map_pow]
      exact dvd_trans ⟨Polynomial.X, by simp only [linSub]; ring⟩ h1
    obtain ⟨H, hH_eq⟩ := hsub_dvd
    obtain ⟨qMD, hqMD⟩ := hMD_dvd_Q j
    obtain ⟨u0_quot, hu0_quot⟩ := hMD_dvd_U0
    let P0 : Polynomial ℤ :=
      Polynomial.C ((p_ap j : ℤ) * (A_bw j : ℤ) ^ 2 * (qMD : ℤ)) * H + Polynomial.C (u0_quot : ℤ)
    have hP0_id : Polynomial.C ((M₀ * D_bw j : ℕ) : ℤ) * P0 =
        Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1 := by
      have hY2 : Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1 =
          Polynomial.C ((p_ap j : ℤ) * (A_bw j : ℤ) ^ 2) * linSub ^ (2 * k_exp j) + 1 := by
        simp only [Y_poly, mul_pow, ← map_pow, ← pow_mul, mul_comm (k_exp j) 2, ← mul_assoc, ← map_mul]
      have hlin_rew : linSub ^ (2 * k_exp j) =
          Polynomial.C ((r₀ : ℤ) ^ (2 * k_exp j)) + Polynomial.C (Q : ℤ) * H := by
        linear_combination hH_eq
      have hU0_cast : (U0 : ℤ) = ((M₀ * D_bw j : ℕ) : ℤ) * (u0_quot : ℤ) := by exact_mod_cast hu0_quot
      have hQ_cast : (Q : ℤ) = ((M₀ * D_bw j : ℕ) : ℤ) * (qMD : ℤ) := by exact_mod_cast hqMD
      have hU0_exp : (p_ap j : ℤ) * (A_bw j : ℤ) ^ 2 * (r₀ : ℤ) ^ (2 * k_exp j) + 1 = (U0 : ℤ) := by
        simp only [U0]; push_cast; rw [mul_pow, ← pow_mul, mul_comm (k_exp j) 2]; ring
      rw [hY2, hlin_rew]
      simp only [P0, mul_add, hQ_cast, map_mul]
      rw [← map_mul Polynomial.C ((M₀ * D_bw j : ℕ) : ℤ) (u0_quot : ℤ), ← hU0_cast, ← hU0_exp]
      simp only [map_add, map_mul, map_one]
      ring
    refine ⟨P0, hP0_id, ?_⟩
    intro r hr_pr hrM hrd
    have : Fact r.Prime := ⟨hr_pr⟩
    have hP0_0 : P0.eval 0 = (u0_quot : ℤ) := by
      have h0 := congrArg (Polynomial.eval 0) hP0_id
      rw [Polynomial.eval_mul, Polynomial.eval_C, hU0_eval] at h0
      have hU0_cast : (U0 : ℤ) = ((M₀ * D_bw j : ℕ) : ℤ) * (u0_quot : ℤ) := by exact_mod_cast hu0_quot
      rw [hU0_cast] at h0
      exact mul_left_cancel₀ (by exact_mod_cast (mul_ne_zero hM₀_pos.ne' (hD_pos j).ne')) h0
    rw [hP0_0] at hrd
    have hr_u0 : r ∣ u0_quot := Int.ofNat_dvd.mp hrd
    have hu0_pos : 0 < u0_quot := by
      by_contra h0; have : u0_quot = 0 := by omega
      rw [this, mul_zero] at hu0_quot; omega
    have hv1 : 1 ≤ padicValNat r u0_quot := one_le_padicValNat_of_dvd hu0_pos.ne' hr_u0
    have hv_eq := congrArg (padicValNat r) hu0_quot
    rw [hv_U0 r hr_pr hrM, padicValNat.mul (mul_ne_zero hM₀_pos.ne' (hD_pos j).ne') hu0_pos.ne',
      padicValNat.mul hM₀_pos.ne' (hD_pos j).ne', hv_D j r hr_pr, if_pos hrM] at hv_eq
    omega
  choose P0_fac hP0_eq hP0_cop using hP0_ex
  -- Step 8: Define the 3L polynomials and verify admissibility, irreducibility, positive LC
  let facs : Fin L → List (Polynomial ℤ) := fun j =>
    [P0_fac j, (L_fac j).comp (Y_poly j), (M_fac j).comp (Y_poly j)]
  let allFacs : List (Polynomial ℤ) := (List.finRange L).flatMap facs
  have hP0_deg : ∀ j : Fin L, (P0_fac j).natDegree = 2 * k_exp j := by
    intro j
    have hMD_ne : ((M₀ * D_bw j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (mul_ne_zero hM₀_pos.ne' (hD_pos j).ne')
    have h1 := congrArg Polynomial.natDegree (hP0_eq j)
    rw [Polynomial.natDegree_C_mul hMD_ne] at h1
    have hY2_deg : (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2).natDegree = 2 * k_exp j := by
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast (hp_pr j).ne_zero),
        Polynomial.natDegree_pow' (pow_pos (hY_lc j) 2).ne', hY_deg j]
    have hlt : (1 : Polynomial ℤ).natDegree < (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2).natDegree := by
      rw [Polynomial.natDegree_one, hY2_deg]; have := hk_pos j; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hY2_deg] at h1
    exact h1
  have hP0_lc : ∀ j : Fin L, 0 < (P0_fac j).leadingCoeff := by
    intro j
    have hMD_pos : (0 : ℤ) < ((M₀ * D_bw j : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hM₀_pos (hD_pos j)
    have h1 := congrArg Polynomial.leadingCoeff (hP0_eq j)
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
    have hY2_deg : (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2).natDegree = 2 * k_exp j := by
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast (hp_pr j).ne_zero),
        Polynomial.natDegree_pow' (pow_pos (hY_lc j) 2).ne', hY_deg j]
    have hlt : (1 : Polynomial ℤ).degree < (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2).degree :=
      Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_one, hY2_deg]; have := hk_pos j; omega)
    rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow] at h1
    have hpos : (0 : ℤ) < (p_ap j : ℤ) * (Y_poly j).leadingCoeff ^ 2 :=
      mul_pos (by exact_mod_cast (hp_pr j).pos) (pow_pos (hY_lc j) 2)
    exact pos_of_mul_pos_right (by rw [h1]; exact hpos) hMD_pos.le
  have hL_lc : ∀ j : Fin L, 0 < ((L_fac j).comp (Y_poly j)).leadingCoeff := by
    intro j
    rw [Polynomial.leadingCoeff_comp (by rw [hY_deg j]; have := hk_pos j; omega), (hAur_spec j).2.2.2.1]
    exact mul_pos (pow_pos (by exact_mod_cast (hp_pr j).pos) _) (pow_pos (hY_lc j) _)
  have hM_lc : ∀ j : Fin L, 0 < ((M_fac j).comp (Y_poly j)).leadingCoeff := by
    intro j
    rw [Polynomial.leadingCoeff_comp (by rw [hY_deg j]; have := hk_pos j; omega), (hAur_spec j).2.2.2.2.1]
    exact mul_pos (pow_pos (by exact_mod_cast (hp_pr j).pos) _) (pow_pos (hY_lc j) _)
  have hL_deg : ∀ j : Fin L, ((L_fac j).comp (Y_poly j)).natDegree = (p_ap j - 1) * k_exp j := by
    intro j; rw [Polynomial.natDegree_comp, (hAur_spec j).2.1, hY_deg j]
  have hM_deg : ∀ j : Fin L, ((M_fac j).comp (Y_poly j)).natDegree = (p_ap j - 1) * k_exp j := by
    intro j; rw [Polynomial.natDegree_comp, (hAur_spec j).2.2.1, hY_deg j]
  -- Admissibility of allFacs
  have hadm_all : ∀ r : ℕ, r.Prime →
      ∃ w : ℤ, ¬ ((r : ℤ) ∣ (allFacs.map (fun P => P.eval w)).prod) := by
    intro r hr
    have hprimeZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
    have hndvd_list : ∀ (w : ℤ), (∀ P ∈ allFacs, ¬ ((r : ℤ) ∣ P.eval w)) →
        ¬ ((r : ℤ) ∣ (allFacs.map (fun P => P.eval w)).prod) := by
      intro w hnot
      have hgen : ∀ l : List (Polynomial ℤ), (∀ P ∈ l, ¬ ((r : ℤ) ∣ P.eval w)) →
          ¬ ((r : ℤ) ∣ (l.map (fun P => P.eval w)).prod) := by
        intro l hl
        induction l with
        | nil => intro h; exact hr.not_dvd_one (Int.ofNat_dvd.mp h)
        | cons P tl ih =>
          intro h
          simp only [List.map_cons, List.prod_cons] at h
          rcases hprimeZ.dvd_or_dvd h with h1 | h2
          · exact hl P List.mem_cons_self h1
          · exact ih (fun Q hQ => hl Q (List.mem_cons_of_mem P hQ)) h2
      exact hgen allFacs hnot
    by_cases hrM : r ∣ M₀
    · refine ⟨0, hndvd_list 0 ?_⟩
      intro P hP
      rw [List.mem_flatMap] at hP
      obtain ⟨j, _, hPj⟩ := hP
      simp only [facs, List.mem_cons, List.not_mem_nil, or_false] at hPj
      rcases hPj with rfl | rfl | rfl
      · exact hP0_cop j r hr hrM
      · intro hrd
        obtain ⟨H_LM, hH_LM⟩ := hLM_mod_U j
        set y0 : ℤ := (Y_poly j).eval 0
        have hev := congrArg (Polynomial.eval y0) hH_LM
        rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul] at hev
        have hU0_dvd : (r : ℤ) ∣ (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1).eval y0 := by
          have h1 := congrArg (Polynomial.eval 0) (hP0_eq j)
          rw [Polynomial.eval_mul, Polynomial.eval_C] at h1
          have heq' : (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1).eval y0 =
              (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1).eval 0 := by
            simp [y0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [heq', ← h1]
          exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left hrM _)) _
        rw [Polynomial.eval_comp] at hrd
        have hprod_dvd : (r : ℤ) ∣ (L_fac j).eval y0 * (M_fac j).eval y0 :=
          dvd_mul_of_dvd_left hrd _
        rw [hev] at hprod_dvd
        have hr_pj : r ∣ p_ap j :=
          Int.ofNat_dvd.mp ((dvd_add_left (dvd_mul_of_dvd_left hU0_dvd (H_LM.eval y0))).mp hprod_dvd)
        have hreq := (Nat.prime_dvd_prime_iff_eq hr (hp_pr j)).mp hr_pj
        have := Nat.le_of_dvd hM₀_pos hrM; have := hp_gt_M₀ j; omega
      · intro hrd
        obtain ⟨H_LM, hH_LM⟩ := hLM_mod_U j
        set y0 : ℤ := (Y_poly j).eval 0
        have hev := congrArg (Polynomial.eval y0) hH_LM
        rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul] at hev
        have hU0_dvd : (r : ℤ) ∣ (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1).eval y0 := by
          have h1 := congrArg (Polynomial.eval 0) (hP0_eq j)
          rw [Polynomial.eval_mul, Polynomial.eval_C] at h1
          have heq' : (Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1).eval y0 =
              (Polynomial.C (p_ap j : ℤ) * (Y_poly j) ^ 2 + 1).eval 0 := by
            simp [y0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [heq', ← h1]
          exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left hrM _)) _
        rw [Polynomial.eval_comp] at hrd
        have hprod_dvd : (r : ℤ) ∣ (L_fac j).eval y0 * (M_fac j).eval y0 :=
          dvd_mul_of_dvd_right hrd _
        rw [hev] at hprod_dvd
        have hr_pj : r ∣ p_ap j :=
          Int.ofNat_dvd.mp ((dvd_add_left (dvd_mul_of_dvd_left hU0_dvd (H_LM.eval y0))).mp hprod_dvd)
        have hreq := (Nat.prime_dvd_prime_iff_eq hr (hp_pr j)).mp hr_pj
        have := Nat.le_of_dvd hM₀_pos hrM; have := hp_gt_M₀ j; omega
    · have hcop_Qr : Nat.Coprime Q r := by
        apply Nat.coprime_of_dvd
        intro q hq hqQ hqr
        have hqeq := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
        exact hrM (hQ_primes r hr (hqeq ▸ hqQ))
      have hbez : (1 : ℤ) = (Q : ℤ) * Nat.gcdA Q r + (r : ℤ) * Nat.gcdB Q r := by
        have := Nat.gcd_eq_gcd_ab Q r; rw [hcop_Qr.gcd_eq_one] at this; exact_mod_cast this
      let w : ℤ := -(r₀ : ℤ) * Nat.gcdA Q r
      have hlin_dvd : (r : ℤ) ∣ linSub.eval w := by
        simp only [linSub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, w]
        refine ⟨(r₀ : ℤ) * Nat.gcdB Q r, ?_⟩
        linear_combination (r₀ : ℤ) * hbez
      refine ⟨w, hndvd_list w ?_⟩
      intro P hP
      rw [List.mem_flatMap] at hP
      obtain ⟨j, _, hPj⟩ := hP
      have hYw : (r : ℤ) ∣ (Y_poly j).eval w := by
        simp only [Y_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        exact dvd_mul_of_dvd_right (dvd_pow hlin_dvd (by have := hk_pos j; omega)) _
      simp only [facs, List.mem_cons, List.not_mem_nil, or_false] at hPj
      rcases hPj with rfl | rfl | rfl
      · intro hrd
        have h1 := congrArg (Polynomial.eval w) (hP0_eq j)
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_one] at h1
        have hr_lhs : (r : ℤ) ∣ (p_ap j : ℤ) * (Y_poly j).eval w ^ 2 + 1 :=
          h1 ▸ dvd_mul_of_dvd_right hrd _
        have hr1 : (r : ℤ) ∣ 1 :=
          (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hYw (by norm_num)) _)).mp hr_lhs
        exact hr.not_dvd_one (Int.ofNat_dvd.mp hr1)
      · intro hrd
        rw [Polynomial.eval_comp] at hrd
        have hdiff : (r : ℤ) ∣ (L_fac j).eval ((Y_poly j).eval w) - (L_fac j).eval 0 := by
          have hsub : (Y_poly j).eval w - 0 ∣ (L_fac j).eval ((Y_poly j).eval w) - (L_fac j).eval 0 :=
            Polynomial.sub_dvd_eval_sub _ _ _
          rw [sub_zero] at hsub
          exact dvd_trans hYw hsub
        have hr0 : (r : ℤ) ∣ (L_fac j).eval 0 := by
          have : (L_fac j).eval 0 = (L_fac j).eval ((Y_poly j).eval w) -
              ((L_fac j).eval ((Y_poly j).eval w) - (L_fac j).eval 0) := by ring
          rw [this]; exact dvd_sub hrd hdiff
        have hr1 : (r : ℤ) ∣ 1 := by
          rw [← (hAur_spec j).2.2.2.2.2.2.1]; exact dvd_pow hr0 (by norm_num)
        exact hr.not_dvd_one (Int.ofNat_dvd.mp hr1)
      · intro hrd
        rw [Polynomial.eval_comp] at hrd
        have hdiff : (r : ℤ) ∣ (M_fac j).eval ((Y_poly j).eval w) - (M_fac j).eval 0 := by
          have hsub : (Y_poly j).eval w - 0 ∣ (M_fac j).eval ((Y_poly j).eval w) - (M_fac j).eval 0 :=
            Polynomial.sub_dvd_eval_sub _ _ _
          rw [sub_zero] at hsub
          exact dvd_trans hYw hsub
        have hr0 : (r : ℤ) ∣ (M_fac j).eval 0 := by
          have : (M_fac j).eval 0 = (M_fac j).eval ((Y_poly j).eval w) -
              ((M_fac j).eval ((Y_poly j).eval w) - (M_fac j).eval 0) := by ring
          rw [this]; exact dvd_sub hrd hdiff
        have hM0_eq : (M_fac j).eval 0 = (L_fac j).eval 0 := by
          rw [(hAur_spec j).2.2.2.2.2.1, Polynomial.eval_comp]; simp
        have hr1 : (r : ℤ) ∣ 1 := by
          rw [← (hAur_spec j).2.2.2.2.2.2.1, ← hM0_eq]; exact dvd_pow hr0 (by norm_num)
        exact hr.not_dvd_one (Int.ofNat_dvd.mp hr1)
  -- Irreducibility and positive LC of every P ∈ allFacs
  have hirr_all : ∀ P ∈ allFacs, Irreducible P ∧ 0 < P.leadingCoeff := by
    intro P hP
    have hprim : P.IsPrimitive := by
      apply isPrimitive_of_no_fixed_prime_divisor'
      intro r hr
      obtain ⟨w, hw⟩ := hadm_all r hr
      exact ⟨w, fun hdiv => hw (dvd_trans hdiv (List.dvd_prod (List.mem_map.mpr ⟨P, hP, rfl⟩)))⟩
    rw [List.mem_flatMap] at hP
    obtain ⟨j, _, hPj⟩ := hP
    have hr_cond_j : ∀ r : ℕ, r.Prime → r ∣ k_exp j →
        r ≠ p_ap j ∧ ¬ (r ∣ p_ap j - 1) ∧ ¬ (r ∣ padicValNat r (A_bw j)) := by
      intro r hr hrk
      rw [hk_eq_erase j] at hrk
      obtain ⟨i, hi, hri⟩ := hr.prime.exists_mem_finset_dvd hrk
      have hreq : r = p_ap i := (Nat.prime_dvd_prime_iff_eq hr (hp_pr i)).mp hri
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      rw [hreq]
      exact ⟨fun h => hij (hp_inj h), hp_ndvd_sub1 i j hij, hv_A_other i j hij⟩
    have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    simp only [facs, List.mem_cons, List.not_mem_nil, or_false] at hPj
    rcases hPj with rfl | rfl | rfl
    · refine ⟨?_, hP0_lc j⟩
      rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim]
      have hMD_ne : ((M₀ * D_bw j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (mul_ne_zero hM₀_pos.ne' (hD_pos j).ne')
      have hmap_eq : Polynomial.C ((M₀ * D_bw j : ℕ) : ℚ) * (P0_fac j).map (algebraMap ℤ ℚ) =
          (Polynomial.C ((p_ap j : ℚ) * (A_bw j : ℚ) ^ 2) * Polynomial.X ^ (2 * k_exp j) + 1).comp
            (Polynomial.C (Q : ℚ) * Polynomial.X + Polynomial.C (r₀ : ℚ)) := by
        have hhom : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
        have h1 := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (hP0_eq j)
        rw [hhom] at h1
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one,
          Y_poly, linSub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast] at h1
        rw [hhom, h1]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
          Polynomial.X_comp, Polynomial.one_comp, map_mul, map_pow, mul_pow, ← pow_mul, mul_comm (k_exp j) 2]
        ring
      have hu : IsUnit (Polynomial.C ((M₀ * D_bw j : ℕ) : ℚ)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hMD_ne)
      apply (associated_unit_mul_left _ _ hu).irreducible
      rw [hmap_eq]
      apply irreducible_comp_linear_rat' _ hQ_ne
      exact irreducible_p_A_sq_X_pow_two_mul_add_one (hp_pr j) (hk_odd j) (hA_pos j)
        (fun r hr hrk => ⟨(hr_cond_j r hr hrk).1, (hr_cond_j r hr hrk).2.2⟩)
    · refine ⟨?_, hL_lc j⟩
      rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim]
      have hmap_eq : ((L_fac j).comp (Y_poly j)).map (algebraMap ℤ ℚ) =
          (((L_fac j).map (Int.castRingHom ℚ)).comp (Polynomial.C (A_bw j : ℚ) * Polynomial.X ^ k_exp j)).comp
            (Polynomial.C (Q : ℚ) * Polynomial.X + Polynomial.C (r₀ : ℚ)) := by
        have hhom : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
        rw [hhom]
        simp only [Y_poly, linSub, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, eq_intCast, Int.cast_natCast]
        rw [Polynomial.comp_assoc]; congr 1
        simp [Polynomial.mul_comp, Polynomial.pow_comp]
      rw [hmap_eq]
      apply irreducible_comp_linear_rat' _ hQ_ne
      exact irreducible_aurifeuillian_comp_mul_X_pow (hp_pr j) (hk_odd j) (hA_pos j)
        (hAur_spec j).2.2.2.2.2.2.2.1 (hAur_spec j).2.1 (hAur_spec j).2.2.2.1
        ⟨(Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1) * M_fac j, by
          rw [← (hAur_spec j).1]; ring⟩
        hr_cond_j
    · refine ⟨?_, hM_lc j⟩
      rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim]
      have hmap_eq : ((M_fac j).comp (Y_poly j)).map (algebraMap ℤ ℚ) =
          (((M_fac j).map (Int.castRingHom ℚ)).comp (Polynomial.C (A_bw j : ℚ) * Polynomial.X ^ k_exp j)).comp
            (Polynomial.C (Q : ℚ) * Polynomial.X + Polynomial.C (r₀ : ℚ)) := by
        have hhom : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
        rw [hhom]
        simp only [Y_poly, linSub, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, eq_intCast, Int.cast_natCast]
        rw [Polynomial.comp_assoc]; congr 1
        simp [Polynomial.mul_comp, Polynomial.pow_comp]
      rw [hmap_eq]
      apply irreducible_comp_linear_rat' _ hQ_ne
      exact irreducible_aurifeuillian_comp_mul_X_pow (hp_pr j) (hk_odd j) (hA_pos j)
        (hAur_spec j).2.2.2.2.2.2.2.2.1 (hAur_spec j).2.2.1 (hAur_spec j).2.2.2.2.1
        ⟨(Polynomial.C (p_ap j : ℤ) * Polynomial.X ^ 2 + 1) * L_fac j, by
          rw [← (hAur_spec j).1]; ring⟩
        hr_cond_j
  -- Step 9: Eventual carry clearing for every j : Fin L
  have hY_eval : ∀ (j : Fin L) (w : ℕ),
      (Y_poly j).eval (w : ℤ) = ((A_bw j * (Q * w + r₀) ^ k_exp j : ℕ) : ℤ) := by
    intro j w
    simp only [Y_poly, linSub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  have hevent_j : ∀ j : Fin L, ∃ Wj : ℕ, ∀ w ≥ Wj,
      (∀ P ∈ facs j, 0 < P.eval (w : ℤ) ∧ (P.eval (w : ℤ)).natAbs.Prime) →
      (C * (Q * w + r₀) ^ (2 * G) + K) / M₀ + j.val ∈ CentralBinomDvdSet :=
    fun j => aurifeuillian_member_eventually_mem_A h8_M₀ hy5 hM₀_gt ha_mod
      huL_lo huL_hi huL_dvd huM_lo huM_hi huM_dvd hM₀_pos hM₀_dvd_Q
      (hp_def j) (hp_pr j) (hp_gt_M₀ j) (hp_mod_a j) (hp_mod4 j) (hp_odd j)
      (hk_pos j) (hp3_dvd_C j) (hr₀_Y j) (hD_pos j) (hD_primes j) hM₀_dvd_num
      (fun w => le_trans (by omega : 1 ≤ L + 1 + β) (hN0_ge w))
      (fun w r hr hrM => by
        obtain ⟨hE, hv⟩ := hsmall_carry w j r hr hrM
        have : Fact r.Prime := ⟨hr⟩
        have hv_le : padicValNat r (L + 1 + β + j.val) ≤ 2 * L + 4 := by
          have h1 : r ^ padicValNat r (L + 1 + β + j.val) ≤ L + 1 + β + j.val :=
            Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have h2 : padicValNat r (L + 1 + β + j.val) < r ^ padicValNat r (L + 1 + β + j.val) :=
            Nat.lt_pow_self hr.one_lt
          have := j.isLt; omega
        rw [hv]; exact le_trans hv_le hE)
      (hAur_spec j).1 (hAur_spec j).2.2.2.2.2.2.2.2.2.1 (hAur_spec j).2.2.2.2.2.2.2.2.2.2
      (hY_deg j) (hY_lc j) (hY_eval j) (hN_poly_eval j) (hN_aur j)
      (hP0_eq j) (hP0_deg j) (hP0_lc j) (hL_lc j) (hM_lc j) (hL_deg j) (hM_deg j)
  -- Step 10: Second application of SchinzelHypothesisH!
  choose W_j hW_j using hevent_j
  let W_max : ℕ := (Finset.univ.sup W_j) + N₀ * M₀ + 1
  obtain ⟨w, hw, hpr_all⟩ := hH allFacs hirr_all hadm_all W_max
  refine ⟨(C * (Q * w + r₀) ^ (2 * G) + K) / M₀, ?_, β, hβ_le1, ?_, ?_⟩
  · have hM_le : M₀ * N₀ ≤ C * (Q * w + r₀) ^ (2 * G) + K := by
      have hQw : w ≤ Q * w + r₀ := by have := Nat.le_mul_of_pos_left w hQ_pos; omega
      have hpow : Q * w + r₀ ≤ (Q * w + r₀) ^ (2 * G) := Nat.le_self_pow (by omega) _
      have hCmul : (Q * w + r₀) ^ (2 * G) ≤ C * (Q * w + r₀) ^ (2 * G) := Nat.le_mul_of_pos_left _ hC_pos
      have hw_ge : M₀ * N₀ ≤ w := by rw [mul_comm]; omega
      omega
    exact (Nat.le_div_iff_mul_le hM₀_pos).mpr (by linarith)
  · intro j hj
    let jf : Fin L := ⟨j, hj⟩
    have hw_j : W_j jf ≤ w :=
      le_trans (le_trans (Finset.le_sup (Finset.mem_univ jf)) (by omega : Finset.univ.sup W_j ≤ W_max)) hw
    have hpr_j : ∀ P ∈ facs jf, 0 < P.eval (w : ℤ) ∧ (P.eval (w : ℤ)).natAbs.Prime :=
      fun P hP => hpr_all P (List.mem_flatMap.mpr ⟨jf, List.mem_finRange jf, hP⟩)
    exact hW_j jf w hw_j hpr_j
  · intro j hj r hr hrL
    exact hsmall_carry w ⟨j, hj⟩ r hr (hpr_dvd_M₀ r hr (le_trans hrL (le_max_left L 4)))

/-- **Arbitrarily long consecutive runs in $\mathcal{A}$ from Schinzel's Hypothesis H:**
Assuming ONLY `SchinzelHypothesisH`, for every run length $L$ and threshold $N_0$ there exists
$N \ge N_0$ such that $N + j \in \mathcal{A}$ (i.e., $N + j \mid \binom{2(N+j)}{N+j}$) for all
$0 \le j < L$. -/
@[category research solved, AMS 11 12]
theorem infinitely_many_runs_in_A_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ L N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet := by
  intro L N₀
  obtain ⟨N, hN, _, _, hrun, _⟩ :=
    infinitely_many_runs_in_A_with_small_primes_of_schinzel_H hH L N₀
  exact ⟨N, hN, hrun⟩

/-- **Main conditional theorem (`SchinzelHypothesisH → Erdos389.erdos_389` with infinitely many $k$):**
Assuming ONLY Schinzel's Hypothesis H (with zero auxiliary hypotheses), for every $n \ge 1$ there
exist infinitely many $k \ge 1$ such that
$$\prod_{i=0}^{k-1} (n + i) \;\Big|\; \prod_{i=0}^{k-1} (n + k + i).$$ -/
@[category research solved, AMS 11 12]
theorem erdos_389_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) :=
  erdos_389_infinitely_many_of_infinitely_many_runs_in_A
    (infinitely_many_runs_in_A_of_schinzel_H hH)

/-- **Verbatim corollary matching `Erdos389.erdos_389`:**
Assuming ONLY `SchinzelHypothesisH`, for every $n \ge 1$ there exists $k \ge 1$ such that
$\prod_{i=0}^{k-1} (n + i) \mid \prod_{i=0}^{k-1} (n + k + i)$. -/
@[category research solved, AMS 11 12]
theorem erdos_389_of_schinzel_H_statement (hH : SchinzelHypothesisH) :
    ∀ n ≥ 1, ∃ k ≥ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn
  obtain ⟨k, hk, hdvd⟩ := erdos_389_of_schinzel_H hH n hn 1
  exact ⟨k, le_trans (le_max_right 1 1) hk, hdvd⟩

end Erdos389Proofs
