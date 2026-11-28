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

/-!
# Erdős Problem #389: Balog–Wooley Cyclotomic Families and Schinzel's Hypothesis H

This file settles the exact carry obstructions and the complete Balog–Wooley polynomial run
pipeline for Erdős Problem #389 under Schinzel's Hypothesis H.

## Main results

### Section 1: Universal carry obstructions for polynomial families under Hypothesis H
1. **`poly_Xpow_sub_one_no_carry_at_X_sub_one`:** For every $g \ge 2$ and every integer $z$ with
   $z - 1$ prime and $z - 1 > 2 \cdot 2^g$, the number $z^g - 1$ has zero carries in base $z - 1$
   when doubled, so $z^g - 1 \notin \mathcal{A}$. Thus $z^g - 1$ shapes are unconditionally
   obstructed even under Hypothesis H.
2. **`symmetric_factor_pair_no_carry`:** For any integer polynomials $P, D \in \mathbb{Z}[X]$ with
   $\mathrm{lc}(P) > 0$, $\mathrm{lc}(D) > 0$, and $\deg D < \deg P$, the product
   $P(z)(P(z) + D(z))$ has zero base-$P(z)$ carries for all sufficiently large $z$ with $P(z)$
   prime, hence never lies in $\mathcal{A}$. This simultaneously rules out Sophie Germain
   ($4 Y^4 + 1$), Type-II even quartic splittings, and Aurifeuillian pairs even under Hypothesis H.

### Section 2: Universal positive carry theorem for cyclotomic factors of $X^g + 1$
3. **`cyclotomic_carry_of_two_mul_lt_three_totient`:** For every odd $g$ and every proper divisor
   $e \mid g$ ($e < g$) satisfying $2 e < 3 \varphi(e)$ (equivalently $\varphi(e)/e > 2/3$), the
   cyclotomic polynomial $\Phi_{2e}(X)$ satisfies the negative-LC remainder carry criterion in
   $X^g + 1$ at $j = 3$ with remainder leading coefficient $-\binom{g / e}{2} < 0$.

### Section 3: Self-contained odd Capelli theorem and irreducibility of $\Phi_{2e}(A X^k)$
4. **`irreducible_X_pow_sub_C_of_odd`:** Over any field $F$ of characteristic $0$, for any odd
   $k \ge 1$ and $a \in F$, if $a \notin F^p$ for every prime $p \mid k$, then $X^k - a$ is
   irreducible in $F[X]$.
5. **`irreducible_cyclotomic_comp_mul_X_pow`:** For any odd $e \ge 1$, odd $k \ge 1$, and $A \ge 1$
   such that every prime $p \mid k$ satisfies $p \nmid \varphi(2e)$ and fails to divide $v_q(A)$
   for some prime $q$, the polynomial $\Phi_{2e}(A X^k)$ is irreducible in $\mathbb{Q}[X]$.

### Section 4: Complete Balog–Wooley run pipeline under Schinzel's Hypothesis H
6. **`CyclotomicCarryExponents`** and **`erdos_389_of_schinzel_H_and_cyclotomic_exponents`:**
   For every run length $L \ge 1$, constructs the explicit Balog–Wooley polynomial run
   $M_L(w) + (K + j) = (K + j) ((A_j (Q w + r_0)^{k_j})^{g_j} + 1)$ ($0 \le j < L$), proves
   irreducibility of every factor $\Phi_{2e}(A_j (Q w + r_0)^{k_j})$ in $\mathbb{Z}[w]$,
   pairwise distinctness, admissibility (no fixed prime divisor), small-prime carry clearing for
   all $p \mid (K + j)$, and large-prime carry passing — reducing the official
   `Erdos389.erdos_389` statement under `SchinzelHypothesisH` purely to `CyclotomicCarryExponents`.
-/

@[expose] public section

namespace Erdos389Proofs

open Finset

/- ### Section 1: Universal carry obstructions for polynomial families under Hypothesis H -/

/-- Helper: $N \mid \binom{2N}{N}$ iff $v_p(N) \le v_p(\binom{2N}{N})$ for every prime $p$. -/
@[category API, AMS 11]
private lemma centralBinomDvd_iff_padicVal_le {N : ℕ} (hN : 0 < N) :
    N ∣ Nat.centralBinom N ↔ ∀ p : ℕ, p.Prime → padicValNat p N ≤ padicValNat p (Nat.centralBinom N) := by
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
private lemma padicValNat_centralBinom_eq_count {p N K : ℕ} (hp : p.Prime)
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

/-- Helper: a single safe band $(2a+1) p^j \le 2 N < 2(a+1) p^j$ gives $1 \le v_p\binom{2N}{N}$. -/
@[category API, AMS 11]
private lemma one_le_padicValNat_centralBinom_of_safe_band {p N j a : ℕ}
    (hp : p.Prime) (hN : 0 < N) (hj : 1 ≤ j)
    (hlo : (2 * a + 1) * p ^ j ≤ 2 * N) (hhi : 2 * N < 2 * (a + 1) * p ^ j) :
    1 ≤ padicValNat p (Nat.centralBinom N) := by
  have hK : 2 * N < p ^ (max (Nat.log p (2 * N) + 1) (j + 1)) := by
    have h1 : 2 * N < p ^ (Nat.log p (2 * N) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * N)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.pos (le_max_left _ _))
  rw [padicValNat_centralBinom_eq_count hp hN hK]
  apply Finset.card_pos.mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)⟩, ?_⟩⟩
  have hdiv_ge : a * p ^ j ≤ N := by nlinarith [pow_pos hp.pos j]
  have hrem_lt : N - a * p ^ j < p ^ j := by
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    have hadd : a * p ^ j + (N - a * p ^ j) = N := Nat.add_sub_cancel' hdiv_ge
    nlinarith
  have hmod : N % p ^ j = N - a * p ^ j := by
    have heq : N = p ^ j * a + (N - a * p ^ j) := by rw [mul_comm]; omega
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod]
  have hadd : a * p ^ j + (N - a * p ^ j) = N := Nat.add_sub_cancel' hdiv_ge
  nlinarith [pow_pos hp.pos j]

/-- Helper: if $p$ is prime, $p \mid N$, $N > 0$, and $2 (N \bmod p^j) < p^j$ for every $j \ge 1$,
then $N \notin \mathcal{A}$. -/
@[category API, AMS 11]
private lemma not_mem_centralBinomDvdSet_of_no_carries {p N : ℕ} (hp : p.Prime)
    (hN : 0 < N) (hdvd : p ∣ N) (hno : ∀ j ≥ 1, 2 * (N % p ^ j) < p ^ j) :
    N ∉ CentralBinomDvdSet := by
  intro hmem
  have h1 : 1 ≤ padicValNat p N := by
    have : Fact p.Prime := ⟨hp⟩
    exact one_le_padicValNat_of_dvd hN.ne' hdvd
  have hle : padicValNat p N ≤ padicValNat p (Nat.centralBinom N) :=
    (centralBinomDvd_iff_padicVal_le hN).mp hmem.2 p hp
  have hzero : padicValNat p (Nat.centralBinom N) = 0 := by
    rw [padicValNat_centralBinom_eq_count hp hN (K := N + 1) (by
      have hp2 : 2 ≤ p := hp.two_le
      have hpow : 2 ^ (N + 1) ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp2 (N + 1)
      have h2 : 2 * N < 2 ^ (N + 1) := by
        have hlt : N < 2 ^ N := Nat.lt_two_pow_self
        rw [pow_succ']; omega
      omega)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hlt := hno j hj.1
    omega
  omega

/-- For every $g \ge 2$ and every integer $z$ with $z - 1$ prime and $z - 1 > 2 \cdot 2^g$, the
number $z^g - 1$ has zero carries when doubled in base $z - 1$, hence $z^g - 1 \notin \mathcal{A}$.
In particular, $z^g - 1$ cyclotomic shapes are unconditionally obstructed even under
Schinzel's Hypothesis H. -/
@[category research solved, AMS 11]
theorem poly_Xpow_sub_one_no_carry_at_X_sub_one {g z : ℕ}
    (hg : 2 ≤ g) (hp : (z - 1).Prime) (hz : 2 * 2 ^ g < z - 1) :
    z ^ g - 1 ∉ CentralBinomDvdSet := by
  set p := z - 1
  have hp2 : 2 ≤ p := hp.two_le
  have hz_eq : z = p + 1 := by omega
  have hsum : z ^ g = ∑ i ∈ Finset.range (g + 1), p ^ i * g.choose i := by
    rw [hz_eq, add_pow]
    apply Finset.sum_congr rfl
    intro i _; simp
  have hsub : z ^ g - 1 = ∑ i ∈ Finset.Ico 1 (g + 1), p ^ i * g.choose i := by
    rw [hsum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < g + 1)]
    simp
  have hN_pos : 0 < z ^ g - 1 := by
    have : 1 < z ^ g := one_lt_pow₀ (by omega) (by omega)
    omega
  have hdvd : p ∣ z ^ g - 1 := by
    rw [hsub]
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_Ico] at hi
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  apply not_mem_centralBinomDvdSet_of_no_carries hp hN_pos hdvd
  intro j hj
  by_cases hjg : g < j
  · have hlt : 2 * (z ^ g - 1) < p ^ j := by
      have h1 : z ^ g ≤ (2 * p) ^ g := Nat.pow_le_pow_left (by omega) g
      have h2 : 2 * (2 * p) ^ g = (2 * 2 ^ g) * p ^ g := by rw [mul_pow]; ring
      have h3 : (2 * 2 ^ g) * p ^ g < p * p ^ g :=
        Nat.mul_lt_mul_of_pos_right hz (pow_pos hp.pos g)
      have h4 : p * p ^ g = p ^ (g + 1) := (pow_succ' p g).symm
      have h5 : p ^ (g + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlt
  · push Not at hjg
    have hsplit : z ^ g - 1 =
        (∑ i ∈ Finset.Ico 1 j, p ^ i * g.choose i) +
        (∑ i ∈ Finset.Ico j (g + 1), p ^ i * g.choose i) := by
      rw [hsub, Finset.sum_Ico_consecutive _ hj (by omega)]
    set r := ∑ i ∈ Finset.Ico 1 j, p ^ i * g.choose i
    have hq_dvd : p ^ j ∣ ∑ i ∈ Finset.Ico j (g + 1), p ^ i * g.choose i := by
      apply Finset.dvd_sum
      intro i hi
      simp only [Finset.mem_Ico] at hi
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hi.1) _
    have hr_bound : 2 * r < p ^ j := by
      have hr_le : r ≤ (∑ i ∈ Finset.Ico 1 j, g.choose i) * p ^ (j - 1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_Ico] at hi
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
      have hch_le : ∑ i ∈ Finset.Ico 1 j, g.choose i ≤ 2 ^ g := by
        calc ∑ i ∈ Finset.Ico 1 j, g.choose i
            ≤ ∑ i ∈ Finset.range (g + 1), g.choose i :=
              Finset.sum_le_sum_of_subset (fun i hi => by
                simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
          _ = 2 ^ g := Nat.sum_range_choose g
      have hmul1 : 2 * r ≤ (2 * 2 ^ g) * p ^ (j - 1) := by
        have := Nat.mul_le_mul_left 2 hr_le
        have := Nat.mul_le_mul_right (p ^ (j - 1)) hch_le
        nlinarith
      have hmul2 : (2 * 2 ^ g) * p ^ (j - 1) < p * p ^ (j - 1) :=
        Nat.mul_lt_mul_of_pos_right hz (pow_pos hp.pos _)
      have hpow_eq : p * p ^ (j - 1) = p ^ j := by
        rw [← pow_succ', Nat.sub_add_cancel hj]
      omega
    obtain ⟨q, hq⟩ := hq_dvd
    rw [hsplit, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hr_bound

/-- Helper: a polynomial with positive leading coefficient eventually evaluates to a positive
integer. -/
@[category API, AMS 11]
private lemma eval_int_pos_eventually' (f : Polynomial ℤ) (hpos : 0 < f.leadingCoeff) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀, 0 < f.eval (z : ℤ) := by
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
    have hz_ge : (B : ℤ) + 2 ≤ (z : ℤ) := by exact_mod_cast hz
    have hleadz : (B : ℤ) + 2 ≤ f.leadingCoeff * (z : ℤ) := by nlinarith
    have hmul_pos : ((B : ℤ) + 2) * (z : ℤ) ^ (f.natDegree - 1) ≤
        f.leadingCoeff * ((z : ℤ) * (z : ℤ) ^ (f.natDegree - 1)) := by
      have : f.leadingCoeff * ((z : ℤ) * (z : ℤ) ^ (f.natDegree - 1)) =
          (f.leadingCoeff * (z : ℤ)) * (z : ℤ) ^ (f.natDegree - 1) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hleadz hpow_pos.le
    nlinarith

/-- **Obstruction to symmetric factor pairs (Sophie Germain, Type-II quartics, Aurifeuillian pairs):**
if $P, D \in \mathbb{Z}[X]$ have $\mathrm{lc}(P) > 0$, $\mathrm{lc}(D) > 0$, and $\deg D < \deg P$,
then for all sufficiently large $z$ with $P(z)$ prime, $P(z)(P(z) + D(z))$ has zero carries in
base $P(z)$ and hence never lies in $\mathcal{A}$. -/
@[category research solved, AMS 11]
theorem symmetric_factor_pair_no_carry (P D : Polynomial ℤ)
    (hP : 0 < P.leadingCoeff) (hD : 0 < D.leadingCoeff)
    (hdeg : D.natDegree < P.natDegree) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀,
      (P.eval (z : ℤ)).natAbs.Prime →
      ((P * (P + D)).eval (z : ℤ)).natAbs ∉ CentralBinomDvdSet := by
  have hP_pos_deg : 0 < P.natDegree := by omega
  have h2D_deg : (Polynomial.C 2 * D).natDegree < P.natDegree := by
    have hle : (Polynomial.C 2 * D).natDegree ≤ D.natDegree := by
      calc (Polynomial.C 2 * D).natDegree
          ≤ (Polynomial.C (2 : ℤ)).natDegree + D.natDegree := Polynomial.natDegree_mul_le
        _ = D.natDegree := by simp
    omega
  have hsub1_lc : 0 < (P - Polynomial.C 2 * D).leadingCoeff := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg]
      exact Polynomial.degree_lt_degree h2D_deg)]
    exact hP
  have hsub2_lc : 0 < (P - Polynomial.C 2).leadingCoeff := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg]
      exact Polynomial.degree_lt_degree (by simp [hP_pos_deg]))]
    exact hP
  obtain ⟨Z₁, hZ₁⟩ := eval_int_pos_eventually' D hD
  obtain ⟨Z₂, hZ₂⟩ := eval_int_pos_eventually' (P - Polynomial.C 2 * D) hsub1_lc
  obtain ⟨Z₃, hZ₃⟩ := eval_int_pos_eventually' (P - Polynomial.C 2) hsub2_lc
  refine ⟨max Z₁ (max Z₂ Z₃), fun z hz hp => ?_⟩
  have hD_pos : 0 < D.eval (z : ℤ) := hZ₁ z (le_trans (le_max_left _ _) hz)
  have hPD_pos : 0 < (P - Polynomial.C 2 * D).eval (z : ℤ) :=
    hZ₂ z (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz)
  have hP2_pos : 0 < (P - Polynomial.C 2).eval (z : ℤ) :=
    hZ₃ z (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hPD_pos hP2_pos
  set p := (P.eval (z : ℤ)).natAbs
  set d := (D.eval (z : ℤ)).natAbs
  have hp_cast : (p : ℤ) = P.eval (z : ℤ) := Int.natAbs_of_nonneg (by omega)
  have hd_cast : (d : ℤ) = D.eval (z : ℤ) := Int.natAbs_of_nonneg (by omega)
  have hp3 : 3 ≤ p := by omega
  have hd_pos : 0 < d := by omega
  have h2d_lt : 2 * d < p := by omega
  have hN_eq : ((P * (P + D)).eval (z : ℤ)).natAbs = p * (p + d) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, ← hp_cast, ← hd_cast]
    exact_mod_cast Int.natAbs_natCast (p * (p + d))
  rw [hN_eq]
  apply not_mem_centralBinomDvdSet_of_no_carries hp (Nat.mul_pos hp.pos (by omega))
    ⟨p + d, rfl⟩
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp [Nat.mul_mod_right]
    exact hp.pos
  · rcases eq_or_lt_of_le (by omega : 2 ≤ j) with rfl | hj3
    · have hexp : p * (p + d) = d * p + p ^ 2 * 1 := by ring
      rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
      nlinarith
    · have hlt : 2 * (p * (p + d)) < p ^ j := by
        have h1 : 2 * (p * (p + d)) < 3 * p ^ 2 := by nlinarith
        have h2 : 3 * p ^ 2 ≤ p ^ 3 := by nlinarith
        have h3 : p ^ 3 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hlt

/- ### Section 2: Universal positive carry theorem for cyclotomic factors of $X^g + 1$ -/

/-- Helper: for any odd $e \ge 1$, $\prod_{d \mid e} \Phi_{2d}(X) = X^e + 1$ in $\mathbb{Z}[X]$. -/
@[category API, AMS 11]
private lemma prod_cyclotomic_two_mul_eq_X_pow_add_one {e : ℕ} (he : Odd e) :
    ∏ d ∈ Nat.divisors e, Polynomial.cyclotomic (2 * d) ℤ = Polynomial.X ^ e + 1 := by
  have he_pos : 0 < e := by obtain ⟨k, rfl⟩ := he; omega
  have h2e := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := 2 * e) (by omega) ℤ
  have he' := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := e) he_pos ℤ
  have hdiv : Nat.divisors (2 * e) = Nat.divisors e ∪ (Nat.divisors e).image (2 * ·) := by
    ext x
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    constructor
    · rintro ⟨hxdvd, hne⟩
      by_cases h2x : 2 ∣ x
      · right
        obtain ⟨y, rfl⟩ := h2x
        exact ⟨y, ⟨(mul_dvd_mul_iff_left (by omega)).mp hxdvd, hne⟩, rfl⟩
      · left
        have hcop : Nat.Coprime x 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2x).symm
        exact ⟨hcop.dvd_of_dvd_mul_left hxdvd, hne⟩
    · rintro (⟨hxdvd, hne⟩ | ⟨y, ⟨hydvd, hne⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hxdvd 2, hne⟩
      · exact ⟨mul_dvd_mul_left 2 hydvd, hne⟩
  have hdisj : Disjoint (Nat.divisors e) ((Nat.divisors e).image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Nat.mem_divisors, Finset.mem_image] at hx1 hx2
    obtain ⟨y, _, rfl⟩ := hx2
    have h2e' : 2 ∣ e := dvd_trans ⟨y, rfl⟩ hx1.1
    obtain ⟨k, rfl⟩ := he
    omega
  rw [hdiv, Finset.prod_union hdisj, he',
    Finset.prod_image (fun a _ b _ h => by omega)] at h2e
  have hfac : (Polynomial.X : Polynomial ℤ) ^ (2 * e) - 1 =
      (Polynomial.X ^ e - 1) * (Polynomial.X ^ e + 1) := by
    rw [pow_mul']; ring
  rw [hfac] at h2e
  have hne : (Polynomial.X : Polynomial ℤ) ^ e - 1 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp [he_pos.ne'] at this
  exact mul_left_cancel₀ hne h2e

/-- **Universal positive carry theorem for cyclotomic factors:** for every odd $g$ and every proper
divisor $e \mid g$ ($e < g$) with $2 e < 3 \varphi(e)$ (equivalently $\varphi(e)/e > 2/3$), the
cyclotomic polynomial $\Phi_{2e}(X)$ satisfies the negative-LC remainder carry criterion in
$X^g + 1$ at $j = 3$ with remainder leading coefficient $-\binom{g/e}{2} < 0$. -/
@[category research solved, AMS 11]
theorem cyclotomic_carry_of_two_mul_lt_three_totient {g e : ℕ}
    (hg : Odd g) (he : e ∣ g) (hlt : e < g) (hphi : 2 * e < 3 * Nat.totient e) :
    ∃ A R : Polynomial ℤ, 0 < A.leadingCoeff ∧ R.leadingCoeff < 0 ∧
      R.natDegree < 3 * (Polynomial.cyclotomic (2 * e) ℤ).natDegree ∧
      Polynomial.X ^ g + 1 = A * (Polynomial.cyclotomic (2 * e) ℤ) ^ 3 + R := by
  obtain ⟨m, rfl⟩ := he
  have he_odd : Odd e := (Nat.odd_mul.mp hg).1
  have hm_odd : Odd m := (Nat.odd_mul.mp hg).2
  have he_pos : 0 < e := by obtain ⟨k, rfl⟩ := he_odd; omega
  have hm3 : 3 ≤ m := by
    obtain ⟨k, rfl⟩ := hm_odd
    have : 1 < 2 * k + 1 := by nlinarith
    omega
  set P : Polynomial ℤ := Polynomial.cyclotomic (2 * e) ℤ
  set Qe : Polynomial ℤ := ∏ d ∈ (Nat.divisors e).erase e, Polynomial.cyclotomic (2 * d) ℤ
  set U : Polynomial ℤ := Polynomial.X ^ e + 1
  have hPQ : P * Qe = U := by
    have hprod := prod_cyclotomic_two_mul_eq_X_pow_add_one he_odd
    rw [show U = Polynomial.X ^ e + 1 from rfl, ← hprod]
    exact Finset.mul_prod_erase (Nat.divisors e) (fun d => Polynomial.cyclotomic (2 * d) ℤ)
      (Nat.mem_divisors_self e he_pos.ne')
  have hQe_monic : Qe.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun d _ => Polynomial.cyclotomic.monic (2 * d) ℤ)
  have hU_monic : U.Monic := Polynomial.monic_X_pow_add_C 1 he_pos.ne'
  have hU_deg : U.natDegree = e := Polynomial.natDegree_X_pow_add_C
  -- Binomial expansion of X^(e*m) + 1 = (U - 1)^m + 1
  have hpow : (Polynomial.X : Polynomial ℤ) ^ (e * m) + 1 = (U - 1) ^ m + 1 := by
    rw [pow_mul]; congr 2; simp only [U, add_sub_cancel_right]
  have hbinom : (U - 1) ^ m + 1 =
      (∑ k ∈ Finset.Ico 3 (m + 1),
        Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ (k - 3)) * U ^ 3 +
      (Polynomial.C (m : ℤ) * U - Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2) := by
    have hadd : (U - 1) ^ m = ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ k := by
      rw [sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hadd, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ m + 1)]
    have h03 : ∑ k ∈ Finset.Ico 0 3,
        Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ k =
        -1 + Polynomial.C (m : ℤ) * U - Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2 := by
      have hset : Finset.Ico 0 3 = {0, 1, 2} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
        Nat.choose_one_right, pow_one]
      have hm1 : (-1 : ℤ) ^ m = -1 := Odd.neg_one_pow hm_odd
      have hm2 : (-1 : ℤ) ^ (m - 1) = 1 := Even.neg_one_pow (by obtain ⟨k, rfl⟩ := hm_odd; exact ⟨k, by omega⟩)
      have hm3' : (-1 : ℤ) ^ (m - 2) = -1 := Odd.neg_one_pow (by obtain ⟨k, rfl⟩ := hm_odd; exact ⟨k - 1, by omega⟩)
      rw [hm1, hm2, hm3']
      simp only [map_neg, map_one, one_mul, neg_mul, map_natCast]
      ring
    have hpull : ∑ k ∈ Finset.Ico 3 (m + 1),
        Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ k =
        (∑ k ∈ Finset.Ico 3 (m + 1),
          Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ (k - 3)) * U ^ 3 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk.1]
    rw [h03, hpull]; ring
  set H : Polynomial ℤ := ∑ k ∈ Finset.Ico 3 (m + 1),
    Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ (k - 3)
  set A : Polynomial ℤ := H * Qe ^ 3
  set R : Polynomial ℤ := Polynomial.C (m : ℤ) * U - Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2
  have hH_monic : H.Monic := by
    have hsplit : H = (∑ k ∈ Finset.Ico 3 m,
        Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ (k - 3)) + U ^ (m - 3) := by
      simp only [H, Finset.sum_Ico_succ_top hm3, Nat.sub_self, pow_zero, Nat.choose_self,
        Nat.cast_one, mul_one, map_one, one_mul]
    rw [hsplit]
    have htop_monic : (U ^ (m - 3)).Monic := hU_monic.pow (m - 3)
    have htop_deg : (U ^ (m - 3)).natDegree = (m - 3) * e := by
      rw [hU_monic.natDegree_pow, hU_deg, mul_comm]
    have hrest_deg : (∑ k ∈ Finset.Ico 3 m,
        Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ (k - 3)).degree <
        (U ^ (m - 3)).degree := by
      rw [Polynomial.degree_eq_natDegree htop_monic.ne_zero, htop_deg]
      apply (Polynomial.degree_sum_le _ _).trans_lt
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k hk
      simp only [Finset.mem_Ico] at hk
      calc (Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) * U ^ (k - 3)).degree
          ≤ (Polynomial.C ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ))).degree + (U ^ (k - 3)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + ((k - 3) * e : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_eq_natDegree (hU_monic.pow _).ne_zero, hU_monic.natDegree_pow,
                hU_deg, mul_comm]
        _ = (((k - 3) * e : ℕ) : WithBot ℕ) := by simp
        _ < (((m - 3) * e : ℕ) : WithBot ℕ) := by
            exact_mod_cast Nat.mul_lt_mul_of_pos_right (by omega) he_pos
    rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt' hrest_deg]
    exact htop_monic
  have hA_lc : 0 < A.leadingCoeff := by
    have hA_monic : A.Monic := hH_monic.mul (hQe_monic.pow 3)
    rw [hA_monic.leadingCoeff]; norm_num
  have hch2_pos : 0 < (m.choose 2 : ℤ) := by
    have : 0 < m.choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hR_t1_deg : (Polynomial.C (m : ℤ) * U).natDegree = e := by
    rw [Polynomial.natDegree_C_mul (by omega), hU_deg]
  have hR_t2_deg : (Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2).natDegree = 2 * e := by
    rw [Polynomial.natDegree_C_mul hch2_pos.ne', hU_monic.natDegree_pow, hU_deg]
  have hR_t1_lt : (Polynomial.C (m : ℤ) * U).degree <
      (-(Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2)).degree := by
    rw [Polynomial.degree_neg]
    exact Polynomial.degree_lt_degree (by omega)
  have hR_deg : R.natDegree = 2 * e := by
    rw [show R = Polynomial.C (m : ℤ) * U + -(Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2) by
      simp [R, sub_eq_add_neg]]
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt hR_t1_lt, Polynomial.natDegree_neg, hR_t2_deg]
  have hR_lc : R.leadingCoeff < 0 := by
    rw [show R = Polynomial.C (m : ℤ) * U + -(Polynomial.C ((m.choose 2 : ℕ) : ℤ) * U ^ 2) by
      simp [R, sub_eq_add_neg]]
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt' hR_t1_lt, Polynomial.leadingCoeff_neg,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, (hU_monic.pow 2).leadingCoeff, mul_one]
    linarith
  have hP_deg : P.natDegree = Nat.totient e := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_mul (by
      obtain ⟨k, rfl⟩ := he_odd
      exact Nat.coprime_two_left.mpr (by exact ⟨k, rfl⟩))]
    simp
  refine ⟨A, R, hA_lc, hR_lc, ?_, ?_⟩
  · omega
  · rw [hpow, hbinom, ← hPQ]
    simp only [A, R]
    ring

/- ### Section 3: Self-contained odd Capelli theorem and irreducibility of $\Phi_{2e}(A X^k)$ -/

/-- Prime-degree odd Capelli lemma: over any field $F$ of characteristic $0$, if $p$ is an odd
prime and $a \in F$ is not a $p$-th power in $F$, then $X^p - a$ is irreducible in $F[X]$. -/
@[category API, AMS 11 12]
private lemma irreducible_X_pow_prime_sub_C {F : Type*} [Field F] [CharZero F]
    {p : ℕ} (hp : p.Prime) (_hp_odd : Odd p) {a : F} (ha : ∀ b : F, b ^ p ≠ a) :
    Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
  have hf_monic : (Polynomial.X ^ p - Polynomial.C a).Monic :=
    Polynomial.monic_X_pow_sub_C a hp.ne_zero
  have hf_deg : (Polynomial.X ^ p - Polynomial.C a).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_C
  have ha_ne : a ≠ 0 := by intro h0; exact ha 0 (by rw [zero_pow hp.ne_zero, h0])
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := hp.two_le; omega
  · intro g₀ h₀ hgh
    by_contra hneither
    push Not at hneither
    have hg0_ne : g₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hf_monic.ne_zero hgh
    have hh0_ne : h₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hf_monic.ne_zero hgh
    have hg0_pos : 0 < g₀.natDegree := by
      by_contra h0
      have hd0 : g₀.natDegree = 0 := by omega
      exact hneither.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0_ne, hd0]; rfl))
    have hh0_pos : 0 < h₀.natDegree := by
      by_contra h0
      have hd0 : h₀.natDegree = 0 := by omega
      exact hneither.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hh0_ne, hd0]; rfl))
    have hdeg_sum : g₀.natDegree + h₀.natDegree = p := by
      have := congrArg Polynomial.natDegree hgh
      rw [hf_deg, Polynomial.natDegree_mul hg0_ne hh0_ne] at this
      exact this.symm
    let g : Polynomial F := Polynomial.C g₀.leadingCoeff⁻¹ * g₀
    have hg_lc_ne : g₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
    have hg_monic : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hg_lc_ne]
    have hgdvd : g ∣ Polynomial.X ^ p - Polynomial.C a := by
      refine ⟨Polynomial.C g₀.leadingCoeff * h₀, ?_⟩
      simp only [g]
      have h1 : Polynomial.C g₀.leadingCoeff⁻¹ * g₀ * (Polynomial.C g₀.leadingCoeff * h₀) =
          (Polynomial.C g₀.leadingCoeff⁻¹ * Polynomial.C g₀.leadingCoeff) * (g₀ * h₀) := by ring
      rw [h1, ← map_mul, inv_mul_cancel₀ hg_lc_ne, map_one, one_mul]
      exact hgh
    have hd_eq : g.natDegree = g₀.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hg_lc_ne)
    have hd_pos : 0 < g.natDegree := by omega
    have hd_lt : g.natDegree < p := by omega
    -- Pass to a splitting field E of X^p - a over F
    let E := (Polynomial.X ^ p - Polynomial.C a).SplittingField
    have hsplits_f : (Polynomial.map (algebraMap F E) (Polynomial.X ^ p - Polynomial.C a)).Splits :=
      Polynomial.SplittingField.splits _
    have hgdvd_E : Polynomial.map (algebraMap F E) g ∣
        Polynomial.map (algebraMap F E) (Polynomial.X ^ p - Polynomial.C a) :=
      Polynomial.map_dvd (algebraMap F E) hgdvd
    have hsplits_g : (Polynomial.map (algebraMap F E) g).Splits :=
      Polynomial.Splits.of_dvd hsplits_f
        (Polynomial.map_monic_ne_zero hf_monic) hgdvd_E
    have hgE_monic : (Polynomial.map (algebraMap F E) g).Monic := hg_monic.map _
    have hfac := Polynomial.Splits.eq_prod_roots_of_monic hsplits_g hgE_monic
    have hroot_pow : ∀ α ∈ (Polynomial.map (algebraMap F E) g).roots, α ^ p = algebraMap F E a := by
      intro α hα
      have hα_f : α ∈ (Polynomial.map (algebraMap F E) (Polynomial.X ^ p - Polynomial.C a)).roots :=
        Multiset.mem_of_le (Polynomial.roots.le_of_dvd (Polynomial.map_monic_ne_zero hf_monic) hgdvd_E) hα
      have hev := (Polynomial.mem_roots (Polynomial.map_monic_ne_zero hf_monic)).mp hα_f
      simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
      exact sub_eq_zero.mp hev
    set d := g.natDegree
    have hcard : (Polynomial.map (algebraMap F E) g).roots.card = d := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits_g,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective]
    have hg0_E : algebraMap F E (g.coeff 0) =
        (-1 : E) ^ d * (Polynomial.map (algebraMap F E) g).roots.prod := by
      have hev0 := congrArg (Polynomial.eval 0) hfac
      have hlhs : Polynomial.eval 0 (Polynomial.map (algebraMap F E) g) =
          algebraMap F E (g.coeff 0) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rw [hlhs] at hev0
      rw [hev0, Polynomial.eval_multiset_prod]
      have hmap : Multiset.map (Polynomial.eval 0)
          (Multiset.map (fun x : E => Polynomial.X - Polynomial.C x)
            (Polynomial.map (algebraMap F E) g).roots) =
          Multiset.map (fun x : E => (-1 : E) * x)
            (Polynomial.map (algebraMap F E) g).roots := by
        rw [Multiset.map_map]
        apply Multiset.map_congr rfl
        intro x _; simp [neg_one_mul]
      rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id', hcard]
    have hpow_E : algebraMap F E (((-1 : F) ^ d * g.coeff 0) ^ p) = algebraMap F E (a ^ d) := by
      rw [map_pow, map_mul, map_pow, map_neg, map_one, hg0_E]
      have hneg : ((-1 : E) ^ d * ((-1 : E) ^ d *
          (Polynomial.map (algebraMap F E) g).roots.prod)) ^ p =
          ((Polynomial.map (algebraMap F E) g).roots.prod) ^ p := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      have hpow_prod : ∀ s : Multiset E, s.prod ^ p = (s.map (fun x : E => x ^ p)).prod := by
        intro s
        induction s using Multiset.induction with
        | empty => simp
        | cons x s ih => simp [mul_pow, ih]
      rw [hneg, hpow_prod]
      have hconst : Multiset.map (fun x : E => x ^ p) (Polynomial.map (algebraMap F E) g).roots =
          Multiset.map (fun _ => algebraMap F E a) (Polynomial.map (algebraMap F E) g).roots :=
        Multiset.map_congr rfl hroot_pow
      rw [hconst, Multiset.map_const', Multiset.prod_replicate, hcard, map_pow]
    have hpow_F : (((-1 : F) ^ d * g.coeff 0) ^ p) = a ^ d :=
      (algebraMap F E).injective hpow_E
    set c : F := (-1 : F) ^ d * g.coeff 0
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_pow hp.ne_zero] at hpow_F
      exact pow_ne_zero d ha_ne hpow_F.symm
    have hcop : Nat.Coprime d p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
    have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p := by
      have := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one] at this
      exact_mod_cast this
    let b : F := c ^ (Nat.gcdA d p) * a ^ (Nat.gcdB d p)
    apply ha b
    have hb_pow : b ^ p = (c ^ p) ^ (Nat.gcdA d p) * a ^ ((p : ℤ) * Nat.gcdB d p) := by
      simp only [b, mul_pow]
      rw [← zpow_natCast (c ^ Nat.gcdA d p) p, ← zpow_mul, mul_comm (Nat.gcdA d p) (p : ℤ),
        zpow_mul, zpow_natCast, ← zpow_natCast (a ^ Nat.gcdB d p) p, ← zpow_mul,
        mul_comm (Nat.gcdB d p) (p : ℤ)]
    rw [hb_pow, hpow_F, ← zpow_natCast a d, ← zpow_mul, ← zpow_add₀ ha_ne, ← hbez, zpow_one]

/-- Degree-transfer lemma: if $f(Y) \in F[Y]$ is monic irreducible and $g(X) = X^k - \alpha$
is monic irreducible over $K = F[Y]/(f)$ where $\alpha = \text{root}(f) / c$ ($c \in F^\times$),
then $f(c X^k)$ is irreducible in $F[X]$. -/
@[category API, AMS 11 12]
private lemma irreducible_comp_C_mul_X_pow_of_adjoinRoot {F : Type*} [Field F]
    {f : Polynomial F} (hf_monic : f.Monic) [hf_irr : Fact (Irreducible f)]
    {c : F} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hg_irr : Irreducible
      (Polynomial.X ^ k - Polynomial.C (AdjoinRoot.root f / algebraMap F (AdjoinRoot f) c))) :
    Irreducible (f.comp (Polynomial.C c * Polynomial.X ^ k)) := by
  set K := AdjoinRoot f
  set ζ : K := AdjoinRoot.root f
  set g : Polynomial K := Polynomial.X ^ k - Polynomial.C (ζ / algebraMap F K c)
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  set L := AdjoinRoot g
  set α : L := AdjoinRoot.root g
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  let hpbK := AdjoinRoot.powerBasis hf_ne
  let hpbL := AdjoinRoot.powerBasis hg_ne
  have hfinK : Module.finrank F K = f.natDegree := by
    rw [hpbK.finrank, AdjoinRoot.powerBasis_dim]
  have hfinL : Module.finrank K L = k := by
    rw [hpbL.finrank, AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C
  have hfinFL : Module.finrank F L = f.natDegree * k := by
    rw [← Module.finrank_mul_finrank F K L, hfinK, hfinL]
  -- α^k = ζ / c in L, so c * α^k = ζ
  have hα_pow : α ^ k = algebraMap K L (ζ / algebraMap F K c) := by
    have h0 : Polynomial.aeval α g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [g, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hζ_eq : algebraMap K L ζ = algebraMap F L c * α ^ k := by
    rw [hα_pow, map_div₀, ← IsScalarTower.algebraMap_apply F K L c]
    have hcL : algebraMap F L c ≠ 0 := (map_ne_zero_iff _ (algebraMap F L).injective).mpr hc
    rw [mul_div_cancel₀ _ hcL]
  -- Therefore F(α) = L (as an IntermediateField F L)
  have htop : IntermediateField.adjoin F ({α} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hζ_mem : algebraMap K L ζ ∈ IntermediateField.adjoin F ({α} : Set L) := by
      rw [hζ_eq]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (pow_mem (IntermediateField.subset_adjoin F ({α} : Set L) rfl) k)
    have hK_mem : ∀ y : K, algebraMap K L y ∈ IntermediateField.adjoin F ({α} : Set L) := by
      intro y
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
      have hmk : AdjoinRoot.mk f q = Polynomial.aeval ζ q := (AdjoinRoot.aeval_eq q).symm
      rw [hmk, Polynomial.aeval_eq_sum_range, map_sum]
      apply sum_mem
      intro i _
      rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply F K L]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hζ_mem i)
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
    have hmk : AdjoinRoot.mk g r = Polynomial.aeval α r := (AdjoinRoot.aeval_eq r).symm
    rw [hmk, Polynomial.aeval_eq_sum_range]
    apply sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem (hK_mem _) (pow_mem (IntermediateField.subset_adjoin F ({α} : Set L) rfl) i)
  have hfin_FL : Module.Finite F L := by
    have : Module.Finite F K := hpbK.finite
    have : Module.Finite K L := hpbL.finite
    exact Module.Finite.trans K L
  have hα_int : IsIntegral F α := IsIntegral.of_finite F α
  have hmin_deg : (minpoly F α).natDegree = f.natDegree * k := by
    have h1 := IntermediateField.adjoin.finrank hα_int
    rw [htop, IntermediateField.finrank_top'] at h1
    omega
  set P : Polynomial F := f.comp (Polynomial.C c * Polynomial.X ^ k)
  have hP_aeval : Polynomial.aeval α P = 0 := by
    simp only [P, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      ← hζ_eq]
    rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hdvd : minpoly F α ∣ P := minpoly.dvd F α hP_aeval
  have hP_deg : P.natDegree = f.natDegree * k := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : f.natDegree = 0 := by
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      rcases mul_eq_zero.mp hP_deg.symm with h | h <;> omega
    exact hf_irr.out.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hf_ne, h1]; rfl))
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact hP_ne hu
  have hu_deg : u.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hu
    rw [hP_deg, Polynomial.natDegree_mul (minpoly.ne_zero hα_int) hu_ne, hmin_deg] at h1
    omega
  have hu_unit : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [Polynomial.degree_eq_natDegree hu_ne, hu_deg]; rfl)
  have hassoc : Associated (minpoly F α) P := ⟨hu_unit.unit, by rw [hu]; rfl⟩
  exact hassoc.irreducible (minpoly.irreducible hα_int)

/-- **Self-contained odd Capelli theorem:** over any field $F$ of characteristic $0$, for any odd
$k \ge 1$ and $a \in F$, if $a \notin F^p$ for every prime $p \mid k$, then $X^k - a$ is
irreducible in $F[X]$. -/
@[category research solved, AMS 11 12]
theorem irreducible_X_pow_sub_C_of_odd :
    ∀ k : ℕ, 1 ≤ k → Odd k → ∀ {F : Type*} [Field F] [CharZero F],
      ∀ a : F, (∀ p : ℕ, p.Prime → p ∣ k → ∀ b : F, b ^ p ≠ a) →
      Irreducible (Polynomial.X ^ k - Polynomial.C a) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hk_odd F _ _ a ha
    by_cases hk1 : k = 1
    · subst hk1
      simpa using Polynomial.irreducible_X_sub_C a
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨m, rfl⟩ := hpk
      have hp_odd : Odd p := (Nat.odd_mul.mp hk_odd).1
      have hm_odd : Odd m := (Nat.odd_mul.mp hk_odd).2
      have hm_pos : 1 ≤ m := by obtain ⟨t, rfl⟩ := hm_odd; omega
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hfp_irr : Irreducible (Polynomial.X ^ p - Polynomial.C a) :=
        irreducible_X_pow_prime_sub_C hp hp_odd (ha p hp ⟨m, rfl⟩)
      have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C a)) := ⟨hfp_irr⟩
      set K := AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)
      set β : K := AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C a)
      have hfp_monic : (Polynomial.X ^ p - Polynomial.C a).Monic :=
        Polynomial.monic_X_pow_sub_C a hp.ne_zero
      -- Norm of β from K to F is a (since p is odd!)
      have hnorm_β : Algebra.norm F β = a := by
        let hpb := AdjoinRoot.powerBasis hfp_monic.ne_zero
        have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly hpb
        rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hfp_monic] at h1
        simp only [hpb, AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim,
          Polynomial.natDegree_X_pow_sub_C] at h1
        have hc0 : (Polynomial.X ^ p - Polynomial.C a).coeff 0 = -a := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
            if_neg hp.ne_zero.symm, if_pos rfl, zero_sub]
        rw [hc0, Odd.neg_one_pow hp_odd, neg_one_mul, neg_neg] at h1
        exact h1
      -- β is not an r-th power in K for any prime r ∣ m
      have hβ_npow : ∀ r : ℕ, r.Prime → r ∣ m → ∀ γ : K, γ ^ r ≠ β := by
        intro r hr hrm γ hγ
        have h2 := congrArg (Algebra.norm F) hγ
        rw [map_pow, hnorm_β] at h2
        exact ha r hr (dvd_mul_of_dvd_right hrm p) (Algebra.norm F γ) h2
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
      have hg_irr : Irreducible (Polynomial.X ^ m - Polynomial.C β) :=
        ih m hm_lt hm_pos hm_odd β hβ_npow
      have hcomp := irreducible_comp_C_mul_X_pow_of_adjoinRoot hfp_monic
        (one_ne_zero : (1 : F) ≠ 0) hm_pos (by simpa using hg_irr)
      have hcomp_eq : (Polynomial.X ^ p - Polynomial.C a).comp
          (Polynomial.C 1 * Polynomial.X ^ m) = Polynomial.X ^ (p * m) - Polynomial.C a := by
        simp [Polynomial.sub_comp, Polynomial.pow_comp, ← pow_mul, mul_comm]
      rwa [hcomp_eq] at hcomp

/-- **Irreducibility of $\Phi_{2e}(A X^k)$ over $\mathbb{Q}$:** for odd $e \ge 1$, odd $k \ge 1$,
and $A \ge 1$, if every prime $p \mid k$ satisfies $p \nmid \varphi(2 e)$ and fails to divide
$v_q(A)$ for some prime $q$, then $\Phi_{2e}(A X^k)$ is irreducible in $\mathbb{Q}[X]$. -/
@[category research solved, AMS 11 12]
theorem irreducible_cyclotomic_comp_mul_X_pow {e k A : ℕ}
    (he_odd : Odd e) (hk_odd : Odd k) (hA : 1 ≤ A)
    (hp_cond : ∀ p : ℕ, p.Prime → p ∣ k →
      ¬ (p ∣ Nat.totient (2 * e)) ∧ ∃ q : ℕ, q.Prime ∧ ¬ (p ∣ padicValNat q A)) :
    Irreducible ((Polynomial.cyclotomic (2 * e) ℚ).comp
      (Polynomial.C (A : ℚ) * Polynomial.X ^ k)) := by
  have he_pos : 0 < e := by obtain ⟨t, rfl⟩ := he_odd; omega
  have hk_pos : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk_odd; omega
  have hcyc_monic : (Polynomial.cyclotomic (2 * e) ℚ).Monic := Polynomial.cyclotomic.monic (2 * e) ℚ
  have hcyc_irr : Irreducible (Polynomial.cyclotomic (2 * e) ℚ) := by
    have hirrZ : Irreducible (Polynomial.cyclotomic (2 * e) ℤ) :=
      Polynomial.cyclotomic.irreducible (by omega)
    have hprimZ : (Polynomial.cyclotomic (2 * e) ℤ).IsPrimitive :=
      (Polynomial.cyclotomic.monic (2 * e) ℤ).isPrimitive
    have hmap := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprimZ).mp hirrZ
    simpa [Polynomial.map_cyclotomic] using hmap
  have : Fact (Irreducible (Polynomial.cyclotomic (2 * e) ℚ)) := ⟨hcyc_irr⟩
  let K := AdjoinRoot (Polynomial.cyclotomic (2 * e) ℚ)
  let ζ : K := AdjoinRoot.root (Polynomial.cyclotomic (2 * e) ℚ)
  have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  apply irreducible_comp_C_mul_X_pow_of_adjoinRoot hcyc_monic hA_ne hk_pos
  apply irreducible_X_pow_sub_C_of_odd k hk_pos hk_odd
  intro p hp hpk γ hγ
  obtain ⟨hp_phi, q, hq, hp_vq⟩ := hp_cond p hp hpk
  let hpb := AdjoinRoot.powerBasis hcyc_monic.ne_zero
  have hdim : hpb.dim = Nat.totient (2 * e) := by
    simp only [hpb, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_cyclotomic]
  have hfin : Module.finrank ℚ K = Nat.totient (2 * e) := by
    rw [hpb.finrank, hdim]
  have hnorm_ζ_abs : |Algebra.norm ℚ ζ| = 1 := by
    have hζ_pow : ζ ^ (2 * e) = 1 := by
      have hdvd : Polynomial.cyclotomic (2 * e) ℚ ∣ Polynomial.X ^ (2 * e) - 1 :=
        Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * e) ℚ
      obtain ⟨q_poly, hq_poly⟩ := hdvd
      have h0 : Polynomial.aeval ζ (Polynomial.X ^ (2 * e) - 1 : Polynomial ℚ) = 0 := by
        rw [hq_poly, map_mul, show Polynomial.aeval ζ (Polynomial.cyclotomic (2 * e) ℚ) = 0 from
          AdjoinRoot.aeval_eq (Polynomial.cyclotomic (2 * e) ℚ) ▸ AdjoinRoot.mk_self, zero_mul]
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
      exact sub_eq_zero.mp h0
    have hpow_abs : |Algebra.norm ℚ ζ| ^ (2 * e) = 1 := by
      rw [← abs_pow, ← map_pow, hζ_pow, map_one, abs_one]
    have h2e_ne : 2 * e ≠ 0 := by omega
    have hnonneg : (0 : ℚ) ≤ |Algebra.norm ℚ ζ| := abs_nonneg _
    rcases lt_trichotomy |Algebra.norm ℚ ζ| 1 with hlt | heq | hgt
    · exfalso
      have : |Algebra.norm ℚ ζ| ^ (2 * e) < 1 ^ (2 * e) := pow_lt_pow_left₀ hlt hnonneg h2e_ne
      rw [one_pow, hpow_abs] at this; linarith
    · exact heq
    · exfalso
      have : (1 : ℚ) ^ (2 * e) < |Algebra.norm ℚ ζ| ^ (2 * e) := pow_lt_pow_left₀ hgt zero_le_one h2e_ne
      rw [one_pow, hpow_abs] at this; linarith
  have hAK_ne : algebraMap ℚ K (A : ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hA_ne
  have hγ_mul : γ ^ p * algebraMap ℚ K (A : ℚ) = ζ := by
    have hγ' : γ ^ p = ζ / algebraMap ℚ K (A : ℚ) := hγ
    rw [hγ', div_mul_cancel₀ _ hAK_ne]
  have hnorm_eq := congrArg (Algebra.norm ℚ) hγ_mul
  rw [map_mul, map_pow, Algebra.norm_algebraMap, hfin] at hnorm_eq
  set x : ℚ := Algebra.norm ℚ γ
  have hx_abs : |x| ^ p * (A : ℚ) ^ Nat.totient (2 * e) = 1 := by
    have h1 := congrArg abs hnorm_eq
    rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) A), hnorm_ζ_abs] at h1
    exact h1
  have hmul_Q : (|(x.num : ℚ)|) ^ p * (A : ℚ) ^ Nat.totient (2 * e) = (x.den : ℚ) ^ p := by
    have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
    have hx_eq : |x| = |(x.num : ℚ)| / (x.den : ℚ) := by
      conv_lhs => rw [← x.num_div_den]
      rw [abs_div, abs_of_pos hden_pos]
    rw [hx_eq, div_pow] at hx_abs
    have hden_p : ((x.den : ℚ) ^ p) ≠ 0 := pow_ne_zero p hden_pos.ne'
    field_simp [hden_p] at hx_abs
    linarith
  have hnat_eq : x.num.natAbs ^ p * A ^ Nat.totient (2 * e) = x.den ^ p := by
    have hcast : (((x.num.natAbs ^ p * A ^ Nat.totient (2 * e) : ℕ) : ℚ)) = ((x.den ^ p : ℕ) : ℚ) := by
      push_cast
      have hnum : ((x.num.natAbs : ℚ)) = |(x.num : ℚ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hnum]
      exact hmul_Q
    exact_mod_cast hcast
  have : Fact q.Prime := ⟨hq⟩
  have hnum_ne : x.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero, zero_mul] at hnat_eq
    exact pow_ne_zero p x.den_pos.ne' hnat_eq.symm
  have hv := congrArg (padicValNat q) hnat_eq
  rw [padicValNat.mul (pow_ne_zero p hnum_ne) (pow_ne_zero _ (by omega)),
    padicValNat.pow, padicValNat.pow, padicValNat.pow] at hv
  have hpdvd : p ∣ Nat.totient (2 * e) * padicValNat q A := by
    have hsub : Nat.totient (2 * e) * padicValNat q A =
        p * (padicValNat q x.den - padicValNat q x.num.natAbs) := by
      rw [Nat.mul_sub]
      omega
    exact ⟨padicValNat q x.den - padicValNat q x.num.natAbs, hsub⟩
  rcases hp.dvd_mul.mp hpdvd with h1 | h2
  · exact hp_phi h1
  · exact hp_vq h2

/- ### Section 4: Complete Balog–Wooley run pipeline under Schinzel's Hypothesis H -/

/-- Existence of arbitrarily large odd squarefree carry-passing cyclotomic exponents $g$
whose prime factors exceed any threshold $P_0$ and avoid $1 \pmod q$ for every odd prime $q \le P_0$.
Note: `cyclotomic_carry_of_two_mul_lt_three_totient` already clears every proper divisor $e \mid g$
with $\varphi(e)/e > 2/3$, and `cyclotomic_165_all_divisors_carry` witnesses $P_0 = 2$ with $g = 165$. -/
@[category API, AMS 11]
def CyclotomicCarryExponents : Prop :=
  ∀ P₀ : ℕ, ∃ g : ℕ, 3 ≤ g ∧ Odd g ∧ Squarefree g ∧
    (∀ p : ℕ, p.Prime → p ∣ g → P₀ < p ∧ ∀ q ≤ P₀, q.Prime → Odd q → ¬ (q ∣ p - 1)) ∧
    IsCarryPassingPoly (Polynomial.X ^ g + 1)
      ((Nat.divisors g).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ))

/-- Helper: produce $L$ distinct primes all strictly greater than $L$. -/
@[category API, AMS 11]
private lemma exists_distinct_primes_gt (L : ℕ) :
    ∃ q : Fin L → ℕ, (∀ j, (q j).Prime ∧ L < q j) ∧ Function.Injective q := by
  have hgen : ∀ n B : ℕ, ∃ q : Fin n → ℕ, (∀ j, (q j).Prime ∧ B < q j) ∧ Function.Injective q := by
    intro n
    induction n with
    | zero => intro _; exact ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩
    | succ k ihk =>
      intro B
      obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (B + 1)
      obtain ⟨q', hq'_pr, hq'_inj⟩ := ihk p
      refine ⟨Fin.cons p q', ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero]; exact ⟨hp_pr, by omega⟩
        · intro i; simp only [Fin.cons_succ]
          exact ⟨(hq'_pr i).1, by have := (hq'_pr i).2; omega⟩
      · intro i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro _; rfl
        · intro j' hij
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          have := (hq'_pr j').2; omega
        · intro i' hij
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          have := (hq'_pr i').2; omega
        · intro i' j' hij
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hq'_inj hij)
  exact hgen L L

/-- Helper: inductively select $L$ pairwise coprime odd squarefree carry-passing exponents
$g_0, \dots, g_{L-1}$ with all prime factors $> P_{\max}$ and $p \nmid (r - 1)$ for all primes
$p \mid g_i$ and $r \mid g_j$ ($i \neq j$). -/
@[category API, AMS 11]
private lemma exists_pairwise_coprime_carry_exponents (hExp : CyclotomicCarryExponents)
    (L Pmax : ℕ) :
    ∃ g : Fin L → ℕ,
      (∀ j, 3 ≤ g j ∧ Odd (g j) ∧ Squarefree (g j)) ∧
      (∀ j p, p.Prime → p ∣ g j → Pmax < p ∧ ∀ q ≤ Pmax, q.Prime → Odd q → ¬ (q ∣ p - 1)) ∧
      (∀ i j, i ≠ j → Nat.Coprime (g i) (g j)) ∧
      (∀ i j p r, i ≠ j → p.Prime → p ∣ g i → r.Prime → r ∣ g j → ¬ (p ∣ r - 1)) ∧
      (∀ j, IsCarryPassingPoly (Polynomial.X ^ g j + 1)
        ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ))) := by
  induction L generalizing Pmax with
  | zero =>
    exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0,
      fun i => i.elim0, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨g0, hg0_3, hg0_odd, hg0_sqf, hg0_pr, hg0_carry⟩ := hExp Pmax
    obtain ⟨g', hg'_basic, hg'_gt, hg'_cop, hg'_ncong, hg'_carry⟩ := ih (max Pmax g0)
    refine ⟨Fin.cons g0 g', ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact Fin.cases ⟨hg0_3, hg0_odd, hg0_sqf⟩ hg'_basic j
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro p hp hpdvd; exact hg0_pr p hp hpdvd
      · intro i p hp hpdvd
        have hi := hg'_gt i p hp hpdvd
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hi.1,
          fun q hq hqpr hqodd => hi.2 q (le_trans hq (le_max_left _ _)) hqpr hqodd⟩
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        apply Nat.coprime_of_dvd
        intro p hp hp0 hpj
        have hgt : max Pmax g0 < p := (hg'_gt j' p hp hpj).1
        have hle : p ≤ g0 := Nat.le_of_dvd (by omega) hp0
        omega
      · intro i' _
        apply Nat.coprime_of_dvd
        intro p hp hpi hp0
        have hgt : max Pmax g0 < p := (hg'_gt i' p hp hpi).1
        have hle : p ≤ g0 := Nat.le_of_dvd (by omega) hp0
        omega
      · intro j' i' hij
        exact hg'_cop i' j' (fun h => hij (congrArg Fin.succ h))
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro p r hij; exact absurd rfl hij
      · intro j' p r _ hp hpi hr hrj
        simp only [Fin.cons_zero, Fin.cons_succ] at hpi hrj
        have hp_le : p ≤ max Pmax g0 := le_trans (Nat.le_of_dvd (by omega) hpi) (le_max_right _ _)
        have hp_odd : Odd p := by
          obtain ⟨t, ht⟩ := hpi
          rw [ht] at hg0_odd
          exact (Nat.odd_mul.mp hg0_odd).1
        exact (hg'_gt j' r hr hrj).2 p hp_le hp hp_odd
      · intro i' p r _ hp hpi hr hrj
        simp only [Fin.cons_zero, Fin.cons_succ] at hpi hrj
        have hgt : max Pmax g0 < p := (hg'_gt i' p hp hpi).1
        have hle : r ≤ g0 := Nat.le_of_dvd (by omega) hrj
        exact Nat.not_dvd_of_pos_of_lt (by have := hr.two_le; omega) (by omega)
      · intro j' i' p r hij hp hpi hr hrj
        simp only [Fin.cons_succ] at hpi hrj
        exact hg'_ncong i' j' p r (fun h => hij (congrArg Fin.succ h)) hp hpi hr hrj
    · intro j
      exact Fin.cases hg0_carry hg'_carry j

/-- Helper: small-prime carry clearing lemma. If $p^{E + B} \mid M + p^E$ and $0 < c < p^E / 2$,
then $v_p\binom{2(M+c)}{M+c} \ge B$ and $v_p(M + c) = v_p(c)$. -/
@[category API, AMS 11]
private lemma small_prime_carry_of_mod_eq {p E B M c : ℕ}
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
    rw [padicValNat_centralBinom_eq_count hp hMc_pos hK_lt]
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

/-- Helper: given prime $p$, $B \ge 1$, $u$ coprime to $p$, and $G$ coprime to $\varphi(p^B)$,
there exists $r \in \mathbb{N}$ such that $p^B \mid u r^G + 1$. -/
@[category API, AMS 11]
private lemma exists_neg_one_pow_root_mod_prime_pow {p B G u : ℕ}
    (hp : p.Prime) (_hB : 1 ≤ B) (hcop_u : Nat.Coprime p u)
    (hcop_G : Nat.Coprime G (p ^ B).totient) :
    ∃ r : ℕ, p ^ B ∣ u * r ^ G + 1 := by
  have hpb_pos : 0 < p ^ B := pow_pos hp.pos B
  have : NeZero (p ^ B) := ⟨hpb_pos.ne'⟩
  have hcop_u' : Nat.Coprime u (p ^ B) := (hcop_u.pow_left B).symm
  let uu : (ZMod (p ^ B))ˣ := ZMod.unitOfCoprime u hcop_u'
  let neg1 : (ZMod (p ^ B))ˣ := ⟨-1, -1, by ring, by ring⟩
  let v : (ZMod (p ^ B))ˣ := neg1 * uu⁻¹
  have hcard : Fintype.card (ZMod (p ^ B))ˣ = (p ^ B).totient := ZMod.card_units_eq_totient (p ^ B)
  have htot_pos : 0 < (p ^ B).totient := Nat.totient_pos.mpr hpb_pos
  have : NeZero (p ^ B).totient := ⟨htot_pos.ne'⟩
  let g_unit : (ZMod (p ^ B).totient)ˣ := ZMod.unitOfCoprime G hcop_G
  let d : ℕ := ((g_unit⁻¹ : (ZMod (p ^ B).totient)ˣ) : ZMod (p ^ B).totient).val
  have hGd_mod : G * d ≡ 1 [MOD (p ^ B).totient] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hd_cast : (d : ZMod (p ^ B).totient) = ((g_unit⁻¹ : (ZMod (p ^ B).totient)ˣ) : ZMod (p ^ B).totient) :=
      ZMod.natCast_zmod_val _
    have hg_cast : (G : ZMod (p ^ B).totient) = (g_unit : ZMod (p ^ B).totient) :=
      (ZMod.coe_unitOfCoprime G hcop_G).symm
    rw [hd_cast, hg_cast, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let r : ℕ := ((v ^ d : (ZMod (p ^ B))ˣ) : ZMod (p ^ B)).val
  refine ⟨r, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hr_cast : (r : ZMod (p ^ B)) = ((v ^ d : (ZMod (p ^ B))ˣ) : ZMod (p ^ B)) :=
    ZMod.natCast_zmod_val _
  have hpow_v : (v ^ d) ^ G = v := by
    rw [← pow_mul, mul_comm d G]
    have htot_ge1 : 1 ≤ (p ^ B).totient := htot_pos
    rcases eq_or_lt_of_le htot_ge1 with htot1 | htot_gt1
    · have hv1 : v = 1 := by
        have h := pow_card_eq_one (x := v)
        rw [hcard, ← htot1, pow_one] at h
        exact h
      rw [hv1, one_pow]
    · have hdiv : G * d = (p ^ B).totient * (G * d / (p ^ B).totient) + 1 := by
        have h1 := Nat.div_add_mod (G * d) (p ^ B).totient
        have h2 : (G * d) % (p ^ B).totient = 1 := by
          rw [hGd_mod, Nat.mod_eq_of_lt htot_gt1]
        omega
      rw [hdiv, pow_add, pow_mul, ← hcard, pow_card_eq_one, one_pow, one_mul, pow_one]
  have huu : (uu : ZMod (p ^ B)) = (u : ZMod (p ^ B)) := ZMod.coe_unitOfCoprime u hcop_u'
  push_cast
  rw [hr_cast, ← Units.val_pow_eq_pow_val, hpow_v, ← huu]
  have hmul : (uu : ZMod (p ^ B)) * (v : ZMod (p ^ B)) = -1 := by
    have : uu * v = neg1 := by simp [v, mul_comm neg1, ← mul_assoc]
    have h2 := congrArg Units.val this
    simpa [neg1] using h2
  rw [hmul]; ring

/-- Helper: affine linear substitution $X \mapsto Q X + r_0$ ($Q \neq 0$) preserves
irreducibility over $\mathbb{Q}$. -/
@[category API, AMS 11 12]
private lemma irreducible_comp_linear_rat {P : Polynomial ℚ} (hP : Irreducible P)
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

/-- Helper: if $P \in \mathbb{Z}[X]$ has no fixed prime divisor (for every prime $p$ there exists
$w \in \mathbb{Z}$ with $p \nmid P(w)$), then $P$ is primitive. -/
@[category API, AMS 11]
private lemma isPrimitive_of_no_fixed_prime_divisor {P : Polynomial ℤ}
    (hadm : ∀ p : ℕ, p.Prime → ∃ w : ℤ, ¬ ((p : ℤ) ∣ P.eval w)) :
    P.IsPrimitive := by
  intro r hr
  by_contra hnotu
  have hr_ne0 : r ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero, zero_dvd_iff] at hr
    obtain ⟨w, hw⟩ := hadm 2 Nat.prime_two
    rw [hr, Polynomial.eval_zero] at hw
    exact hw (dvd_zero _)
  have hr_na_ne1 : r.natAbs ≠ 1 := by
    intro h1
    apply hnotu
    rw [Int.isUnit_iff_natAbs_eq]
    exact h1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hr_na_ne1
  have hp_dvd_r : (p : ℤ) ∣ r := Int.natCast_dvd.mpr hpdvd
  obtain ⟨Q, hQ⟩ := hr
  obtain ⟨w, hw⟩ := hadm p hp
  apply hw
  rw [hQ, Polynomial.eval_mul, Polynomial.eval_C]
  exact dvd_mul_of_dvd_left hp_dvd_r _

/-- Helper: composition with a positive-LC polynomial $h$ of degree $\ge 1$ and scaling by a
positive integer $c > 0$ preserves the negative-LC carry condition. -/
@[category API, AMS 11]
private lemma carryPassing_comp_pos_lc {N P A R h : Polynomial ℤ} {k c : ℕ}
    (hc : 0 < c) (hAlc : 0 < A.leadingCoeff) (hRlc : R.leadingCoeff < 0)
    (hdeg : R.natDegree < k * P.natDegree) (heq : N = A * P ^ k + R)
    (hh_lc : 0 < h.leadingCoeff) (hh_deg : 1 ≤ h.natDegree) :
    0 < (Polynomial.C (c : ℤ) * A.comp h).leadingCoeff ∧
    (Polynomial.C (c : ℤ) * R.comp h).leadingCoeff < 0 ∧
    (Polynomial.C (c : ℤ) * R.comp h).natDegree < k * (P.comp h).natDegree ∧
    Polynomial.C (c : ℤ) * N.comp h =
      (Polynomial.C (c : ℤ) * A.comp h) * (P.comp h) ^ k + (Polynomial.C (c : ℤ) * R.comp h) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  have hA_comp_lc : (A.comp h).leadingCoeff = A.leadingCoeff * h.leadingCoeff ^ A.natDegree :=
    Polynomial.leadingCoeff_comp (by omega)
  have hR_comp_lc : (R.comp h).leadingCoeff = R.leadingCoeff * h.leadingCoeff ^ R.natDegree :=
    Polynomial.leadingCoeff_comp (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hA_comp_lc]
    exact mul_pos hcZ (mul_pos hAlc (pow_pos hh_lc _))
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hR_comp_lc]
    have hpos : 0 < (c : ℤ) * h.leadingCoeff ^ R.natDegree := mul_pos hcZ (pow_pos hh_lc _)
    nlinarith
  · rw [Polynomial.natDegree_C_mul hcZ.ne', Polynomial.natDegree_comp, Polynomial.natDegree_comp]
    have hmul : R.natDegree * h.natDegree < (k * P.natDegree) * h.natDegree :=
      Nat.mul_lt_mul_of_pos_right hdeg (by omega)
    linarith
  · rw [heq, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp]
    ring

/-- Helper: distinct polynomials $P_1, P_2 \in \mathbb{Z}[X]$ with positive leading coefficients
eventually have distinct positive evaluations. -/
@[category API, AMS 11]
private lemma distinct_irred_polys_eventually_ne_eval {P₁ P₂ : Polynomial ℤ}
    (hlc1 : 0 < P₁.leadingCoeff) (hlc2 : 0 < P₂.leadingCoeff) (hne : P₁ ≠ P₂) :
    ∃ Z₀ : ℕ, ∀ z ≥ Z₀, (P₁.eval (z : ℤ)).natAbs ≠ (P₂.eval (z : ℤ)).natAbs := by
  obtain ⟨Z₁, hZ₁⟩ := eval_int_pos_eventually' P₁ hlc1
  obtain ⟨Z₂, hZ₂⟩ := eval_int_pos_eventually' P₂ hlc2
  have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hZ_diff : ∃ Z₃ : ℕ, ∀ z ≥ Z₃, P₁.eval (z : ℤ) ≠ P₂.eval (z : ℤ) := by
    by_cases hpos : 0 < (P₁ - P₂).leadingCoeff
    · obtain ⟨Z₃, hZ₃⟩ := eval_int_pos_eventually' (P₁ - P₂) hpos
      exact ⟨Z₃, fun z hz heq => by have := hZ₃ z hz; simp [heq] at this⟩
    · have hneg : 0 < (P₂ - P₁).leadingCoeff := by
        have hlc_ne : (P₁ - P₂).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne
        have hrew : P₂ - P₁ = -(P₁ - P₂) := by ring
        rw [hrew, Polynomial.leadingCoeff_neg]; omega
      obtain ⟨Z₃, hZ₃⟩ := eval_int_pos_eventually' (P₂ - P₁) hneg
      exact ⟨Z₃, fun z hz heq => by have := hZ₃ z hz; simp [heq] at this⟩
  obtain ⟨Z₃, hZ₃⟩ := hZ_diff
  refine ⟨max (max Z₁ Z₂) Z₃, fun z hz heq => ?_⟩
  have hp1 : 0 < P₁.eval (z : ℤ) := hZ₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz)
  have hp2 : 0 < P₂.eval (z : ℤ) := hZ₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz)
  exact hZ₃ z (le_trans (le_max_right _ _) hz) (by omega)

/-- Helper: product of `s.toList.map f` equals `∏ x ∈ s, f x`. -/
@[category API, AMS 11]
private lemma list_map_prod_toList {α M : Type*} [CommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]

/-- Helper: product of `l.flatMap f` equals `(l.map (fun x => (f x).prod)).prod`. -/
@[category API, AMS 11]
private lemma list_prod_flatMap {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map (fun x => (f x).prod)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- **Complete Balog–Wooley conditional proof of Erdős Problem #389 under Schinzel's Hypothesis H:**
assuming `SchinzelHypothesisH` and `CyclotomicCarryExponents`, the official `Erdos389.erdos_389`
statement holds with infinitely many valid $k$ for every $n \ge 1$.

For every run length $L \ge 1$, this theorem explicitly constructs the Balog–Wooley polynomial run
$$M_L(w) + (K + j) = (K + j) \cdot \left(\left(A_j (Q w + r_0)^{k_j}\right)^{g_j} + 1\right)
  \qquad (0 \le j < L),$$
proves irreducibility of every factor $\Phi_{2e}(A_j (Q w + r_0)^{k_j})$ in $\mathbb{Z}[w]$,
admissibility (no fixed prime divisor), small-prime carry clearing for all $p \mid (K + j)$,
and large-prime carry passing via `poly_neg_lc_base_carry_eventually`. -/
@[category research solved, AMS 11 12]
theorem erdos_389_of_schinzel_H_and_cyclotomic_exponents
    (hH : SchinzelHypothesisH) (hExp : CyclotomicCarryExponents) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  apply erdos_389_infinitely_many_of_infinitely_many_runs_in_A
  intro L N₀
  by_cases hL0 : L = 0
  · subst hL0; exact ⟨N₀, le_refl _, fun j hj => by omega⟩
  -- Step 1: Pick L distinct primes q_0, ..., q_{L-1} > L
  obtain ⟨q, hq_pr, hq_inj⟩ := exists_distinct_primes_gt L
  -- Step 2: Pick K ≥ 1 with K + j ≡ q j [MOD (q j)^2] via CRT
  have hq2_pw : List.Pairwise (Function.onFun Nat.Coprime (fun j : Fin L => (q j) ^ 2))
      (List.finRange L) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_finRange, Function.onFun]
    have hne : (⟨a, by simpa using ha⟩ : Fin L) ≠ ⟨b, by simpa using hb⟩ := by
      intro h; exact hab.ne (congrArg Fin.val h)
    have hqne : q ⟨a, by simpa using ha⟩ ≠ q ⟨b, by simpa using hb⟩ := fun h => hne (hq_inj h)
    exact ((Nat.coprime_primes (hq_pr _).1 (hq_pr _).1).mpr hqne).pow 2 2
  obtain ⟨K₀, hK₀⟩ := Nat.chineseRemainderOfList
    (fun j : Fin L => (q j) ^ 2 + q j - j.val)
    (fun j : Fin L => (q j) ^ 2)
    (List.finRange L) hq2_pw
  let Qq : ℕ := ∏ j : Fin L, (q j) ^ 2
  let K : ℕ := K₀ + Qq
  have hK_pos : 1 ≤ K := by
    have : 1 ≤ Qq := Finset.one_le_prod' (fun j _ => pow_pos (hq_pr j).1.pos 2)
    omega
  have hK_mod : ∀ j : Fin L, K + j.val ≡ q j [MOD (q j) ^ 2] := by
    intro j
    have hmem : j ∈ List.finRange L := List.mem_finRange j
    have h0 := hK₀ j hmem
    have hQq_dvd : (q j) ^ 2 ∣ Qq := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hK_eq : K ≡ K₀ [MOD (q j) ^ 2] := by
      obtain ⟨m, hm⟩ := hQq_dvd
      show (K₀ + Qq) % (q j) ^ 2 = K₀ % (q j) ^ 2
      rw [hm, Nat.add_mul_mod_self_left]
    have h1 := hK_eq.trans h0
    have h2 := h1.add_right j.val
    have hsub : (q j) ^ 2 + q j - j.val + j.val = (q j) ^ 2 + q j := by
      have := (hq_pr j).2; have := j.isLt; omega
    rw [hsub] at h2
    have h3 : (q j) ^ 2 + q j ≡ q j [MOD (q j) ^ 2] := by
      show ((q j) ^ 2 + q j) % (q j) ^ 2 = q j % (q j) ^ 2
      rw [Nat.add_mod_left]
    exact h2.trans h3
  have hv_q_self : ∀ j : Fin L, padicValNat (q j) (K + j.val) = 1 := by
    intro j
    have : Fact (q j).Prime := ⟨(hq_pr j).1⟩
    have hmod := hK_mod j
    have hlt : q j < (q j) ^ 2 := by have := (hq_pr j).1.two_le; nlinarith
    have h1' : (K + j.val) % (q j) ^ 2 = q j := by
      rw [hmod, Nat.mod_eq_of_lt hlt]
    have h1 : q j ∣ K + j.val := by
      rw [← Nat.div_add_mod (K + j.val) ((q j) ^ 2), h1']
      exact dvd_add (dvd_mul_of_dvd_left ⟨q j, by ring⟩ _) (dvd_refl _)
    have h2 : ¬ ((q j) ^ 2 ∣ K + j.val) := by
      intro hdvd
      have hm0 : (K + j.val) % (q j) ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [h1'] at hm0
      have := (hq_pr j).1.pos; omega
    have hle1 : 1 ≤ padicValNat (q j) (K + j.val) :=
      one_le_padicValNat_of_dvd (by omega) h1
    have hlt2 : padicValNat (q j) (K + j.val) < 2 := by
      by_contra hge; push Not at hge
      exact h2 (dvd_trans (Nat.pow_dvd_pow (q j) hge) pow_padicValNat_dvd)
    omega
  have hv_q_other : ∀ i j : Fin L, i ≠ j → padicValNat (q i) (K + j.val) = 0 := by
    intro i j hij
    have : Fact (q i).Prime := ⟨(hq_pr i).1⟩
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd_j
    have hdvd_i : q i ∣ K + i.val := by
      have hv1 := hv_q_self i
      have : (q i) ^ 1 ∣ K + i.val := hv1 ▸ pow_padicValNat_dvd
      simpa using this
    have hqi_gt : L < q i := (hq_pr i).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hdiff : q i ∣ j.val - i.val := by
        have heq : (K + i.val) + (j.val - i.val) = K + j.val := by omega
        exact (Nat.dvd_add_right hdvd_i).mp (heq ▸ hdvd_j)
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := j.isLt; omega) hdiff
    · have hdiff : q i ∣ i.val - j.val := by
        have heq : (K + j.val) + (i.val - j.val) = K + i.val := by omega
        exact (Nat.dvd_add_right hdvd_j).mp (heq ▸ hdvd_i)
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := i.isLt; omega) hdiff
  -- Step 3: Pick L pairwise coprime odd squarefree carry-passing exponents g_0, ..., g_{L-1}
  let Pmax : ℕ := K + L
  obtain ⟨g, hg_basic, hg_gt, hg_cop, hg_ncong, hg_carry⟩ :=
    exists_pairwise_coprime_carry_exponents hExp L Pmax
  let G : ℕ := ∏ j : Fin L, g j
  have hG_pos : 1 ≤ G := Finset.one_le_prod' (fun j _ => by have := (hg_basic j).1; omega)
  have hG_odd : Odd G := by
    have : ∀ s : Finset (Fin L), Odd (∏ j ∈ s, g j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih => rw [Finset.prod_cons]; exact (hg_basic a).2.1.mul ih
    exact this Finset.univ
  have hG_primes_gt : ∀ p : ℕ, p.Prime → p ∣ G → Pmax < p := by
    intro p hp hpG
    obtain ⟨j, _, hpj⟩ := hp.prime.exists_mem_finset_dvd hpG
    exact (hg_gt j p hp hpj).1
  -- Step 4: For each prime p ≤ Pmax, choose exponent E p ≡ v_p(K + j) [MOD g j]
  have hg_pw : List.Pairwise (Function.onFun Nat.Coprime g) (List.finRange L) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_finRange, Function.onFun]
    exact hg_cop _ _ (fun h => hab.ne (congrArg Fin.val h))
  have hE_exists : ∀ p : ℕ, ∃ E : ℕ,
      (∀ j : Fin L, E ≡ padicValNat p (K + j.val) [MOD g j]) ∧
      (p.Prime → ∀ j : Fin L, padicValNat p (K + j.val) < E) ∧
      (p.Prime → 2 * (K + L) < p ^ E) := by
    intro p
    obtain ⟨e₀, he₀⟩ := Nat.chineseRemainderOfList
      (fun j : Fin L => padicValNat p (K + j.val)) g (List.finRange L) hg_pw
    refine ⟨e₀ + (Pmax + 2) * G, ?_, ?_, ?_⟩
    · intro j
      have hgj : g j ∣ G := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h1 : e₀ + (Pmax + 2) * G ≡ e₀ [MOD g j] := by
        obtain ⟨m, hm⟩ := hgj
        rw [hm]
        show (e₀ + (Pmax + 2) * (g j * m)) % g j = e₀ % g j
        rw [show (Pmax + 2) * (g j * m) = g j * ((Pmax + 2) * m) by ring,
          Nat.add_mul_mod_self_left]
      exact h1.trans (he₀ j (List.mem_finRange j))
    · intro hp j
      have : Fact p.Prime := ⟨hp⟩
      have hle : padicValNat p (K + j.val) ≤ K + j.val := by
        have h1 : p ^ padicValNat p (K + j.val) ≤ K + j.val :=
          Nat.le_of_dvd (by omega) pow_padicValNat_dvd
        have h2 : padicValNat p (K + j.val) < 2 ^ padicValNat p (K + j.val) :=
          Nat.lt_two_pow_self
        have h3 : 2 ^ padicValNat p (K + j.val) ≤ p ^ padicValNat p (K + j.val) :=
          Nat.pow_le_pow_left hp.two_le _
        omega
      have := j.isLt
      have : Pmax + 2 ≤ (Pmax + 2) * G := Nat.le_mul_of_pos_right _ hG_pos
      omega
    · intro hp
      have hE_ge : Pmax + 2 ≤ e₀ + (Pmax + 2) * G := by
        have : Pmax + 2 ≤ (Pmax + 2) * G := Nat.le_mul_of_pos_right _ hG_pos
        omega
      have h2_lt : 2 * Pmax < 2 ^ (Pmax + 2) := by
        have h1 : Pmax + 1 < 2 ^ (Pmax + 1) := Nat.lt_two_pow_self
        rw [pow_succ']
        omega
      calc 2 * (K + L) = 2 * Pmax := rfl
        _ < 2 ^ (Pmax + 2) := h2_lt
        _ ≤ p ^ (Pmax + 2) := Nat.pow_le_pow_left hp.two_le _
        _ ≤ p ^ (e₀ + (Pmax + 2) * G) := Nat.pow_le_pow_right hp.pos hE_ge
  choose E hE_mod hE_gt hE_pow using hE_exists
  -- Step 5: Define C = ∏_{p ≤ Pmax prime} p^{E p} and A_j = (C / (K + j))^{1 / g_j}
  let S_pr : Finset ℕ := (Finset.range (Pmax + 1)).filter Nat.Prime
  let C : ℕ := ∏ p ∈ S_pr, p ^ (E p)
  have hC_pos : 0 < C := Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hv_C : ∀ p : ℕ, p.Prime → padicValNat p C = if p ≤ Pmax then E p else 0 := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hprod_val : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) →
        padicValNat p (∏ r ∈ s, r ^ (E r)) = if p ∈ s then E p else 0 := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
        have ha_pr : a.Prime := hs a (Finset.mem_cons_self a s')
        have hs'_pr : ∀ r ∈ s', r.Prime := fun r hr => hs r (Finset.mem_cons_of_mem hr)
        have hprod_ne : (∏ r ∈ s', r ^ (E r)) ≠ 0 :=
          (Finset.prod_pos (fun r hr => pow_pos (hs'_pr r hr).pos _)).ne'
        rw [Finset.prod_cons, padicValNat.mul (pow_ne_zero _ ha_pr.ne_zero) hprod_ne,
          padicValNat.pow, ih hs'_pr]
        by_cases hpa : p = a
        · subst hpa
          simp [ha]
        · have h0 : padicValNat p a = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun hd => hpa ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp hd))
          simp [h0, hpa]
    rw [hprod_val S_pr (fun r hr => (Finset.mem_filter.mp hr).2)]
    simp [S_pr, hp]
  let A : Fin L → ℕ := fun j =>
    ∏ p ∈ S_pr, p ^ ((E p - padicValNat p (K + j.val)) / g j)
  have hA_pos : ∀ j, 0 < A j := fun j =>
    Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hv_A : ∀ j : Fin L, ∀ p : ℕ, p.Prime →
      padicValNat p (A j) = if p ≤ Pmax then (E p - padicValNat p (K + j.val)) / g j else 0 := by
    intro j p hp
    have : Fact p.Prime := ⟨hp⟩
    have hprod_val : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime) →
        padicValNat p (∏ r ∈ s, r ^ ((E r - padicValNat r (K + j.val)) / g j)) =
          if p ∈ s then (E p - padicValNat p (K + j.val)) / g j else 0 := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
        have ha_pr : a.Prime := hs a (Finset.mem_cons_self a s')
        have hs'_pr : ∀ r ∈ s', r.Prime := fun r hr => hs r (Finset.mem_cons_of_mem hr)
        have hprod_ne : (∏ r ∈ s', r ^ ((E r - padicValNat r (K + j.val)) / g j)) ≠ 0 :=
          (Finset.prod_pos (fun r hr => pow_pos (hs'_pr r hr).pos _)).ne'
        rw [Finset.prod_cons, padicValNat.mul (pow_ne_zero _ ha_pr.ne_zero) hprod_ne,
          padicValNat.pow, ih hs'_pr]
        by_cases hpa : p = a
        · subst hpa
          simp [ha]
        · have h0 : padicValNat p a = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun hd => hpa ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp hd))
          simp [h0, hpa]
    rw [hprod_val S_pr (fun r hr => (Finset.mem_filter.mp hr).2)]
    simp [S_pr, hp]
  have hC_eq_Kj_A : ∀ j : Fin L, (K + j.val) * (A j) ^ (g j) = C := by
    intro j
    apply Nat.eq_of_factorization_eq (mul_ne_zero (by omega) (pow_ne_zero _ (hA_pos j).ne')) hC_pos.ne'
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul (by omega) (pow_ne_zero _ (hA_pos j).ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        hv_C p hp, hv_A j p hp]
      by_cases hle : p ≤ Pmax
      · simp only [hle, ↓reduceIte]
        have hmod : E p % g j = padicValNat p (K + j.val) % g j := hE_mod p j
        have hlt := hE_gt p hp j
        have hgpos : 0 < g j := by have := (hg_basic j).1; omega
        have hdvd : g j ∣ E p - padicValNat p (K + j.val) :=
          Nat.dvd_of_mod_eq_zero (by
            have h1 := Nat.div_add_mod (E p) (g j)
            have h2 := Nat.div_add_mod (padicValNat p (K + j.val)) (g j)
            have h3 : E p - padicValNat p (K + j.val) =
                g j * (E p / g j - padicValNat p (K + j.val) / g j) := by
              rw [Nat.mul_sub]; omega
            rw [h3, Nat.mul_mod_right])
        rw [Nat.mul_div_cancel' hdvd]
        omega
      · simp only [hle, ↓reduceIte, mul_zero, add_zero]
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        have : p ≤ K + j.val := Nat.le_of_dvd (by omega) hd
        have := j.isLt
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hp_dvd_A : ∀ j : Fin L, ∀ p : ℕ, p.Prime → p ≤ Pmax → p ∣ A j := by
    intro j p hp hle
    have : Fact p.Prime := ⟨hp⟩
    have hlt := hE_gt p hp j
    have hmod : E p % g j = padicValNat p (K + j.val) % g j := hE_mod p j
    have hgpos : 0 < g j := by have := (hg_basic j).1; omega
    have hdvd : g j ∣ E p - padicValNat p (K + j.val) := by
      have h1 := Nat.div_add_mod (E p) (g j)
      have h2 := Nat.div_add_mod (padicValNat p (K + j.val)) (g j)
      refine ⟨E p / g j - padicValNat p (K + j.val) / g j, ?_⟩
      rw [Nat.mul_sub]; omega
    have hq_pos : 1 ≤ (E p - padicValNat p (K + j.val)) / g j := by
      obtain ⟨t, ht⟩ := hdvd
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at ht
        omega
      rw [ht, Nat.mul_div_cancel_left t hgpos]
      exact ht_pos
    have hvpos : 1 ≤ padicValNat p (A j) := by rw [hv_A j p hp]; simp [hle, hq_pos]
    exact dvd_trans (dvd_pow_self p (by omega)) (pow_padicValNat_dvd (p := p) (n := A j))
  -- Step 6: Build Q and r₀ via CRT for small-prime carries at all primes p ≤ Pmax
  let B : ℕ := Pmax + 1
  have hQ_exists : ∃ r₀ : ℕ, ∀ p ∈ S_pr, p ^ (E p + B) ∣ C * r₀ ^ G + p ^ (E p) := by
    let Q_mod : ℕ → ℕ := fun p => p ^ B
    have hS_pw : List.Pairwise (Function.onFun Nat.Coprime Q_mod) S_pr.toList := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [Function.onFun, Q_mod]
      have hnd := S_pr.nodup_toList
      have hne : S_pr.toList[a] ≠ S_pr.toList[b] := fun h =>
        hab.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (show (fun i : Fin S_pr.toList.length => S_pr.toList[i.val]) ⟨a, ha⟩ = (fun i : Fin S_pr.toList.length => S_pr.toList[i.val]) ⟨b, hb⟩ from h)))
      have ha_pr : S_pr.toList[a].Prime :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem ha))).2
      have hb_pr : S_pr.toList[b].Prime :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hb))).2
      exact ((Nat.coprime_primes ha_pr hb_pr).mpr hne).pow B B
    have hr_each : ∀ p : ℕ, p ∈ S_pr → ∃ r : ℕ, p ^ B ∣ (C / p ^ (E p)) * r ^ G + 1 := by
      intro p hpS
      have hp : p.Prime := (Finset.mem_filter.mp hpS).2
      have hple : p ≤ Pmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpS).1)
      have : Fact p.Prime := ⟨hp⟩
      have hpe_dvd : p ^ (E p) ∣ C := by
        have : padicValNat p C = E p := by rw [hv_C p hp]; simp [hple]
        rw [← this]; exact pow_padicValNat_dvd
      have hcop_u : Nat.Coprime p (C / p ^ (E p)) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro hpdvd
        have h1 : p ^ (E p + 1) ∣ C := by
          rw [pow_succ]
          obtain ⟨t, ht⟩ := hpdvd
          refine ⟨t, ?_⟩
          have hmul := Nat.mul_div_cancel' hpe_dvd
          rw [ht] at hmul
          linarith
        have h2 : padicValNat p C = E p := by rw [hv_C p hp]; simp [hple]
        exact pow_succ_padicValNat_not_dvd hC_pos.ne' (h2 ▸ h1)
      have hcop_G : Nat.Coprime G (p ^ B).totient := by
        apply Nat.coprime_of_dvd
        intro r hr hrG hrtot
        have hr_gt : Pmax < r := hG_primes_gt r hr hrG
        rw [Nat.totient_prime_pow hp (by omega : 0 < B)] at hrtot
        rcases hr.dvd_mul.mp hrtot with h1 | h2
        · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
          omega
        · have : r ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) h2
          omega
      exact exists_neg_one_pow_root_mod_prime_pow hp (by omega : 1 ≤ B) hcop_u hcop_G
    let r_loc : ℕ → ℕ := fun p => if hp : p ∈ S_pr then (hr_each p hp).choose else 0
    have hr_loc : ∀ p : ℕ, p ∈ S_pr → p ^ B ∣ (C / p ^ (E p)) * (r_loc p) ^ G + 1 := by
      intro p hp
      simp only [r_loc, dif_pos hp]
      exact (hr_each p hp).choose_spec
    obtain ⟨r₀, hr₀⟩ := Nat.chineseRemainderOfList r_loc Q_mod S_pr.toList hS_pw
    refine ⟨r₀, fun p hpS => ?_⟩
    have hp : p.Prime := (Finset.mem_filter.mp hpS).2
    have hple : p ≤ Pmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpS).1)
    have : Fact p.Prime := ⟨hp⟩
    have hpe_dvd : p ^ (E p) ∣ C := by
      have : padicValNat p C = E p := by rw [hv_C p hp]; simp [hple]
      rw [← this]; exact pow_padicValNat_dvd
    have hmod_r : r₀ ≡ r_loc p [MOD p ^ B] := hr₀ p (Finset.mem_toList.mpr hpS)
    have h1 : (C / p ^ (E p)) * r₀ ^ G + 1 ≡ (C / p ^ (E p)) * (r_loc p) ^ G + 1 [MOD p ^ B] :=
      ((hmod_r.pow G).mul_left _).add_right 1
    have h2 : p ^ B ∣ (C / p ^ (E p)) * r₀ ^ G + 1 := by
      have h0 : ((C / p ^ (E p)) * (r_loc p) ^ G + 1) % p ^ B = 0 :=
        Nat.mod_eq_zero_of_dvd (hr_loc p hpS)
      exact Nat.dvd_of_mod_eq_zero (by rw [h1, h0])
    have hmul := mul_dvd_mul_left (p ^ (E p)) h2
    rw [← pow_add, mul_add, ← mul_assoc, Nat.mul_div_cancel' hpe_dvd, mul_one] at hmul
    exact hmul
  obtain ⟨r₀, hr₀⟩ := hQ_exists
  let Q : ℕ := ∏ p ∈ S_pr, p ^ B
  have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  -- Step 7: Define the Balog-Wooley polynomials for each j : Fin L and e ∣ g j
  let k_exp : Fin L → ℕ := fun j => G / g j
  have hk_mul : ∀ j : Fin L, k_exp j * g j = G := fun j =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hk_odd : ∀ j : Fin L, Odd (k_exp j) := by
    intro j
    have h1 := hG_odd
    rw [← hk_mul j] at h1
    exact (Nat.odd_mul.mp h1).1
  have hk_pos : ∀ j : Fin L, 1 ≤ k_exp j := fun j => by
    obtain ⟨t, ht⟩ := hk_odd j; omega
  let linSub : Polynomial ℤ := Polynomial.C (Q : ℤ) * Polynomial.X + Polynomial.C (r₀ : ℤ)
  have hlin_deg : linSub.natDegree = 1 := by
    have hQne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have h1 : (Polynomial.C (Q : ℤ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hQne
    have hlt : (Polynomial.C (r₀ : ℤ)).natDegree < (Polynomial.C (Q : ℤ) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    simp only [linSub]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
  have hlin_lc : linSub.leadingCoeff = (Q : ℤ) := by
    have hQne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have h1 : (Polynomial.C (Q : ℤ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hQne
    have hlt : (Polynomial.C (r₀ : ℤ)).degree < (Polynomial.C (Q : ℤ) * Polynomial.X).degree :=
      Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_C, h1]; omega)
    simp only [linSub]
    rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt, Polynomial.leadingCoeff_C_mul_X]
  let Y_poly : Fin L → Polynomial ℤ := fun j =>
    Polynomial.C (A j : ℤ) * linSub ^ (k_exp j)
  have hY_deg : ∀ j, (Y_poly j).natDegree = k_exp j := by
    intro j
    have hAne : (A j : ℤ) ≠ 0 := by exact_mod_cast (hA_pos j).ne'
    have hQne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have hpow_deg : (linSub ^ k_exp j).natDegree = k_exp j := by
      rw [Polynomial.natDegree_pow' (by rw [hlin_lc]; exact pow_ne_zero _ hQne), hlin_deg, mul_one]
    simp only [Y_poly]
    rw [Polynomial.natDegree_C_mul hAne, hpow_deg]
  have hY_lc : ∀ j, 0 < (Y_poly j).leadingCoeff := by
    intro j
    have hQposZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
    have hAposZ : (0 : ℤ) < (A j : ℤ) := by exact_mod_cast hA_pos j
    simp only [Y_poly]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow, hlin_lc]
    exact mul_pos hAposZ (pow_pos hQposZ _)
  -- The factor lists for each j : Fin L
  let facs : Fin L → List (Polynomial ℤ) := fun j =>
    (Nat.divisors (g j)).toList.map (fun e => (Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j))
  let allFacs : List (Polynomial ℤ) := (List.finRange L).flatMap facs
  -- Algebraic factorization: C (K + j) * (facs j).prod = C C * linSub ^ G + C (K + j)
  have hfac_prod : ∀ j : Fin L,
      Polynomial.C ((K + j.val : ℕ) : ℤ) * (facs j).prod =
        Polynomial.C (C : ℤ) * linSub ^ G + Polynomial.C ((K + j.val : ℕ) : ℤ) := by
    intro j
    have hprod_cyc : ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).prod =
        Polynomial.X ^ (g j) + 1 := by
      rw [list_map_prod_toList]
      exact prod_cyclotomic_two_mul_eq_X_pow_add_one (hg_basic j).2.1
    have hcomp_prod : (facs j).prod = (Y_poly j) ^ (g j) + 1 := by
      have hmap : ∀ l : List (Polynomial ℤ), (l.map (fun P => P.comp (Y_poly j))).prod =
          l.prod.comp (Y_poly j) := by
        intro l
        induction l with
        | nil => simp
        | cons P tl ih => simp [ih, Polynomial.mul_comp]
      have h1 : facs j = ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).map
          (fun P => P.comp (Y_poly j)) := by
        simp [facs, List.map_map, Function.comp_def]
      rw [h1, hmap, hprod_cyc, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.one_comp]
    rw [hcomp_prod]
    have hY_pow : (Y_poly j) ^ (g j) = Polynomial.C ((A j) ^ (g j) : ℤ) * linSub ^ G := by
      simp only [Y_poly, mul_pow, ← map_pow, ← pow_mul, hk_mul j]
    rw [hY_pow, mul_add, ← mul_assoc, ← map_mul, mul_one]
    have hC_cast : ((K + j.val : ℕ) : ℤ) * ((A j : ℤ) ^ (g j)) = (C : ℤ) := by
      exact_mod_cast hC_eq_Kj_A j
    rw [hC_cast]
  -- Step 8: Admissibility of allFacs (for EVERY prime p!)
  have hadm_all : ∀ p : ℕ, p.Prime →
      ∃ w : ℤ, ¬ ((p : ℤ) ∣ (allFacs.map (fun P => P.eval w)).prod) := by
    intro p hp
    have hprod_eval : ∀ (l : List (Polynomial ℤ)) (w : ℤ),
        (l.map (fun P => P.eval w)).prod = l.prod.eval w := by
      intro l w
      induction l with
      | nil => simp
      | cons P tl ih => simp [ih, Polynomial.eval_mul]
    have hflat_eval : ∀ w : ℤ,
        (allFacs.map (fun P => P.eval w)).prod =
          ((List.finRange L).map (fun j => ((Y_poly j).eval w) ^ (g j) + 1)).prod := by
      intro w
      rw [hprod_eval]
      have h1 : allFacs.prod = ((List.finRange L).map (fun j => (facs j).prod)).prod := by
        simp only [allFacs, list_prod_flatMap]
      rw [h1, ← hprod_eval]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      have hcomp_prod : (facs j).prod = (Y_poly j) ^ (g j) + 1 := by
        have hmap : ∀ l : List (Polynomial ℤ), (l.map (fun P => P.comp (Y_poly j))).prod =
            l.prod.comp (Y_poly j) := by
          intro l
          induction l with
          | nil => simp
          | cons P tl ih => simp [ih, Polynomial.mul_comp]
        have h2 : facs j = ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).map
            (fun P => P.comp (Y_poly j)) := by
          simp [facs, List.map_map, Function.comp_def]
        have hprod_cyc : ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).prod =
            Polynomial.X ^ (g j) + 1 := by
          rw [list_map_prod_toList]
          exact prod_cyclotomic_two_mul_eq_X_pow_add_one (hg_basic j).2.1
        rw [h2, hmap, hprod_cyc, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp]
      rw [hcomp_prod, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one]
    by_cases hple : p ≤ Pmax
    · refine ⟨0, ?_⟩
      rw [hflat_eval 0]
      intro hdvd
      have hcong1 : ∀ j : Fin L, ((Y_poly j).eval 0) ^ (g j) + 1 ≡ 1 [ZMOD (p : ℤ)] := by
        intro j
        have hpA : (p : ℤ) ∣ (A j : ℤ) := Int.ofNat_dvd.mpr (hp_dvd_A j p hp hple)
        have hY0 : (p : ℤ) ∣ (Y_poly j).eval 0 := by
          simp only [Y_poly, Polynomial.eval_mul, Polynomial.eval_C]
          exact dvd_mul_of_dvd_left hpA _
        have hpow0 : (p : ℤ) ∣ ((Y_poly j).eval 0) ^ (g j) :=
          dvd_pow hY0 (by have := (hg_basic j).1; omega)
        exact Int.modEq_iff_dvd.mpr (by rw [show (1 : ℤ) - (((Y_poly j).eval 0) ^ (g j) + 1) =
          -(((Y_poly j).eval 0) ^ (g j)) by ring]; exact dvd_neg.mpr hpow0)
      have hprod_cong1 : ((List.finRange L).map (fun j => ((Y_poly j).eval 0) ^ (g j) + 1)).prod ≡
          1 [ZMOD (p : ℤ)] := by
        have hgen : ∀ l : List (Fin L),
            (l.map (fun j => ((Y_poly j).eval 0) ^ (g j) + 1)).prod ≡ 1 [ZMOD (p : ℤ)] := by
          intro l
          induction l with
          | nil => simp
          | cons j tl ih =>
            simp only [List.map_cons, List.prod_cons]
            simpa using (hcong1 j).mul ih
        exact hgen (List.finRange L)
      have h0 : ((List.finRange L).map (fun j => ((Y_poly j).eval 0) ^ (g j) + 1)).prod ≡
          0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdvd
      have h10 : (1 : ℤ) ≡ 0 [ZMOD (p : ℤ)] := hprod_cong1.symm.trans h0
      exact hp.not_dvd_one (Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp h10))
    · have hcopQp : Nat.Coprime Q p := by
        apply Nat.coprime_of_dvd
        intro r hr hrQ hrp
        have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
        rw [hr_eq] at hrQ
        obtain ⟨s, hsS, hps⟩ := hp.prime.exists_mem_finset_dvd hrQ
        have hs_pr : s.Prime := (Finset.mem_filter.mp hsS).2
        have hs_le : s ≤ Pmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
        have hps' : p = s := (Nat.prime_dvd_prime_iff_eq hp hs_pr).mp (hp.dvd_of_dvd_pow hps)
        omega
      have hbez : (1 : ℤ) = (Q : ℤ) * Nat.gcdA Q p + (p : ℤ) * Nat.gcdB Q p := by
        have := Nat.gcd_eq_gcd_ab Q p
        rw [hcopQp.gcd_eq_one] at this
        exact_mod_cast this
      let w : ℤ := -(r₀ : ℤ) * Nat.gcdA Q p
      have hlin_dvd : (p : ℤ) ∣ linSub.eval w := by
        simp only [linSub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, w]
        refine ⟨(r₀ : ℤ) * Nat.gcdB Q p, ?_⟩
        linear_combination (r₀ : ℤ) * hbez
      refine ⟨w, ?_⟩
      rw [hflat_eval w]
      intro hdvd
      have hcong1 : ∀ j : Fin L, ((Y_poly j).eval w) ^ (g j) + 1 ≡ 1 [ZMOD (p : ℤ)] := by
        intro j
        have hYw : (p : ℤ) ∣ (Y_poly j).eval w := by
          simp only [Y_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
          exact dvd_mul_of_dvd_right (dvd_pow hlin_dvd (by have := hk_pos j; omega)) _
        have hpoww : (p : ℤ) ∣ ((Y_poly j).eval w) ^ (g j) :=
          dvd_pow hYw (by have := (hg_basic j).1; omega)
        exact Int.modEq_iff_dvd.mpr (by rw [show (1 : ℤ) - (((Y_poly j).eval w) ^ (g j) + 1) =
          -(((Y_poly j).eval w) ^ (g j)) by ring]; exact dvd_neg.mpr hpoww)
      have hprod_cong1 : ((List.finRange L).map (fun j => ((Y_poly j).eval w) ^ (g j) + 1)).prod ≡
          1 [ZMOD (p : ℤ)] := by
        have hgen : ∀ l : List (Fin L),
            (l.map (fun j => ((Y_poly j).eval w) ^ (g j) + 1)).prod ≡ 1 [ZMOD (p : ℤ)] := by
          intro l
          induction l with
          | nil => simp
          | cons j tl ih =>
            simp only [List.map_cons, List.prod_cons]
            simpa using (hcong1 j).mul ih
        exact hgen (List.finRange L)
      have h0 : ((List.finRange L).map (fun j => ((Y_poly j).eval w) ^ (g j) + 1)).prod ≡
          0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdvd
      have h10 : (1 : ℤ) ≡ 0 [ZMOD (p : ℤ)] := hprod_cong1.symm.trans h0
      exact hp.not_dvd_one (Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp h10))
  -- Step 9: Irreducibility and positive leading coefficient of every P ∈ allFacs
  have hirr_all : ∀ P ∈ allFacs, Irreducible P ∧ 0 < P.leadingCoeff := by
    intro P hP
    rw [List.mem_flatMap] at hP
    obtain ⟨j, _, hPj⟩ := hP
    rw [List.mem_map] at hPj
    obtain ⟨e, he_list, rfl⟩ := hPj
    have he_mem : e ∈ Nat.divisors (g j) := Finset.mem_toList.mp he_list
    have he_dvd : e ∣ g j := (Nat.mem_divisors.mp he_mem).1
    have he_odd : Odd e := by
      obtain ⟨t, ht⟩ := he_dvd
      have := (hg_basic j).2.1
      rw [ht] at this
      exact (Nat.odd_mul.mp this).1
    have he_sqf : Squarefree e := (hg_basic j).2.2.squarefree_of_dvd he_dvd
    have he_pos : 0 < e := by obtain ⟨t, rfl⟩ := he_odd; omega
    have hcyc_monic : (Polynomial.cyclotomic (2 * e) ℤ).Monic :=
      Polynomial.cyclotomic.monic (2 * e) ℤ
    have hlc_pos : 0 < ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [hY_deg j]; have := hk_pos j; omega),
        hcyc_monic.leadingCoeff, one_mul]
      exact pow_pos (hY_lc j) _
    refine ⟨?_, hlc_pos⟩
    have hprim : ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)).IsPrimitive := by
      apply isPrimitive_of_no_fixed_prime_divisor
      intro p hp
      obtain ⟨w, hw⟩ := hadm_all p hp
      refine ⟨w, fun hdiv => hw ?_⟩
      have hmem_all : (Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j) ∈ allFacs :=
        List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨e, he_list, rfl⟩⟩
      exact dvd_trans hdiv (List.dvd_prod (List.mem_map.mpr ⟨_, hmem_all, rfl⟩))
    rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim]
    have hmap_eq : Polynomial.map (algebraMap ℤ ℚ)
        ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)) =
        ((Polynomial.cyclotomic (2 * e) ℚ).comp
          (Polynomial.C (A j : ℚ) * Polynomial.X ^ (k_exp j))).comp
          (Polynomial.C (Q : ℚ) * Polynomial.X + Polynomial.C (r₀ : ℚ)) := by
      simp only [Y_poly, linSub, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_cyclotomic,
        eq_intCast, Int.cast_natCast]
      rw [Polynomial.comp_assoc]
      congr 1
      simp [Polynomial.mul_comp, Polynomial.pow_comp]
    rw [hmap_eq]
    apply irreducible_comp_linear_rat _ (by exact_mod_cast hQ_pos.ne')
    apply irreducible_cyclotomic_comp_mul_X_pow he_odd (hk_odd j) (hA_pos j)
    intro p hp hpk
    have hpG : p ∣ G := dvd_trans hpk ⟨g j, (hk_mul j).symm⟩
    obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hpG
    have hij : i ≠ j := by
      intro heq_ij; subst heq_ij
      have hcop_kg : Nat.Coprime (k_exp i) (g i) := by
        have hk_eq : k_exp i = ∏ l ∈ Finset.univ.erase i, g l := by
          have h1 := Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)
          have h2 : g i * k_exp i = G := by rw [mul_comm, hk_mul i]
          exact Nat.mul_left_cancel (by have := (hg_basic i).1; omega) (h2.trans h1.symm)
        rw [hk_eq]
        exact Nat.Coprime.prod_left (fun l hl => hg_cop l i (Finset.ne_of_mem_erase hl))
      exact hp.not_dvd_one (hcop_kg.gcd_eq_one ▸ Nat.dvd_gcd hpk hpi)
    constructor
    · have htot_eq : Nat.totient (2 * e) = Nat.totient e := by
        rw [Nat.totient_mul (Nat.coprime_two_left.mpr he_odd)]; simp
      rw [htot_eq]
      have htot_dvd : ∀ n : ℕ, Squarefree n → n ∣ g j → ¬ (p ∣ Nat.totient n) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hsqf hndvd
          by_cases hn1 : n ≤ 1
          · have : n = 1 := by
              rcases Nat.eq_zero_or_pos n with rfl | hpos
              · exact absurd hsqf (by simp)
              · omega
            subst this; simp [hp.not_dvd_one]
          · obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
            obtain ⟨m, rfl⟩ := hrn
            have hm_sqf : Squarefree m := hsqf.squarefree_of_dvd ⟨r, mul_comm r m⟩
            have hm_cop : Nat.Coprime r m := by
              apply hr.coprime_iff_not_dvd.mpr
              intro hrm
              have : r * r ∣ r * m := mul_dvd_mul_left r hrm
              exact hr.not_isUnit (hsqf r this)
            rw [Nat.totient_mul hm_cop, Nat.totient_prime hr]
            intro hpdvd
            rcases hp.dvd_mul.mp hpdvd with h1 | h2
            · exact hg_ncong i j p r hij hp hpi hr (dvd_trans ⟨m, rfl⟩ hndvd) h1
            · have hm_lt : m < r * m := lt_mul_of_one_lt_left (by
                rcases Nat.eq_zero_or_pos m with rfl | hmpos
                · exfalso; simp at hsqf
                · exact hmpos) hr.one_lt
              exact ih m hm_lt hm_sqf (dvd_trans ⟨r, mul_comm r m⟩ hndvd) h2
      exact htot_dvd e he_sqf he_dvd
    · refine ⟨q i, (hq_pr i).1, ?_⟩
      have hqi_le : q i ≤ Pmax := by
        have h1 : q i ∣ K + i.val := by
          have hv1 := hv_q_self i
          have : (q i) ^ 1 ∣ K + i.val := hv1 ▸ pow_padicValNat_dvd
          simpa using this
        have h2 : q i ≤ K + i.val := Nat.le_of_dvd (by omega) h1
        have := i.isLt; omega
      have hv_Aj : padicValNat (q i) (A j) * g j = E (q i) := by
        rw [hv_A j (q i) (hq_pr i).1]
        simp only [hqi_le, ↓reduceIte, hv_q_other i j hij, Nat.sub_zero]
        have hmod := hE_mod (q i) j
        rw [hv_q_other i j hij] at hmod
        exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hE_mod_i : E (q i) ≡ 1 [MOD g i] := by
        have := hE_mod (q i) i
        rwa [hv_q_self i] at this
      intro hpv
      have hpE : p ∣ E (q i) := hv_Aj ▸ dvd_mul_of_dvd_left hpv (g j)
      have hE_mod_p : E (q i) ≡ 1 [MOD p] := hE_mod_i.of_dvd hpi
      have h0 : E (q i) % p = 0 := Nat.mod_eq_zero_of_dvd hpE
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
      have hEq : E (q i) % p = 1 % p := hE_mod_p
      omega
  -- Step 10: Build eventual carry thresholds for every j and every factor in facs j
  have hevent_j : ∀ j : Fin L, ∃ Wj : ℕ, ∀ w ≥ Wj,
      (∀ P ∈ facs j, 0 < P.eval (w : ℤ) ∧ (P.eval (w : ℤ)).natAbs.Prime) →
      C * (Q * w + r₀) ^ G + (K + j.val) ∈ CentralBinomDvdSet := by
    intro j
    let Nj : Polynomial ℤ := Polynomial.C (C : ℤ) * linSub ^ G + Polynomial.C ((K + j.val : ℕ) : ℤ)
    have hP_bound : ∀ P ∈ facs j, ∃ Wp : ℕ, ∀ w ≥ Wp,
        Pmax < (P.eval (w : ℤ)).natAbs ∧
        ((P.eval (w : ℤ)).natAbs.Prime →
          1 ≤ padicValNat (P.eval (w : ℤ)).natAbs (Nat.centralBinom (Nj.eval (w : ℤ)).natAbs)) := by
      intro P hP
      rw [List.mem_map] at hP
      obtain ⟨e, he_list, rfl⟩ := hP
      have hmem_cyc : Polynomial.cyclotomic (2 * e) ℤ ∈
          (Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ) :=
        List.mem_map.mpr ⟨e, he_list, rfl⟩
      obtain ⟨_, _, m, A₀, R₀, hm, hA0, hR0, hdeg0, heq0⟩ := (hg_carry j).2.2 _ hmem_cyc
      have hcomp_carry := carryPassing_comp_pos_lc (c := K + j.val) (h := Y_poly j)
        (by omega) hA0 hR0 hdeg0 heq0 (hY_lc j) (by rw [hY_deg j]; exact hk_pos j)
      have hNj_eq : Nj = Polynomial.C ((K + j.val : ℕ) : ℤ) *
          ((Polynomial.X : Polynomial ℤ) ^ (g j) + 1).comp (Y_poly j) := by
        dsimp only [Nj]
        rw [← hfac_prod j]
        congr 1
        have hmap : ∀ l : List (Polynomial ℤ), (l.map (fun P => P.comp (Y_poly j))).prod =
            l.prod.comp (Y_poly j) := by
          intro l
          induction l with
          | nil => simp
          | cons Q' tl ih => simp [ih, Polynomial.mul_comp]
        have h1 : facs j = ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).map
            (fun P => P.comp (Y_poly j)) := by
          simp [facs, List.map_map, Function.comp_def]
        have hprod_cyc : ((Nat.divisors (g j)).toList.map (fun e => Polynomial.cyclotomic (2 * e) ℤ)).prod =
            Polynomial.X ^ (g j) + 1 := by
          rw [list_map_prod_toList]
          exact prod_cyclotomic_two_mul_eq_X_pow_add_one (hg_basic j).2.1
        rw [h1, hmap, hprod_cyc]
      have hPe_lc : 0 < ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)).leadingCoeff :=
        (hirr_all _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨e, he_list, rfl⟩⟩)).2
      obtain ⟨W₁, hW₁⟩ := poly_neg_lc_base_carry_eventually Nj
        ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j))
        (Polynomial.C ((K + j.val : ℕ) : ℤ) * A₀.comp (Y_poly j))
        (Polynomial.C ((K + j.val : ℕ) : ℤ) * R₀.comp (Y_poly j))
        m hm hPe_lc hcomp_carry.1 hcomp_carry.2.1 hcomp_carry.2.2.1
        (hNj_eq.trans hcomp_carry.2.2.2)
      have hPe_deg_pos : 1 ≤ ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)).natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, hY_deg j]
        have he_dvd : e ∣ g j := (Nat.mem_divisors.mp (Finset.mem_toList.mp he_list)).1
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (by have := (hg_basic j).1; omega)
        exact Nat.mul_pos (Nat.totient_pos.mpr (by omega)) (hk_pos j)
      have hsub_lc : 0 < (((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)) -
          Polynomial.C (Pmax : ℤ)).leadingCoeff := by
        rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' (by
          rw [Polynomial.degree_neg]
          exact Polynomial.degree_lt_degree (by simp; omega))]
        exact hPe_lc
      obtain ⟨W₂, hW₂⟩ := eval_int_pos_eventually' _ hsub_lc
      refine ⟨max W₁ W₂, fun w hw => ?_⟩
      have hgt : (Pmax : ℤ) < ((Polynomial.cyclotomic (2 * e) ℤ).comp (Y_poly j)).eval (w : ℤ) := by
        have := hW₂ w (le_trans (le_max_right _ _) hw)
        simp only [Polynomial.eval_sub, Polynomial.eval_C] at this
        omega
      refine ⟨by omega, fun hpr => ?_⟩
      obtain ⟨_, hNz_pos, a, hlo, hhi⟩ := hW₁ w (le_trans (le_max_left _ _) hw)
      exact one_le_padicValNat_centralBinom_of_safe_band hpr (by omega) hm hlo hhi
    have hfacs_nodup : (facs j).Nodup := by
      have hnd_e : (Nat.divisors (g j)).toList.Nodup := (Nat.divisors (g j)).nodup_toList
      rw [List.nodup_map_iff_inj_on hnd_e]
      intro e₁ he₁ e₂ he₂ heq
      have hnd_cyc := (hg_carry j).1
      rw [List.nodup_map_iff_inj_on hnd_e] at hnd_cyc
      apply hnd_cyc e₁ he₁ e₂ he₂
      have hmap_eq : (Polynomial.cyclotomic (2 * e₁) ℚ).comp (Polynomial.map (Int.castRingHom ℚ) (Y_poly j)) =
          (Polynomial.cyclotomic (2 * e₂) ℚ).comp (Polynomial.map (Int.castRingHom ℚ) (Y_poly j)) := by
        have := congrArg (Polynomial.map (Int.castRingHom ℚ)) heq
        simpa [Polynomial.map_comp, Polynomial.map_cyclotomic] using this
      have hY_not_const : (Polynomial.map (Int.castRingHom ℚ) (Y_poly j)).natDegree ≠ 0 := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hY_deg j]
        have := hk_pos j; omega
      have hQ_eq : Polynomial.cyclotomic (2 * e₁) ℚ = Polynomial.cyclotomic (2 * e₂) ℚ := by
        by_contra hne_q
        have hdiff_ne : Polynomial.cyclotomic (2 * e₁) ℚ - Polynomial.cyclotomic (2 * e₂) ℚ ≠ 0 :=
          sub_ne_zero.mpr hne_q
        have hcomp_zero : (Polynomial.cyclotomic (2 * e₁) ℚ - Polynomial.cyclotomic (2 * e₂) ℚ).comp
            (Polynomial.map (Int.castRingHom ℚ) (Y_poly j)) = 0 := by
          rw [Polynomial.sub_comp, hmap_eq, sub_self]
        have hdeg_comp := congrArg Polynomial.natDegree hcomp_zero
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hdeg_comp
        have hd0 : (Polynomial.cyclotomic (2 * e₁) ℚ - Polynomial.cyclotomic (2 * e₂) ℚ).natDegree = 0 :=
          (mul_eq_zero.mp hdeg_comp).resolve_right hY_not_const
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd0
        have hc_zero : c = 0 := by
          have := congrArg (Polynomial.eval 0) hcomp_zero
          rw [← hc, Polynomial.C_comp, Polynomial.eval_C, Polynomial.eval_zero] at this
          exact this
        rw [hc_zero, map_zero] at hc
        exact hdiff_ne hc.symm
      exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by
        simpa [Polynomial.map_cyclotomic] using hQ_eq)
    have hall_P : ∃ W_all : ℕ,
        (∀ P ∈ facs j, ∀ w ≥ W_all, Pmax < (P.eval (w : ℤ)).natAbs ∧
          ((P.eval (w : ℤ)).natAbs.Prime →
            1 ≤ padicValNat (P.eval (w : ℤ)).natAbs (Nat.centralBinom (Nj.eval (w : ℤ)).natAbs))) ∧
        (∀ P₁ ∈ facs j, ∀ P₂ ∈ facs j, P₁ ≠ P₂ → ∀ w ≥ W_all,
          (P₁.eval (w : ℤ)).natAbs ≠ (P₂.eval (w : ℤ)).natAbs) := by
      have h1 : ∃ W₁ : ℕ, ∀ P ∈ facs j, ∀ w ≥ W₁, Pmax < (P.eval (w : ℤ)).natAbs ∧
          ((P.eval (w : ℤ)).natAbs.Prime →
            1 ≤ padicValNat (P.eval (w : ℤ)).natAbs (Nat.centralBinom (Nj.eval (w : ℤ)).natAbs)) := by
        have hlist : ∀ l : List (Polynomial ℤ), (∀ P ∈ l, P ∈ facs j) →
            ∃ W : ℕ, ∀ P ∈ l, ∀ w ≥ W, Pmax < (P.eval (w : ℤ)).natAbs ∧
              ((P.eval (w : ℤ)).natAbs.Prime →
                1 ≤ padicValNat (P.eval (w : ℤ)).natAbs (Nat.centralBinom (Nj.eval (w : ℤ)).natAbs)) := by
          intro l hl
          induction l with
          | nil => exact ⟨0, fun _ h => absurd h (List.not_mem_nil)⟩
          | cons P tl ih =>
            obtain ⟨Wp, hWp⟩ := hP_bound P (hl P List.mem_cons_self)
            obtain ⟨Wtl, hWtl⟩ := ih (fun Q hQ => hl Q (List.mem_cons_of_mem P hQ))
            refine ⟨max Wp Wtl, fun Q hQ w hw => ?_⟩
            rcases List.mem_cons.mp hQ with rfl | hQtl
            · exact hWp w (le_trans (le_max_left _ _) hw)
            · exact hWtl Q hQtl w (le_trans (le_max_right _ _) hw)
        exact hlist (facs j) (fun _ h => h)
      have h2 : ∃ W₂ : ℕ, ∀ P₁ ∈ facs j, ∀ P₂ ∈ facs j, P₁ ≠ P₂ → ∀ w ≥ W₂,
          (P₁.eval (w : ℤ)).natAbs ≠ (P₂.eval (w : ℤ)).natAbs := by
        have hpairs : ∀ l₁ l₂ : List (Polynomial ℤ),
            (∀ P ∈ l₁, P ∈ facs j) → (∀ P ∈ l₂, P ∈ facs j) →
            ∃ W : ℕ, ∀ P₁ ∈ l₁, ∀ P₂ ∈ l₂, P₁ ≠ P₂ → ∀ w ≥ W,
              (P₁.eval (w : ℤ)).natAbs ≠ (P₂.eval (w : ℤ)).natAbs := by
          intro l₁
          induction l₁ with
          | nil => intro _ _ _; exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
          | cons P₁ tl₁ ih₁ =>
            intro l₂ hl₁ hl₂
            obtain ⟨Wtl, hWtl⟩ := ih₁ l₂ (fun Q hQ => hl₁ Q (List.mem_cons_of_mem P₁ hQ)) hl₂
            have hone : ∀ l : List (Polynomial ℤ), (∀ P ∈ l, P ∈ facs j) →
                ∃ W : ℕ, ∀ P₂ ∈ l, P₁ ≠ P₂ → ∀ w ≥ W,
                  (P₁.eval (w : ℤ)).natAbs ≠ (P₂.eval (w : ℤ)).natAbs := by
              intro l hl
              induction l with
              | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
              | cons P₂ tl₂ ih₂ =>
                obtain ⟨Wtl2, hWtl2⟩ := ih₂ (fun Q hQ => hl Q (List.mem_cons_of_mem P₂ hQ))
                by_cases h12 : P₁ = P₂
                · refine ⟨Wtl2, fun Q hQ hne w hw => ?_⟩
                  rcases List.mem_cons.mp hQ with rfl | hQtl
                  · exact absurd h12 hne
                  · exact hWtl2 Q hQtl hne w hw
                · have hi1 := hirr_all P₁ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hl₁ P₁ List.mem_cons_self⟩)
                  have hi2 := hirr_all P₂ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hl P₂ List.mem_cons_self⟩)
                  obtain ⟨W12, hW12⟩ := distinct_irred_polys_eventually_ne_eval hi1.2 hi2.2 h12
                  refine ⟨max W12 Wtl2, fun Q hQ hne w hw => ?_⟩
                  rcases List.mem_cons.mp hQ with rfl | hQtl
                  · exact hW12 w (le_trans (le_max_left _ _) hw)
                  · exact hWtl2 Q hQtl hne w (le_trans (le_max_right _ _) hw)
            obtain ⟨W1, hW1⟩ := hone l₂ hl₂
            refine ⟨max W1 Wtl, fun Q₁ hQ₁ Q₂ hQ₂ hne w hw => ?_⟩
            rcases List.mem_cons.mp hQ₁ with rfl | hQ1tl
            · exact hW1 Q₂ hQ₂ hne w (le_trans (le_max_left _ _) hw)
            · exact hWtl Q₁ hQ1tl Q₂ hQ₂ hne w (le_trans (le_max_right _ _) hw)
        exact hpairs (facs j) (facs j) (fun _ h => h) (fun _ h => h)
      obtain ⟨W₁, hW₁⟩ := h1
      obtain ⟨W₂, hW₂⟩ := h2
      exact ⟨max W₁ W₂,
        fun P hP w hw => hW₁ P hP w (le_trans (le_max_left _ _) hw),
        fun P₁ h1 P₂ h2 hne w hw => hW₂ P₁ h1 P₂ h2 hne w (le_trans (le_max_right _ _) hw)⟩
    obtain ⟨Wj, hWj_carry, hWj_dist⟩ := hall_P
    refine ⟨Wj, fun w hw hpr => ?_⟩
    set M_val : ℕ := C * (Q * w + r₀) ^ G + (K + j.val)
    have hM_pos : 0 < M_val := by omega
    have hNj_eval : (Nj.eval (w : ℤ)).natAbs = M_val := by
      have h1 : Nj.eval (w : ℤ) = (M_val : ℤ) := by
        simp only [Nj, linSub, M_val, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        push_cast; ring
      rw [h1]; exact Int.natAbs_natCast M_val
    have hM_fac : M_val = (K + j.val) * ((facs j).map (fun P => (P.eval (w : ℤ)).natAbs)).prod := by
      have h1 := congrArg (Polynomial.eval (w : ℤ)) (hfac_prod j)
      have h2 : ∀ l : List (Polynomial ℤ),
          l.prod.eval (w : ℤ) = (l.map (fun P => P.eval (w : ℤ))).prod := by
        intro l
        induction l with
        | nil => simp
        | cons P tl ih => simp [ih, Polynomial.eval_mul]
      rw [Polynomial.eval_mul, Polynomial.eval_C, h2] at h1
      have h3 : ∀ l : List (Polynomial ℤ),
          ((l.map (fun P : Polynomial ℤ => P.eval (w : ℤ))).prod).natAbs =
            (l.map (fun P : Polynomial ℤ => (P.eval (w : ℤ)).natAbs)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons P tl ih => simp [Int.natAbs_mul, ih]
      have h4 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast, h3] at h4
      exact hNj_eval.symm.trans h4.symm
    refine ⟨hM_pos, (centralBinomDvd_iff_padicVal_le hM_pos).mpr ?_⟩
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpdvd : p ∣ M_val
    · by_cases hple : p ≤ Pmax
      · -- Small prime p ≤ Pmax: cleared by small_prime_carry_of_mod_eq!
        have hpS : p ∈ S_pr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
        have hQ_dvd_pB : p ^ B ∣ Q := Finset.dvd_prod_of_mem _ hpS
        have hmod_Qw : Q * w + r₀ ≡ r₀ [MOD p ^ B] := by
          obtain ⟨t, ht⟩ := hQ_dvd_pB
          rw [ht]
          show (p ^ B * t * w + r₀) % p ^ B = r₀ % p ^ B
          rw [mul_assoc, Nat.mul_add_mod_self_left]
        have hmod_C : C * (Q * w + r₀) ^ G + p ^ (E p) ≡ C * r₀ ^ G + p ^ (E p) [MOD p ^ (E p + B)] := by
          have hpe_dvd : p ^ (E p) ∣ C := by
            have : padicValNat p C = E p := by rw [hv_C p hp]; simp [hple]
            rw [← this]; exact pow_padicValNat_dvd
          obtain ⟨u, hu⟩ := hpe_dvd
          have h1 : u * (Q * w + r₀) ^ G + 1 ≡ u * r₀ ^ G + 1 [MOD p ^ B] :=
            ((hmod_Qw.pow G).mul_left u).add_right 1
          have h2 : p ^ (E p) * (u * (Q * w + r₀) ^ G + 1) ≡
              p ^ (E p) * (u * r₀ ^ G + 1) [MOD p ^ (E p) * p ^ B] :=
            h1.mul_left' (p ^ (E p))
          rw [← pow_add, mul_add, ← mul_assoc, ← hu, mul_one, mul_add, ← mul_assoc, ← hu, mul_one] at h2
          exact h2
        have hdiv_M : p ^ (E p + B) ∣ C * (Q * w + r₀) ^ G + p ^ (E p) := by
          have h0 : (C * r₀ ^ G + p ^ (E p)) % p ^ (E p + B) = 0 :=
            Nat.mod_eq_zero_of_dvd (hr₀ p hpS)
          exact Nat.dvd_of_mod_eq_zero (by rw [hmod_C, h0])
        have hE_c : 2 * (K + j.val) < p ^ (E p) := by
          have := hE_pow p hp; have := j.isLt; omega
        obtain ⟨hB_le, hv_eq⟩ := small_prime_carry_of_mod_eq hp hE_c (by omega) hdiv_M
        have hv_le_B : padicValNat p (K + j.val) ≤ B := by
          have h1 : p ^ padicValNat p (K + j.val) ≤ K + j.val :=
            Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have h2 : padicValNat p (K + j.val) < 2 ^ padicValNat p (K + j.val) := Nat.lt_two_pow_self
          have h3 : 2 ^ padicValNat p (K + j.val) ≤ p ^ padicValNat p (K + j.val) :=
            Nat.pow_le_pow_left hp.two_le _
          have := j.isLt; omega
        show padicValNat p M_val ≤ padicValNat p (Nat.centralBinom M_val)
        rw [hv_eq]
        exact le_trans hv_le_B hB_le
      · -- Large prime p > Pmax: must equal (P.eval w).natAbs for a unique P ∈ facs j!
        have hp_ndvd_Kj : ¬ (p ∣ K + j.val) := fun hd =>
          hple (le_trans (Nat.le_of_dvd (by omega) hd) (by have := j.isLt; omega))
        rw [hM_fac] at hpdvd
        have hp_dvd_prod : p ∣ ((facs j).map (fun P => (P.eval (w : ℤ)).natAbs)).prod :=
          (hp.dvd_mul.mp hpdvd).resolve_left hp_ndvd_Kj
        obtain ⟨q_val, hq_mem, hp_dvd_q⟩ := prime_dvd_list_prod hp hp_dvd_prod
        rw [List.mem_map] at hq_mem
        obtain ⟨P, hP_mem, rfl⟩ := hq_mem
        have hP_pr : (P.eval (w : ℤ)).natAbs.Prime := (hpr P hP_mem).2
        have hp_eq : p = (P.eval (w : ℤ)).natAbs :=
          (Nat.prime_dvd_prime_iff_eq hp hP_pr).mp hp_dvd_q
        -- Show v_p(M_val) = 1 since all other factors in facs j are distinct primes ≠ p!
        have hv_M_eq1 : padicValNat p M_val = 1 := by
          rw [hM_fac, padicValNat.mul (by omega) (by
            apply List.prod_ne_zero
            intro h0
            rw [List.mem_map] at h0
            obtain ⟨Q', hQ', hQ0⟩ := h0
            exact (hpr Q' hQ').2.ne_zero hQ0)]
          have hvKj0 : padicValNat p (K + j.val) = 0 := padicValNat.eq_zero_of_not_dvd hp_ndvd_Kj
          rw [hvKj0, zero_add]
          have hlist_val : ∀ l : List (Polynomial ℤ), l.Nodup → (∀ Q' ∈ l, Q' ∈ facs j) →
              padicValNat p (l.map (fun Q' => (Q'.eval (w : ℤ)).natAbs)).prod =
                if P ∈ l then 1 else 0 := by
            intro l hnd hl
            induction l with
            | nil => simp
            | cons Q' tl ih =>
              have hnd' := List.nodup_cons.mp hnd
              have hQ'_mem : Q' ∈ facs j := hl Q' List.mem_cons_self
              have htl_mem : ∀ R ∈ tl, R ∈ facs j := fun R hR => hl R (List.mem_cons_of_mem Q' hR)
              have hQ'_ne0 : (Q'.eval (w : ℤ)).natAbs ≠ 0 := (hpr Q' hQ'_mem).2.ne_zero
              have htl_ne0 : (tl.map (fun R => (R.eval (w : ℤ)).natAbs)).prod ≠ 0 := by
                apply List.prod_ne_zero
                intro h0; rw [List.mem_map] at h0
                obtain ⟨R, hR, hR0⟩ := h0
                exact (hpr R (htl_mem R hR)).2.ne_zero hR0
              rw [List.map_cons, List.prod_cons, padicValNat.mul hQ'_ne0 htl_ne0, ih hnd'.2 htl_mem]
              by_cases hPQ : P = Q'
              · subst hPQ
                rw [hp_eq, padicValNat.self hP_pr.one_lt]
                simp [hnd'.1]
              · have hne_val : p ≠ (Q'.eval (w : ℤ)).natAbs := by
                  rw [hp_eq]; exact hWj_dist P hP_mem Q' hQ'_mem hPQ w hw
                have hv0 : padicValNat p (Q'.eval (w : ℤ)).natAbs = 0 := by
                  apply padicValNat.eq_zero_of_not_dvd
                  intro hd
                  exact hne_val ((Nat.prime_dvd_prime_iff_eq hp (hpr Q' hQ'_mem).2).mp hd)
                simp [hv0, hPQ]
          rw [hlist_val (facs j) hfacs_nodup (fun _ h => h)]
          simp [hP_mem]
        rw [hv_M_eq1, hp_eq, ← hNj_eval]
        exact (hWj_carry P hP_mem w hw).2 hP_pr
    · rw [padicValNat.eq_zero_of_not_dvd hpdvd]; exact Nat.zero_le _
  -- Step 11: Combine all Wj and apply SchinzelHypothesisH!
  choose W_j hW_j using hevent_j
  let W_max : ℕ := (Finset.univ.sup W_j) + N₀ + 1
  obtain ⟨w, hw, hpr_all⟩ := hH allFacs hirr_all hadm_all W_max
  refine ⟨C * (Q * w + r₀) ^ G + K, ?_, ?_⟩
  · have h1 : w ≤ C * (Q * w + r₀) ^ G + K := by
      have hQw : w ≤ Q * w + r₀ := by
        have := Nat.le_mul_of_pos_left w hQ_pos; omega
      have hpow : Q * w + r₀ ≤ (Q * w + r₀) ^ G := Nat.le_self_pow (by omega : G ≠ 0) _
      have hCmul : (Q * w + r₀) ^ G ≤ C * (Q * w + r₀) ^ G := Nat.le_mul_of_pos_left _ hC_pos
      omega
    have h2 : N₀ ≤ W_max := by omega
    omega
  · intro j hj
    let jf : Fin L := ⟨j, hj⟩
    have hw_j : W_j jf ≤ w := le_trans (le_trans (Finset.le_sup (Finset.mem_univ jf)) (by omega : Finset.univ.sup W_j ≤ W_max)) hw
    have hpr_j : ∀ P ∈ facs jf, 0 < P.eval (w : ℤ) ∧ (P.eval (w : ℤ)).natAbs.Prime :=
      fun P hP => hpr_all P (List.mem_flatMap.mpr ⟨jf, List.mem_finRange jf, hP⟩)
    have hres := hW_j jf w hw_j hpr_j
    simpa [add_assoc, jf] using hres

end Erdos389Proofs
