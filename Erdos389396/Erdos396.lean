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
public import FormalConjectures.ErdosProblems.«396»
public import Erdos389396.Erdos389Aurifeuillian
public import Erdos389396.Erdos396Transfer

/-!
# Erdős Problem #396: Conditional Proof from Schinzel's Hypothesis H & Unconditional Results

*Reference:* [erdosproblems.com/396](https://www.erdosproblems.com/396)

Erdős Problem #396 (`FormalConjectures/ErdosProblems/396.lean`, `Erdos396.erdos_396`) asks whether
for every $k \in \mathbb{N}$ there exists $n \in \mathbb{N}$ such that
$$\prod_{0 \le i \le k} (n - i) \;\Big|\; \binom{2n}{n},$$
formalized in Lean as `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`.

This module proves:

1. **Shift monotonicity of central binomial carries (`padicValNat_centralBinom_le_of_dvd_shift`):**
   for any prime $p$, $M \ge 1$ with $p \mid M$, and $0 \le i < p$,
   $$v_p\binom{2M}{M} \le v_p\binom{2(M + i)}{M + i}.$$
2. **Congruence-free reductions from runs in $\mathcal{A} = \{N \ge 1 \mid N \mid \binom{2N}{N}\}$
   to Erdős Problem #396 (`erdos_396_of_arbitrarily_long_runs_in_A`,
   `erdos_396_infinitely_many_of_infinitely_many_runs_in_A`, `erdos_396_of_inductive_run_step`):**
   for every $k$, a run of length $k + 1 + D(k)$ in $\mathcal{A}$ automatically contains an endpoint
   $n$ with $D(k) \mid n + 1$ (clearing every small prime $p \le k$) and $n - i \in \mathcal{A}$ for
   all $0 \le i \le k$ (clearing every prime $p > k$ via shift monotonicity).
3. **Full conditional proof from Schinzel's Hypothesis H alone (`erdos_396_of_schinzel_H` and
   `erdos_396_of_schinzel_H_statement`):** chaining `infinitely_many_runs_in_A_with_small_primes_of_schinzel_H`
   (from the Aurifeuillian Balog–Wooley construction in `Erdos389Aurifeuillian.lean`) with
   `Erdos396.Transfer` (`Erdos396Transfer.lean`) yields `SchinzelHypothesisH → Erdos396.erdos_396`
   (with infinitely many valid $n$ for every $k$) with **zero auxiliary hypotheses**, using only an
   Aurifeuillian run of length $k + 1$ (instead of $k + 1 + D(k)$).
4. **Unconditional infinitude for $k = 0, 1, 2$ (`erdos_396_zero_infinitely_many`,
   `erdos_396_one_infinitely_many`, `erdos_396_two_infinitely_many`):** directly from our
   unconditional consecutive pairs (`Erdos389Pairs.lean`) and consecutive triples with
   $1800 \mid N_3 + 1$ (`Erdos389Triples.lean`).
5. **The large-prime smoothness barrier (`erdos_396_large_prime_barrier`):** every solution $(k, n)$
   to Erdős #396 satisfies $n \ge k + 1$ and $p^2 \le 2n$ for every prime $p > 2k$ dividing any
   $n - i$ ($0 \le i \le k$), i.e., $P^+(n - i) \le \sqrt{2n}$.
-/

@[expose] public section

namespace Erdos389Proofs

open scoped BigOperators

/-! ### Section 1: Shift monotonicity & small-prime congruence clearing -/

/-- Helper: Kummer carry count formula for `padicValNat p (Nat.centralBinom N)`. -/
@[category API, AMS 11]
private lemma padicValNat_centralBinom_eq_count_396 {p N K : ℕ} (hp : p.Prime)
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

/-- **Shift monotonicity of central binomial carries:**
If $p$ is prime, $M \ge 1$ satisfies $p \mid M$, and $0 \le i < p$, then every base-$p$ carry in
$M + M$ survives in $(M + i) + (M + i)$, so
$$v_p\binom{2M}{M} \le v_p\binom{2(M + i)}{M + i}.$$ -/
@[category API, AMS 11]
theorem padicValNat_centralBinom_le_of_dvd_shift {p M i : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) (hpM : p ∣ M) (hip : i < p) :
    padicValNat p (Nat.centralBinom M) ≤ padicValNat p (Nat.centralBinom (M + i)) := by
  have hp2 : 2 ≤ p := hp.two_le
  set K : ℕ := M + i + 2
  have hK_Mi : 2 * (M + i) < p ^ K := by
    have h1 : 2 * (M + i) < 2 ^ (M + i + 1) := by
      have hlt : M + i < 2 ^ (M + i) := Nat.lt_two_pow_self
      rw [pow_succ']; omega
    calc 2 * (M + i) < 2 ^ (M + i + 1) := h1
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p ^ K := Nat.pow_le_pow_left hp2 K
  have hK_M : 2 * M < p ^ K := lt_of_le_of_lt (by omega) hK_Mi
  rw [padicValNat_centralBinom_eq_count_396 hp (by omega) hK_M,
    padicValNat_centralBinom_eq_count_396 hp (by omega) hK_Mi]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  obtain ⟨⟨hj1, hjK⟩, hcarry⟩ := hj
  refine ⟨⟨hj1, hjK⟩, ?_⟩
  have hp_dvd_pj : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hp_dvd_rem : p ∣ M % p ^ j := by
    have hdm := Nat.div_add_mod M (p ^ j)
    have h1 : p ∣ p ^ j * (M / p ^ j) := dvd_mul_of_dvd_left hp_dvd_pj _
    exact (Nat.dvd_add_right h1).mp (by rwa [hdm])
  obtain ⟨c, hc⟩ := hp_dvd_rem
  have hpj_eq : p ^ j = p * p ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  have hrem_lt : M % p ^ j < p ^ j := Nat.mod_lt M (pow_pos hp.pos j)
  have hc_lt : c < p ^ (j - 1) := by
    rw [hc, hpj_eq] at hrem_lt
    exact (Nat.mul_lt_mul_left hp.pos).mp hrem_lt
  have hadd_lt : M % p ^ j + i < p ^ j := by
    have hstep : M % p ^ j + p ≤ p ^ j := by
      rw [hc, hpj_eq]
      calc p * c + p = p * (c + 1) := by ring
        _ ≤ p * p ^ (j - 1) := Nat.mul_le_mul_left p (by omega)
    omega
  have hmod_eq : (M + i) % p ^ j = M % p ^ j + i := by
    have hdm := Nat.div_add_mod M (p ^ j)
    have hrew : M + i = (M % p ^ j + i) + p ^ j * (M / p ^ j) := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hadd_lt]
  rw [hmod_eq]
  omega

/-- Helper: `padicValNat` of a finite product of nonzero naturals equals the sum of `padicValNat`. -/
@[category API, AMS 11]
private lemma padicValNat_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  rw [← Nat.factorization_def _ hp, Nat.factorization_prod hf, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl (fun i _ => Nat.factorization_def (f i) hp)

/-- Helper: if $p^E \mid n + 1$ with $k + 1 < p^E$ and $k + 1 \le n$, then
$v_p(\operatorname{descFactorial} n (k + 1)) = v_p((k + 1)!)$ and $v_p\binom{2n}{n} \ge E$. -/
@[category API, AMS 11]
private lemma small_prime_val_descFactorial_and_centralBinom {p k n E : ℕ}
    (hp : p.Prime) (hn : k + 1 ≤ n) (hE_dvd : p ^ E ∣ n + 1) (hE_gt : k + 1 < p ^ E) :
    padicValNat p (Nat.descFactorial n (k + 1)) = padicValNat p (k + 1).factorial ∧
    E ≤ padicValNat p (Nat.centralBinom n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_range_add_one_eq_factorial]
    rw [padicValNat_finset_prod hp (fun i hi => by simp only [Finset.mem_range] at hi; omega),
      padicValNat_finset_prod hp (fun i _ => Nat.succ_ne_zero i)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    have hni_ne : n - i ≠ 0 := by omega
    have hi1_ne : i + 1 ≠ 0 := Nat.succ_ne_zero i
    set a := padicValNat p (i + 1)
    set b := padicValNat p (n - i)
    have ha_dvd : p ^ a ∣ i + 1 := pow_padicValNat_dvd
    have hb_dvd : p ^ b ∣ n - i := pow_padicValNat_dvd
    have ha_lt_E : a < E := by
      by_contra hge
      have hle : E ≤ a := by omega
      have hpe : p ^ E ∣ i + 1 := dvd_trans (Nat.pow_dvd_pow p hle) ha_dvd
      have hle' : p ^ E ≤ i + 1 := Nat.le_of_dvd (by omega) hpe
      omega
    have hb_lt_E : b < E := by
      by_contra hge
      have hle : E ≤ b := by omega
      have hpe_ni : p ^ E ∣ n - i := dvd_trans (Nat.pow_dvd_pow p hle) hb_dvd
      have hpe_i1 : p ^ E ∣ i + 1 := (Nat.dvd_add_right hpe_ni).mp (by rwa [hsum])
      have hle' : p ^ E ≤ i + 1 := Nat.le_of_dvd (by omega) hpe_i1
      omega
    have ha_le_b : a ≤ b := by
      have hpa_sum : p ^ a ∣ (n - i) + (i + 1) := by
        rw [hsum]; exact dvd_trans (Nat.pow_dvd_pow p ha_lt_E.le) hE_dvd
      have hpa_ni : p ^ a ∣ n - i := (Nat.dvd_add_left ha_dvd).mp hpa_sum
      exact (padicValNat_dvd_iff_le hni_ne).mp hpa_ni
    have hb_le_a : b ≤ a := by
      have hpb_sum : p ^ b ∣ (n - i) + (i + 1) := by
        rw [hsum]; exact dvd_trans (Nat.pow_dvd_pow p hb_lt_E.le) hE_dvd
      have hpb_i1 : p ^ b ∣ i + 1 := (Nat.dvd_add_right hb_dvd).mp hpb_sum
      exact (padicValNat_dvd_iff_le hi1_ne).mp hpb_i1
    omega
  · set K : ℕ := max (E + 1) (n + 2)
    have hK_lt : 2 * n < p ^ K := by
      have h1 : 2 * n < 2 ^ (n + 1) := by
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        rw [pow_succ']; omega
      calc 2 * n < 2 ^ (n + 1) := h1
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p ^ K := Nat.pow_le_pow_left hp2 K
    rw [padicValNat_centralBinom_eq_count_396 hp (by omega) hK_lt]
    have hsub : Finset.Ico 1 (E + 1) ⊆
        (Finset.Ico 1 K).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢
      refine ⟨⟨hj.1, lt_of_lt_of_le hj.2 (le_max_left _ _)⟩, ?_⟩
      have hj_dvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p (by omega)) hE_dvd
      obtain ⟨q, hq⟩ := hj_dvd
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have hpj2 : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hmod : n % p ^ j = p ^ j - 1 := by
        have hrew : n = (p ^ j - 1) + p ^ j * (q - 1) := by
          have hmul : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
    have hcard := Finset.card_le_card hsub
    simpa only [Nat.card_Ico, Nat.add_sub_cancel] using hcard

/-- **Prime-by-prime sufficient criterion for Erdős Problem #396:**
If $n \ge k + 1$, every small prime $p \le k$ has an exponent $E$ with $p^E \mid n + 1$,
$k + 1 < p^E$, and $v_p((k + 1)!) \le E$, and every $n - i$ ($0 \le i \le k$) belongs to
$\mathcal{A} = \{M \ge 1 \mid M \mid \binom{2M}{M}\}$, then
$$\prod_{0 \le i \le k} (n - i) \;\Big|\; \binom{2n}{n}.$$ -/
@[category API, AMS 11]
theorem descFactorial_dvd_centralBinom_of_run_and_small_primes
    {k n : ℕ} (hn : k + 1 ≤ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ k →
      ∃ E : ℕ, p ^ E ∣ n + 1 ∧ k + 1 < p ^ E ∧ padicValNat p (k + 1).factorial ≤ E)
    (hrun : ∀ i ≤ k, n - i ∈ CentralBinomDvdSet) :
    Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  have hdesc_pos : 0 < Nat.descFactorial n (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.prod_pos (fun i hi => by simp only [Finset.mem_range] at hi; omega)
  rw [← Nat.factorization_le_iff_dvd hdesc_pos.ne' (Nat.centralBinom_pos n).ne', Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpk : p ≤ k
    · obtain ⟨E, hE_dvd, hE_gt, hE_fac⟩ := hsmall p hp hpk
      obtain ⟨hval_eq, hE_le⟩ := small_prime_val_descFactorial_and_centralBinom hp hn hE_dvd hE_gt
      omega
    · have hkp : k < p := by omega
      rw [Nat.descFactorial_eq_prod_range,
        padicValNat_finset_prod hp (fun i hi => by simp only [Finset.mem_range] at hi; omega)]
      by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
      · obtain ⟨i₀, hi₀_mem, hp_i₀⟩ := hex
        have hi₀_le : i₀ ≤ k := by simp only [Finset.mem_range] at hi₀_mem; omega
        have hsum_single : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
            padicValNat p (n - i₀) := by
          apply Finset.sum_eq_single i₀
          · intro i hi hne
            have hi_le : i ≤ k := by simp only [Finset.mem_range] at hi; omega
            apply padicValNat.eq_zero_of_not_dvd
            intro hp_i
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hdiff : (n - i₀) + (i₀ - i) = n - i := by omega
              have hpd : p ∣ i₀ - i := (Nat.dvd_add_right hp_i₀).mp (by rwa [hdiff])
              have hle : p ≤ i₀ - i := Nat.le_of_dvd (by omega) hpd
              omega
            · have hdiff : (n - i) + (i - i₀) = n - i₀ := by omega
              have hpd : p ∣ i - i₀ := (Nat.dvd_add_right hp_i).mp (by rwa [hdiff])
              have hle : p ≤ i - i₀ := Nat.le_of_dvd (by omega) hpd
              omega
          · intro hnot; exact absurd hi₀_mem hnot
        rw [hsum_single]
        have hmem := hrun i₀ hi₀_le
        have hM_dvd : padicValNat p (n - i₀) ≤ padicValNat p (Nat.centralBinom (n - i₀)) := by
          have hfac := Nat.factorization_le_factorization_of_dvd_right (a := p) hmem.2 (by omega)
            (Nat.centralBinom_pos (n - i₀)).ne'
          rwa [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hfac
        have hshift := padicValNat_centralBinom_le_of_dvd_shift (i := i₀) hp (by omega) hp_i₀ (by omega)
        have hadd : (n - i₀) + i₀ = n := by omega
        rw [hadd] at hshift
        exact le_trans hM_dvd hshift
      · push Not at hex
        have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
          Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi))
        rw [hzero]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-! ### Section 2: Congruence-free reductions from consecutive runs in $\mathcal{A}$ to #396 -/

/-- Pigeonhole congruence lemma: among any `D ≥ 1` consecutive integers starting at `a`,
there is an element `a + r` (`r < D`) satisfying `D ∣ (a + r) + 1`. -/
@[category API, AMS 11]
private lemma exists_dvd_succ_in_block_396 {D : ℕ} (hD : 1 ≤ D) (a : ℕ) :
    ∃ r < D, D ∣ (a + r) + 1 := by
  set rem := (a + 1) % D
  have hrem_lt : rem < D := Nat.mod_lt (a + 1) (by omega)
  by_cases h0 : rem = 0
  · refine ⟨0, by omega, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (by simpa [rem] using h0)
  · refine ⟨D - rem, by omega, ?_⟩
    have hdiv := Nat.div_add_mod (a + 1) D
    refine ⟨(a + 1) / D + 1, ?_⟩
    have hmul : D * ((a + 1) / D + 1) = D * ((a + 1) / D) + D := by ring
    omega

/-- Small-prime modulus for Erdős Problem #396 at parameter `k`:
$D(k) = \prod_{p \le k \text{ prime}} p^{v_p((k+1)!) + k + 2} \ge 1$. -/
@[category API, AMS 11]
private lemma exists_small_prime_modulus_396 (k : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ p : ℕ, p.Prime → p ≤ k →
      ∃ E : ℕ, p ^ E ∣ D ∧ k + 1 < p ^ E ∧ padicValNat p (k + 1).factorial ≤ E := by
  let S : Finset ℕ := (Finset.range (k + 1)).filter Nat.Prime
  let D : ℕ := ∏ p ∈ S, p ^ (padicValNat p (k + 1).factorial + k + 2)
  refine ⟨D, Nat.succ_le_of_lt (Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)), ?_⟩
  intro p hp hpk
  refine ⟨padicValNat p (k + 1).factorial + k + 2, ?_, ?_, by omega⟩
  · exact Finset.dvd_prod_of_mem (fun q => q ^ (padicValNat q (k + 1).factorial + k + 2))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  · have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    calc k + 1 < 2 ^ (k + 1) := hlt
      _ ≤ 2 ^ (padicValNat p (k + 1).factorial + k + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p ^ (padicValNat p (k + 1).factorial + k + 2) :=
        Nat.pow_le_pow_left hp.two_le _

/-- **Congruence-free infinitude reduction for Erdős Problem #396:**
If `CentralBinomDvdSet` contains infinitely many consecutive $L$-runs for every $L$, then Erdős
Problem #396 has infinitely many solutions $n$ for every $k \in \mathbb{N}$. -/
@[category research solved, AMS 11]
theorem erdos_396_infinitely_many_of_infinitely_many_runs_in_A
    (h : ∀ L N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet) :
    ∀ k N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k N₀
  obtain ⟨D, hD1, hD⟩ := exists_small_prime_modulus_396 k
  obtain ⟨N, hN_ge, hrun⟩ := h (k + 1 + D) (max N₀ 1)
  obtain ⟨r, hrD, hDr⟩ := exists_dvd_succ_in_block_396 hD1 (N + k)
  set n := N + k + r
  refine ⟨n, by omega, ?_⟩
  apply descFactorial_dvd_centralBinom_of_run_and_small_primes (by omega)
  · intro p hp hpk
    obtain ⟨E, hpE_D, hE_gt, hE_fac⟩ := hD p hp hpk
    exact ⟨E, dvd_trans hpE_D hDr, hE_gt, hE_fac⟩
  · intro i hi
    have hidx : n - i = N + (k + r - i) := by omega
    rw [hidx]
    exact hrun (k + r - i) (by omega)

/-- **Congruence-free general reduction for Erdős Problem #396:**
If `CentralBinomDvdSet` contains a run of $L$ consecutive integers for every $L$ (with **no**
congruence hypothesis), then the official `Erdos396.erdos_396` holds for every $k \in \mathbb{N}$. -/
@[category research solved, AMS 11]
theorem erdos_396_of_arbitrarily_long_runs_in_A
    (h : ∀ L : ℕ, ∃ N ≥ 1, ∀ j < L, N + j ∈ CentralBinomDvdSet) :
    ∀ k : ℕ, ∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k
  obtain ⟨D, hD1, hD⟩ := exists_small_prime_modulus_396 k
  obtain ⟨N, hN1, hrun⟩ := h (k + 1 + D)
  obtain ⟨r, hrD, hDr⟩ := exists_dvd_succ_in_block_396 hD1 (N + k)
  set n := N + k + r
  refine ⟨n, ?_⟩
  apply descFactorial_dvd_centralBinom_of_run_and_small_primes (by omega)
  · intro p hp hpk
    obtain ⟨E, hpE_D, hE_gt, hE_fac⟩ := hD p hp hpk
    exact ⟨E, dvd_trans hpE_D hDr, hE_gt, hE_fac⟩
  · intro i hi
    have hidx : n - i = N + (k + r - i) := by omega
    rw [hidx]
    exact hrun (k + r - i) (by omega)

/-- **Inductive-step reduction for Erdős Problem #396:**
Chaining our unconditional $L = 3$ base case (`infinitely_many_consecutive_triple_centralBinomDvd`)
with the single inductive step `∀ L ≥ 3, (infinitely many L-runs in A) → (infinitely many (L+1)-runs in A)`
yields infinitely many solutions to Erdős Problem #396 for every $k \in \mathbb{N}$. -/
@[category research solved, AMS 11]
theorem erdos_396_of_inductive_run_step
    (hstep : ∀ L ≥ 3,
      (∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet) →
      (∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L + 1, N + j ∈ CentralBinomDvdSet)) :
    ∀ k N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  apply erdos_396_infinitely_many_of_infinitely_many_runs_in_A
  have hbase3 : ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < 3, N + j ∈ CentralBinomDvdSet := by
    intro N₀
    obtain ⟨N, hN, h0, h1, h2⟩ := infinitely_many_consecutive_triple_centralBinomDvd N₀
    refine ⟨N, hN, fun j hj => ?_⟩
    interval_cases j
    · simpa using h0
    · exact h1
    · exact h2
  have hge3 : ∀ L : ℕ, 3 ≤ L → ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ j < L, N + j ∈ CentralBinomDvdSet := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => exact hbase3
    | succ m hm ihm => exact hstep m hm ihm
  intro L N₀
  by_cases hL3 : 3 ≤ L
  · exact hge3 L hL3 N₀
  · obtain ⟨N, hN, hrun⟩ := hbase3 N₀
    exact ⟨N, hN, fun j hj => hrun j (by omega)⟩

/-! ### Section 3: Full conditional proof `SchinzelHypothesisH → Erdos396.erdos_396` -/

/-- **Main conditional theorem (`SchinzelHypothesisH → Erdos396.erdos_396` with infinitely many $n$):**
Assuming ONLY Schinzel's Hypothesis H (with zero auxiliary hypotheses), for every $k \in \mathbb{N}$
there exist infinitely many $n \ge k + 1$ such that
$$\prod_{0 \le i \le k} (n - i) \;\Big|\; \binom{2n}{n}.$$
Wired directly through `Erdos396.Transfer` (`Erdos396Transfer.lean`) so that only a single
Aurifeuillian run of length $k + 1$ (instead of $k + 1 + D(k)$) is needed. -/
@[category research solved, AMS 11 12]
theorem erdos_396_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ k N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k N₀
  obtain ⟨N, hN_ge, β, hβ_le1, hrun, hsmall⟩ :=
    infinitely_many_runs_in_A_with_small_primes_of_schinzel_H hH (k + 1) (max N₀ 1)
  set n := N + k
  refine ⟨n, by omega, ?_⟩
  apply Erdos396.Transfer.descFactorial_dvd_centralBinom (by omega)
  · intro p hp hpk
    have htop := hsmall k (by omega) p hp hpk
    apply Erdos396.Transfer.padicValNat_descFactorial_le_of_valuations
      hp (by omega) (by omega : k < 2 * k + 2 + β) (by omega : 2 * k + 2 + β ≤ 2 * (k + 1) + 4) htop.1
    intro i hi
    have hidx : n - i = N + (k - i) := by omega
    have hcidx : 2 * k + 2 + β - i = (k + 1) + 1 + β + (k - i) := by omega
    rw [hidx, hcidx]
    exact (hsmall (k - i) (by omega) p hp hpk).2
  · intro p hp hpk i hi
    have hmem := hrun (k - i) (by omega)
    have hidx : n - i = N + (k - i) := by omega
    rw [hidx]
    by_cases hpdvd : p ∣ N + (k - i)
    · have hM_dvd : padicValNat p (N + (k - i)) ≤ padicValNat p (Nat.centralBinom (N + (k - i))) := by
        have hfac := Nat.factorization_le_factorization_of_dvd_right (a := p) hmem.2 (by omega)
          (Nat.centralBinom_pos (N + (k - i))).ne'
        rwa [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hfac
      have hshift := padicValNat_centralBinom_le_of_dvd_shift (i := i) hp (by omega) hpdvd (by omega)
      have hadd : N + (k - i) + i = n := by omega
      rw [hadd] at hshift
      exact le_trans hM_dvd hshift
    · have : Fact p.Prime := ⟨hp⟩
      rw [padicValNat.eq_zero_of_not_dvd hpdvd]; exact Nat.zero_le _

/-- **Verbatim corollary matching `Erdos396.erdos_396`:**
Assuming ONLY `SchinzelHypothesisH`, for every $k \in \mathbb{N}$ there exists $n \in \mathbb{N}$
such that `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`. -/
@[category research solved, AMS 11 12]
theorem erdos_396_of_schinzel_H_statement (hH : SchinzelHypothesisH) :
    ∀ k : ℕ, ∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k
  obtain ⟨n, _, hdvd⟩ := erdos_396_of_schinzel_H hH k 0
  exact ⟨n, hdvd⟩

/-! ### Section 4: Unconditional infinitude for $k = 0, 1, 2$ and the $P^+ \le \sqrt{2n}$ barrier -/

/-- Unconditional theorem: Erdős Problem #396 has infinitely many solutions $n$ for $k = 0$
(i.e., $n \mid \binom{2n}{n}$). -/
@[category research solved, AMS 11]
theorem erdos_396_zero_infinitely_many :
    ∀ N₀ : ℕ, ∃ n ≥ max N₀ 1, Nat.descFactorial n 1 ∣ Nat.centralBinom n := by
  intro N₀
  obtain ⟨N, hN, h0, _⟩ := infinitely_many_consecutive_centralBinomDvd (max N₀ 1)
  refine ⟨N, hN, ?_⟩
  simpa only [Nat.descFactorial_one] using h0.2

/-- Unconditional theorem: Erdős Problem #396 has infinitely many solutions $n$ for $k = 1$
(i.e., $n(n - 1) \mid \binom{2n}{n}$), directly from `infinitely_many_consecutive_centralBinomDvd`
and shift monotonicity. -/
@[category research solved, AMS 11]
theorem erdos_396_one_infinitely_many :
    ∀ N₀ : ℕ, ∃ n ≥ max N₀ 2, Nat.descFactorial n 2 ∣ Nat.centralBinom n := by
  intro N₀
  obtain ⟨N, hN, h0, h1⟩ := infinitely_many_consecutive_centralBinomDvd (max N₀ 2)
  refine ⟨N + 1, by omega, ?_⟩
  apply descFactorial_dvd_centralBinom_of_run_and_small_primes (k := 1) (n := N + 1) (by omega)
  · intro p hp hp1; have := hp.two_le; omega
  · intro i hi
    interval_cases i
    · simpa using h1
    · simpa using h0

/-- Unconditional theorem: Erdős Problem #396 has infinitely many solutions $n$ for $k = 2$
(i.e., $n(n - 1)(n - 2) \mid \binom{2n}{n}$), directly from our quadratic triple family
(`exists_good_triple_ge` in `Erdos389Triples.lean`), where $1800 \mid N_3 + 1$ provides $4 \mid N_3 + 1$. -/
@[category research solved, AMS 11]
theorem erdos_396_two_infinitely_many :
    ∀ N₀ : ℕ, ∃ n ≥ max N₀ 3, Nat.descFactorial n 3 ∣ Nat.centralBinom n := by
  intro N₀
  obtain ⟨x, hx, hx1800, h1, h2, h3⟩ := exists_good_triple_ge (max N₀ 3)
  have hx1 : 1 ≤ x := by omega
  set n := tripN3 x
  have hn_ge : max N₀ 3 ≤ n := by
    dsimp only [n]; unfold tripN3
    have h14 : x ≤ 14 * x - 1 := by omega
    have h15 : 1 ≤ 15 * x - 1 := by omega
    nlinarith
  have h1_eq : n - 2 = tripN1 x := by
    dsimp only [n]; unfold tripN1 tripN3
    have h14 : 1 ≤ 14 * x := by omega
    have h15 : 1 ≤ 15 * x := by omega
    have h6 : 1 ≤ 6 * x := by omega
    have hge : 2 ≤ (14 * x - 1) * (15 * x - 1) := by
      have : 2 ≤ 14 * x - 1 := by omega
      have : 1 ≤ 15 * x - 1 := by omega
      nlinarith
    zify [h14, h15, h6, hge]
    ring
  have h2_eq : n - 1 = tripN2 x := by
    dsimp only [n]; unfold tripN2 tripN3
    have h14 : 1 ≤ 14 * x := by omega
    have h15 : 1 ≤ 15 * x := by omega
    have h210 : 29 ≤ 210 * x := by omega
    have hge : 1 ≤ (14 * x - 1) * (15 * x - 1) := by
      have : 1 ≤ 14 * x - 1 := by omega
      have : 1 ≤ 15 * x - 1 := by omega
      nlinarith
    zify [h14, h15, h210, hge]
    ring
  have h4_dvd : 4 ∣ n + 1 := by
    obtain ⟨q, hq⟩ : ∃ q, x = 1800 * q + 898 := ⟨x / 1800, by omega⟩
    dsimp only [n]; unfold tripN3
    have ha : 14 * x - 1 = 25200 * q + 12571 := by omega
    have hb : 15 * x - 1 = 27000 * q + 13469 := by omega
    rw [ha, hb]
    refine ⟨(25200 * q + 12571) * (6750 * q + 3367) + 6300 * q + 3143, ?_⟩
    ring
  refine ⟨n, hn_ge, ?_⟩
  apply descFactorial_dvd_centralBinom_of_run_and_small_primes (k := 2) (n := n) (by omega)
  · intro p hp hp2
    have hp_eq : p = 2 := by have := hp.two_le; omega
    subst hp_eq
    refine ⟨2, by simpa using h4_dvd, by norm_num, ?_⟩
    have : (3 : ℕ).factorial = 6 := by decide
    rw [this]
    have : padicValNat 2 6 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show (6 : ℕ) = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
    omega
  · intro i hi
    interval_cases i
    · simpa using h3
    · rwa [h2_eq]
    · rwa [h1_eq]

/-- Unified unconditional infinitude for Erdős Problem #396 for all $k \in \{0, 1, 2\}$. -/
@[category research solved, AMS 11]
theorem erdos_396_zero_through_two :
    ∀ k ≤ 2, ∀ N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k hk N₀
  interval_cases k
  · exact erdos_396_zero_infinitely_many N₀
  · exact erdos_396_one_infinitely_many N₀
  · exact erdos_396_two_infinitely_many N₀

/-- **Large-prime smoothness barrier for Erdős Problem #396 ($P^+ \le \sqrt{2n}$):**
For any solution $(k, n)$ of $\prod_{0 \le i \le k} (n - i) \mid \binom{2n}{n}$, we necessarily have
$k + 1 \le n$, and every prime $p > 2k$ dividing any $n - i$ ($0 \le i \le k$) must satisfy
$p^2 \le 2n$. -/
@[category research solved, AMS 11]
theorem erdos_396_large_prime_barrier {k n : ℕ}
    (hdvd : Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n) :
    k + 1 ≤ n ∧ ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i → p ^ 2 ≤ 2 * n := by
  have hdesc_ne : Nat.descFactorial n (k + 1) ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Nat.centralBinom_pos n).ne' hdvd
  have hn_ge : k + 1 ≤ n := by
    by_contra hlt
    have h0 : Nat.descFactorial n (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    exact hdesc_ne h0
  refine ⟨hn_ge, fun i hi p hp h2kp hp_ni => ?_⟩
  have hni_dvd_desc : n - i ∣ Nat.descFactorial n (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun r => n - r) (Finset.mem_range.mpr (by omega))
  have hp_cb : p ∣ Nat.centralBinom n := dvd_trans hp_ni (dvd_trans hni_dvd_desc hdvd)
  have hv_pos : 1 ≤ padicValNat p (Nat.centralBinom n) := by
    have : Fact p.Prime := ⟨hp⟩
    exact one_le_padicValNat_of_dvd (Nat.centralBinom_pos n).ne' hp_cb
  by_contra hgt
  push Not at hgt
  have hK_lt : 2 * n < p ^ 2 := hgt
  rw [padicValNat_centralBinom_eq_count_396 hp (by omega) hK_lt] at hv_pos
  have hcard_pos : 0 < ((Finset.Ico 1 2).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  have hj1 : j = 1 := by omega
  subst hj1
  rw [pow_one] at hj
  have hmod : n % p = i := by
    obtain ⟨q, hq⟩ := hp_ni
    have hrew : n = i + p * q := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hj
  omega

end Erdos389Proofs
