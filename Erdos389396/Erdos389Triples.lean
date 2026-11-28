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

/-!
# Erdős Problem 389: Consecutive Triples in $\mathcal{A}$ and Infinitude for $n = 6, 7$

*Reference:* [erdosproblems.com/389](https://www.erdosproblems.com/389)

This module proves:

1. **Explicit predicate instantiations for $n = 4$ and $n = 5$** directly against the raw
   product-divisibility statement of `FormalConjectures/ErdosProblems/389.lean`.
2. **Mertens' First and Second Theorems in Arithmetic Progressions** (`mertens_first_ap_bounds`,
   `mertens_second_ap_upper`) for every modulus $q \ge 1$ and every unit $a \in (\mathbb{Z}/q\mathbb{Z})^\times$,
   using Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and uniform Abel summation.
3. **Unconditional infinitude of consecutive triples $(N, N + 1, N + 2) \in \mathcal{A}^3$** and
   **unconditional infinitude of solutions $k \ge 1$ for $n = 6$ and $n = 7$**, via the quadratic
   triple identity
   $$N_1(x) = (6x - 1)(35x + 1), \quad N_2(x) = x(210x - 29), \quad N_3(x) = (14x - 1)(15x - 1)$$
   along a CRT progression $x \equiv 898 \pmod{1800}$ avoiding primes $7 \le p \le 2000$.
-/

@[expose] public section

namespace Erdos389Proofs

/-! ### Section 0: Explicit `389.lean` Predicate Corollaries for $n = 4, 5$ -/

/-- Explicit instantiation of the `Erdos389.erdos_389` product-divisibility predicate at `n = 4`:
there exist infinitely many `k` such that
`∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i)`. -/
@[category research solved, AMS 11]
theorem erdos_389_four_infinitely_many_explicit :
    ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) :=
  erdos389_four_infinitely_many

/-- Explicit instantiation of the `Erdos389.erdos_389` product-divisibility predicate at `n = 5`:
there exist infinitely many `k` such that
`∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i)`. -/
@[category research solved, AMS 11]
theorem erdos_389_five_infinitely_many_explicit :
    ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i) :=
  erdos389_five_infinitely_many

/-- Direct instantiation of the exact `Erdos389.erdos_389` predicate for `n = 4` and `n = 5`
(with `k ≥ 1`). -/
@[category research solved, AMS 11]
theorem erdos_389_four_and_five :
    ∀ n : ℕ, (n = 4 ∨ n = 5) →
      ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  rintro n (rfl | rfl)
  · exact erdos_389_four_infinitely_many_explicit 1
  · exact erdos_389_five_infinitely_many_explicit 1

/-! ### Section 1: Mertens' First and Second Theorems in Arithmetic Progressions -/

/-- General Abel summation norm bound for a complex sequence with bounded partial sums weighted
by a nonnegative antitone real sequence on `Ioc N M` (`N < M`). -/
@[category API, AMS 11]
private lemma norm_sum_abel_Ioc_le {a : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} {N M : ℕ}
    (hNM : N < M) (_hB : 0 ≤ B)
    (hS : ∀ k : ℕ, ‖∑ m ∈ Finset.Icc 1 k, a m‖ ≤ B)
    (hw_nn : ∀ m ∈ Finset.Ioc N M, 0 ≤ w m)
    (hw_anti : ∀ m, N + 1 ≤ m → m < M → w (m + 1) ≤ w m) :
    ‖∑ m ∈ Finset.Ioc N M, a m * (w m : ℂ)‖ ≤ 2 * B * w (N + 1) := by
  have hlt : N < M := hNM
  set S : ℕ → ℂ := fun k => ∑ m ∈ Finset.Icc 1 k, a m
  have ha_diff : ∀ m : ℕ, 1 ≤ m → a m = S m - S (m - 1) := by
    intro m hm
    dsimp only [S]
    cases m with
    | zero => omega
    | succ k =>
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; ring
  -- Summation by parts identity by induction on M ≥ N + 1
  have hparts : ∀ K : ℕ, N + 1 ≤ K →
      ∑ m ∈ Finset.Ioc N K, a m * (w m : ℂ) =
        S K * (w K : ℂ) - S N * (w (N + 1) : ℂ) +
        ∑ m ∈ Finset.Ico (N + 1) K, S m * (((w m - w (m + 1) : ℝ) : ℂ)) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc N (N + 1) = {N + 1} := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ico (N + 1) (N + 1) = ∅ := Finset.Ico_self _
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero, ha_diff (N + 1) (by omega)]
      have hsub : N + 1 - 1 = N := by omega
      rw [hsub]; ring
    | succ r hr ihr =>
      have hIoc : Finset.Ioc N (r + 1) = insert (r + 1) (Finset.Ioc N r) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (N + 1) (r + 1) = insert r (Finset.Ico (N + 1) r) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ihr, hIco, Finset.sum_insert (by simp),
        ha_diff (r + 1) (by omega)]
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]
      push_cast
      ring
  rw [hparts M hlt]
  have htel_aux : ∀ K : ℕ, N + 1 ≤ K →
      ∑ m ∈ Finset.Ico (N + 1) K, (w m - w (m + 1)) = w (N + 1) - w K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ r hr ihr =>
      have hIco : Finset.Ico (N + 1) (r + 1) = insert r (Finset.Ico (N + 1) r) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ihr]
      ring
  have htel : ∑ m ∈ Finset.Ico (N + 1) M, (w m - w (m + 1)) = w (N + 1) - w M :=
    htel_aux M hlt
  have hsum_bd : ‖∑ m ∈ Finset.Ico (N + 1) M, S m * (((w m - w (m + 1) : ℝ) : ℂ))‖ ≤
      B * (w (N + 1) - w M) := by
    calc ‖∑ m ∈ Finset.Ico (N + 1) M, S m * (((w m - w (m + 1) : ℝ) : ℂ))‖
        ≤ ∑ m ∈ Finset.Ico (N + 1) M, ‖S m * (((w m - w (m + 1) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico (N + 1) M, B * (w m - w (m + 1)) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [Finset.mem_Ico] at hm
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hw_anti m hm.1 hm.2))]
          exact mul_le_mul_of_nonneg_right (hS m) (sub_nonneg.mpr (hw_anti m hm.1 hm.2))
      _ = B * ∑ m ∈ Finset.Ico (N + 1) M, (w m - w (m + 1)) := (Finset.mul_sum _ _ _).symm
      _ = B * (w (N + 1) - w M) := by rw [htel]
  have hwM : 0 ≤ w M := hw_nn M (Finset.mem_Ioc.mpr ⟨hlt, le_refl M⟩)
  have hwN1 : 0 ≤ w (N + 1) := hw_nn (N + 1) (Finset.mem_Ioc.mpr ⟨by omega, hlt⟩)
  calc ‖S M * (w M : ℂ) - S N * (w (N + 1) : ℂ) +
        ∑ m ∈ Finset.Ico (N + 1) M, S m * (((w m - w (m + 1) : ℝ) : ℂ))‖
      ≤ ‖S M * (w M : ℂ) - S N * (w (N + 1) : ℂ)‖ +
        ‖∑ m ∈ Finset.Ico (N + 1) M, S m * (((w m - w (m + 1) : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖S M * (w M : ℂ)‖ + ‖S N * (w (N + 1) : ℂ)‖) + B * (w (N + 1) - w M) :=
        add_le_add (norm_sub_le _ _) hsum_bd
    _ ≤ (B * w M + B * w (N + 1)) + B * (w (N + 1) - w M) := by
        have h1 : ‖S M * (w M : ℂ)‖ ≤ B * w M := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwM]
          exact mul_le_mul_of_nonneg_right (hS M) hwM
        have h2 : ‖S N * (w (N + 1) : ℂ)‖ ≤ B * w (N + 1) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwN1]
          exact mul_le_mul_of_nonneg_right (hS N) hwN1
        linarith
    _ = 2 * B * w (N + 1) := by ring

/-- Partial sums of a non-trivial Dirichlet character `χ ≠ 1` modulo `q ≥ 1` are bounded by `q`. -/
@[category API, AMS 11]
private lemma norm_sum_dirichlet_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 N, χ m‖ ≤ (q : ℝ) := by
  have hq : 0 < q := NeZero.pos q
  -- First show any full block of length q sums to 0
  have hblock : ∀ a : ℕ, ∑ m ∈ Finset.Icc (a + 1) (a + q), χ m = 0 := by
    intro a
    have hbij : ∑ m ∈ Finset.Icc (a + 1) (a + q), χ m = ∑ j : ZMod q, χ j := by
      refine Finset.sum_bij (fun m _ => (m : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_Icc] at hm₁ hm₂
        have hmod : m₁ ≡ m₂ [MOD q] := (ZMod.natCast_eq_natCast_iff m₁ m₂ q).mp heq
        have h1 : m₁ % q = m₂ % q := hmod
        have hdiv1 := Nat.div_add_mod m₁ q
        have hdiv2 := Nat.div_add_mod m₂ q
        have hqeq : m₁ / q = m₂ / q := by
          rcases lt_trichotomy (m₁ / q) (m₂ / q) with hlt | heq' | hgt
          · exfalso
            have : q * (m₁ / q + 1) ≤ q * (m₂ / q) := Nat.mul_le_mul_left q hlt
            nlinarith
          · exact heq'
          · exfalso
            have : q * (m₂ / q + 1) ≤ q * (m₁ / q) := Nat.mul_le_mul_left q hgt
            nlinarith
        rw [hqeq] at hdiv1
        omega
      · intro j _
        set r := ((j - (a + 1 : ZMod q)).val)
        have hr : r < q := ZMod.val_lt _
        refine ⟨a + 1 + r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        push_cast
        dsimp only [r]
        rw [ZMod.natCast_zmod_val]
        ring
    rw [hbij, χ.sum_eq_zero_of_ne_one hχ]
  -- By strong induction on N, reduce modulo q
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hNq : N < q
    · calc ‖∑ m ∈ Finset.Icc 1 N, χ m‖
          ≤ ∑ m ∈ Finset.Icc 1 N, ‖χ m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun m _ => χ.norm_le_one _
        _ = (N : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hNq.le
    · have hge : q ≤ N := by omega
      have hunion : Finset.Icc 1 N = Finset.Icc 1 (N - q) ∪ Finset.Icc ((N - q) + 1) ((N - q) + q) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N - q)) (Finset.Icc ((N - q) + 1) ((N - q) + q)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, hblock (N - q), add_zero]
      exact ih (N - q) (by omega)

/-- Uniform partial-summation tail bound for `L(1, χ)` when `χ ≠ 1` mod `q ≥ 1`:
`‖L(1, χ) - ∑_{1 ≤ m ≤ N} χ(m) / m‖ ≤ 2 q / N` for all `N ≥ 1`. -/
@[category API, AMS 11]
private lemma norm_LFunction_one_sub_partialSum_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 N, χ m / (m : ℂ)‖ ≤
      2 * (q : ℝ) / (N : ℝ) := by
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Step 1: For any real σ > 1, ‖L(σ, χ) - ∑_{m ≤ N} χ(m) / m^σ‖ ≤ 2 q / N
  have hreal : ∀ σ : ℝ, 1 < σ →
      ‖DirichletCharacter.LFunction χ (σ : ℂ) -
        ∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))‖ ≤ 2 * (q : ℝ) / (N : ℝ) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    have hsum : HasSum (LSeries.term (χ ·) (σ : ℂ)) (LSeries (χ ·) (σ : ℂ)) :=
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre).hasSum
    have htend : Filter.Tendsto (fun M : ℕ => ‖(∑ m ∈ Finset.range (M + 1), LSeries.term (χ ·) (σ : ℂ) m) -
        ∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))‖)
        Filter.atTop (nhds ‖LSeries (χ ·) (σ : ℂ) - ∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))‖) := by
      have h1 : Filter.Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), LSeries.term (χ ·) (σ : ℂ) m)
          Filter.atTop (nhds (LSeries (χ ·) (σ : ℂ))) :=
        hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      exact (h1.sub tendsto_const_nhds).norm
    refine le_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun M hM => ?_⟩
    -- Rewrite range (M + 1) sum as Icc 1 M sum
    have hrange_eq : ∑ m ∈ Finset.range (M + 1), LSeries.term (χ ·) (σ : ℂ) m =
        ∑ m ∈ Finset.Icc 1 M, χ m / ((m : ℂ) ^ (σ : ℂ)) := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < M + 1)]
      have h0 : LSeries.term (χ ·) (σ : ℂ) 0 = 0 := by simp [LSeries.term]
      rw [h0, zero_add]
      have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      simp [LSeries.term, hm0]
    rw [hrange_eq]
    have hsplit : (∑ m ∈ Finset.Icc 1 M, χ m / ((m : ℂ) ^ (σ : ℂ))) -
        (∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))) =
        ∑ m ∈ Finset.Ioc N M, χ m * ((((m : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
      have hunion : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ioc N M := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N M) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hm).1; omega : 0 < m)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, Complex.ofReal_cpow hm_pos.le]
    rw [hsplit]
    have habel := norm_sum_abel_Ioc_le (a := fun m => χ m) (w := fun m => (m : ℝ) ^ (-σ))
      (B := (q : ℝ)) (N := N) (M := M) (by omega) hq_nn (norm_sum_dirichlet_le hχ)
      (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (fun m hm1 _ => by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [Real.rpow_neg hm_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos σ)
          (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.le_succ m) (by linarith)))
    have hw_le : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (N : ℝ) := by
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
      rw [Real.rpow_neg hN1_pos.le, one_div]
      apply inv_anti₀ hN_pos
      calc (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
        _ = ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hN1_ge1 hσ.le
    calc ‖∑ m ∈ Finset.Ioc N M, χ m * ((((m : ℝ) ^ (-σ) : ℝ) : ℂ))‖
        ≤ 2 * (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := habel
      _ ≤ 2 * (q : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ = 2 * (q : ℝ) / (N : ℝ) := by ring
  -- Step 2: Take σ → 1⁺ using continuity of χ.LFunction at 1
  have hcont_L : ContinuousAt (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) 1 := by
    have h1 : ContinuousAt (DirichletCharacter.LFunction χ) ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]
      exact (DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hχ)).continuousAt
    exact h1.comp (Complex.continuous_ofReal.continuousAt)
  have hcont_sum : ContinuousAt (fun σ : ℝ => ∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))) 1 := by
    have hgen : ∀ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m) →
        ContinuousAt (fun σ : ℝ => ∑ m ∈ s, χ m / ((m : ℂ) ^ (σ : ℂ))) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert m s' hm ih =>
        intro hs
        simp_rw [Finset.sum_insert hm]
        apply ContinuousAt.add
        · have hm1 : 1 ≤ m := hs m (Finset.mem_insert_self m s')
          have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have hcp : ContinuousAt (fun σ : ℝ => (m : ℂ) ^ (σ : ℂ)) 1 := by
            have h1 : ContinuousAt (fun z : ℂ => (m : ℂ) ^ z) ((1 : ℝ) : ℂ) :=
              ContinuousAt.cpow continuousAt_const continuousAt_id (Or.inl (by
                rw [← Complex.ofReal_natCast, Complex.ofReal_re]
                exact_mod_cast (by omega : 0 < m)))
            exact h1.comp Complex.continuous_ofReal.continuousAt
          have hne : (m : ℂ) ^ ((1 : ℝ) : ℂ) ≠ 0 := by simpa using hm_ne
          exact continuousAt_const.div hcp hne
        · exact ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    exact hgen (Finset.Icc 1 N) (fun m hm => (Finset.mem_Icc.mp hm).1)
  have htend : Filter.Tendsto (fun σ : ℝ => ‖DirichletCharacter.LFunction χ (σ : ℂ) -
        ∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))‖)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (nhds ‖DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 N, χ m / (m : ℂ)‖) := by
    have hsub := ((hcont_L.sub hcont_sum).norm).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    have hval : ((fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) -
        fun σ : ℝ => ∑ m ∈ Finset.Icc 1 N, χ m / ((m : ℂ) ^ (σ : ℂ))) 1 =
        DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 N, χ m / (m : ℂ) := by
      simp
    rw [hval] at hsub
    exact hsub
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact hreal σ hσ

/-- For `χ ≠ 1` mod `q ≥ 1`, `‖∑_{1 ≤ n ≤ N} χ(n) log(n) / n‖ ≤ 3 q`. -/
@[category API, AMS 11]
private lemma norm_sum_dirichlet_log_div_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ ≤ 3 * (q : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  have hlog2 : Real.log 2 / 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog3 : Real.log 3 / 3 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  -- For m ≥ 3, log (m + 1) / (m + 1) ≤ log m / m
  have hanti : ∀ m : ℕ, 3 ≤ m → Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
      Real.log (m : ℝ) / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hm1_pos hm_pos]
    have hlog_step : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
      have h3 : Real.exp 1 ≤ (3 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      have h3m : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h := Real.log_le_log (Real.exp_pos 1) (h3.trans h3m)
      rwa [Real.log_exp] at h
    have hmul : Real.log ((m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ Real.log (m : ℝ) * (m : ℝ) + 1 := by
      have := mul_le_mul_of_nonneg_right hlog_step hm_pos.le
      rw [one_div_mul_cancel hm_pos.ne'] at this
      linarith
    push_cast at hmul ⊢
    nlinarith
  by_cases hN2 : N ≤ 2
  · interval_cases N
    · simp
    · simp
    · have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖χ 2‖ * (Real.log 2 / 2) ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) hlog2 (by positivity) zero_le_one
        _ ≤ 3 * (q : ℝ) := by linarith
  · have hN3 : 3 ≤ N := by omega
    have hunion : Finset.Icc (1 : ℕ) N = Finset.Icc 1 2 ∪ Finset.Ioc 2 N := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) 2) (Finset.Ioc 2 N) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hhead : ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖χ 2‖ * (Real.log 2 / 2) ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) hlog2 (by positivity) zero_le_one
        _ = 1 := mul_one 1
    have htail := norm_sum_abel_Ioc_le (a := fun m => χ m) (w := fun m => Real.log (m : ℝ) / (m : ℝ))
      (B := (q : ℝ)) (N := 2) (M := N) (by omega) (Nat.cast_nonneg q) (norm_sum_dirichlet_le hχ)
      (fun m hm => div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Ioc.mp hm).1; omega : 1 ≤ m))) (Nat.cast_nonneg m))
      (fun m hm _ => hanti m hm)
    have htail2 : 2 * (q : ℝ) * (Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) ≤ 2 * (q : ℝ) := by
      have : Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) ≤ 1 := by norm_num; exact hlog3
      nlinarith
    calc ‖(∑ n ∈ Finset.Icc (1 : ℕ) 2, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)) +
          (∑ n ∈ Finset.Ioc (2 : ℕ) N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ))‖
        ≤ ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ +
          ‖∑ n ∈ Finset.Ioc (2 : ℕ) N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 2 * (q : ℝ) := by linarith
      _ ≤ 3 * (q : ℝ) := by linarith

/-- Key Mertens-in-AP lemma: for every non-trivial character `χ ≠ 1` modulo `q ≥ 1`,
`∑_{1 ≤ d ≤ N} χ(d) Λ(d) / d` is uniformly bounded in `N`. -/
@[category API, AMS 11]
private lemma norm_sum_dirichlet_vonMangoldt_div_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)‖ ≤ C := by
  have hL_ne : DirichletCharacter.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp)
  have hL_pos : 0 < ‖DirichletCharacter.LFunction χ 1‖ := norm_pos_iff.mpr hL_ne
  refine ⟨(3 * (q : ℝ) + 24 * (q : ℝ)) / ‖DirichletCharacter.LFunction χ 1‖, by positivity, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Hyperbola identity: ∑_{n ≤ N} χ(n) log(n) / n = ∑_{d ≤ N} (χ(d) Λ(d) / d) * (∑_{m ≤ N/d} χ(m) / m)
  have hhyp : ∑ n ∈ Finset.Icc 1 N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc 1 N,
        (χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) *
        (∑ m ∈ Finset.Icc 1 (N / d), χ m / (m : ℂ)) := by
    have hlog_eq : ∑ n ∈ Finset.Icc 1 N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) * (χ (n / d) / ((n / d : ℕ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n)]
      push_cast
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hχ_mul : χ n = χ d * χ (n / d) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      have hcast : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by exact_mod_cast hmul.symm
      rw [hχ_mul, hcast]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hnd_ne : ((n / d : ℕ) : ℂ) ≠ 0 := by
        have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
        exact_mod_cast this.ne'
      field_simp [hd_ne, hnd_ne]
    rw [hlog_eq]
    trans ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors),
        (χ p.2 * ((ArithmeticFunction.vonMangoldt p.2 / (p.2 : ℝ) : ℝ) : ℂ)) *
          (χ (p.1 / p.2) / ((p.1 / p.2 : ℕ) : ℂ))
    · rw [Finset.sum_sigma]
    trans ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
        (χ p.1 * ((ArithmeticFunction.vonMangoldt p.1 / (p.1 : ℝ) : ℝ) : ℂ)) *
          (χ p.2 / (p.2 : ℂ))
    · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨n, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hn1, hnN⟩, hdvd, hn0⟩ := hp
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hd_le : d ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hnN
        have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
        have hq_le : n / d ≤ N / d := Nat.div_le_div_right hnN
        exact ⟨⟨hd_pos, hd_le⟩, ⟨hq_pos, hq_le⟩⟩
      · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hq⟩ := heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
        have h1 := Nat.mul_div_cancel' hp₁.2.1
        have h2 := Nat.mul_div_cancel' hp₂.2.1
        ext
        · dsimp only; rw [← h1, ← h2, hq]
        · rfl
      · intro ⟨d, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨hd1, hdN⟩, ⟨hm1, hmle⟩⟩ := hp
        have hdm : d * m ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmle
          linarith [mul_comm d m]
        refine ⟨⟨d * m, d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, hdm⟩, dvd_mul_right d m, by nlinarith⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
          exact Nat.mul_div_cancel_left m (by omega)
      · intro _ _; rfl
    · rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
  -- Write L(1, χ) * (∑_{d ≤ N} χ(d) Λ(d) / d) = LHS + error sum
  set SΛ : ℂ := ∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)
  set Err : ℂ := ∑ d ∈ Finset.Icc 1 N,
    (χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) *
      (DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 (N / d), χ m / (m : ℂ))
  have hident : DirichletCharacter.LFunction χ 1 * SΛ =
      (∑ n ∈ Finset.Icc 1 N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)) + Err := by
    rw [hhyp]
    dsimp only [SΛ, Err]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  -- Bound ‖Err‖ ≤ 4 q * (ψ N / N) ≤ 24 q
  have hErr : ‖Err‖ ≤ 24 * (q : ℝ) := by
    have hψ_le : Chebyshev.psi (N : ℝ) ≤ 6 * (N : ℝ) := by
      have h1 := Chebyshev.psi_le (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have := Real.log_le_log (by norm_num) h4
        rwa [Real.log_exp] at this
      have hsqrt_log : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 2 * (N : ℝ) := by
        have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
        rw [Real.log_sqrt hN_pos.le] at hsq
        have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith
        calc Real.sqrt (N : ℝ) * Real.log (N : ℝ)
            ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
          _ = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = 2 * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
      nlinarith
    have hsum_Λ : ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d = Chebyshev.psi (N : ℝ) := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast]
      have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
        ext d; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc]
    have hterm : ∀ d ∈ Finset.Icc 1 N,
        ‖(χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) *
          (DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 (N / d), χ m / (m : ℂ))‖ ≤
          (4 * (q : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt d := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hNd1 : 1 ≤ N / d := Nat.div_pos hd.2 (by omega)
      have hNd_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / d)
      have hNd_ge : (N : ℝ) ≤ 2 * (d : ℝ) * ((N / d : ℕ) : ℝ) := by
        have h1 : N < d * (N / d) + d := by
          have hdm := Nat.div_add_mod N d
          have hlt := Nat.mod_lt N (by omega : 0 < d)
          omega
        have h2 : d ≤ d * (N / d) := Nat.le_mul_of_pos_right d (by omega)
        have h3 : N ≤ 2 * d * (N / d) := by linarith
        exact_mod_cast h3
      have htail := norm_LFunction_one_sub_partialSum_le hχ hNd1
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
      have h1 : ‖χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)‖ ≤
          ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hΛ_nn hd_pos.le)]
        exact mul_le_of_le_one_left (div_nonneg hΛ_nn hd_pos.le) (χ.norm_le_one _)
      have h2 : 2 * (q : ℝ) / ((N / d : ℕ) : ℝ) ≤ 4 * (q : ℝ) * (d : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ hNd_pos hN_pos]
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
      calc ‖(χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) *
            (DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 (N / d), χ m / (m : ℂ))‖
          = ‖χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)‖ *
            ‖DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 (N / d), χ m / (m : ℂ)‖ := norm_mul _ _
        _ ≤ (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (4 * (q : ℝ) * (d : ℝ) / (N : ℝ)) :=
            mul_le_mul h1 (htail.trans h2) (norm_nonneg _) (div_nonneg hΛ_nn hd_pos.le)
        _ = (4 * (q : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt d := by
            field_simp [hd_pos.ne', hN_pos.ne']
    calc ‖Err‖
        ≤ ∑ d ∈ Finset.Icc 1 N,
            ‖(χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) *
              (DirichletCharacter.LFunction χ 1 - ∑ m ∈ Finset.Icc 1 (N / d), χ m / (m : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (4 * (q : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt d :=
          Finset.sum_le_sum hterm
      _ = (4 * (q : ℝ) / (N : ℝ)) * Chebyshev.psi (N : ℝ) := by rw [← Finset.mul_sum, hsum_Λ]
      _ ≤ (4 * (q : ℝ) / (N : ℝ)) * (6 * (N : ℝ)) := mul_le_mul_of_nonneg_left hψ_le (by positivity)
      _ = 24 * (q : ℝ) := by field_simp [hN_pos.ne']; ring
  rw [le_div_iff₀ hL_pos, mul_comm, ← norm_mul, hident]
  calc ‖(∑ n ∈ Finset.Icc 1 N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)) + Err‖
      ≤ ‖∑ n ∈ Finset.Icc 1 N, χ n * ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ + ‖Err‖ := norm_add_le _ _
    _ ≤ 3 * (q : ℝ) + 24 * (q : ℝ) := add_le_add (norm_sum_dirichlet_log_div_le hχ N) hErr

/-- Total contribution of higher prime powers `p^k` (`k ≥ 2`) to `∑_{d ≤ N} Λ(d) / d` is at most `8`. -/
@[category API, AMS 11]
private lemma sum_vonMangoldt_nonprime_div_le (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 8 := by
  -- Every term with Λ d ≠ 0 and ¬ d.Prime is p^k with p prime, p ≤ N, 2 ≤ k ≤ N
  set S := (Finset.Icc 1 N).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)
  have hfilt : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      ∑ d ∈ S, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    symm
    apply Finset.sum_subset
    · intro d hd; simp only [S, Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
    · intro d hd hnot
      simp only [Finset.mem_filter] at hd
      have hnp : ¬ IsPrimePow d := fun h => hnot (Finset.mem_filter.mpr ⟨hd.1, hd.2, h⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
  rw [hfilt]
  -- Map each d ∈ S into (p, k) ∈ (primesLE N) × (Icc 2 (N + 2)) via (d.minFac, d.factorization d.minFac)
  have hsub : S ⊆ ((Finset.Icc 2 N).filter Nat.Prime).biUnion (fun p =>
      (Finset.Icc 2 (N + 2)).image (fun k => p ^ k)) := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdN⟩, hd_notp, hpp⟩ := hd
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hd_notp; exact hd_notp hp
    have hp_le : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hdN
    have hk_le : k ≤ N + 2 := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    exact ⟨p, ⟨⟨hp.two_le, hp_le⟩, hp⟩, k, ⟨hk2, hk_le⟩, rfl⟩
  have hstep1 : ∑ d ∈ S, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 2 (N + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ)) hsub
      (fun d _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
    have h2 : ∑ d ∈ ((Finset.Icc 2 N).filter Nat.Prime).biUnion (fun p =>
          (Finset.Icc 2 (N + 2)).image (fun k => p ^ k)),
          ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑ d ∈ (Finset.Icc 2 (N + 2)).image (fun k => p ^ k),
            ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      have hbi : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
          ∑ x ∈ s.biUnion t, ArithmeticFunction.vonMangoldt x / (x : ℝ) ≤
            ∑ p ∈ s, ∑ x ∈ t p, ArithmeticFunction.vonMangoldt x / (x : ℝ) := by
        intro s t
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t)
            (f := fun x => ArithmeticFunction.vonMangoldt x / (x : ℝ))
          have hnn : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, ArithmeticFunction.vonMangoldt x / (x : ℝ) :=
            Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
          linarith
      exact hbi _ _
    have h3 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑ d ∈ (Finset.Icc 2 (N + 2)).image (fun k => p ^ k),
            ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 (N + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      rw [Finset.sum_image (fun k₁ _ k₂ _ heq => Nat.pow_right_injective hprime.two_le heq)]
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk1, ArithmeticFunction.vonMangoldt_apply_prime hprime]
      push_cast; exact le_refl _
    exact (h1.trans h2).trans h3
  -- For each prime p ≥ 2: ∑_{k=2}^{N+2} log p / p^k ≤ 2 * log p / p^2 ≤ 4 / (p * √p)
  have hper_p : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 2 (N + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k) ≤
        4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hgeom : ∑ k ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 / ((p : ℝ) ^ 2) := by
      have hshift : ∑ k ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / ((p : ℝ) ^ k) =
          (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          rw [one_div_pow, one_div_mul_one_div, ← pow_add, show 2 + (k - 2) = k by omega]
      rw [hshift]
      have hlt1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hp_pos]; linarith
      have hsum_le : ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ j ≤ 2 := by
        rw [geom_sum_eq hlt1.ne]
        have h1 : 1 - (1 / (p : ℝ)) ^ (N + 1) ≤ 1 := by
          have : 0 ≤ (1 / (p : ℝ)) ^ (N + 1) := by positivity
          linarith
        have h2 : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        rw [show ((1 / (p : ℝ)) ^ (N + 1) - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ (N + 1)) / (1 - 1 / (p : ℝ)) by
              rw [← neg_div_neg_eq]; congr 1 <;> ring]
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ j
          ≤ (1 / (p : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 / (p : ℝ) ^ 2 := by ring
    have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      rw [Real.log_sqrt hp_pos.le] at hsq
      linarith
    calc ∑ k ∈ Finset.Icc 2 (N + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k)
        = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / ((p : ℝ) ^ k) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgeom hlog_nn
      _ ≤ (2 * Real.sqrt (p : ℝ)) * (2 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
          have hne1 : (p : ℝ) ≠ 0 := hp_pos.ne'
          have hne2 : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp [hne1, hne2]
          nlinarith [hsq]
  -- Sum 4 / (k * √k) over k ∈ Icc 2 N ≤ 8 via telescoping 2/√(k-1) - 2/√k
  have htel : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
          2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hsq_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsq_k1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        have h1 : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
            (k : ℝ) - ((k - 1 : ℕ) : ℝ) := by
          nlinarith [Real.mul_self_sqrt hk_pos.le, Real.mul_self_sqrt hk1_pos.le]
        rw [h1, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      have hle_sum : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
        linarith
      have hrew : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) =
          2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
        field_simp [hsq_k.ne', hsq_k1.ne']
      rw [hrew, hdiff]
      have h1 : 1 / (2 * Real.sqrt (k : ℝ)) ≤ 1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hle_sum
      have h2 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
            ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)) hsq_k.le
          _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      calc (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
          = (2 * (1 / (2 * Real.sqrt (k : ℝ)))) / (k : ℝ) := by field_simp [hk_pos.ne', hsq_k.ne']
        _ ≤ (2 * (1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)))) /
              (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (by positivity) h2
    have hsum_tel : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 2 M, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
          2 - 2 / Real.sqrt (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ihr]
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub]; ring
    by_cases hN1 : N = 0
    · subst hN1; simp
    · calc ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc 2 N, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 2 - 2 / Real.sqrt (N : ℝ) := hsum_tel N (by omega)
        _ ≤ 2 := sub_le_self 2 (by positivity)
  calc ∑ d ∈ S, ArithmeticFunction.vonMangoldt d / (d : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 (N + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k) := hstep1
    _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum hper_p
    _ ≤ ∑ k ∈ Finset.Icc 2 N, 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 4 * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left htel (by norm_num)
    _ = 8 := by norm_num

open scoped Classical in
/-- Mertens' First Theorem in Arithmetic Progressions: for every modulus `q ≥ 1` and unit
`a : ZMod q`, there exists `C ≥ 0` such that for all `N ≥ 1`,
`|∑_{p ≤ N, p prime, p ≡ a (mod q)} log p / p - log N / φ(q)| ≤ C`. -/
@[category API, AMS 11]
theorem mertens_first_ap_bounds {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ p ∈ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
          Real.log (p : ℝ) / (p : ℝ)) -
        Real.log (N : ℝ) / (q.totient : ℝ)| ≤ C := by
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  -- For each non-trivial character χ ≠ 1, choose its uniform bound C_χ
  have hchar : ∀ χ : DirichletCharacter ℂ q,
      ∃ C : ℝ, 0 ≤ C ∧ (χ ≠ 1 → ∀ N : ℕ, 1 ≤ N →
        ‖∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)‖ ≤ C) := by
    intro χ
    by_cases h1 : χ = 1
    · exact ⟨0, le_refl 0, fun h => absurd h1 h⟩
    · obtain ⟨C, hC0, hC⟩ := norm_sum_dirichlet_vonMangoldt_div_le h1
      exact ⟨C, hC0, fun _ => hC⟩
  choose C_χ hC_nn hC_bd using hchar
  set C_nontriv : ℝ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, C_χ χ
  have hCn_nn : 0 ≤ C_nontriv := Finset.sum_nonneg fun χ _ => hC_nn χ
  -- Contribution of primes dividing q (at most ∑_{p ∈ Icc 1 q} log p / p)
  set C_divq : ℝ := ∑ p ∈ (Finset.Icc 1 q).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hCd_nn : 0 ≤ C_divq := Finset.sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p)
  refine ⟨(9 + 8 + C_divq + C_nontriv) / (q.totient : ℝ) + 8, by positivity, fun N hN => ?_⟩
  -- Step 1: By character orthogonality,
  -- (q.totient : ℂ) * ∑_{d ∈ Icc 1 N, d ≡ a} Λ d / d = ∑_χ χ(a⁻¹) * ∑_{d ∈ Icc 1 N} χ(d) * Λ d / d
  set S_ap : ℝ := ∑ d ∈ (Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a),
    ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have horth : ((q.totient : ℝ) * S_ap : ℂ) =
      (∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) d *
        ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ a⁻¹ * ∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ) := by
    have hsum1 : ((q.totient : ℝ) * S_ap : ℂ) =
        ∑ d ∈ Finset.Icc 1 N,
          (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ) := by
      dsimp only [S_ap]
      push_cast
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (d : ZMod q)]
      by_cases hda : (d : ZMod q) = a
      · simp [hda]
      · have hne : a ≠ (d : ZMod q) := fun h => hda h.symm
        simp [hda, hne]
    rw [hsum1]
    have hswap : ∑ d ∈ Finset.Icc 1 N,
          (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ d) *
            ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ * ∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ) := by
      calc _ = ∑ d ∈ Finset.Icc 1 N, ∑ χ : DirichletCharacter ℂ q,
              χ a⁻¹ * (χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) := by
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro χ _; ring
        _ = ∑ χ : DirichletCharacter ℂ q, ∑ d ∈ Finset.Icc 1 N,
              χ a⁻¹ * (χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)) := Finset.sum_comm
        _ = _ := by apply Finset.sum_congr rfl; intro χ _; rw [← Finset.mul_sum]
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    have h1a : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 := by
      have ha_inv : IsUnit a⁻¹ :=
        isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact ZMod.mul_inv_of_unit a ha⟩
      exact MulChar.one_apply ha_inv
    rw [h1a, one_mul]
  -- Step 2: Principal character sum = ∑_{d ∈ Icc 1 N, IsUnit (d : ZMod q)} Λ d / d
  set S_triv : ℝ := ∑ d ∈ (Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => IsUnit (d : ZMod q)),
    ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have htriv_eq : ∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) d *
      ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ) = (S_triv : ℂ) := by
    dsimp only [S_triv]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hu : IsUnit (d : ZMod q)
    · rw [MulChar.one_apply hu, one_mul, if_pos hu]
    · rw [MulChar.map_nonunit _ hu, zero_mul, if_neg hu]
  -- Step 3: Compare S_triv with Real.log N: |S_triv - Real.log N| ≤ 9 + 8 + C_divq
  have htriv_diff : |S_triv - Real.log (N : ℝ)| ≤ 9 + 8 + C_divq := by
    set S_all : ℝ := ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)
    set S_p : ℝ := ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
    have hSp_eq : S_p = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hSall_split : S_all = S_p + ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      dsimp only [S_all]
      rw [hSp_eq, Finset.sum_filter_add_sum_filter_not]
    have hnonp_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
      Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
    have hnonp_le : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 8 := sum_vonMangoldt_nonprime_div_le N
    -- Also S_all - S_triv = ∑_{d ∈ Icc 1 N, ¬ IsUnit (d : ZMod q)} Λ d / d ≤ C_divq + 8
    have hStriv_split : S_all - S_triv =
        ∑ d ∈ (Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => ¬ IsUnit (d : ZMod q)),
          ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc (1 : ℕ) N)
        (p := fun d : ℕ => IsUnit (d : ZMod q))
        (f := fun d : ℕ => ArithmeticFunction.vonMangoldt d / (d : ℝ))
      dsimp only [S_all, S_triv] at *; linarith
    have hnu_nn : 0 ≤ S_all - S_triv := by
      rw [hStriv_split]
      exact Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
    have hnu_le : S_all - S_triv ≤ C_divq + 8 := by
      rw [hStriv_split]
      set U := (Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => ¬ IsUnit (d : ZMod q))
      have hsplit2 := Finset.sum_filter_add_sum_filter_not
        (s := U) (p := Nat.Prime) (f := fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ))
      have h1 : ∑ d ∈ U.filter Nat.Prime,
            ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ C_divq := by
        have hsub : U.filter Nat.Prime ⊆ (Finset.Icc 1 q).filter Nat.Prime := by
          intro p hp
          simp only [U, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          have hnotcop : ¬ Nat.Coprime p q := fun hcop =>
            hp.1.2 ((ZMod.isUnit_iff_coprime p q).mpr hcop)
          have hdvd : p ∣ q := by
            by_contra hndvd
            exact hnotcop (hp.2.coprime_iff_not_dvd.mpr hndvd)
          exact ⟨⟨hp.2.one_le, Nat.le_of_dvd (NeZero.pos q) hdvd⟩, hp.2⟩
        have heq : ∑ d ∈ U.filter Nat.Prime,
              ArithmeticFunction.vonMangoldt d / (d : ℝ) =
            ∑ p ∈ U.filter Nat.Prime,
              Real.log (p : ℝ) / (p : ℝ) := by
          apply Finset.sum_congr rfl; intro p hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p)
      have h2 : ∑ d ∈ U.filter (fun d => ¬ d.Prime),
            ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 8 := by
        have hsub : U.filter (fun d => ¬ d.Prime) ⊆ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime) := by
          intro d hd; simp only [U, Finset.mem_filter] at hd ⊢; exact ⟨hd.1.1, hd.2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)).trans
          (sum_vonMangoldt_nonprime_div_le N)
      linarith
    -- Mertens' first theorem for S_p
    have hm1 := mertens_first_bounds hN
    have hSp_mert : S_p = ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.primesLE, Nat.mem_primesBelow]
      constructor
      · rintro ⟨⟨_, hpN⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpN, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
    rw [← hSp_mert] at hm1
    rw [abs_le]
    constructor <;> linarith
  -- Step 4: Bound |q.totient * S_ap - Real.log N| ≤ 9 + 8 + C_divq + C_nontriv
  have hSap_diff : |S_ap - Real.log (N : ℝ) / (q.totient : ℝ)| ≤
      (9 + 8 + C_divq + C_nontriv) / (q.totient : ℝ) := by
    have hnt_bd : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ a⁻¹ * ∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)‖ ≤
        C_nontriv := by
      calc _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ‖χ a⁻¹ * ∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, C_χ χ := by
            apply Finset.sum_le_sum
            intro χ hχ
            have hne1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hC_bd χ hne1 N hN)
    have hreal_diff : |(q.totient : ℝ) * S_ap - S_triv| ≤ C_nontriv := by
      have h1 : (((q.totient : ℝ) * S_ap - S_triv : ℝ) : ℂ) =
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ a⁻¹ * ∑ d ∈ Finset.Icc 1 N, χ d * ((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_mul, horth, htriv_eq]; ring
      have h2 := congrArg norm h1
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      linarith
    have hcomb : |(q.totient : ℝ) * S_ap - Real.log (N : ℝ)| ≤ 9 + 8 + C_divq + C_nontriv := by
      have htri := abs_add_le ((q.totient : ℝ) * S_ap - S_triv) (S_triv - Real.log (N : ℝ))
      have heq : ((q.totient : ℝ) * S_ap - S_triv) + (S_triv - Real.log (N : ℝ)) =
          (q.totient : ℝ) * S_ap - Real.log (N : ℝ) := by ring
      rw [heq] at htri
      linarith
    have hrew : S_ap - Real.log (N : ℝ) / (q.totient : ℝ) =
        ((q.totient : ℝ) * S_ap - Real.log (N : ℝ)) / (q.totient : ℝ) := by
      field_simp [hφ_pos.ne']
    rw [hrew, abs_div, abs_of_pos hφ_pos]
    exact div_le_div_of_nonneg_right hcomb hφ_pos.le
  -- Step 5: Restrict S_ap from all d ≡ a to prime p ≡ a (difference ≤ 8)
  set P_ap : ℝ := ∑ p ∈ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
    Real.log (p : ℝ) / (p : ℝ)
  have hPap_diff : |P_ap - S_ap| ≤ 8 := by
    have hPeq : P_ap = ∑ p ∈ ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      dsimp only [P_ap]
      have hset : (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a) =
          ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hset]
      apply Finset.sum_congr rfl; intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a))
      (p := Nat.Prime) (f := fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ))
    have hsub : ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a)).filter (fun d => ¬ d.Prime) ⊆
        (Finset.Icc 1 N).filter (fun d => ¬ d.Prime) := by
      intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1.1, hd.2⟩
    have hle8 : ∑ d ∈ ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a)).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 8 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)).trans
        (sum_vonMangoldt_nonprime_div_le N)
    have hnn : 0 ≤ ∑ d ∈ ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a)).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
      Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
    have hdiff : S_ap - P_ap =
        ∑ d ∈ ((Finset.Icc (1 : ℕ) N).filter (fun d : ℕ => (d : ZMod q) = a)).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      dsimp only [S_ap] at *; linarith
    rw [abs_le]; constructor <;> linarith
  have htri := abs_add_le (P_ap - S_ap) (S_ap - Real.log (N : ℝ) / (q.totient : ℝ))
  have heq : (P_ap - S_ap) + (S_ap - Real.log (N : ℝ) / (q.totient : ℝ)) =
      P_ap - Real.log (N : ℝ) / (q.totient : ℝ) := by ring
  rw [heq] at htri
  linarith

open scoped Classical in
/-- Mertens' Second Theorem (upper bound) in Arithmetic Progressions: for every modulus `q ≥ 1`
and unit `a : ZMod q`, there exists `C ≥ 0` such that for all `2 ≤ A ≤ B`,
`∑_{p ∈ (A, B] prime, p ≡ a (mod q)} 1 / p ≤ (1 / φ(q)) * log(log B / log A) + C / log A`. -/
@[category API, AMS 11]
theorem mertens_second_ap_upper {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A B : ℕ}, 2 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc (A : ℕ) B).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (1 : ℝ) / (p : ℝ) ≤
        (1 / (q.totient : ℝ)) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
          C / Real.log (A : ℝ) := by
  obtain ⟨C₁, hC₁0, hM1⟩ := mertens_first_ap_bounds ha
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine ⟨2 * C₁ + 2, by positivity, fun {A B} hA hAB => ?_⟩
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  by_cases hEq : A = B
  · subst hEq
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, div_self hlogA_pos.ne',
      Real.log_one, mul_zero, zero_add]
    positivity
  have hlt : A < B := by omega
  set f : ℕ → ℝ := fun n =>
    if n.Prime ∧ (n : ZMod q) = a then Real.log (n : ℝ) / (n : ℝ) else 0
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, f k
  have hS_eq : ∀ n : ℕ, S n =
      ∑ p ∈ (Finset.Icc (1 : ℕ) n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
        Real.log (p : ℝ) / (p : ℝ) := by
    intro n; dsimp only [S, f]; rw [Finset.sum_filter]
  have hS_bd : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) / (q.totient : ℝ) - C₁ ≤ S n ∧
        S n ≤ Real.log (n : ℝ) / (q.totient : ℝ) + C₁ := by
    intro n hn
    have h := hM1 n hn
    rw [← hS_eq n, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have hLHS : ∑ p ∈ (Finset.Ioc (A : ℕ) B).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc A B, f k / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [f]
    split_ifs with h
    · have hk2 : 2 ≤ k := h.1.two_le
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      field_simp [hlogk]
    · simp
  rw [hLHS]
  -- Summation by parts on Ioc A B with weight 1 / log k
  have hfk : ∀ k : ℕ, 1 ≤ k → f k = S k - S (k - 1) := by
    intro k hk
    dsimp only [S]
    cases k with
    | zero => omega
    | succ r =>
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]; ring
  have hparts : ∀ M : ℕ, A < M →
      ∑ k ∈ Finset.Ioc A M, f k / Real.log (k : ℝ) =
        S M / Real.log (M : ℝ) - S A / Real.log ((A + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (A + 1) M, S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ico (A + 1) (A + 1) = ∅ := Finset.Ico_self _
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero, hfk (A + 1) (by omega)]
      have hsub : A + 1 - 1 = A := by omega
      rw [hsub]; ring
    | succ r hr ihr =>
      have hIoc : Finset.Ioc A (r + 1) = insert (r + 1) (Finset.Ioc A r) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (A + 1) (r + 1) = insert r (Finset.Ico (A + 1) r) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ihr, hIco, Finset.sum_insert (by simp),
        hfk (r + 1) (by omega)]
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]; ring
  rw [hparts B hlt]
  -- Bound the sum ∑_{k ∈ Ico (A+1) B} S k * (1 / log k - 1 / log (k + 1))
  have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < A + 1))
  have hsum_bd : ∑ k ∈ Finset.Ico (A + 1) B,
        S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (1 / (q.totient : ℝ)) * Real.log (Real.log (B : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) +
        C₁ * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico (A + 1) B,
        S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (1 / (q.totient : ℝ)) * (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
          C₁ * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hk2 : 2 ≤ k := by omega
      have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlk hle)
      have hSk := (hS_bd k (by omega)).2
      -- (log k) * (1/log k - 1/log(k+1)) = 1 - log k / log(k+1) ≤ log(log(k+1) / log k)
      have hlog_ineq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
        rw [Real.log_div hlk.ne' hlk1.ne'] at h1
        have h2 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
            1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by field_simp [hlk.ne', hlk1.ne']
        linarith
      calc S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
          ≤ (Real.log (k : ℝ) / (q.totient : ℝ) + C₁) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hSk hdiff_nn
        _ = (1 / (q.totient : ℝ)) * (Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
              C₁ * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hlog_ineq (by positivity : 0 ≤ 1 / (q.totient : ℝ))
            linarith
    have htel_gen : ∀ (g : ℕ → ℝ) (M : ℕ), A + 1 ≤ M →
        ∑ k ∈ Finset.Ico (A + 1) M, (g (k + 1) - g k) = g M - g (A + 1) := by
      intro g M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        have hIco : Finset.Ico (A + 1) (r + 1) = insert r (Finset.Ico (A + 1) r) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihr]; ring
    have htel1 := htel_gen (fun k => Real.log (Real.log (k : ℝ))) B hlt
    have htel2 := htel_gen (fun k => -(1 / Real.log (k : ℝ))) B hlt
    have htel2' : ∑ k ∈ Finset.Ico (A + 1) B, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ) := by
      have : ∀ k : ℕ, 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) =
          -(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ)) := fun k => by ring
      simp_rw [this]
      rw [htel2]; ring
    calc ∑ k ∈ Finset.Ico (A + 1) B, S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico (A + 1) B,
            ((1 / (q.totient : ℝ)) * (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              C₁ * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hterm
      _ = (1 / (q.totient : ℝ)) * (Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))) +
            C₁ * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel1, htel2']
      _ = (1 / (q.totient : ℝ)) * Real.log (Real.log (B : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) +
            C₁ * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) := by
          rw [Real.log_div hlogB_pos.ne' hlogA1_pos.ne']
  -- Combine boundary terms and hsum_bd
  have hSB : S B / Real.log (B : ℝ) ≤ 1 / (q.totient : ℝ) + C₁ / Real.log (B : ℝ) := by
    have h1 := (hS_bd B (by omega)).2
    have h2 : S B / Real.log (B : ℝ) ≤ (Real.log (B : ℝ) / (q.totient : ℝ) + C₁) / Real.log (B : ℝ) :=
      div_le_div_of_nonneg_right h1 hlogB_pos.le
    have h3 : (Real.log (B : ℝ) / (q.totient : ℝ) + C₁) / Real.log (B : ℝ) =
        1 / (q.totient : ℝ) + C₁ / Real.log (B : ℝ) := by field_simp [hlogB_pos.ne']
    linarith
  have hSA : Real.log (A : ℝ) / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) -
      C₁ / Real.log ((A + 1 : ℕ) : ℝ) ≤ S A / Real.log ((A + 1 : ℕ) : ℝ) := by
    have h1 := (hS_bd A (by omega)).1
    have h2 : (Real.log (A : ℝ) / (q.totient : ℝ) - C₁) / Real.log ((A + 1 : ℕ) : ℝ) ≤
        S A / Real.log ((A + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h1 hlogA1_pos.le
    have h3 : (Real.log (A : ℝ) / (q.totient : ℝ) - C₁) / Real.log ((A + 1 : ℕ) : ℝ) =
        Real.log (A : ℝ) / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) -
          C₁ / Real.log ((A + 1 : ℕ) : ℝ) := by field_simp [hlogA1_pos.ne', hφ_pos.ne']
    linarith
  have hlogA_le_A1 : Real.log (A : ℝ) ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_le_log hA_pos (by exact_mod_cast Nat.le_succ A)
  have hlog_mono : Real.log (Real.log (B : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
    apply Real.log_le_log (div_pos hlogB_pos hlogA1_pos)
    exact div_le_div_of_nonneg_left hlogB_pos.le hlogA_pos hlogA_le_A1
  have hbdry : 1 / (q.totient : ℝ) - Real.log (A : ℝ) / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) ≤
      2 / Real.log (A : ℝ) := by
    have hstep : Real.log ((A + 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤ 1 := by
      rw [← Real.log_div (by positivity) hA_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((A + 1 : ℕ) : ℝ)) hA_pos)
      have h2 : ((A + 1 : ℕ) : ℝ) / (A : ℝ) - 1 = 1 / (A : ℝ) := by push_cast; field_simp [hA_pos.ne']; ring
      have h3 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one hA_pos]; exact_mod_cast (by omega : 1 ≤ A)
      linarith
    have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hrew : 1 / (q.totient : ℝ) - Real.log (A : ℝ) / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) =
        (Real.log ((A + 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) := by
      field_simp [hφ_pos.ne', hlogA1_pos.ne']
    rw [hrew]
    calc (Real.log ((A + 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ))
        ≤ 1 / ((q.totient : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hstep (by positivity)
      _ ≤ 1 / (1 * Real.log (A : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (mul_le_mul hφ1 hlogA_le_A1 hlogA_pos.le (by linarith))
      _ ≤ 2 / Real.log (A : ℝ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) hlogA_pos.le
  have hC1_le : 2 * C₁ / Real.log ((A + 1 : ℕ) : ℝ) ≤ 2 * C₁ / Real.log (A : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hlogA_pos hlogA_le_A1
  have hmul_log : (1 / (q.totient : ℝ)) * Real.log (Real.log (B : ℝ) / Real.log ((A + 1 : ℕ) : ℝ)) ≤
      (1 / (q.totient : ℝ)) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_mono (by positivity)
  have hrewC : C₁ / Real.log (B : ℝ) + C₁ / Real.log ((A + 1 : ℕ) : ℝ) +
      C₁ * (1 / Real.log ((A + 1 : ℕ) : ℝ) - 1 / Real.log (B : ℝ)) =
      2 * C₁ / Real.log ((A + 1 : ℕ) : ℝ) := by ring
  have hrewC2 : (2 * C₁ + 2) / Real.log (A : ℝ) = 2 * C₁ / Real.log (A : ℝ) + 2 / Real.log (A : ℝ) := by ring
  linarith

/-! ### Section 2: The Algebraic Triple, Small Primes, CRT Avoidance, and Unified Auto-Pass -/

/-- First element of the consecutive triple: `N₁(x) = (6x - 1)(35x + 1) = 210x² - 29x - 1`. -/
def tripN1 (x : ℕ) : ℕ := (6 * x - 1) * (35 * x + 1)

/-- Second element of the consecutive triple: `N₂(x) = x(210x - 29) = 210x² - 29x`. -/
def tripN2 (x : ℕ) : ℕ := x * (210 * x - 29)

/-- Third element of the consecutive triple: `N₃(x) = (14x - 1)(15x - 1) = 210x² - 29x + 1`. -/
def tripN3 (x : ℕ) : ℕ := (14 * x - 1) * (15 * x - 1)

@[category API, AMS 11]
private lemma tripN1_add_one {x : ℕ} (hx : 1 ≤ x) : tripN1 x + 1 = tripN2 x := by
  unfold tripN1 tripN2
  zify [show 1 ≤ 6 * x by omega, show 29 ≤ 210 * x by omega]
  ring

@[category API, AMS 11]
private lemma tripN2_add_one {x : ℕ} (hx : 1 ≤ x) : tripN2 x + 1 = tripN3 x := by
  unfold tripN2 tripN3
  zify [show 29 ≤ 210 * x by omega, show 1 ≤ 14 * x by omega, show 1 ≤ 15 * x by omega]
  ring

@[category API, AMS 11]
private lemma trip_mod1800 {x : ℕ} (hx : 1 ≤ x) (h1800 : x % 1800 = 898) :
    1800 ∣ tripN3 x + 1 ∧
    ¬ 2 ∣ tripN1 x ∧ 2 ∣ tripN2 x ∧ ¬ 4 ∣ tripN2 x ∧ ¬ 2 ∣ tripN3 x ∧
    3 ∣ tripN1 x ∧ ¬ 9 ∣ tripN1 x ∧ (tripN1 x / 3) % 3 = 2 ∧
    ¬ 3 ∣ tripN2 x ∧ ¬ 3 ∣ tripN3 x ∧
    ¬ 5 ∣ tripN1 x ∧ ¬ 5 ∣ tripN2 x ∧ ¬ 5 ∣ tripN3 x := by
  obtain ⟨q, hq⟩ : ∃ q, x = 1800 * q + 898 := ⟨x / 1800, by omega⟩
  have h1 : tripN1 x = (10800 * q + 5387) * (63000 * q + 31431) := by
    unfold tripN1; rw [hq]
    have ha : 6 * (1800 * q + 898) - 1 = 10800 * q + 5387 := by omega
    have hb : 35 * (1800 * q + 898) + 1 = 63000 * q + 31431 := by ring
    rw [ha, hb]
  have h2 : tripN2 x = (1800 * q + 898) * (378000 * q + 188551) := by
    unfold tripN2; rw [hq]
    have hb : 210 * (1800 * q + 898) - 29 = 378000 * q + 188551 := by omega
    rw [hb]
  have h3 : tripN3 x = (25200 * q + 12571) * (27000 * q + 13469) := by
    unfold tripN3; rw [hq]
    have ha : 14 * (1800 * q + 898) - 1 = 25200 * q + 12571 := by omega
    have hb : 15 * (1800 * q + 898) - 1 = 27000 * q + 13469 := by
      have h : 15 * (1800 * q + 898) = (27000 * q + 13469) + 1 := by ring
      rw [h, Nat.add_sub_cancel]
    rw [ha, hb]
  have h1_div3 : tripN1 x / 3 = (10800 * q + 5387) * (21000 * q + 10477) := by
    have hmul : tripN1 x = 3 * ((10800 * q + 5387) * (21000 * q + 10477)) := by rw [h1]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨378000 * q ^ 2 + 377131 * q + 94066, ?_⟩; rw [h3]; ring
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h1, Nat.mul_mod] at hm
    rw [show (10800 * q + 5387) % 2 = 1 by omega, show (63000 * q + 31431) % 2 = 1 by omega] at hm
    norm_num at hm
  · refine ⟨(900 * q + 449) * (378000 * q + 188551), ?_⟩; rw [h2]; ring
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h2, Nat.mul_mod] at hm
    rw [show (1800 * q + 898) % 4 = 2 by omega, show (378000 * q + 188551) % 4 = 3 by omega] at hm
    norm_num at hm
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h3, Nat.mul_mod] at hm
    rw [show (25200 * q + 12571) % 2 = 1 by omega, show (27000 * q + 13469) % 2 = 1 by omega] at hm
    norm_num at hm
  · refine ⟨(10800 * q + 5387) * (21000 * q + 10477), ?_⟩; rw [h1]; ring
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h1, Nat.mul_mod] at hm
    rw [show (10800 * q + 5387) % 9 = 5 by omega, show (63000 * q + 31431) % 9 = 3 by omega] at hm
    norm_num at hm
  · rw [h1_div3, Nat.mul_mod]
    rw [show (10800 * q + 5387) % 3 = 2 by omega, show (21000 * q + 10477) % 3 = 1 by omega]
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h2, Nat.mul_mod] at hm
    rw [show (1800 * q + 898) % 3 = 1 by omega, show (378000 * q + 188551) % 3 = 1 by omega] at hm
    norm_num at hm
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h3, Nat.mul_mod] at hm
    rw [show (25200 * q + 12571) % 3 = 1 by omega, show (27000 * q + 13469) % 3 = 2 by omega] at hm
    norm_num at hm
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h1, Nat.mul_mod] at hm
    rw [show (10800 * q + 5387) % 5 = 2 by omega, show (63000 * q + 31431) % 5 = 1 by omega] at hm
    norm_num at hm
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h2, Nat.mul_mod] at hm
    rw [show (1800 * q + 898) % 5 = 3 by omega, show (378000 * q + 188551) % 5 = 1 by omega] at hm
    norm_num at hm
  · intro hdvd; have hm := Nat.mod_eq_zero_of_dvd hdvd; rw [h3, Nat.mul_mod] at hm
    rw [show (25200 * q + 12571) % 5 = 1 by omega, show (27000 * q + 13469) % 5 = 4 by omega] at hm
    norm_num at hm

/-- If `1800 ∣ M + 1` and `M > m` with `m ∈ {5, 6}`, then `Erdos389AtPrime m (M - m) p` holds
for all primes `p ≤ m` (namely `p = 2, 3, 5`). -/
@[category API, AMS 11]
private lemma erdos389AtPrime_small_of_dvd_1800 {m M : ℕ} (hm : m = 5 ∨ m = 6) (hMm : m < M)
    (h1800 : 1800 ∣ M + 1) :
    ∀ p : ℕ, p.Prime → p ≤ m → Erdos389AtPrime m (M - m) p := by
  intro p hp hpm
  have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    have h2 := hp.two_le
    by_cases h4 : p = 4
    · subst h4; exact absurd hp (by decide)
    by_cases h6 : p = 6
    · subst h6; exact absurd hp (by decide)
    omega
  have hlog : Nat.log p (m + 2 * (M - m)) < 2 * M + 1 := by
    have hle : Nat.log p (m + 2 * (M - m)) ≤ m + 2 * (M - m) := Nat.log_le_self p _
    omega
  rw [erdos389AtPrime_iff_floor_sum hp hlog]
  have h2m : m + 2 * (M - m) = 2 * M - m := by omega
  have hmk : m + (M - m) = M := by omega
  rw [h2m, hmk]
  obtain ⟨q, hq⟩ := h1800
  have hterm : ∀ j ∈ Finset.Ico 1 (2 * M + 1),
      2 * (M / p ^ j) ≤ (2 * M - m) / p ^ j + m / p ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rcases hp235 with rfl | rfl | rfl
    · have h8 : M = 8 * (225 * q) - 1 := by omega
      have hq_pos : 1 ≤ 225 * q := by omega
      by_cases hj3 : j ≤ 3
      · interval_cases j <;> rcases hm with rfl | rfl <;> omega
      · have h8dvd : 8 ∣ 2 ^ j := by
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
    · have h9 : M = 9 * (200 * q) - 1 := by omega
      have hq_pos : 1 ≤ 200 * q := by omega
      by_cases hj2 : j ≤ 2
      · interval_cases j <;> rcases hm with rfl | rfl <;> omega
      · have h9dvd : 9 ∣ 3 ^ j := by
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
    · have h25 : M = 25 * (72 * q) - 1 := by omega
      have hq_pos : 1 ≤ 72 * q := by omega
      by_cases hj2 : j ≤ 2
      · interval_cases j <;> rcases hm with rfl | rfl <;> omega
      · have h25dvd : 25 ∣ 5 ^ j := by
          have : 5 ^ 2 ∣ 5 ^ j := pow_dvd_pow 5 (by omega)
          simpa using this
        have hrem24 : 24 ≤ M % 5 ^ j := by
          have hmod25 : (M % 5 ^ j) % 25 = M % 25 := Nat.mod_mod_of_dvd M h25dvd
          have hM25 : M % 25 = 24 := by omega
          omega
        have hdiv_le : 2 * (M / 5 ^ j) ≤ (2 * M - m) / 5 ^ j := by
          have h1 : 5 ^ j * (2 * (M / 5 ^ j)) ≤ 2 * M - m := by
            have hdm := Nat.div_add_mod M (5 ^ j)
            have hmul : 5 ^ j * (2 * (M / 5 ^ j)) = 2 * (5 ^ j * (M / 5 ^ j)) := by ring
            omega
          exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) j)).mpr (by linarith)
        exact le_trans hdiv_le (Nat.le_add_right _ _)
  calc 2 * ∑ j ∈ Finset.Ico 1 (2 * M + 1), M / p ^ j
      = ∑ j ∈ Finset.Ico 1 (2 * M + 1), 2 * (M / p ^ j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.Ico 1 (2 * M + 1), ((2 * M - m) / p ^ j + m / p ^ j) :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.Ico 1 (2 * M + 1), (2 * M - m) / p ^ j +
        ∑ j ∈ Finset.Ico 1 (2 * M + 1), m / p ^ j := Finset.sum_add_distrib

/-- For every prime `p ≥ 7`, there exists `r` with `1 ≤ r < p` such that `p` divides none of
`tripN1 r`, `tripN2 r`, `tripN3 r`. -/
@[category API, AMS 11]
private lemma exists_good_residue_trip_mod_prime {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ ¬ p ∣ tripN1 r ∧ ¬ p ∣ tripN2 r ∧ ¬ p ∣ tripN3 r := by
  have : Fact p.Prime := ⟨hp⟩
  -- Note: when p = 7, (35 : ZMod 7) = 0, (210 : ZMod 7) = 0, (14 : ZMod 7) = 0, so
  -- 35*r + 1 ≡ 1, 210*r - 29 ≡ -1, 14*r - 1 ≡ -1 are automatically nonzero!
  set bad : Finset (ZMod p) :=
    {0, (6 : ZMod p)⁻¹, -((35 : ZMod p)⁻¹), (29 : ZMod p) * (210 : ZMod p)⁻¹,
      (14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹}
  have hbad_card : bad.card ≤ 6 := by
    calc bad.card
        ≤ ({(6 : ZMod p)⁻¹, -((35 : ZMod p)⁻¹), (29 : ZMod p) * (210 : ZMod p)⁻¹,
            (14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({-((35 : ZMod p)⁻¹), (29 : ZMod p) * (210 : ZMod p)⁻¹,
            (14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹} : Finset (ZMod p)).card + 2 := by
          have := Finset.card_insert_le ((6 : ZMod p)⁻¹)
            {-((35 : ZMod p)⁻¹), (29 : ZMod p) * (210 : ZMod p)⁻¹, (14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹}
          omega
      _ ≤ ({(29 : ZMod p) * (210 : ZMod p)⁻¹, (14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹} : Finset (ZMod p)).card + 3 := by
          have := Finset.card_insert_le (-((35 : ZMod p)⁻¹))
            {(29 : ZMod p) * (210 : ZMod p)⁻¹, (14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹}
          omega
      _ ≤ ({(14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹} : Finset (ZMod p)).card + 4 := by
          have := Finset.card_insert_le ((29 : ZMod p) * (210 : ZMod p)⁻¹) {(14 : ZMod p)⁻¹, (15 : ZMod p)⁻¹}
          omega
      _ ≤ ({(15 : ZMod p)⁻¹} : Finset (ZMod p)).card + 5 := by
          have := Finset.card_insert_le ((14 : ZMod p)⁻¹) {(15 : ZMod p)⁻¹}
          omega
      _ = 6 := by simp
  have hlt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]; omega
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hz0 : z ≠ 0 := fun h => hz_not (by simp [bad, h])
  have hz6 : z ≠ (6 : ZMod p)⁻¹ := fun h => hz_not (by simp [bad, h])
  have hz35 : z ≠ -((35 : ZMod p)⁻¹) := fun h => hz_not (by simp [bad, h])
  have hz210 : z ≠ (29 : ZMod p) * (210 : ZMod p)⁻¹ := fun h => hz_not (by simp [bad, h])
  have hz14 : z ≠ (14 : ZMod p)⁻¹ := fun h => hz_not (by simp [bad, h])
  have hz15 : z ≠ (15 : ZMod p)⁻¹ := fun h => hz_not (by simp [bad, h])
  set r := z.val
  have hr_lt : r < p := z.val_lt
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : z.val = 0 := by omega
    apply hz0
    rw [← ZMod.natCast_zmod_val z, hr0, Nat.cast_zero]
  have hz_eq : (r : ZMod p) = z := ZMod.natCast_zmod_val z
  have h_lin_ne : ∀ (a : ℕ) (b : ZMod p), (a : ZMod p) * z = b → b ≠ 0 → z = b * (a : ZMod p)⁻¹ := by
    intro a b hab hb
    have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hab; exact hb hab.symm
    calc z = ((a : ZMod p) * z) * (a : ZMod p)⁻¹ := by
          rw [mul_comm (a : ZMod p) z, mul_assoc, mul_inv_cancel₀ ha_ne, mul_one]
      _ = b * (a : ZMod p)⁻¹ := by rw [hab]
  have hone_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine ⟨r, hr_pos, hr_lt, ?_, ?_, ?_⟩
  · intro hdvd
    have h0 : ((tripN1 r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    unfold tripN1 at h0
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * r), Nat.cast_add] at h0
    push_cast at h0; rw [hz_eq] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hz6 (by simpa using h_lin_ne 6 1 (sub_eq_zero.mp h) hone_ne)
    · exact hz35 (by simpa using h_lin_ne 35 (-1) (eq_neg_of_add_eq_zero_left h) hneg1_ne)
  · intro hdvd
    have h0 : ((tripN2 r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    unfold tripN2 at h0
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 29 ≤ 210 * r)] at h0
    push_cast at h0; rw [hz_eq] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hz0 h
    · have h29_ne : (29 : ZMod p) ≠ 0 := by
        intro h29
        have hd29 : p ∣ 29 := (ZMod.natCast_eq_zero_iff 29 p).mp (by simpa using h29)
        have h210_0 : (210 : ZMod p) * z = 0 := by rw [sub_eq_zero.mp h, h29]
        have h210_ne : (210 : ZMod p) ≠ 0 := by
          intro h210
          have hd210 : p ∣ 210 := (ZMod.natCast_eq_zero_iff 210 p).mp (by simpa using h210)
          have hgcd : p ∣ 1 := by
            have h := Nat.dvd_gcd hd29 hd210
            rwa [show Nat.gcd 29 210 = 1 by decide] at h
          have hle := Nat.le_of_dvd (by norm_num) hgcd
          omega
        exact (mul_eq_zero.mp h210_0).elim h210_ne hz0
      exact hz210 (h_lin_ne 210 29 (sub_eq_zero.mp h) h29_ne)
  · intro hdvd
    have h0 : ((tripN3 r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    unfold tripN3 at h0
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * r),
      Nat.cast_sub (by omega : 1 ≤ 15 * r)] at h0
    push_cast at h0; rw [hz_eq] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hz14 (by simpa using h_lin_ne 14 1 (sub_eq_zero.mp h) hone_ne)
    · exact hz15 (by simpa using h_lin_ne 15 1 (sub_eq_zero.mp h) hone_ne)

/-- Chinese Remainder Theorem construction of an arithmetic progression `x ≡ r₀ (mod Q₀)`
with `1800 ∣ Q₀`, `r₀ % 1800 = 898`, all prime factors of `Q₀` at most `P₀`, and
`p ∤ tripN1 x`, `p ∤ tripN2 x`, `p ∤ tripN3 x` for every prime `7 ≤ p ≤ P₀`. -/
@[category API, AMS 11]
private lemma exists_small_prime_avoidance_ap_trip (P₀ : ℕ) (hP₀ : 7 ≤ P₀) :
    ∃ Q₀ r₀ : ℕ, 1800 ∣ Q₀ ∧ 1 ≤ Q₀ ∧ r₀ < Q₀ ∧ 1 ≤ r₀ ∧ r₀ % 1800 = 898 ∧
      (∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ P₀) ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ P₀ → ∀ x : ℕ, 1 ≤ x → x % Q₀ = r₀ →
        ¬ p ∣ tripN1 x ∧ ¬ p ∣ tripN2 x ∧ ¬ p ∣ tripN3 x) := by
  have hCRT : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ P₀) →
      ∃ Q r : ℕ, 1800 ∣ Q ∧ 1 ≤ Q ∧ r < Q ∧ r % 1800 = 898 ∧
        (∀ p : ℕ, p.Prime → p ∣ Q → p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ S) ∧
        (∀ p ∈ S, ∀ x : ℕ, 1 ≤ x → x % Q = r →
          ¬ p ∣ tripN1 x ∧ ¬ p ∣ tripN2 x ∧ ¬ p ∣ tripN3 x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1800, 898, dvd_refl 1800, by omega, by omega, by omega, ?_, by simp⟩
      intro p hp hdvd
      have h1800 : 1800 = 2 ^ 3 * 3 ^ 2 * 5 ^ 2 := by norm_num
      rw [h1800] at hdvd
      rcases hp.dvd_mul.mp hdvd with h23 | h5
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h5))))
    | @insert q S hq_not ih =>
      intro hS
      have hq_info := hS q (Finset.mem_insert_self q S)
      have hq_prime : q.Prime := hq_info.1
      have hq7 : 7 ≤ q := hq_info.2.1
      obtain ⟨Q, r, hQ1800, hQ1, hrQ, hr1800, hQpf, hQav⟩ :=
        ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime Q q := by
        rw [Nat.coprime_comm]
        apply hq_prime.coprime_iff_not_dvd.mpr
        intro hdvd
        rcases hQpf q hq_prime hdvd with h2 | h3 | h5 | hmem
        · omega
        · omega
        · omega
        · exact hq_not hmem
      obtain ⟨rq, hrq1, hrq_lt, hqN1, hqN2, hqN3⟩ := exists_good_residue_trip_mod_prime hq_prime hq7
      set crt := Nat.chineseRemainder hcop r rq
      set r' := crt.val % (Q * q)
      have hQq_pos : 0 < Q * q := Nat.mul_pos (by omega) hq_prime.pos
      have hr'_modQ : r' % Q = r := by
        have h1 : r' % Q = crt.val % Q := Nat.mod_mod_of_dvd crt.val (dvd_mul_right Q q)
        rw [h1, crt.property.1, Nat.mod_eq_of_lt hrQ]
      have hr'_modq : r' % q = rq := by
        have h1 : r' % q = crt.val % q := Nat.mod_mod_of_dvd crt.val (dvd_mul_left q Q)
        rw [h1, crt.property.2, Nat.mod_eq_of_lt hrq_lt]
      refine ⟨Q * q, r', dvd_mul_of_dvd_left hQ1800 q, by omega, Nat.mod_lt _ hQq_pos, ?_, ?_, ?_⟩
      · have h1 : r' % 1800 = (r' % Q) % 1800 := (Nat.mod_mod_of_dvd r' hQ1800).symm
        rw [h1, hr'_modQ, hr1800]
      · intro p hp hdvd
        rcases hp.dvd_mul.mp hdvd with hdQ | hdq
        · rcases hQpf p hp hdQ with h2 | h3 | h5 | hmem
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr (Or.inl h5))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem hmem)))
        · exact Or.inr (Or.inr (Or.inr (by
            rw [(Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hdq]
            exact Finset.mem_insert_self q S)))
      · intro p hp x hx hxmod
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · have hx_modp : x % p = rq := by
            have h1 : x % p = (x % (Q * p)) % p := (Nat.mod_mod_of_dvd x (dvd_mul_left p Q)).symm
            rw [h1, hxmod, hr'_modq]
          have hmod_eq : (x : ZMod p) = (rq : ZMod p) := by
            rw [← ZMod.natCast_mod x p, ← ZMod.natCast_mod rq p, hx_modp, Nat.mod_eq_of_lt hrq_lt]
          refine ⟨?_, ?_, ?_⟩
          · intro hdvd; apply hqN1
            rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
            unfold tripN1 at hdvd ⊢
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_add] at hdvd
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * rq), Nat.cast_add]
            push_cast at hdvd ⊢; rwa [← hmod_eq]
          · intro hdvd; apply hqN2
            rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
            unfold tripN2 at hdvd ⊢
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 29 ≤ 210 * x)] at hdvd
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 29 ≤ 210 * rq)]
            push_cast at hdvd ⊢; rwa [← hmod_eq]
          · intro hdvd; apply hqN3
            rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
            unfold tripN3 at hdvd ⊢
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * x),
              Nat.cast_sub (by omega : 1 ≤ 15 * x)] at hdvd
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * rq),
              Nat.cast_sub (by omega : 1 ≤ 15 * rq)]
            push_cast at hdvd ⊢; rwa [← hmod_eq]
        · have hx_modQ : x % Q = r := by
            have h1 : x % Q = (x % (Q * q)) % Q := (Nat.mod_mod_of_dvd x (dvd_mul_right Q q)).symm
            rw [h1, hxmod, hr'_modQ]
          exact hQav p hpS x hx hx_modQ
  set S := (Finset.Icc 7 P₀).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ P₀ := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  obtain ⟨Q₀, r₀, hQ1800, hQ1, hrQ, hr1800, hQpf, hQav⟩ := hCRT S hS
  refine ⟨Q₀, r₀, hQ1800, hQ1, hrQ, by omega, hr1800, ?_, ?_⟩
  · intro p hp hdvd
    rcases hQpf p hp hdvd with rfl | rfl | rfl | hmem
    · omega
    · omega
    · omega
    · exact (hS p hmem).2.2
  · intro p hp hp7 hpP₀ x hx hxmod
    exact hQav p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp7, hpP₀⟩, hp⟩) x hx hxmod

/-- Unified large-prime auto-pass criterion: if `N = (r * x + u) * (s * x + v)` with
`r * x + u = p * a`, `Δ = r * v - s * u`, `m = (s * a^2) % r`, `r < 2 * m`, and
`2 * |Δ| * a ≤ p`, then `p ≤ 2 * ((N / p) % p)`. -/
@[category API, AMS 11]
private lemma auto_pass_of_linear_quad {p N r s x a : ℕ} {u v : ℤ}
    (hp : p.Prime) (hr : 1 ≤ r)
    (hpa : (r : ℤ) * (x : ℤ) + u = (p : ℤ) * (a : ℤ))
    (hN : (N : ℤ) = ((r : ℤ) * (x : ℤ) + u) * ((s : ℤ) * (x : ℤ) + v))
    (hm_gt : r < 2 * ((s * a ^ 2) % r))
    (hdelta : 2 * |((r : ℤ) * v - (s : ℤ) * u)| * (a : ℤ) ≤ (p : ℤ)) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((N / p) % p ^ j) := by
  refine ⟨1, le_refl 1, ?_⟩
  simp only [pow_one]
  set Δ : ℤ := (r : ℤ) * v - (s : ℤ) * u
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (by omega : 0 < r)
  have hp_dvd : p ∣ N := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(a : ℤ) * ((s : ℤ) * (x : ℤ) + v), ?_⟩
    rw [hN, hpa]; ring
  have hNp_eq : ((N / p : ℕ) : ℤ) = (a : ℤ) * ((s : ℤ) * (x : ℤ) + v) := by
    have h1 : (p : ℤ) * ((N / p : ℕ) : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hp_dvd
    have h2 : (p : ℤ) * ((N / p : ℕ) : ℤ) = (p : ℤ) * ((a : ℤ) * ((s : ℤ) * (x : ℤ) + v)) := by
      rw [h1, hN, hpa]; ring
    exact mul_left_cancel₀ hp_pos.ne' h2
  have hr_mul : (r : ℤ) * ((N / p : ℕ) : ℤ) =
      (s : ℤ) * (p : ℤ) * (a : ℤ) ^ 2 + Δ * (a : ℤ) := by
    rw [hNp_eq]
    have hlin : (r : ℤ) * ((s : ℤ) * (x : ℤ) + v) = (s : ℤ) * ((r : ℤ) * (x : ℤ) + u) + Δ := by
      dsimp only [Δ]; ring
    calc (r : ℤ) * ((a : ℤ) * ((s : ℤ) * (x : ℤ) + v))
        = (a : ℤ) * ((r : ℤ) * ((s : ℤ) * (x : ℤ) + v)) := by ring
      _ = (a : ℤ) * ((s : ℤ) * ((p : ℤ) * (a : ℤ)) + Δ) := by rw [hlin, hpa]
      _ = (s : ℤ) * (p : ℤ) * (a : ℤ) ^ 2 + Δ * (a : ℤ) := by ring
  set qa : ℕ := (s * a ^ 2) / r
  set m : ℕ := (s * a ^ 2) % r
  have hdm : r * qa + m = s * a ^ 2 := Nat.div_add_mod (s * a ^ 2) r
  have hm_lt : m < r := Nat.mod_lt (s * a ^ 2) (by omega)
  have hm_ge1 : 1 ≤ m := by omega
  have hdiff : (r : ℤ) * (((N / p : ℕ) : ℤ) - (qa : ℤ) * (p : ℤ)) =
      (m : ℤ) * (p : ℤ) + Δ * (a : ℤ) := by
    have hdmZ : (s : ℤ) * (a : ℤ) ^ 2 = (r : ℤ) * (qa : ℤ) + (m : ℤ) := by exact_mod_cast hdm.symm
    calc (r : ℤ) * (((N / p : ℕ) : ℤ) - (qa : ℤ) * (p : ℤ))
        = (r : ℤ) * ((N / p : ℕ) : ℤ) - (r : ℤ) * (qa : ℤ) * (p : ℤ) := by ring
      _ = ((s : ℤ) * (a : ℤ) ^ 2 - (r : ℤ) * (qa : ℤ)) * (p : ℤ) + Δ * (a : ℤ) := by
          rw [hr_mul]; ring
      _ = (m : ℤ) * (p : ℤ) + Δ * (a : ℤ) := by rw [hdmZ]; ring
  have hΔa_lo : -(p : ℤ) ≤ 2 * (Δ * (a : ℤ)) := by
    have habs : |Δ * (a : ℤ)| = |Δ| * (a : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    have h1 := neg_abs_le (Δ * (a : ℤ))
    linarith
  have hΔa_hi : 2 * (Δ * (a : ℤ)) ≤ (p : ℤ) := by
    have habs : |Δ * (a : ℤ)| = |Δ| * (a : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    have h1 := le_abs_self (Δ * (a : ℤ))
    linarith
  have hr_rem_pos : 0 < (m : ℤ) * (p : ℤ) + Δ * (a : ℤ) := by
    have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge1
    nlinarith
  have hr_rem_lt : (m : ℤ) * (p : ℤ) + Δ * (a : ℤ) < (r : ℤ) * (p : ℤ) := by
    have hm_le : (m : ℤ) ≤ (r : ℤ) - 1 := by omega
    nlinarith
  have hqap_le : qa * p ≤ N / p := by
    have hnn : 0 ≤ ((N / p : ℕ) : ℤ) - (qa : ℤ) * (p : ℤ) := by nlinarith
    have : (qa : ℤ) * (p : ℤ) ≤ ((N / p : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  set rem : ℕ := N / p - qa * p
  have hrem_eqZ : (rem : ℤ) = ((N / p : ℕ) : ℤ) - (qa : ℤ) * (p : ℤ) := by
    dsimp only [rem]; rw [Nat.cast_sub hqap_le]; push_cast; ring
  have hrem_lt : rem < p := by
    have h1 : (r : ℤ) * (rem : ℤ) < (r : ℤ) * (p : ℤ) := by rw [hrem_eqZ, hdiff]; exact hr_rem_lt
    have h2 : (rem : ℤ) < (p : ℤ) := lt_of_mul_lt_mul_left h1 hr_pos.le
    exact_mod_cast h2
  have hmod_eq : (N / p) % p = rem := by
    have hdecomp : N / p = rem + p * qa := by
      dsimp only [rem]
      have h1 := Nat.sub_add_cancel hqap_le
      linarith [mul_comm qa p]
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod_eq]
  have h2r_rem : (r : ℤ) * (p : ℤ) ≤ (r : ℤ) * (2 * (rem : ℤ)) := by
    have h1 : (r : ℤ) * (2 * (rem : ℤ)) = 2 * ((m : ℤ) * (p : ℤ) + Δ * (a : ℤ)) := by
      rw [← hdiff, ← hrem_eqZ]; ring
    have hm2Z : (r : ℤ) + 1 ≤ 2 * (m : ℤ) := by exact_mod_cast hm_gt
    nlinarith
  have h2rem_Z : (p : ℤ) ≤ 2 * (rem : ℤ) := le_of_mul_le_mul_left h2r_rem hr_pos
  exact_mod_cast h2rem_Z

/-- Carmichael-12 congruence reduction: if `r ≥ 1`, `((p % r) ^ 12) % r = 1`, `u^2 ≡ 1 (mod r)`,
and `p * a ≡ u (mod r)`, then `(s * a^2) % r = (s * (p % r)^10) % r`. -/
@[category API, AMS 11]
private lemma sq_mod_eq_pow10_of_carmichael12 {p a r s : ℕ} {u : ℤ} [NeZero r]
    (hp12 : ((p % r) ^ 12) % r = 1)
    (hu2 : ((u ^ 2 : ℤ) : ZMod r) = 1)
    (hpa : ((p : ℤ) * (a : ℤ) : ZMod r) = (u : ZMod r)) :
    (s * a ^ 2) % r = (s * (p % r) ^ 10) % r := by
  have hp_mod : ((p % r : ℕ) : ZMod r) = (p : ZMod r) := ZMod.natCast_mod p r
  have hp12Z : (p : ZMod r) ^ 12 = 1 := by
    have h1 : ((((p % r) ^ 12 % r : ℕ)) : ZMod r) = ((1 : ℕ) : ZMod r) := by rw [hp12]
    rw [ZMod.natCast_mod, Nat.cast_pow, hp_mod, Nat.cast_one] at h1
    exact h1
  have hpaZ : (p : ZMod r) * (a : ZMod r) = (u : ZMod r) := by
    simpa [Int.cast_mul, Int.cast_natCast] using hpa
  have hu2Z : (u : ZMod r) ^ 2 = 1 := by simpa [Int.cast_pow] using hu2
  have ha2Z : (a : ZMod r) ^ 2 = (p : ZMod r) ^ 10 := by
    calc (a : ZMod r) ^ 2
        = (p : ZMod r) ^ 12 * (a : ZMod r) ^ 2 := by rw [hp12Z, one_mul]
      _ = (p : ZMod r) ^ 10 * ((p : ZMod r) * (a : ZMod r)) ^ 2 := by ring
      _ = (p : ZMod r) ^ 10 * 1 := by rw [hpaZ, hu2Z]
      _ = (p : ZMod r) ^ 10 := mul_one _
  have hZ : ((s * a ^ 2 : ℕ) : ZMod r) = ((s * (p % r) ^ 10 : ℕ) : ZMod r) := by
    push_cast; rw [ha2Z, hp_mod]
  have hval := congrArg ZMod.val hZ
  simpa only [ZMod.val_natCast] using hval

/-- Failing residue classes mod `35` for Factor 1 (`35x + 1`). -/
private def failMod35 : Finset ℕ := {1, 6, 29, 34}

/-- Failing residue classes mod `210` for Factor 3 (`210x - 29`). -/
private def failMod210 : Finset ℕ :=
  {1, 23, 29, 37, 41, 47, 71, 103, 107, 139, 163, 169, 173, 181, 187, 209}

/-- Failing residue classes mod `14` for Factor 4 (`14x - 1`). -/
private def failMod14 : Finset ℕ := {1, 13}

@[category API, AMS 11]
private lemma carmichael12_check_6 :
    ∀ p₀ : Fin 6, Nat.gcd p₀.val 6 = 1 → (p₀.val ^ 12) % 6 = 1 ∧ 6 < 2 * ((35 * p₀.val ^ 10) % 6) := by
  decide

@[category API, AMS 11]
private lemma carmichael12_check_35 :
    ∀ p₀ : Fin 35, Nat.gcd p₀.val 35 = 1 →
      (p₀.val ^ 12) % 35 = 1 ∧ (p₀.val ∉ failMod35 → 35 < 2 * ((6 * p₀.val ^ 10) % 35)) := by
  decide

@[category API, AMS 11]
private lemma carmichael12_check_210 :
    ∀ p₀ : Fin 210, Nat.gcd p₀.val 210 = 1 →
      (p₀.val ^ 12) % 210 = 1 ∧ (p₀.val ∉ failMod210 → 210 < 2 * ((1 * p₀.val ^ 10) % 210)) := by
  decide +kernel

@[category API, AMS 11]
private lemma carmichael12_check_14 :
    ∀ p₀ : Fin 14, Nat.gcd p₀.val 14 = 1 →
      (p₀.val ^ 12) % 14 = 1 ∧ (p₀.val ∉ failMod14 → 14 < 2 * ((15 * p₀.val ^ 10) % 14)) := by
  decide

@[category API, AMS 11]
private lemma carmichael12_check_15 :
    ∀ p₀ : Fin 15, Nat.gcd p₀.val 15 = 1 → (p₀.val ^ 12) % 15 = 1 ∧ 15 < 2 * ((14 * p₀.val ^ 10) % 15) := by
  decide

/-- Helper: if `p.Prime` and `r < p` (`1 ≤ r`), then `Nat.gcd (p % r) r = 1`. -/
@[category API, AMS 11]
private lemma gcd_mod_eq_one_of_prime_gt {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrp : r < p) :
    Nat.gcd (p % r) r = 1 := by
  have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr fun h =>
    absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have h1 : Nat.gcd (p % r) r = Nat.gcd p r := by
    rw [← Nat.gcd_rec r p, Nat.gcd_comm]
  rw [h1]
  exact hcop

/-- Large-prime auto-pass for Factor 0 (`6x - 1`, `N₁`): passes for 100% of primes `p > 2000`
with `13000 * x < p^2`. -/
@[category API, AMS 11]
private lemma trip_auto_pass_0 {p x : ℕ} (hp : p.Prime) (hp2000 : 2000 < p) (hx : 1 ≤ x)
    (hdvd : p ∣ 6 * x - 1) (hp2 : 13000 * x < p ^ 2) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((tripN1 x / p) % p ^ j) := by
  obtain ⟨a, ha⟩ := hdvd
  have hpa : (6 : ℤ) * (x : ℤ) + (-1 : ℤ) = (p : ℤ) * (a : ℤ) := by
    have : ((6 * x - 1 : ℕ) : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rwa [Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
  have hN : (tripN1 x : ℤ) = ((6 : ℤ) * (x : ℤ) + (-1 : ℤ)) * ((35 : ℤ) * (x : ℤ) + (1 : ℤ)) := by
    unfold tripN1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_add]; push_cast; ring
  have hchk := carmichael12_check_6 ⟨p % 6, Nat.mod_lt p (by norm_num)⟩
    (gcd_mod_eq_one_of_prime_gt hp (by norm_num) (by omega))
  have hm_eq : (35 * a ^ 2) % 6 = (35 * (p % 6) ^ 10) % 6 := by
    apply sq_mod_eq_pow10_of_carmichael12 (u := (-1 : ℤ)) hchk.1 (by decide)
    have h1 := congrArg (Int.cast : ℤ → ZMod 6) hpa
    have h60 : (6 : ZMod 6) = 0 := by decide
    simpa [Int.cast_add, Int.cast_mul, h60] using h1.symm
  have hdelta : 2 * |((6 : ℤ) * (1 : ℤ) - (35 : ℤ) * (-1 : ℤ))| * (a : ℤ) ≤ (p : ℤ) := by
    have habs : |((6 : ℤ) * (1 : ℤ) - (35 : ℤ) * (-1 : ℤ))| = 41 := by norm_num
    rw [habs]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmul : (p : ℤ) * (2 * 41 * (a : ℤ)) ≤ (p : ℤ) * (p : ℤ) := by
      have hp2Z : 13000 * (x : ℤ) < (p : ℤ) * (p : ℤ) := by
        have : 13000 * x < p * p := by simpa [sq] using hp2
        exact_mod_cast this
      nlinarith
    exact le_of_mul_le_mul_left hmul hp_pos
  exact auto_pass_of_linear_quad hp (by norm_num) hpa hN (by rw [hm_eq]; exact hchk.2) hdelta

/-- Large-prime auto-pass for Factor 1 (`35x + 1`, `N₁`): passes for every prime `p > 2000`
with `13000 * x < p^2` and `p % 35 ∉ failMod35`. -/
@[category API, AMS 11]
private lemma trip_auto_pass_1 {p x : ℕ} (hp : p.Prime) (hp2000 : 2000 < p) (hx : 1 ≤ x)
    (hdvd : p ∣ 35 * x + 1) (hp2 : 13000 * x < p ^ 2) (hres : p % 35 ∉ failMod35) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((tripN1 x / p) % p ^ j) := by
  obtain ⟨a, ha⟩ := hdvd
  have hpa : (35 : ℤ) * (x : ℤ) + (1 : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
  have hN : (tripN1 x : ℤ) = ((35 : ℤ) * (x : ℤ) + (1 : ℤ)) * ((6 : ℤ) * (x : ℤ) + (-1 : ℤ)) := by
    unfold tripN1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_add]; push_cast; ring
  have hchk := carmichael12_check_35 ⟨p % 35, Nat.mod_lt p (by norm_num)⟩
    (gcd_mod_eq_one_of_prime_gt hp (by norm_num) (by omega))
  have hm_eq : (6 * a ^ 2) % 35 = (6 * (p % 35) ^ 10) % 35 := by
    apply sq_mod_eq_pow10_of_carmichael12 (u := (1 : ℤ)) hchk.1 (by decide)
    have h1 := congrArg (Int.cast : ℤ → ZMod 35) hpa
    have h350 : (35 : ZMod 35) = 0 := by decide
    simpa [Int.cast_add, Int.cast_mul, h350] using h1.symm
  have hdelta : 2 * |((35 : ℤ) * (-1 : ℤ) - (6 : ℤ) * (1 : ℤ))| * (a : ℤ) ≤ (p : ℤ) := by
    have habs : |((35 : ℤ) * (-1 : ℤ) - (6 : ℤ) * (1 : ℤ))| = 41 := by norm_num
    rw [habs]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmul : (p : ℤ) * (2 * 41 * (a : ℤ)) ≤ (p : ℤ) * (p : ℤ) := by
      have hp2Z : 13000 * (x : ℤ) < (p : ℤ) * (p : ℤ) := by
        have : 13000 * x < p * p := by simpa [sq] using hp2
        exact_mod_cast this
      have hx1Z : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
      nlinarith
    exact le_of_mul_le_mul_left hmul hp_pos
  exact auto_pass_of_linear_quad hp (by norm_num) hpa hN (by rw [hm_eq]; exact hchk.2 hres) hdelta

/-- Large-prime auto-pass for Factor 2 (`x`, `N₂`): passes for 100% of primes `p > 2000`
with `13000 * x < p^2`. -/
@[category API, AMS 11]
private lemma trip_auto_pass_2 {p x : ℕ} (hp : p.Prime) (hp2000 : 2000 < p) (hx : 1 ≤ x)
    (hdvd : p ∣ x) (hp2 : 13000 * x < p ^ 2) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((tripN2 x / p) % p ^ j) := by
  refine ⟨1, le_refl 1, ?_⟩
  simp only [pow_one]
  obtain ⟨a, ha⟩ := hdvd
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simp at ha; omega
    · exact hpos
  have ha_small : 58 * a ≤ p := by
    have h1 : 13000 * (p * a) < p * p := by rw [← ha]; simpa [sq] using hp2
    have h2 : p * (13000 * a) < p * p := by linarith
    have h3 : 13000 * a < p := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hdiv : tripN2 x / p = a * (210 * x - 29) := by
    unfold tripN2
    rw [ha, mul_assoc, Nat.mul_div_right _ hp.pos]
  have hdecomp : a * (210 * x - 29) = (p - 29 * a) + p * (210 * a ^ 2 - 1) := by
    have h210Z : (210 : ℤ) * (x : ℤ) = 210 * (p : ℤ) * (a : ℤ) := by
      have : 210 * x = 210 * p * a := by rw [ha]; ring
      exact_mod_cast this
    have hge1 : 1 ≤ 210 * a ^ 2 := by nlinarith
    have hge2 : 29 ≤ 210 * x := by omega
    have hge3 : 29 * a ≤ p := by omega
    zify [hge1, hge2, hge3]
    rw [h210Z]; ring
  have hrem_lt : p - 29 * a < p := by omega
  rw [hdiv, hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  omega

/-- Large-prime auto-pass for Factor 3 (`210x - 29`, `N₂`): passes for every prime `p > 2000`
with `13000 * x < p^2` and `p % 210 ∉ failMod210`. -/
@[category API, AMS 11]
private lemma trip_auto_pass_3 {p x : ℕ} (hp : p.Prime) (hp2000 : 2000 < p) (hx : 1 ≤ x)
    (hdvd : p ∣ 210 * x - 29) (hp2 : 13000 * x < p ^ 2) (hres : p % 210 ∉ failMod210) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((tripN2 x / p) % p ^ j) := by
  obtain ⟨a, ha⟩ := hdvd
  have hpa : (210 : ℤ) * (x : ℤ) + (-29 : ℤ) = (p : ℤ) * (a : ℤ) := by
    have : ((210 * x - 29 : ℕ) : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rwa [Nat.cast_sub (by omega : 29 ≤ 210 * x), Nat.cast_mul, Nat.cast_ofNat] at this
  have hN : (tripN2 x : ℤ) = ((210 : ℤ) * (x : ℤ) + (-29 : ℤ)) * ((1 : ℤ) * (x : ℤ) + (0 : ℤ)) := by
    unfold tripN2
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 29 ≤ 210 * x)]; push_cast; ring
  have hchk := carmichael12_check_210 ⟨p % 210, Nat.mod_lt p (by norm_num)⟩
    (gcd_mod_eq_one_of_prime_gt hp (by norm_num) (by omega))
  have hm_eq : (1 * a ^ 2) % 210 = (1 * (p % 210) ^ 10) % 210 := by
    apply sq_mod_eq_pow10_of_carmichael12 (u := (-29 : ℤ)) hchk.1 (by decide)
    have h1 := congrArg (Int.cast : ℤ → ZMod 210) hpa
    have h2100 : (210 : ZMod 210) = 0 := by decide
    simpa [Int.cast_add, Int.cast_mul, h2100] using h1.symm
  have hdelta : 2 * |((210 : ℤ) * (0 : ℤ) - (1 : ℤ) * (-29 : ℤ))| * (a : ℤ) ≤ (p : ℤ) := by
    have habs : |((210 : ℤ) * (0 : ℤ) - (1 : ℤ) * (-29 : ℤ))| = 29 := by norm_num
    rw [habs]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmul : (p : ℤ) * (2 * 29 * (a : ℤ)) ≤ (p : ℤ) * (p : ℤ) := by
      have hp2Z : 13000 * (x : ℤ) < (p : ℤ) * (p : ℤ) := by
        have : 13000 * x < p * p := by simpa [sq] using hp2
        exact_mod_cast this
      nlinarith
    exact le_of_mul_le_mul_left hmul hp_pos
  exact auto_pass_of_linear_quad hp (by norm_num) hpa hN (by rw [hm_eq]; exact hchk.2 hres) hdelta

/-- Large-prime auto-pass for Factor 4 (`14x - 1`, `N₃`): passes for every prime `p > 2000`
with `13000 * x < p^2` and `p % 14 ∉ failMod14`. -/
@[category API, AMS 11]
private lemma trip_auto_pass_4 {p x : ℕ} (hp : p.Prime) (hp2000 : 2000 < p) (hx : 1 ≤ x)
    (hdvd : p ∣ 14 * x - 1) (hp2 : 13000 * x < p ^ 2) (hres : p % 14 ∉ failMod14) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((tripN3 x / p) % p ^ j) := by
  obtain ⟨a, ha⟩ := hdvd
  have hpa : (14 : ℤ) * (x : ℤ) + (-1 : ℤ) = (p : ℤ) * (a : ℤ) := by
    have : ((14 * x - 1 : ℕ) : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rwa [Nat.cast_sub (by omega : 1 ≤ 14 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
  have hN : (tripN3 x : ℤ) = ((14 : ℤ) * (x : ℤ) + (-1 : ℤ)) * ((15 : ℤ) * (x : ℤ) + (-1 : ℤ)) := by
    unfold tripN3
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * x),
      Nat.cast_sub (by omega : 1 ≤ 15 * x)]; push_cast; ring
  have hchk := carmichael12_check_14 ⟨p % 14, Nat.mod_lt p (by norm_num)⟩
    (gcd_mod_eq_one_of_prime_gt hp (by norm_num) (by omega))
  have hm_eq : (15 * a ^ 2) % 14 = (15 * (p % 14) ^ 10) % 14 := by
    apply sq_mod_eq_pow10_of_carmichael12 (u := (-1 : ℤ)) hchk.1 (by decide)
    have h1 := congrArg (Int.cast : ℤ → ZMod 14) hpa
    have h140 : (14 : ZMod 14) = 0 := by decide
    simpa [Int.cast_add, Int.cast_mul, h140] using h1.symm
  have hdelta : 2 * |((14 : ℤ) * (-1 : ℤ) - (15 : ℤ) * (-1 : ℤ))| * (a : ℤ) ≤ (p : ℤ) := by
    have habs : |((14 : ℤ) * (-1 : ℤ) - (15 : ℤ) * (-1 : ℤ))| = 1 := by norm_num
    rw [habs]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmul : (p : ℤ) * (2 * 1 * (a : ℤ)) ≤ (p : ℤ) * (p : ℤ) := by
      have hp2Z : 13000 * (x : ℤ) < (p : ℤ) * (p : ℤ) := by
        have : 13000 * x < p * p := by simpa [sq] using hp2
        exact_mod_cast this
      nlinarith
    exact le_of_mul_le_mul_left hmul hp_pos
  exact auto_pass_of_linear_quad hp (by norm_num) hpa hN (by rw [hm_eq]; exact hchk.2 hres) hdelta

/-- Large-prime auto-pass for Factor 5 (`15x - 1`, `N₃`): passes for 100% of primes `p > 2000`
with `13000 * x < p^2`. -/
@[category API, AMS 11]
private lemma trip_auto_pass_5 {p x : ℕ} (hp : p.Prime) (hp2000 : 2000 < p) (hx : 1 ≤ x)
    (hdvd : p ∣ 15 * x - 1) (hp2 : 13000 * x < p ^ 2) :
    ∃ j ≥ 1, p ^ j ≤ 2 * ((tripN3 x / p) % p ^ j) := by
  obtain ⟨a, ha⟩ := hdvd
  have hpa : (15 : ℤ) * (x : ℤ) + (-1 : ℤ) = (p : ℤ) * (a : ℤ) := by
    have : ((15 * x - 1 : ℕ) : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rwa [Nat.cast_sub (by omega : 1 ≤ 15 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
  have hN : (tripN3 x : ℤ) = ((15 : ℤ) * (x : ℤ) + (-1 : ℤ)) * ((14 : ℤ) * (x : ℤ) + (-1 : ℤ)) := by
    unfold tripN3
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * x),
      Nat.cast_sub (by omega : 1 ≤ 15 * x)]; push_cast; ring
  have hchk := carmichael12_check_15 ⟨p % 15, Nat.mod_lt p (by norm_num)⟩
    (gcd_mod_eq_one_of_prime_gt hp (by norm_num) (by omega))
  have hm_eq : (14 * a ^ 2) % 15 = (14 * (p % 15) ^ 10) % 15 := by
    apply sq_mod_eq_pow10_of_carmichael12 (u := (-1 : ℤ)) hchk.1 (by decide)
    have h1 := congrArg (Int.cast : ℤ → ZMod 15) hpa
    have h150 : (15 : ZMod 15) = 0 := by decide
    simpa [Int.cast_add, Int.cast_mul, h150] using h1.symm
  have hdelta : 2 * |((15 : ℤ) * (-1 : ℤ) - (14 : ℤ) * (-1 : ℤ))| * (a : ℤ) ≤ (p : ℤ) := by
    have habs : |((15 : ℤ) * (-1 : ℤ) - (14 : ℤ) * (-1 : ℤ))| = 1 := by norm_num
    rw [habs]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hmul : (p : ℤ) * (2 * 1 * (a : ℤ)) ≤ (p : ℤ) * (p : ℤ) := by
      have hp2Z : 13000 * (x : ℤ) < (p : ℤ) * (p : ℤ) := by
        have : 13000 * x < p * p := by simpa [sq] using hp2
        exact_mod_cast this
      nlinarith
    exact le_of_mul_le_mul_left hmul hp_pos
  exact auto_pass_of_linear_quad hp (by norm_num) hpa hN (by rw [hm_eq]; exact hchk.2) hdelta

/-- Bridge from `NoCarryUpTo` failure to `CentralBinomDvdSet` (local copy). -/
@[category API, AMS 11]
private lemma trip_mem_centralBinomDvdSet_of_exists_carry {N : ℕ} (hN : 1 ≤ N)
    (hsqf : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ N)
    (hcarry : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j ≥ 1, p ^ j ≤ 2 * ((N / p) % p ^ j)) :
    N ∈ CentralBinomDvdSet := by
  apply mem_centralBinomDvdSet_of_safe_bands hN
  · intro p hp
    by_contra hgt
    have h2 : 2 ≤ N.factorization p := by omega
    exact hsqf p hp ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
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
private lemma trip_exists_carry_two {N : ℕ} (hN : 2 ≤ N) (h2 : 2 ∣ N) :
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

/-- The `i`-th linear factor of the triple (`0 ↦ 6x-1`, `1 ↦ 35x+1`, `2 ↦ x`,
`3 ↦ 210x-29`, `4 ↦ 14x-1`, `5 ↦ 15x-1`). -/
private def tripLinFactor (i : Fin 6) (x : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => 6 * x - 1
  | ⟨1, _⟩ => 35 * x + 1
  | ⟨2, _⟩ => x
  | ⟨3, _⟩ => 210 * x - 29
  | ⟨4, _⟩ => 14 * x - 1
  | ⟨5, _⟩ => 15 * x - 1

/-- The corresponding triple element (`tripN1` for `0, 1`; `tripN2` for `2, 3`; `tripN3` for `4, 5`). -/
private def tripValFactor (i : Fin 6) (x : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => tripN1 x
  | ⟨1, _⟩ => tripN1 x
  | ⟨2, _⟩ => tripN2 x
  | ⟨3, _⟩ => tripN2 x
  | ⟨4, _⟩ => tripN3 x
  | ⟨5, _⟩ => tripN3 x

open scoped Classical in
/-- The set of `t ∈ Ico T (2 * T)` failing at factor `i : Fin 6` and prime `p`. -/
private noncomputable def tripBadFactorSet (Q₀ r₀ T : ℕ) (i : Fin 6) (p : ℕ) : Finset ℕ :=
  (Finset.Ico T (2 * T)).filter
    (fun t => p ∣ tripLinFactor i (Q₀ * t + r₀) ∧
      ∀ j ≥ 1, 2 * ((tripValFactor i (Q₀ * t + r₀) / p) % p ^ j) < p ^ j)

open scoped Classical in
/-- Unified parameterization of all six linear factors along `x(t) = Q₀ * t + r₀`:
for `t ∈ Ico T (2 * T)` divisible by `p > 2000` at factor `i : Fin 6`, the quotient
`val(x(t)) / p` runs along `F(k) = (210 * Q₀^2) * p * k^2 + B * k + C` for `k < T / p + 1`
with `¬ p ∣ 2 * (210 * Q₀^2)` and `¬ p ∣ B`. -/
@[category API, AMS 11]
private lemma trip_factor_ap_quad_param {Q₀ r₀ T p : ℕ} (hp : p.Prime) (hp2000 : 2000 < p)
    (hpQ : ¬ p ∣ Q₀) (hr1 : 1 ≤ r₀) (_hT : 1 ≤ T)
    (i : Fin 6) :
    tripBadFactorSet Q₀ r₀ T i p = ∅ ∨
      ∃ (B C : ℤ) (F : ℕ → ℕ),
        ¬ (p : ℤ) ∣ (2 * ((210 * Q₀ ^ 2 : ℕ) : ℤ)) ∧
        ¬ (p : ℤ) ∣ B ∧
        (∀ k, (F k : ℤ) = ((210 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) ∧
        (∀ S : Finset ℕ, (∀ j ∈ S, 1 ≤ j) →
          (tripBadFactorSet Q₀ r₀ T i p).card ≤ ((Finset.range (T / p + 1)).filter
            (fun k => ∀ j ∈ S, 2 * (F k % p ^ j) < p ^ j)).card) := by
  set Lf := tripLinFactor i
  set Vf := tripValFactor i
  set Bad := tripBadFactorSet Q₀ r₀ T i p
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
    · exact dvd_mul_of_dvd_right ht₀_dvd _
    · exact dvd_mul_of_dvd_left ht₀_dvd _
    · exact dvd_mul_of_dvd_right ht₀_dvd _
    · exact dvd_mul_of_dvd_left ht₀_dvd _
    · exact dvd_mul_of_dvd_right ht₀_dvd _
  set B : ℤ := (420 * (x₀ : ℤ) - 29) * (Q₀ : ℤ)
  set C : ℤ := ((Vf x₀ / p : ℕ) : ℤ)
  set F : ℕ → ℕ := fun k => Vf (Q₀ * (t₀ + p * k) + r₀) / p
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpQ_Z : ¬ (p : ℤ) ∣ (Q₀ : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  have hndvd_small : ∀ n : ℕ, 1 ≤ n → n ≤ 2000 → ¬ (p : ℤ) ∣ (n : ℤ) := by
    intro n hn1 hn2000 hdvd
    have hnat : p ∣ n := Int.natCast_dvd_natCast.mp hdvd
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hnat
    omega
  have hndvd_A : ¬ (p : ℤ) ∣ (2 * ((210 * Q₀ ^ 2 : ℕ) : ℤ)) := by
    intro h
    have h1 : (p : ℤ) ∣ ((420 : ℕ) : ℤ) * ((Q₀ : ℤ) * (Q₀ : ℤ)) := by
      convert h using 1; push_cast; ring
    rcases hpZ.dvd_or_dvd h1 with h420 | hQ2
    · exact hndvd_small 420 (by norm_num) (by norm_num) h420
    · exact (hpZ.dvd_or_dvd hQ2).elim hpQ_Z hpQ_Z
  have hndvd_B : ¬ (p : ℤ) ∣ B := by
    intro h
    rcases hpZ.dvd_or_dvd h with h420x | hQ
    · have hL : (p : ℤ) ∣ (Lf x₀ : ℤ) := by exact_mod_cast ht₀_dvd
      fin_cases i
      · have hL' : (p : ℤ) ∣ 6 * (x₀ : ℤ) - 1 := by
          dsimp only [Lf, tripLinFactor] at hL
          rwa [Nat.cast_sub (by omega : 1 ≤ 6 * x₀), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
        have h41 : (p : ℤ) ∣ ((41 : ℕ) : ℤ) := by
          have : ((41 : ℕ) : ℤ) = (420 * (x₀ : ℤ) - 29) - 70 * (6 * (x₀ : ℤ) - 1) := by ring
          rw [this]; exact dvd_sub h420x (dvd_mul_of_dvd_right hL' 70)
        exact hndvd_small 41 (by norm_num) (by norm_num) h41
      · have hL' : (p : ℤ) ∣ 35 * (x₀ : ℤ) + 1 := by
          dsimp only [Lf, tripLinFactor] at hL
          rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
        have h41 : (p : ℤ) ∣ ((41 : ℕ) : ℤ) := by
          have : ((41 : ℕ) : ℤ) = 12 * (35 * (x₀ : ℤ) + 1) - (420 * (x₀ : ℤ) - 29) := by ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hL' 12) h420x
        exact hndvd_small 41 (by norm_num) (by norm_num) h41
      · have h29 : (p : ℤ) ∣ ((29 : ℕ) : ℤ) := by
          have : ((29 : ℕ) : ℤ) = 420 * (x₀ : ℤ) - (420 * (x₀ : ℤ) - 29) := by ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hL 420) h420x
        exact hndvd_small 29 (by norm_num) (by norm_num) h29
      · have hL' : (p : ℤ) ∣ 210 * (x₀ : ℤ) - 29 := by
          dsimp only [Lf, tripLinFactor] at hL
          rwa [Nat.cast_sub (by omega : 29 ≤ 210 * x₀), Nat.cast_mul, Nat.cast_ofNat] at hL
        have h29 : (p : ℤ) ∣ ((29 : ℕ) : ℤ) := by
          have : ((29 : ℕ) : ℤ) = (420 * (x₀ : ℤ) - 29) - 2 * (210 * (x₀ : ℤ) - 29) := by ring
          rw [this]; exact dvd_sub h420x (dvd_mul_of_dvd_right hL' 2)
        exact hndvd_small 29 (by norm_num) (by norm_num) h29
      · have hL' : (p : ℤ) ∣ 14 * (x₀ : ℤ) - 1 := by
          dsimp only [Lf, tripLinFactor] at hL
          rwa [Nat.cast_sub (by omega : 1 ≤ 14 * x₀), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
        have h1 : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by
          have : ((1 : ℕ) : ℤ) = (420 * (x₀ : ℤ) - 29) - 30 * (14 * (x₀ : ℤ) - 1) := by ring
          rw [this]; exact dvd_sub h420x (dvd_mul_of_dvd_right hL' 30)
        exact hndvd_small 1 (by norm_num) (by norm_num) h1
      · have hL' : (p : ℤ) ∣ 15 * (x₀ : ℤ) - 1 := by
          dsimp only [Lf, tripLinFactor] at hL
          rwa [Nat.cast_sub (by omega : 1 ≤ 15 * x₀), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL
        have h1 : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by
          have : ((1 : ℕ) : ℤ) = 28 * (15 * (x₀ : ℤ) - 1) - (420 * (x₀ : ℤ) - 29) := by ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hL' 28) h420x
        exact hndvd_small 1 (by norm_num) (by norm_num) h1
    · exact hpQ_Z hQ
  have hF_eq : ∀ k : ℕ,
      (F k : ℤ) = ((210 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C := by
    intro k
    have hV_diff : (Vf (Q₀ * (t₀ + p * k) + r₀) : ℤ) =
        (Vf x₀ : ℤ) + (p : ℤ) * (((210 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ)) := by
      have hx_eq : Q₀ * (t₀ + p * k) + r₀ = x₀ + Q₀ * p * k := by dsimp only [x₀]; ring
      rw [hx_eq]
      fin_cases i
      · dsimp only [Vf, tripValFactor, tripN1, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 6 * x₀), Nat.cast_add]
        push_cast; ring
      · dsimp only [Vf, tripValFactor, tripN1, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 6 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 6 * x₀), Nat.cast_add]
        push_cast; ring
      · dsimp only [Vf, tripValFactor, tripN2, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 29 ≤ 210 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 29 ≤ 210 * x₀)]
        push_cast; ring
      · dsimp only [Vf, tripValFactor, tripN2, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 29 ≤ 210 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 29 ≤ 210 * x₀)]
        push_cast; ring
      · dsimp only [Vf, tripValFactor, tripN3, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 15 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 14 * x₀), Nat.cast_sub (by omega : 1 ≤ 15 * x₀)]
        push_cast; ring
      · dsimp only [Vf, tripValFactor, tripN3, B]
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 14 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 15 * (x₀ + Q₀ * p * k)),
          Nat.cast_sub (by omega : 1 ≤ 14 * x₀), Nat.cast_sub (by omega : 1 ≤ 15 * x₀)]
        push_cast; ring
    have hV0_mul : (Vf x₀ : ℤ) = (p : ℤ) * C := by
      dsimp only [C]; exact_mod_cast (Nat.mul_div_cancel' hp_dvd_V0).symm
    have hV_mul : (Vf (Q₀ * (t₀ + p * k) + r₀) : ℤ) =
        (p : ℤ) * (((210 * Q₀ ^ 2 : ℕ) : ℤ) * (p : ℤ) * (k : ℤ) ^ 2 + B * (k : ℤ) + C) := by
      rw [hV_diff, hV0_mul]; ring
    have hp_dvd_Vk : p ∣ Vf (Q₀ * (t₀ + p * k) + r₀) := by
      apply Int.natCast_dvd_natCast.mp; exact ⟨_, hV_mul⟩
    have hF_mul : (p : ℤ) * (F k : ℤ) = (Vf (Q₀ * (t₀ + p * k) + r₀) : ℤ) := by
      dsimp only [F]; exact_mod_cast Nat.mul_div_cancel' hp_dvd_Vk
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_left_cancel₀ hp_ne (hF_mul.trans hV_mul)
  have hp_sub_of_dvd : ∀ t, t₀ ≤ t → p ∣ Lf (Q₀ * t + r₀) → p ∣ (t - t₀) := by
    intro t hge hd
    have hdiff : (p : ℤ) ∣ (Lf (Q₀ * t + r₀) : ℤ) - (Lf x₀ : ℤ) :=
      dvd_sub (by exact_mod_cast hd) (by exact_mod_cast ht₀_dvd)
    have hQ_sub : (p : ℤ) ∣ ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
      fin_cases i
      · dsimp only [Lf, tripLinFactor] at hdiff
        have hc : (p : ℤ) ∣ ((6 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((6 * (Q₀ * t + r₀) - 1 : ℕ) : ℤ) - ((6 * x₀ - 1 : ℕ) : ℤ) =
              ((6 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 6 * (Q₀ * t + r₀)),
              Nat.cast_sub (by omega : 1 ≤ 6 * x₀), Nat.cast_sub hge]
            dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd hc).resolve_left (hndvd_small 6 (by norm_num) (by norm_num))
      · dsimp only [Lf, tripLinFactor] at hdiff
        have hc : (p : ℤ) ∣ ((35 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((35 * (Q₀ * t + r₀) + 1 : ℕ) : ℤ) - ((35 * x₀ + 1 : ℕ) : ℤ) =
              ((35 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub hge]; dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd hc).resolve_left (hndvd_small 35 (by norm_num) (by norm_num))
      · dsimp only [Lf, tripLinFactor] at hdiff
        have heq' : ((Q₀ * t + r₀ : ℕ) : ℤ) - (x₀ : ℤ) = (Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ) := by
          dsimp only [x₀]; rw [Nat.cast_sub hge]; push_cast; ring
        rwa [heq'] at hdiff
      · dsimp only [Lf, tripLinFactor] at hdiff
        have hc : (p : ℤ) ∣ ((210 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((210 * (Q₀ * t + r₀) - 29 : ℕ) : ℤ) - ((210 * x₀ - 29 : ℕ) : ℤ) =
              ((210 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 29 ≤ 210 * (Q₀ * t + r₀)),
              Nat.cast_sub (by omega : 29 ≤ 210 * x₀), Nat.cast_sub hge]
            dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd hc).resolve_left (hndvd_small 210 (by norm_num) (by norm_num))
      · dsimp only [Lf, tripLinFactor] at hdiff
        have hc : (p : ℤ) ∣ ((14 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((14 * (Q₀ * t + r₀) - 1 : ℕ) : ℤ) - ((14 * x₀ - 1 : ℕ) : ℤ) =
              ((14 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 14 * (Q₀ * t + r₀)),
              Nat.cast_sub (by omega : 1 ≤ 14 * x₀), Nat.cast_sub hge]
            dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd hc).resolve_left (hndvd_small 14 (by norm_num) (by norm_num))
      · dsimp only [Lf, tripLinFactor] at hdiff
        have hc : (p : ℤ) ∣ ((15 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
          have heq' : ((15 * (Q₀ * t + r₀) - 1 : ℕ) : ℤ) - ((15 * x₀ - 1 : ℕ) : ℤ) =
              ((15 : ℕ) : ℤ) * ((Q₀ : ℤ) * ((t - t₀ : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 15 * (Q₀ * t + r₀)),
              Nat.cast_sub (by omega : 1 ≤ 15 * x₀), Nat.cast_sub hge]
            dsimp only [x₀]; push_cast; ring
          rwa [← heq']
        exact (hpZ.dvd_or_dvd hc).resolve_left (hndvd_small 15 (by norm_num) (by norm_num))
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
      have := Nat.mul_div_cancel' hp_sub; omega
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, fun j hj => ?_⟩
    · have : t - t₀ < T := by omega
      have : (t - t₀) / p ≤ T / p := Nat.div_le_div_right this.le
      omega
    · dsimp only [F]; rw [ht_eq]; exact ht_nc j (hS1 j hj)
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

/-! ### Section 3: Range Bounds and Asymptotic Union Bound for the Triple -/

/-- Sum of `1 / p` over primes `p ∈ (A, B]` whose residue mod `q` lies in a finite set `R` of
reduced residues (`r < q` and `Nat.Coprime r q`). -/
@[category API, AMS 11]
private lemma mertens_second_ap_set_upper {q : ℕ} [NeZero q] (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q ∧ Nat.Coprime r q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {A B : ℕ}, 2 ≤ A → A ≤ B →
        ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ p % q ∈ R), (1 : ℝ) / (p : ℝ) ≤
          ((R.card : ℝ) / (q.totient : ℝ)) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
            C / Real.log (A : ℝ) := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨0, le_refl 0, fun {A B} _ _ => ?_⟩
    simp
  | @insert r R hr_not ih =>
    have hr_info := hR r (Finset.mem_insert_self r R)
    have hr_unit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr_info.2
    obtain ⟨C₁, hC₁, hbd₁⟩ := mertens_second_ap_upper (q := q) (a := (r : ZMod q)) hr_unit
    obtain ⟨C₂, hC₂, hbd₂⟩ := ih (fun x hx => hR x (Finset.mem_insert_of_mem hx))
    refine ⟨C₁ + C₂, by linarith, fun {A B} hA hAB => ?_⟩
    have hdisj : Disjoint
        ((Finset.Ioc A B).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (r : ZMod q)))
        ((Finset.Ioc A B).filter (fun p : ℕ => p.Prime ∧ p % q ∈ R)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      have hmod : p % q = r := by
        have hv := congrArg ZMod.val hp1.2.2
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr_info.1] using hv
      exact hr_not (hmod ▸ hp2.2.2)
    have hunion : (Finset.Ioc A B).filter (fun p : ℕ => p.Prime ∧ p % q ∈ insert r R) =
        (Finset.Ioc A B).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (r : ZMod q)) ∪
        (Finset.Ioc A B).filter (fun p : ℕ => p.Prime ∧ p % q ∈ R) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
      constructor
      · rintro ⟨hI, hp, hmem | hmem⟩
        · refine Or.inl ⟨hI, hp, ?_⟩
          rw [← ZMod.natCast_mod p q, hmem]
        · exact Or.inr ⟨hI, hp, hmem⟩
      · rintro (⟨hI, hp, hZ⟩ | ⟨hI, hp, hmem⟩)
        · refine ⟨hI, hp, Or.inl ?_⟩
          have hv := congrArg ZMod.val hZ
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr_info.1] using hv
        · exact ⟨hI, hp, Or.inr hmem⟩
    rw [hunion, Finset.sum_union hdisj, Finset.card_insert_of_notMem hr_not]
    have h1 := hbd₁ hA hAB
    have h2 := hbd₂ hA hAB
    push_cast
    have hrew : ((R.card : ℝ) + 1) / (q.totient : ℝ) *
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + (C₁ + C₂) / Real.log (A : ℝ) =
        (1 / (q.totient : ℝ) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C₁ / Real.log (A : ℝ)) +
        ((R.card : ℝ) / (q.totient : ℝ) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
          C₂ / Real.log (A : ℝ)) := by ring
    linarith

@[category API, AMS 11]
private lemma trip_sum_inv_sq_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · have : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  have hlt : a < b := by omega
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
  have hpt : ∀ k ∈ Finset.Ioc a b,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hksub]; field_simp [hk_pos.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [hdiff]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  calc ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ioc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum hpt
    _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel b hlt.le
    _ ≤ 1 / (a : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        linarith

@[category API, AMS 11]
private lemma trip_sum_inv_mul_sqrt_Ioc_le {a b : ℕ} (ha : 1 ≤ a) :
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
  have hpt : ∀ k ∈ Finset.Ioc a b,
      (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hs1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hdiff_sq : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
      have h1 : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
          Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le, Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
      linarith
    have hrew : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) =
        2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
          (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
      field_simp [hs_pos.ne', hs1_pos.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle1 : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
    have hsub_nn : 0 ≤ Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith
    have hmul : 1 ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (k : ℝ)) := by
      calc (1 : ℝ) = (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := hdiff_sq.symm
        _ ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le hsub_nn
    have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    calc 1 * (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ))
        ≤ 1 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by nlinarith
      _ = (k : ℝ) := by rw [one_mul, hsqk]
      _ ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (k : ℝ)) * (k : ℝ) := by
          have := mul_le_mul_of_nonneg_right hmul hk_pos.le; linarith
      _ = 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
  calc ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
      ≤ ∑ k ∈ Finset.Ioc a b,
          (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) := Finset.sum_le_sum hpt
    _ = 2 / Real.sqrt (a : ℝ) - 2 / Real.sqrt (b : ℝ) := htel b hlt.le
    _ ≤ 2 / Real.sqrt (a : ℝ) := by
        have : (0 : ℝ) ≤ 2 / Real.sqrt (b : ℝ) := by positivity
        linarith

open scoped Classical in
/-- Count of `t ∈ Ico T (2 * T)` for which some prime `p > P₀` (`P₀ ≥ 2000`) satisfies
`p^2 ∣ tripN1 (Q₀ * t + r₀)`, `p^2 ∣ tripN2 (Q₀ * t + r₀)`, or `p^2 ∣ tripN3 (Q₀ * t + r₀)`. -/
@[category API, AMS 11]
private lemma trip_card_badSquares_le {Q₀ r₀ P₀ T : ℕ} (hP₀ : 2000 ≤ P₀) (hQ1 : 1 ≤ Q₀)
    (hr1 : 1 ≤ r₀) (hrQ : r₀ < Q₀) (hT : 1 ≤ T)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ P₀) :
    (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
      (p ^ 2 ∣ tripN1 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN2 (Q₀ * t + r₀) ∨
        p ^ 2 ∣ tripN3 (Q₀ * t + r₀)))).card : ℝ) ≤
      6 * ((T : ℝ) / (P₀ : ℝ) + Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ))) := by
  set S_max := Nat.sqrt (421 * Q₀ * T)
  set Pset := (Finset.Ioc P₀ S_max).filter Nat.Prime
  set BadSq := (Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
    (p ^ 2 ∣ tripN1 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN2 (Q₀ * t + r₀) ∨
      p ^ 2 ∣ tripN3 (Q₀ * t + r₀)))
  have hcover : BadSq ⊆ (Finset.univ : Finset (Fin 6)).biUnion (fun i =>
      Pset.biUnion (fun p => (Finset.Ico T (2 * T)).filter
        (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀)))) := by
    intro t ht
    simp only [BadSq, Finset.mem_filter, Finset.mem_Ico] at ht
    obtain ⟨⟨ht1, ht2⟩, p, hp, hpP, hsq⟩ := ht
    set x := Q₀ * t + r₀
    have hx1 : 1 ≤ x := by omega
    have hx_le_2 : x ≤ 2 * Q₀ * T := by
      have h1 : Q₀ * t + Q₀ ≤ 2 * Q₀ * T := by
        calc Q₀ * t + Q₀ = Q₀ * (t + 1) := by ring
          _ ≤ Q₀ * (2 * T) := Nat.mul_le_mul_left Q₀ ht2
          _ = 2 * Q₀ * T := by ring
      omega
    have hx_le : 210 * x ≤ 421 * Q₀ * T := by
      have h1 : 210 * x ≤ 210 * (2 * Q₀ * T) := Nat.mul_le_mul_left 210 hx_le_2
      have h2 : 420 * (Q₀ * T) ≤ 421 * (Q₀ * T) := Nat.mul_le_mul_right _ (by norm_num)
      linarith
    have hex_i : ∃ i : Fin 6, p ^ 2 ∣ tripLinFactor i x := by
      rcases hsq with h1 | h2 | h3
      · have hnotboth : ¬ (p ∣ 6 * x - 1 ∧ p ∣ 35 * x + 1) := by
          rintro ⟨ha, hb⟩
          have h41 : p ∣ 41 := by
            have haZ : (p : ℤ) ∣ 6 * (x : ℤ) - 1 := by
              have : (p : ℤ) ∣ ((6 * x - 1 : ℕ) : ℤ) := by exact_mod_cast ha
              rwa [Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
            have hbZ : (p : ℤ) ∣ 35 * (x : ℤ) + 1 := by exact_mod_cast hb
            have : ((41 : ℕ) : ℤ) = 6 * (35 * (x : ℤ) + 1) - 35 * (6 * (x : ℤ) - 1) := by ring
            exact Int.natCast_dvd_natCast.mp (this ▸ dvd_sub (dvd_mul_of_dvd_right hbZ 6) (dvd_mul_of_dvd_right haZ 35))
          have := Nat.le_of_dvd (by norm_num) h41; omega
        by_cases ha : p ∣ 6 * x - 1
        · exact ⟨⟨0, by omega⟩, ((hp.coprime_iff_not_dvd.mpr fun hb => hnotboth ⟨ha, hb⟩).pow_left 2).dvd_of_dvd_mul_right h1⟩
        · exact ⟨⟨1, by omega⟩, ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_left h1⟩
      · have hnotboth : ¬ (p ∣ x ∧ p ∣ 210 * x - 29) := by
          rintro ⟨ha, hb⟩
          have h29 : p ∣ 29 := by
            have haZ : (p : ℤ) ∣ (x : ℤ) := by exact_mod_cast ha
            have hbZ : (p : ℤ) ∣ 210 * (x : ℤ) - 29 := by
              have : (p : ℤ) ∣ ((210 * x - 29 : ℕ) : ℤ) := by exact_mod_cast hb
              rwa [Nat.cast_sub (by omega : 29 ≤ 210 * x), Nat.cast_mul, Nat.cast_ofNat] at this
            have : ((29 : ℕ) : ℤ) = 210 * (x : ℤ) - (210 * (x : ℤ) - 29) := by ring
            exact Int.natCast_dvd_natCast.mp (this ▸ dvd_sub (dvd_mul_of_dvd_right haZ 210) hbZ)
          have := Nat.le_of_dvd (by norm_num) h29; omega
        by_cases ha : p ∣ x
        · exact ⟨⟨2, by omega⟩, ((hp.coprime_iff_not_dvd.mpr fun hb => hnotboth ⟨ha, hb⟩).pow_left 2).dvd_of_dvd_mul_right h2⟩
        · exact ⟨⟨3, by omega⟩, ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_left h2⟩
      · have hnotboth : ¬ (p ∣ 14 * x - 1 ∧ p ∣ 15 * x - 1) := by
          rintro ⟨ha, hb⟩
          have h1d : p ∣ 1 := by
            have haZ : (p : ℤ) ∣ 14 * (x : ℤ) - 1 := by
              have : (p : ℤ) ∣ ((14 * x - 1 : ℕ) : ℤ) := by exact_mod_cast ha
              rwa [Nat.cast_sub (by omega : 1 ≤ 14 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
            have hbZ : (p : ℤ) ∣ 15 * (x : ℤ) - 1 := by
              have : (p : ℤ) ∣ ((15 * x - 1 : ℕ) : ℤ) := by exact_mod_cast hb
              rwa [Nat.cast_sub (by omega : 1 ≤ 15 * x), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
            have : ((1 : ℕ) : ℤ) = 14 * (15 * (x : ℤ) - 1) - 15 * (14 * (x : ℤ) - 1) := by ring
            exact Int.natCast_dvd_natCast.mp (this ▸ dvd_sub (dvd_mul_of_dvd_right hbZ 14) (dvd_mul_of_dvd_right haZ 15))
          have := Nat.le_of_dvd (by norm_num) h1d; omega
        by_cases ha : p ∣ 14 * x - 1
        · exact ⟨⟨4, by omega⟩, ((hp.coprime_iff_not_dvd.mpr fun hb => hnotboth ⟨ha, hb⟩).pow_left 2).dvd_of_dvd_mul_right h3⟩
        · exact ⟨⟨5, by omega⟩, ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_left h3⟩
    obtain ⟨i, hi⟩ := hex_i
    have hLpos : 0 < tripLinFactor i x := by fin_cases i <;> dsimp only [tripLinFactor] <;> omega
    have hLle : tripLinFactor i x ≤ 421 * Q₀ * T := by fin_cases i <;> dsimp only [tripLinFactor] <;> omega
    have hp2_le : p ^ 2 ≤ 421 * Q₀ * T := (Nat.le_of_dvd hLpos hi).trans hLle
    have hp_le_S : p ≤ S_max := Nat.le_sqrt.mpr (by rw [← sq]; exact hp2_le)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Pset, Finset.mem_filter,
      Finset.mem_Ioc, Finset.mem_Ico]
    exact ⟨i, p, ⟨⟨hpP, hp_le_S⟩, hp⟩, ⟨ht1, ht2⟩, hi⟩
  have hsingle : ∀ (i : Fin 6) (p : ℕ), p ∈ Pset →
      (((Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀))).card : ℝ) ≤
        (T : ℝ) / ((p : ℝ) ^ 2) + 1 := by
    intro i p hpP
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hpP
    obtain ⟨⟨hpP0, _⟩, hp⟩ := hpP
    set E := (Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀))
    by_cases he : E = ∅
    · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    set t₀ := E.min' hne
    have ht₀_mem : t₀ ∈ E := Finset.min'_mem E hne
    have ht₀_ico : T ≤ t₀ ∧ t₀ < 2 * T := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_dvd : p ^ 2 ∣ tripLinFactor i (Q₀ * t₀ + r₀) := (Finset.mem_filter.mp ht₀_mem).2
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp h; omega
    have hcop_cQ : ∀ c : ℕ, 1 ≤ c → c ≤ 210 → Nat.Coprime (p ^ 2) (c * Q₀) := by
      intro c hc1 hc210
      have hc : ¬ p ∣ c := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact ((hp.coprime_iff_not_dvd.mpr hc).mul_right (hp.coprime_iff_not_dvd.mpr hpQ)).pow_left 2
    have hsub_dvd : ∀ t ∈ E, p ^ 2 ∣ (t - t₀) := by
      intro t ht
      have hge : t₀ ≤ t := Finset.min'_le E t ht
      have hd : p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀) := (Finset.mem_filter.mp ht).2
      have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣
          (tripLinFactor i (Q₀ * t + r₀) : ℤ) - (tripLinFactor i (Q₀ * t₀ + r₀) : ℤ) :=
        dvd_sub (by exact_mod_cast hd) (by exact_mod_cast ht₀_dvd)
      have hnat_mul : ∀ c : ℕ, 1 ≤ c → c ≤ 210 →
          (tripLinFactor i (Q₀ * t + r₀) : ℤ) - (tripLinFactor i (Q₀ * t₀ + r₀) : ℤ) =
            ((c * Q₀ : ℕ) : ℤ) * ((t - t₀ : ℕ) : ℤ) →
          p ^ 2 ∣ (t - t₀) := by
        intro c hc1 hc210 hrew
        rw [hrew] at hdiff
        have hnat : p ^ 2 ∣ (c * Q₀) * (t - t₀) := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdiff)
        exact (hcop_cQ c hc1 hc210).dvd_of_dvd_mul_left hnat
      fin_cases i
      · exact hnat_mul 6 (by norm_num) (by norm_num) (by
          dsimp only [tripLinFactor]
          rw [Nat.cast_sub (by omega : 1 ≤ 6 * (Q₀ * t + r₀)),
            Nat.cast_sub (by omega : 1 ≤ 6 * (Q₀ * t₀ + r₀)), Nat.cast_sub hge]
          push_cast; ring)
      · exact hnat_mul 35 (by norm_num) (by norm_num) (by
          dsimp only [tripLinFactor]; rw [Nat.cast_sub hge]; push_cast; ring)
      · exact hnat_mul 1 (by norm_num) (by norm_num) (by
          dsimp only [tripLinFactor]; rw [Nat.cast_sub hge]; push_cast; ring)
      · exact hnat_mul 210 (by norm_num) (by norm_num) (by
          dsimp only [tripLinFactor]
          rw [Nat.cast_sub (by omega : 29 ≤ 210 * (Q₀ * t + r₀)),
            Nat.cast_sub (by omega : 29 ≤ 210 * (Q₀ * t₀ + r₀)), Nat.cast_sub hge]
          push_cast; ring)
      · exact hnat_mul 14 (by norm_num) (by norm_num) (by
          dsimp only [tripLinFactor]
          rw [Nat.cast_sub (by omega : 1 ≤ 14 * (Q₀ * t + r₀)),
            Nat.cast_sub (by omega : 1 ≤ 14 * (Q₀ * t₀ + r₀)), Nat.cast_sub hge]
          push_cast; ring)
      · exact hnat_mul 15 (by norm_num) (by norm_num) (by
          dsimp only [tripLinFactor]
          rw [Nat.cast_sub (by omega : 1 ≤ 15 * (Q₀ * t + r₀)),
            Nat.cast_sub (by omega : 1 ≤ 15 * (Q₀ * t₀ + r₀)), Nat.cast_sub hge]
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
        dsimp only at heq; rw [heq] at h1eq; omega
    have hdiv : ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((p : ℝ) ^ 2) := by
      have := Nat.cast_div_le (m := T) (n := p ^ 2) (α := ℝ); simpa using this
    have hcardR : (E.card : ℝ) ≤ ((T / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hsum_Pset : ∑ p ∈ Pset, ((T : ℝ) / ((p : ℝ) ^ 2) + 1) ≤
      (T : ℝ) / (P₀ : ℝ) + Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ)) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p ∈ Pset, (T : ℝ) / ((p : ℝ) ^ 2) ≤ (T : ℝ) / (P₀ : ℝ) := by
      calc ∑ p ∈ Pset, (T : ℝ) / ((p : ℝ) ^ 2)
          = (T : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (T : ℝ) * ∑ k ∈ Finset.Ioc P₀ S_max, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (T : ℝ) * (1 / (P₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (trip_sum_inv_sq_Ioc_le (by omega)) (Nat.cast_nonneg T)
        _ = (T : ℝ) / (P₀ : ℝ) := by ring
    have h2 : ∑ _p ∈ Pset, (1 : ℝ) ≤ Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : Pset.card ≤ S_max := by
        calc Pset.card ≤ (Finset.Ioc P₀ S_max).card := Finset.card_filter_le _ _
          _ = S_max - P₀ := Nat.card_Ioc P₀ S_max
          _ ≤ S_max := Nat.sub_le _ _
      have hS_le : (S_max : ℝ) ≤ Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : S_max * S_max ≤ 421 * Q₀ * T := Nat.sqrt_le _
        rw [sq]; exact_mod_cast this
      exact (Nat.cast_le.mpr hcard).trans hS_le
    linarith
  have hcard_le : BadSq.card ≤ ∑ i : Fin 6, ∑ p ∈ Pset,
      ((Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀))).card := by
    calc BadSq.card
        ≤ ((Finset.univ : Finset (Fin 6)).biUnion (fun i =>
            Pset.biUnion (fun p => (Finset.Ico T (2 * T)).filter
              (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀))))).card := Finset.card_le_card hcover
      _ ≤ ∑ i : Fin 6, (Pset.biUnion (fun p => (Finset.Ico T (2 * T)).filter
            (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀)))).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 6, ∑ p ∈ Pset,
            ((Finset.Ico T (2 * T)).filter (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀))).card :=
          Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
  calc (BadSq.card : ℝ)
      ≤ ∑ i : Fin 6, ∑ p ∈ Pset,
          (((Finset.Ico T (2 * T)).filter
            (fun t => p ^ 2 ∣ tripLinFactor i (Q₀ * t + r₀))).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ _i : Fin 6, ∑ p ∈ Pset, ((T : ℝ) / ((p : ℝ) ^ 2) + 1) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => hsingle i p hp
    _ ≤ ∑ _i : Fin 6, ((T : ℝ) / (P₀ : ℝ) + Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ))) :=
        Finset.sum_le_sum fun _ _ => hsum_Pset
    _ = 6 * ((T : ℝ) / (P₀ : ℝ) + Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ))) := by simp; ring

/-- Trivial bound on `tripBadFactorSet`: at most `T / p + 1` elements. -/
@[category API, AMS 11]
private lemma trip_card_badFactorSet_trivial {Q₀ r₀ T p : ℕ} (hp : p.Prime) (hp2000 : 2000 < p)
    (hpQ : ¬ p ∣ Q₀) (hr1 : 1 ≤ r₀) (hT : 1 ≤ T) (i : Fin 6) :
    ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
  rcases trip_factor_ap_quad_param (T := T) hp hp2000 hpQ hr1 hT i with hempty | ⟨_, _, _, _, _, _, hcard⟩
  · have : tripBadFactorSet Q₀ r₀ T i p = ∅ := hempty
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · have hle : (tripBadFactorSet Q₀ r₀ T i p).card ≤ T / p + 1 := by
      calc (tripBadFactorSet Q₀ r₀ T i p).card
          ≤ ((Finset.range (T / p + 1)).filter _).card := hcard ∅ (by simp)
        _ ≤ (Finset.range (T / p + 1)).card := Finset.card_filter_le _ _
        _ = T / p + 1 := Finset.card_range _
    have hdiv : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
      have := Nat.cast_div_le (m := T) (n := p) (α := ℝ); simpa using this
    have hR : ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((T / p : ℕ) : ℝ) + 1 := by
      exact_mod_cast hle
    linarith

/-- Hensel bound on `tripBadFactorSet` for any `D ≥ 1` with `p > 2000`. -/
@[category API, AMS 11]
private lemma trip_card_badFactorSet_hensel {Q₀ r₀ T p : ℕ} (hp : p.Prime) (hp2000 : 2000 < p)
    (hpQ : ¬ p ∣ Q₀) (hr1 : 1 ≤ r₀) (hT : 1 ≤ T) (i : Fin 6) (D : ℕ) :
    ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      (501 / 1000 : ℝ) ^ D * ((T : ℝ) / (p : ℝ)) +
      2 * (501 / 1000 : ℝ) ^ D * ((p : ℝ) ^ D) := by
  rcases trip_factor_ap_quad_param (T := T) hp hp2000 hpQ hr1 hT i with hempty | ⟨B, C, F, _, hB, hF, hcard⟩
  · have : tripBadFactorSet Q₀ r₀ T i p = ∅ := hempty
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · have hle1 := hcard (Finset.Icc 1 D) (fun j hj => (Finset.mem_Icc.mp hj).1)
    have hle2 := card_range_quad_noCarry_le hp (by omega) hB F hF D (T / p + 1)
    have hcard_nat : (tripBadFactorSet Q₀ r₀ T i p).card ≤
        ((T / p + 1) / p ^ D + 1) * ((p + 1) / 2) ^ D := hle1.trans hle2
    have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (501 / 1000 : ℝ) * (p : ℝ) := by
      have h1 : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
        have := Nat.cast_div_le (m := p + 1) (n := 2) (α := ℝ); simpa using this
      have hpR : (2000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2000.le
      linarith
    have hpow : ((((p + 1) / 2 : ℕ) ^ D : ℕ) : ℝ) ≤ (501 / 1000 : ℝ) ^ D * (p : ℝ) ^ D := by
      push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hhalf D
    have hdiv_le : (((T / p + 1) / p ^ D + 1 : ℕ) : ℝ) ≤ (T : ℝ) / ((p : ℝ) ^ (D + 1)) + 2 := by
      have hpD_pos : (0 : ℝ) < (p : ℝ) ^ D := by positivity
      have h1 : (((T / p + 1) / p ^ D : ℕ) : ℝ) ≤ ((T / p : ℕ) + 1 : ℝ) / ((p : ℝ) ^ D) := by
        have := Nat.cast_div_le (m := T / p + 1) (n := p ^ D) (α := ℝ); simpa using this
      have h2 : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
        have := Nat.cast_div_le (m := T) (n := p) (α := ℝ); simpa using this
      have h3 : (1 : ℝ) / ((p : ℝ) ^ D) ≤ 1 := by
        rw [div_le_one hpD_pos]; exact_mod_cast (pow_pos hp.pos D : 1 ≤ p ^ D)
      have h4 : ((T : ℝ) / (p : ℝ)) / ((p : ℝ) ^ D) = (T : ℝ) / ((p : ℝ) ^ (D + 1)) := by
        rw [div_div, pow_succ']
      have h5 : ((T / p : ℕ) + 1 : ℝ) / ((p : ℝ) ^ D) ≤ (T : ℝ) / ((p : ℝ) ^ (D + 1)) + 1 := by
        rw [add_div]
        have h2' := div_le_div_of_nonneg_right h2 hpD_pos.le
        linarith
      push_cast; linarith
    have hmul : ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((T : ℝ) / ((p : ℝ) ^ (D + 1)) + 2) * ((501 / 1000 : ℝ) ^ D * (p : ℝ) ^ D) := by
      have hR : ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (((T / p + 1) / p ^ D + 1 : ℕ) : ℝ) * ((((p + 1) / 2 : ℕ) ^ D : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      exact hR.trans (mul_le_mul hdiv_le hpow (by positivity) (by positivity))
    have heq : ((T : ℝ) / ((p : ℝ) ^ (D + 1)) + 2) * ((501 / 1000 : ℝ) ^ D * (p : ℝ) ^ D) =
        (501 / 1000 : ℝ) ^ D * ((T : ℝ) / (p : ℝ)) + 2 * (501 / 1000 : ℝ) ^ D * ((p : ℝ) ^ D) := by
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ']; field_simp [hp_ne]
    linarith

@[category API, AMS 11]
private lemma trip_poly3_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

@[category API, AMS 11]
private lemma trip_log_le_of_poly3 {y x : ℝ} (hy : 0 < y) (hx : 0 ≤ x)
    (h : y ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6) : Real.log y ≤ x := by
  have h2 := Real.log_le_log hy (h.trans (trip_poly3_le_exp hx))
  rwa [Real.log_exp] at h2

@[category API, AMS 11]
private lemma trip_sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m n : ℕ) :
    ∑ k ∈ Finset.Icc m n, r ^ k ≤ r ^ m / (1 - r) := by
  by_cases hmn : n < m
  · have : Finset.Icc m n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; exact div_nonneg (pow_nonneg hr0 m) (by linarith)
  have hshift : ∑ k ∈ Finset.Icc m n, r ^ k = r ^ m * ∑ j ∈ Finset.range (n - m + 1), r ^ j := by
    rw [Finset.mul_sum]; symm
    apply Finset.sum_nbij (fun j => m + j)
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; exact Nat.add_left_cancel h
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

@[category API, AMS 11]
private lemma trip_linear_mul_half_pow_le (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k ≤ 2 * (4 / 5 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hstep : ((m + 3 : ℕ) : ℝ) * (501 / 1000 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * (4 / 5 : ℝ) := by
      push_cast; nlinarith
    calc ((m + 1 + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ (m + 1)
        = (((m + 3 : ℕ) : ℝ) * (501 / 1000 : ℝ)) * (501 / 1000 : ℝ) ^ m := by rw [pow_succ]; ring
      _ ≤ (((m + 2 : ℕ) : ℝ) * (4 / 5 : ℝ)) * (501 / 1000 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (4 / 5 : ℝ) * (((m + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ m) := by ring
      _ ≤ (4 / 5 : ℝ) * (2 * (4 / 5 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 2 * (4 / 5 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

@[category API, AMS 11]
private lemma trip_seven_le_log_2000 : (7 : ℝ) ≤ Real.log (2000 : ℝ) := by
  have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he7 : Real.exp 7 ≤ 2000 := by
    have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hle : (Real.exp 1) ^ 7 ≤ (2.72 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 7
    linarith [show (2.72 : ℝ) ^ 7 ≤ 2000 by norm_num]
  have hlog := Real.log_le_log (Real.exp_pos 7) he7
  rwa [Real.log_exp] at hlog

/-- Hensel range sum bound on `(2000, ⌊T^(1/7)⌋₊]` (shells `k ≥ 6`): at most `(8 / 1000) * T`
per factor `i : Fin 6` for `Real.log T ≥ 300000`. -/
@[category API, AMS 11]
private lemma trip_hensel_range_sum_le {Q₀ r₀ T : ℕ} (hr1 : 1 ≤ r₀) (hT : 2 ≤ T)
    (hlogT : (300000 : ℝ) ≤ Real.log (T : ℝ))
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000) (i : Fin 6) :
    ∑ p ∈ (Finset.Ioc 2000 ⌊(T : ℝ) ^ (1 / 7 : ℝ)⌋₊).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      (8 / 1000 : ℝ) * (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlog2000_ge7 : (7 : ℝ) ≤ Real.log (2000 : ℝ) := trip_seven_le_log_2000
  set P_h := ⌊(T : ℝ) ^ (1 / 7 : ℝ)⌋₊
  set K_max := ⌊Real.log (T : ℝ) / Real.log (2000 : ℝ)⌋₊ + 1
  set a : ℕ → ℕ := fun k => max 2000 ⌊(T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))⌋₊
  set b : ℕ → ℕ := fun k => ⌊(T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊
  have hcover : (Finset.Ioc 2000 P_h).filter Nat.Prime ⊆
      (Finset.Icc 6 K_max).biUnion (fun k => (Finset.Ioc (a k) (b k)).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp2000, hpPh⟩, hprime⟩ := hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog2000_lt : Real.log (2000 : ℝ) < Real.log (p : ℝ) :=
      Real.log_lt_log (by norm_num) (by exact_mod_cast hp2000)
    have hp_le_rpow : (p : ℝ) ≤ (T : ℝ) ^ (1 / 7 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hpPh
    have h7_le : (7 : ℝ) ≤ Real.log (T : ℝ) / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]
      have hlog_le := Real.log_le_log hp_pos hp_le_rpow
      rw [Real.log_rpow hT_pos] at hlog_le; linarith
    set q := ⌊Real.log (T : ℝ) / Real.log (p : ℝ)⌋₊
    have hq7 : 7 ≤ q := (Nat.le_floor_iff (by positivity)).mpr h7_le
    set k := q - 1
    have hk6 : 6 ≤ k := by omega
    have hk_le : k ≤ K_max := by
      have hdiv_lt : Real.log (T : ℝ) / Real.log (p : ℝ) ≤ Real.log (T : ℝ) / Real.log (2000 : ℝ) :=
        div_le_div_of_nonneg_left hlogT_pos.le (by linarith) hlog2000_lt.le
      have hq_le : q ≤ ⌊Real.log (T : ℝ) / Real.log (2000 : ℝ)⌋₊ := Nat.floor_mono hdiv_lt
      omega
    have hk1_eq : k + 1 = q := by omega
    have hpb : p ≤ b k := by
      dsimp only [b]; rw [Nat.le_floor_iff (by positivity)]
      have hq_le : (q : ℝ) ≤ Real.log (T : ℝ) / Real.log (p : ℝ) := Nat.floor_le (by positivity)
      rw [← hk1_eq, le_div_iff₀ hlogp_pos] at hq_le
      have hlog_le : Real.log (p : ℝ) ≤ Real.log ((T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [Real.log_rpow hT_pos, one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      exact (Real.log_le_log_iff hp_pos (by positivity)).mp hlog_le
    have hap : a k < p := by
      dsimp only [a]; rw [max_lt_iff]; refine ⟨hp2000, ?_⟩
      have hlt : Real.log (T : ℝ) / Real.log (p : ℝ) < ((k + 2 : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one (Real.log (T : ℝ) / Real.log (p : ℝ))
        have h2 : (q : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by
          have : q + 1 = k + 2 := by omega
          exact_mod_cast this
        linarith
      rw [div_lt_iff₀ hlogp_pos] at hlt
      have hlog_lt : Real.log ((T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))) < Real.log (p : ℝ) := by
        rw [Real.log_rpow hT_pos, one_div_mul_eq_div, div_lt_iff₀ (by positivity)]; linarith
      have hrpow_lt : (T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ)) < (p : ℝ) :=
        (Real.log_lt_log_iff (by positivity) hp_pos).mp hlog_lt
      have hfl_le : (⌊(T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ))⌋₊ : ℝ) ≤ (T : ℝ) ^ (1 / ((k + 2 : ℕ) : ℝ)) :=
        Nat.floor_le (by positivity)
      exact_mod_cast lt_of_le_of_lt hfl_le hrpow_lt
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨k, ⟨hk6, hk_le⟩, ⟨hap, hpb⟩, hprime⟩
  have hshell : ∀ k ∈ Finset.Icc 6 K_max,
      ∑ p ∈ (Finset.Ioc (a k) (b k)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (T : ℝ) * ((20 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
          26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) := by
    intro k hk
    have hk6 : 6 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hempty : b k ≤ a k
    · have h0 : Finset.Ioc (a k) (b k) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [h0, Finset.filter_empty, Finset.sum_empty]; positivity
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
    have hbk_le_rpow : (b k : ℝ) ≤ (T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := Nat.floor_le (by positivity)
    have hbk_pow_le_T : (b k : ℝ) ^ (k + 1) ≤ (T : ℝ) := by
      have h1 := pow_le_pow_left₀ hb_pos.le hbk_le_rpow (k + 1)
      have h2 : ((T : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (T : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        rw [one_div_mul_cancel (by positivity), Real.rpow_one]
      linarith
    have hlogb_le : Real.log (b k : ℝ) ≤ Real.log (T : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log hb_pos hbk_le_rpow
      rwa [Real.log_rpow hT_pos, one_div_mul_eq_div] at h1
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
    have hmert_k : Real.log (Real.log (b k : ℝ) / Real.log (a k : ℝ)) + 15 / Real.log (a k : ℝ) ≤
        (1 / 7 : ℝ) + 1 / 7000 + 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
      have hratio : Real.log (b k : ℝ) / Real.log (a k : ℝ) ≤
          (7001 / 7000 : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hloga_pos]
        have h1 : Real.log (T : ℝ) / ((k + 1 : ℕ) : ℝ) =
            (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          field_simp
        rw [h1] at hlogb_le
        have h2 := mul_le_mul_of_nonneg_right hlogT_div_le (by positivity : 0 ≤ ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
        linarith
      have hlog_rat : Real.log (Real.log (b k : ℝ) / Real.log (a k : ℝ)) ≤ 1 / 7 + 1 / 7000 := by
        have h1 := Real.log_le_log (div_pos (by linarith) hloga_pos) hratio
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        have h2 : Real.log (7001 / 7000 : ℝ) ≤ 1 / 7000 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7001 / 7000)]
        have h3 : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 / 7 := by
          have hle1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
          have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          have hk7 : (7 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ k + 1)
          have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hk7
          linarith
        linarith
      have h15 : 15 / Real.log (a k : ℝ) ≤ 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
        have h1 : (7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤ Real.log (a k : ℝ) := by
          linarith
        have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) (by positivity) h1
        have h3 : 15 / ((7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ))) =
            (15 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by field_simp
        have h4 : (15 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) ≤
            16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogT_pos.le
          have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
          nlinarith
        linarith
      linarith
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
          have h2 := mul_le_mul_of_nonneg_right h40 (Real.sqrt_nonneg (b k : ℝ))
          rw [Real.mul_self_sqrt hb_pos.le] at h2
          rw [pow_succ']
          have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hb_pos.le k)
          linarith
        linarith
      have hlog_term : (4 * (b k : ℝ) / Real.log (b k : ℝ)) * (b k : ℝ) ^ k ≤
          5 * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
        have heq : (4 * (b k : ℝ) / Real.log (b k : ℝ)) * (b k : ℝ) ^ k =
            4 * (b k : ℝ) ^ (k + 1) / Real.log (b k : ℝ) := by rw [pow_succ']; ring
        rw [heq]
        have h1 : 4 * (b k : ℝ) ^ (k + 1) / Real.log (b k : ℝ) ≤ 4 * (T : ℝ) / Real.log (a k : ℝ) :=
          div_le_div₀ (by positivity) (by linarith) hloga_pos hlogb_ge_a
        have h2 : (7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤ Real.log (a k : ℝ) := by
          linarith
        have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (T : ℝ)) (by positivity) h2
        have h4 : 4 * (T : ℝ) / ((7000 / 7001 : ℝ) * (Real.log (T : ℝ) / ((k + 2 : ℕ) : ℝ))) =
            (4 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by field_simp
        have h5 : (4 * 7001 / 7000 : ℝ) * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) ≤
            5 * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogT_pos.le
          have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (T : ℝ) := by positivity
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hb_pos.le k)
      rw [add_mul] at hmul
      have hrew : (T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) =
          2 * ((T : ℝ) / 40 + 5 * ((k + 2 : ℕ) : ℝ) * (T : ℝ) / Real.log (T : ℝ)) := by ring
      linarith
    set Sk := (Finset.Ioc (a k) (b k)).filter Nat.Prime
    have hpt_k : ∀ p ∈ Sk, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (501 / 1000 : ℝ) ^ k * ((T : ℝ) / (p : ℝ)) +
        2 * (501 / 1000 : ℝ) ^ k * ((b k : ℝ) ^ k) := by
      intro p hp
      simp only [Sk, Finset.mem_filter, Finset.mem_Ioc] at hp
      obtain ⟨⟨hap, hpb⟩, hprime⟩ := hp
      have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hprime h; omega
      have hbd := trip_card_badFactorSet_hensel (T := T) hprime (by omega) hpQ hr1 (by omega) i k
      have hpow_le : (p : ℝ) ^ k ≤ (b k : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpb) k
      have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ 2 * (501 / 1000 : ℝ) ^ k)
      linarith
    calc ∑ p ∈ Sk, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ)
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
          (501 / 1000 : ℝ) ^ k * ((T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mertens_second_upper (by omega) hab.le) (by positivity))
            (mul_le_mul_of_nonneg_left hrem_k (by positivity))
      _ ≤ (501 / 1000 : ℝ) ^ k * (T : ℝ) *
            ((1 / 7 : ℝ) + 1 / 7000 + 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) +
          (501 / 1000 : ℝ) ^ k * ((T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ))) := by
          gcongr
      _ ≤ (T : ℝ) * ((20 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
            26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) := by
          have hnn : 0 ≤ (501 / 1000 : ℝ) ^ k * (T : ℝ) := by positivity
          have hlhs : (501 / 1000 : ℝ) ^ k * (T : ℝ) *
              ((1 / 7 : ℝ) + 1 / 7000 + 16 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) +
              (501 / 1000 : ℝ) ^ k * ((T : ℝ) * (1 / 20 + 10 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ))) =
              ((501 / 1000 : ℝ) ^ k * (T : ℝ)) *
                ((1 / 7 + 1 / 7000 + 1 / 20 : ℝ) + 26 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) := by ring
          have hrhs : (T : ℝ) * ((20 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
              26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) =
              ((501 / 1000 : ℝ) ^ k * (T : ℝ)) *
                ((20 / 100 : ℝ) + 26 * ((k + 2 : ℕ) : ℝ) / Real.log (T : ℝ)) := by ring
          rw [hlhs, hrhs]; apply mul_le_mul_of_nonneg_left _ hnn; norm_num
  have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := by
    intro s t f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hx]
      have hunion : ∑ y ∈ t x ∪ s.biUnion t, f y ≤ ∑ y ∈ t x, f y + ∑ y ∈ s.biUnion t, f y := by
        have h := Finset.sum_union_inter (s₁ := t x) (s₂ := s.biUnion t) (f := f)
        have hinter : 0 ≤ ∑ y ∈ t x ∩ s.biUnion t, f y := Finset.sum_nonneg fun y _ => hf y
        linarith
      linarith
  have hsum_main : ∑ k ∈ Finset.Icc 6 K_max, (501 / 1000 : ℝ) ^ k ≤ 32 / 1000 := by
    calc ∑ k ∈ Finset.Icc 6 K_max, (501 / 1000 : ℝ) ^ k
        ≤ (501 / 1000 : ℝ) ^ 6 / (1 - 501 / 1000) :=
          trip_sum_Icc_pow_le (by norm_num) (by norm_num) 6 K_max
      _ ≤ 32 / 1000 := by norm_num
  have hsum_err : ∑ k ∈ Finset.Icc 6 K_max, ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k ≤ 10 := by
    calc ∑ k ∈ Finset.Icc 6 K_max, ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.Icc 6 K_max, 2 * (4 / 5 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => trip_linear_mul_half_pow_le k
      _ = 2 * ∑ k ∈ Finset.Icc 6 K_max, (4 / 5 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((4 / 5 : ℝ) ^ 6 / (1 - 4 / 5)) :=
          mul_le_mul_of_nonneg_left (trip_sum_Icc_pow_le (by norm_num) (by norm_num) 6 K_max) (by norm_num)
      _ ≤ 10 := by norm_num
  calc ∑ p ∈ (Finset.Ioc 2000 P_h).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 6 K_max).biUnion (fun k => (Finset.Ioc (a k) (b k)).filter Nat.Prime),
          ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.Icc 6 K_max,
          ∑ p ∈ (Finset.Ioc (a k) (b k)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) :=
        hbiUnion_le _ _ _ (fun _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.Icc 6 K_max,
          (T : ℝ) * ((20 / 100 : ℝ) * (501 / 1000 : ℝ) ^ k +
            26 * ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k / Real.log (T : ℝ)) :=
        Finset.sum_le_sum hshell
    _ = (T : ℝ) * ((20 / 100 : ℝ) * (∑ k ∈ Finset.Icc 6 K_max, (501 / 1000 : ℝ) ^ k) +
          (26 / Real.log (T : ℝ)) *
            (∑ k ∈ Finset.Icc 6 K_max, ((k + 2 : ℕ) : ℝ) * (501 / 1000 : ℝ) ^ k)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ (T : ℝ) * ((20 / 100 : ℝ) * (32 / 1000) + (26 / Real.log (T : ℝ)) * 10) := by gcongr
    _ ≤ (8 / 1000 : ℝ) * (T : ℝ) := by
        have h1 : (26 / Real.log (T : ℝ)) * 10 ≤ 260 / 300000 := by
          have h2 : 260 / Real.log (T : ℝ) ≤ 260 / 300000 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogT
          have h3 : (26 / Real.log (T : ℝ)) * 10 = 260 / Real.log (T : ℝ) := by ring
          linarith
        nlinarith

@[category API, AMS 11]
private lemma trip_eventually_log_pow_lt_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ T : ℕ in Filter.atTop, C * (Real.log (T : ℝ)) ^ k < (T : ℝ) ^ ε := by
  set δ : ℝ := ε / ((k + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  set C' : ℝ := max 1 (|C| / δ ^ k + 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set T₀ : ℕ := ⌈C' ^ (1 / δ)⌉₊ + 2
  rw [Filter.eventually_atTop]
  refine ⟨T₀, fun T hT => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
  have hlog_le : Real.log (T : ℝ) ≤ (T : ℝ) ^ δ / δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos δ)
    rw [Real.log_rpow hT_pos] at h1; rw [le_div_iff₀ hδ]; linarith
  have hpow_le : (Real.log (T : ℝ)) ^ k ≤ (T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k := by
    calc (Real.log (T : ℝ)) ^ k ≤ ((T : ℝ) ^ δ / δ) ^ k := pow_le_pow_left₀ hlogT_nn hlog_le k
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
    rw [← Real.rpow_add hT_pos]; congr 1; dsimp only [δ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk1]
  have hC_pow : C * (Real.log (T : ℝ)) ^ k ≤ |C| * ((T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hlogT_nn k)).trans
      (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg C))
  have habs_lt : |C| / δ ^ k < (T : ℝ) ^ δ := by
    have : |C| / δ ^ k + 1 ≤ C' := le_max_right _ _; linarith
  have hmul2 := mul_lt_mul_of_pos_right habs_lt (Real.rpow_pos_of_pos hT_pos ((k : ℝ) * δ))
  have heq1 : |C| * ((T : ℝ) ^ ((k : ℝ) * δ) / δ ^ k) = (|C| / δ ^ k) * (T : ℝ) ^ ((k : ℝ) * δ) := by ring
  rw [hsplit]; linarith

@[category API, AMS 11]
private lemma trip_eventually_le_log (C : ℝ) :
    ∀ᶠ T : ℕ in Filter.atTop, C ≤ Real.log (T : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp C⌉₊ + 1, fun T hT => ?_⟩
  have h1 : Real.exp C ≤ (T : ℝ) := by
    have h2 : Real.exp C ≤ (⌈Real.exp C⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp C⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hlog := Real.log_le_log (Real.exp_pos C) h1
  rwa [Real.log_exp] at hlog

/-- Weighted Fourier/Weyl range sum bound for a single factor `i : Fin 6` over primes
`p ∈ (a, b]` satisfying a predicate `P_pred` whose reciprocal sum obeys a Mertens bound with
weight `W` and error constant `C_m`. -/
@[category API, AMS 11]
private lemma trip_fourier_range_sum_le {M : ℕ}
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
    {Q₀ r₀ P₀ T a b D : ℕ} (hP₀ : 2000 ≤ P₀) (hr1 : 1 ≤ r₀) (hT : 2 ≤ T)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ P₀)
    (ha_big : max M P₀ ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hD : 2 ≤ D)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 D) (i : Fin 6)
    (P_pred : ℕ → Prop) [DecidablePred P_pred] {W C_m : ℝ}
    (hmert : ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ P_pred p), (1 : ℝ) / (p : ℝ) ≤
      W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) :
    ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ P_pred p),
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      ((102 / 199 : ℝ) ^ S.card) * (T : ℝ) *
        (W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) +
      ((102 / 199 : ℝ) ^ S.card) * (b : ℝ) +
      ((4 * (M : ℝ)) ^ S.card) *
        ((if 1 ∈ S then (b : ℝ) ^ 2 else 0) +
          6 * (T : ℝ) / Real.sqrt (a : ℝ) +
          2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
          2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  set Pset := (Finset.Ioc a b).filter (fun p => p.Prime ∧ P_pred p)
  set R_const : ℝ :=
    (if 1 ∈ S then (b : ℝ) else 0) +
    2 * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
    2 * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))
  have hR_nn : 0 ≤ R_const := by
    dsimp only [R_const]
    have : 0 ≤ (if 1 ∈ S then (b : ℝ) else 0) := by split_ifs <;> positivity
    positivity
  have hpt : ∀ p ∈ Pset, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
      ((102 / 199 : ℝ) ^ S.card) * ((T : ℝ) / (p : ℝ) + 1) +
      ((4 * (M : ℝ)) ^ S.card) * (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
    intro p hpP
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hpP
    obtain ⟨⟨hap, hpb⟩, hp, _⟩ := hpP
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp h; omega
    rcases trip_factor_ap_quad_param (T := T) hp (by omega) hpQ hr1 (by omega) i with
      hempty | ⟨B, C, F, hA, hB, hF, hcard⟩
    · have : tripBadFactorSet Q₀ r₀ T i p = ∅ := hempty
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    · set L := T / p + 1
      have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
      have hcard1 := hcard S (fun j hj => (Finset.mem_Icc.mp (hS_sub hj)).1)
      have hcard2 := hM_spec hp (by omega) hD hL1 S hS_sub hA hB F hF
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
      have hL_le_2Ta : (L : ℝ) ≤ 2 * (T : ℝ) / (a : ℝ) :=
        hL_le_2Tp.trans (div_le_div_of_nonneg_left (by positivity) ha_pos ha_le_p)
      have hlog_bd : Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2 ≤ (D : ℝ) * Real.log (T : ℝ) + 2 := by
        rw [Nat.cast_pow, Real.log_pow]
        have h1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
        have h2 : Real.log (p : ℝ) ≤ Real.log (T : ℝ) := Real.log_le_log hp_pos hp_le_T
        have h3 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
        nlinarith
      have hsqrt_split : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
          Real.sqrt (u + v + w) ≤ Real.sqrt u + Real.sqrt v + Real.sqrt w := by
        intro u v w hu hv hw
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        have hsu := Real.mul_self_sqrt hu; have hsv := Real.mul_self_sqrt hv
        have hsw := Real.mul_self_sqrt hw
        have : 0 ≤ Real.sqrt u * Real.sqrt v := by positivity
        have : 0 ≤ Real.sqrt u * Real.sqrt w := by positivity
        have : 0 ≤ Real.sqrt v * Real.sqrt w := by positivity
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
            2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) =
            2 * (L : ℝ) ^ 2 / (p : ℝ) +
            2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) +
            2 * ((p ^ (D - 1) : ℕ) : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) := by ring
        rw [hrew]
        refine (hsqrt_split _ _ _ (by positivity) (by positivity) (by positivity)).trans ?_
        have hs1 : Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ)) ≤
            3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          have hL2 := pow_le_pow_left₀ (by positivity) hL_le_2Tp 2
          have h1 : 2 * (L : ℝ) ^ 2 / (p : ℝ) ≤ 2 * (2 * (T : ℝ) / (p : ℝ)) ^ 2 / (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hp_pos.le
          have h2 : 2 * (2 * (T : ℝ) / (p : ℝ)) ^ 2 / (p : ℝ) = 8 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by ring
          have h3 : (3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 =
              9 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
          have hnn : 0 ≤ (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) := by positivity
          linarith [show 8 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) = 8 * ((T : ℝ) ^ 2 / ((p : ℝ) ^ 3)) by ring,
            show 9 * (T : ℝ) ^ 2 / ((p : ℝ) ^ 3) = 9 * ((T : ℝ) ^ 2 / ((p : ℝ) ^ 3)) by ring]
        have hs2 : Real.sqrt (2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2)) ≤
            2 * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
          have h1 : 2 * (L : ℝ) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2) ≤
              4 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
            have hmul := mul_le_mul hL_le_2Ta hlog_bd hlog_nn (by positivity)
            linarith [show 2 * (2 * (T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
                4 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) by ring]
          calc Real.sqrt _ ≤ Real.sqrt (4 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) :=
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
          calc Real.sqrt _ ≤ Real.sqrt (4 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) :=
                Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        linarith
      have hif_le : (if 1 ∈ S then (p : ℝ) / 2 else 0) ≤ (if 1 ∈ S then (b : ℝ) else 0) := by
        split_ifs <;> linarith
      have hcard_comb := (Nat.cast_le.mpr hcard1).trans hcard2
      have h1 := mul_le_mul_of_nonneg_left hLR (by positivity : (0 : ℝ) ≤ (102 / 199 : ℝ) ^ S.card)
      have h2 : ((4 * (M : ℝ)) ^ S.card) *
          ((if 1 ∈ S then (p : ℝ) / 2 else 0) +
            Real.sqrt (2 * (L : ℝ) ^ 2 / (p : ℝ) +
              2 * ((L : ℝ) + ((p ^ (D - 1) : ℕ) : ℝ)) * (Real.log ((p ^ (D - 1) : ℕ) : ℝ) + 2))) ≤
          ((4 * (M : ℝ)) ^ S.card) * (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [R_const]; linarith
      linarith
  have hPset_card : (Pset.card : ℝ) ≤ (b : ℝ) := by
    have h1 : Pset.card ≤ b := by
      calc Pset.card ≤ (Finset.Ioc a b).card := Finset.card_filter_le _ _
        _ = b - a := Nat.card_Ioc a b
        _ ≤ b := Nat.sub_le b a
    exact_mod_cast h1
  have hsum_inv : ∑ p ∈ Pset, ((T : ℝ) / (p : ℝ) + 1) ≤
      (T : ℝ) * (W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) + (b : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmert' : ∑ p ∈ Pset, (T : ℝ) / (p : ℝ) ≤
        (T : ℝ) * (W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) := by
      calc ∑ p ∈ Pset, (T : ℝ) / (p : ℝ)
          = (T : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmert hT_pos.le
    linarith
  have hsum_err : ∑ p ∈ Pset, (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤
      (b : ℝ) * R_const + 6 * (T : ℝ) / Real.sqrt (a : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right hPset_card hR_nn
    have h2 : ∑ p ∈ Pset, 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        6 * (T : ℝ) / Real.sqrt (a : ℝ) := by
      calc ∑ p ∈ Pset, 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))
          = (3 * (T : ℝ)) * ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (3 * (T : ℝ)) * ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (3 * (T : ℝ)) * (2 / Real.sqrt (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (trip_sum_inv_mul_sqrt_Ioc_le (by omega)) (by positivity)
        _ = 6 * (T : ℝ) / Real.sqrt (a : ℝ) := by ring
    linarith
  calc ∑ p ∈ Pset, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ Pset, (((102 / 199 : ℝ) ^ S.card) * ((T : ℝ) / (p : ℝ) + 1) +
          ((4 * (M : ℝ)) ^ S.card) * (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) :=
        Finset.sum_le_sum hpt
    _ = ((102 / 199 : ℝ) ^ S.card) * (∑ p ∈ Pset, ((T : ℝ) / (p : ℝ) + 1)) +
        ((4 * (M : ℝ)) ^ S.card) * (∑ p ∈ Pset, (R_const + 3 * (T : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((102 / 199 : ℝ) ^ S.card) *
          ((T : ℝ) * (W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) + (b : ℝ)) +
        ((4 * (M : ℝ)) ^ S.card) * ((b : ℝ) * R_const + 6 * (T : ℝ) / Real.sqrt (a : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
          (mul_le_mul_of_nonneg_left hsum_err (by positivity))
    _ = _ := by dsimp only [R_const]; split_ifs <;> ring

@[category API, AMS 11]
private lemma trip_fourier_window_ht5 {a b T D : ℕ} {α β cW mS η : ℝ}
    (hcW_pos : 0 < cW) (hmS_nn : 0 ≤ mS) (hη_pos : 0 < η)
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hlogT_100 : (100 : ℝ) ≤ Real.log (T : ℝ))
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hb_pos : (0 : ℝ) < (b : ℝ))
    (h_alo : (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 ≤ (a : ℝ))
    (h_bhi : (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (h_ba : (20 * (mS + 1) / (cW * η)) ^ 2 * ((D : ℝ) + 2) * Real.log (T : ℝ) <
      (T : ℝ) ^ (1 + α - 2 * β)) :
    mS * (2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) ≤
      cW * (η / 10) * (T : ℝ) := by
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hsq_le : (b : ℝ) ^ 2 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
      (cW * η / (20 * (mS + 1))) ^ 2 * (T : ℝ) ^ 2 := by
    have hb2 : (b : ℝ) ^ 2 ≤ (T : ℝ) ^ (2 * β) / (Real.log (T : ℝ)) ^ 8 := by
      have h1 := pow_le_pow_left₀ hb_pos.le h_bhi 2
      rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ β), ← Real.rpow_mul hT_pos.le] at h1
      have heq1 : β * (2 : ℕ) = 2 * β := by push_cast; ring
      have heq2 : ((Real.log (T : ℝ)) ^ 4) ^ 2 = (Real.log (T : ℝ)) ^ 8 := by ring
      rwa [heq1, heq2] at h1
    have ha_inv : (T : ℝ) / (a : ℝ) ≤ (T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5 := by
      have h1 := div_le_div_of_nonneg_left hT_pos.le (by positivity) h_alo
      have h2 : (T : ℝ) / ((T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5) =
          (T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5 := by
        rw [div_div_eq_mul_div, mul_div_right_comm, Real.rpow_sub hT_pos, Real.rpow_one]
      linarith
    have hDlog : (D : ℝ) * Real.log (T : ℝ) + 2 ≤ ((D : ℝ) + 2) * Real.log (T : ℝ) := by
      linarith [show ((D : ℝ) + 2) * Real.log (T : ℝ) = (D : ℝ) * Real.log (T : ℝ) + 2 * Real.log (T : ℝ) by ring]
    have hmul := mul_le_mul hb2 (mul_le_mul ha_inv hDlog (by positivity) (by positivity))
      (by positivity) (by positivity)
    have hsimp : ((T : ℝ) ^ (2 * β) / (Real.log (T : ℝ)) ^ 8) *
        (((T : ℝ) ^ (1 - α) * (Real.log (T : ℝ)) ^ 5) * (((D : ℝ) + 2) * Real.log (T : ℝ))) =
        ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 := by
      have hrpow : (T : ℝ) ^ (2 * β) * (T : ℝ) ^ (1 - α) = (T : ℝ) ^ (1 + 2 * β - α) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      have hne : Real.log (T : ℝ) ≠ 0 := hlogT_pos.ne'
      calc _ = ((D : ℝ) + 2) * ((T : ℝ) ^ (2 * β) * (T : ℝ) ^ (1 - α)) *
            ((Real.log (T : ℝ)) ^ 6 / (Real.log (T : ℝ)) ^ 8) := by ring
        _ = _ := by rw [hrpow]; field_simp [hne]
    have hpow_comb : (T : ℝ) ^ (1 + 2 * β - α) * (T : ℝ) ^ (1 + α - 2 * β) = (T : ℝ) ^ 2 := by
      rw [← Real.rpow_add hT_pos, show (1 + 2 * β - α) + (1 + α - 2 * β) = (2 : ℕ) by push_cast; ring,
        Real.rpow_natCast]
    have hdom : ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 ≤
        (cW * η / (20 * (mS + 1))) ^ 2 * (T : ℝ) ^ 2 := by
      have hlog1 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
      have h1 : ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / (Real.log (T : ℝ)) ^ 2 ≤
          ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) := by
        calc _ ≤ ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog1
          _ = _ := div_one _
      have hba' : ((20 * (mS + 1) / (cW * η)) ^ 2 * ((D : ℝ) + 2)) ≤ (T : ℝ) ^ (1 + α - 2 * β) := by
        have h2' := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Real.log (T : ℝ))
          (by positivity : 0 ≤ (20 * (mS + 1) / (cW * η)) ^ 2 * ((D : ℝ) + 2))
        linarith
      have h2 := mul_le_mul_of_nonneg_right hba' (Real.rpow_pos_of_pos hT_pos (1 + 2 * β - α)).le
      rw [mul_comm ((T : ℝ) ^ (1 + α - 2 * β)), hpow_comb] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (cW * η / (20 * (mS + 1))) ^ 2)
      have hcancel : (cW * η / (20 * (mS + 1))) ^ 2 *
          ((20 * (mS + 1) / (cW * η)) ^ 2 * ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α)) =
          ((D : ℝ) + 2) * (T : ℝ) ^ (1 + 2 * β - α) := by
        have hcne : cW * η ≠ 0 := by positivity
        have hmne : 20 * (mS + 1) ≠ 0 := by positivity
        field_simp [hcne, hmne]
      linarith
    linarith
  have hsqrt_le : (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) ≤
      (cW * η / (20 * (mS + 1))) * (T : ℝ) := by
    have hlhs : (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
        Real.sqrt ((b : ℝ) ^ 2 * ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
      rw [Real.sqrt_mul (sq_nonneg (b : ℝ)), Real.sqrt_sq hb_pos.le]
    rw [hlhs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rwa [mul_pow]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)) hmS_nn
  have hratio : mS * (2 * (cW * η / (20 * (mS + 1)))) ≤ cW * (η / 10) := by
    have h1 : mS / (mS + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : mS * (2 * (cW * η / (20 * (mS + 1)))) = (mS / (mS + 1)) * (cW * (η / 10)) := by
      have : mS + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ cW * (η / 10))
    linarith
  have h4 := mul_le_mul_of_nonneg_right hratio hT_pos.le
  linarith [show mS * (2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) =
      mS * (2 * ((b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)))) by ring,
    show mS * (2 * ((cW * η / (20 * (mS + 1))) * (T : ℝ))) =
      mS * (2 * (cW * η / (20 * (mS + 1)))) * (T : ℝ) by ring]

@[category API, AMS 11]
private lemma trip_fourier_window_ht6 {b T D : ℕ} {β cW mS η : ℝ}
    (hD : 2 ≤ D) (hD_exp : ((D + 1 : ℕ) : ℝ) * β ≤ 2)
    (hcW_pos : 0 < cW) (hmS_nn : 0 ≤ mS) (hη_pos : 0 < η)
    (hT2 : 2 ≤ T) (hlogT_100 : (100 : ℝ) ≤ Real.log (T : ℝ))
    (hb_pos : (0 : ℝ) < (b : ℝ))
    (h_bhi : (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (h_log_D : (100 * (mS + 1) * ((D : ℝ) + 2) / (cW * η)) ^ 2 ≤ Real.log (T : ℝ)) :
    mS * (2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) ≤
      cW * (η / 10) * (T : ℝ) := by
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
      (cW * η / (20 * (mS + 1))) ^ 2 * (T : ℝ) ^ 2 := by
    have h1 : (b : ℝ) ^ 2 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
        (b : ℝ) ^ (D + 1) * ((D : ℝ) * Real.log (T : ℝ) + 2) := by rw [← mul_assoc, hbd_pow]
    rw [h1]
    have h2 := mul_le_mul hbD1 hDlog (by positivity) (by positivity)
    have h3 : ((T : ℝ) ^ 2 / (Real.log (T : ℝ)) ^ 4) * (((D : ℝ) + 2) * Real.log (T : ℝ)) =
        (((D : ℝ) + 2) / (Real.log (T : ℝ)) ^ 3) * (T : ℝ) ^ 2 := by
      have hne : Real.log (T : ℝ) ≠ 0 := hlogT_pos.ne'; field_simp [hne]
    have h4 : ((D : ℝ) + 2) / (Real.log (T : ℝ)) ^ 3 ≤ (cW * η / (20 * (mS + 1))) ^ 2 := by
      have h5 : ((D : ℝ) + 2) / (Real.log (T : ℝ)) ^ 3 ≤ ((D : ℝ) + 2) / Real.log (T : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hlogT_pos
        calc Real.log (T : ℝ) = (Real.log (T : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (T : ℝ)) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : ((D : ℝ) + 2) / Real.log (T : ℝ) ≤ (cW * η / (20 * (mS + 1))) ^ 2 := by
        rw [div_le_iff₀ hlogT_pos]
        have hsub : (20 * (mS + 1) * ((D : ℝ) + 2) / (cW * η)) ^ 2 ≤ Real.log (T : ℝ) := by
          have hle : 20 * (mS + 1) * ((D : ℝ) + 2) / (cW * η) ≤
              100 * (mS + 1) * ((D : ℝ) + 2) / (cW * η) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hnn : 0 ≤ (mS + 1) * ((D : ℝ) + 2) := by positivity
            linarith [show 20 * (mS + 1) * ((D : ℝ) + 2) = 20 * ((mS + 1) * ((D : ℝ) + 2)) by ring,
              show 100 * (mS + 1) * ((D : ℝ) + 2) = 100 * ((mS + 1) * ((D : ℝ) + 2)) by ring]
          exact (pow_le_pow_left₀ (by positivity) hle 2).trans h_log_D
        have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (cW * η / (20 * (mS + 1))) ^ 2)
        have hcancel : (cW * η / (20 * (mS + 1))) ^ 2 *
            (20 * (mS + 1) * ((D : ℝ) + 2) / (cW * η)) ^ 2 = ((D : ℝ) + 2) ^ 2 := by
          have hcne : cW * η ≠ 0 := by positivity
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
      (cW * η / (20 * (mS + 1))) * (T : ℝ) := by
    have hlhs : (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)) =
        Real.sqrt ((b : ℝ) ^ 2 * ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
      rw [Real.sqrt_mul (sq_nonneg (b : ℝ)), Real.sqrt_sq hb_pos.le]
    rw [hlhs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rwa [mul_pow]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)) hmS_nn
  have hratio : mS * (2 * (cW * η / (20 * (mS + 1)))) ≤ cW * (η / 10) := by
    have h1 : mS / (mS + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : mS * (2 * (cW * η / (20 * (mS + 1)))) = (mS / (mS + 1)) * (cW * (η / 10)) := by
      have : mS + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ cW * (η / 10))
    linarith
  have h4 := mul_le_mul_of_nonneg_right hratio hT_pos.le
  linarith [show mS * (2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) =
      mS * (2 * ((b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2)))) by ring,
    show mS * (2 * ((cW * η / (20 * (mS + 1))) * (T : ℝ))) =
      mS * (2 * (cW * η / (20 * (mS + 1)))) * (T : ℝ) by ring]

/-- Weighted pure real-analytic algebra for a Fourier/Weyl window bound (handles both full-prime
windows with `W = 1` and AP-restricted windows with `W = |R| / φ(q)`). -/
@[category API, AMS 11]
private lemma trip_fourier_window_algebra {a b T D : ℕ} {α β C_log cS mS W C_m : ℝ} {has1 : Bool}
    (hα : 0 < α) (hαβ : α < β) (hD : 2 ≤ D)
    (h1S : has1 = true → β ≤ 1 / 2)
    (hD_exp : ((D + 1 : ℕ) : ℝ) * β ≤ 2)
    (hcS_pos : 0 < cS) (hmS_nn : 0 ≤ mS) (hW_pos : 0 < W) (hCm_nn : 0 ≤ C_m)
    (hC : Real.log (β / ((999 / 1000 : ℝ) * α)) < C_log)
    (hT2 : 2 ≤ T) (ha2 : 2 ≤ a) (hab : a ≤ b)
    (h_alo : (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 ≤ (a : ℝ))
    (h_bhi : (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (h_log100 : (100 : ℝ) ≤ Real.log (T : ℝ))
    (h_log_a : (10000 / α) ^ 2 ≤ Real.log (T : ℝ))
    (h_log_Cm : 20 * (C_m + 1) / (W * α * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α)))) ≤ Real.log (T : ℝ))
    (h_log_m : mS * 10 / ((cS * W) * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α)))) ≤ Real.log (T : ℝ))
    (h_log_D : (100 * (mS + 1) * ((D : ℝ) + 2) /
        ((cS * W) * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))))) ^ 2 ≤ Real.log (T : ℝ))
    (h_bT : 10 / (W * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α)))) < (T : ℝ) ^ (1 - β))
    (h_sqa : (60 * (mS + 1) / ((cS * W) * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))))) ^ 2 *
        (Real.log (T : ℝ)) ^ 5 < (T : ℝ) ^ α)
    (h_ba : (20 * (mS + 1) / ((cS * W) * (C_log - Real.log (β / ((999 / 1000 : ℝ) * α))))) ^ 2 *
        ((D : ℝ) + 2) * Real.log (T : ℝ) < (T : ℝ) ^ (1 + α - 2 * β)) :
    cS * (T : ℝ) * (W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) +
      cS * (b : ℝ) +
      mS * ((if has1 = true then (b : ℝ) ^ 2 else 0) +
        6 * (T : ℝ) / Real.sqrt (a : ℝ) +
        2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
        2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) ≤
    (cS * W) * C_log * (T : ℝ) := by
  set cW : ℝ := cS * W
  set η : ℝ := C_log - Real.log (β / ((999 / 1000 : ℝ) * α))
  have hcW_pos : 0 < cW := mul_pos hcS_pos hW_pos
  have hη_pos : 0 < η := by linarith
  have hβ : 0 < β := hα.trans hαβ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hloga_ge : (999 / 1000 : ℝ) * α * Real.log (T : ℝ) ≤ Real.log (a : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h_alo
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hT_pos, Real.log_pow] at h1
    push_cast at h1
    have hloglog : Real.log (Real.log (T : ℝ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ)) := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogT_pos)
      rw [Real.log_sqrt hlogT_pos.le] at hsq; linarith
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
  have hlogb_le : Real.log (b : ℝ) ≤ β * Real.log (T : ℝ) := by
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have hb_le_rpow : (b : ℝ) ≤ (T : ℝ) ^ β := by
      calc (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4 := h_bhi
        _ ≤ (T : ℝ) ^ β / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ β := div_one _
    have h1 := Real.log_le_log hb_pos hb_le_rpow
    rwa [Real.log_rpow hT_pos] at h1
  -- Term 1
  have ht1 : W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ) ≤
      W * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) := by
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
    have hCm_bd : C_m / Real.log (a : ℝ) ≤ W * (η / 10) := by
      have hmul : 20 * (C_m + 1) / (W * η) ≤ α * Real.log (T : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at h_log_Cm
        linarith [show Real.log (T : ℝ) * (W * α * η) = α * Real.log (T : ℝ) * (W * η) by ring]
      have h1 : 10 * C_m / (W * η) ≤ (999 / 1000 : ℝ) * α * Real.log (T : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 999 / 1000)
        have h3 : 10 * C_m / (W * η) ≤ (999 / 1000 : ℝ) * (20 * (C_m + 1) / (W * η)) := by
          have hinv : (0 : ℝ) ≤ 1 / (W * η) := by positivity
          have h4 : 10 * C_m ≤ (999 / 1000 : ℝ) * (20 * (C_m + 1)) := by linarith
          have h5 := mul_le_mul_of_nonneg_right h4 hinv
          linarith [show 10 * C_m * (1 / (W * η)) = 10 * C_m / (W * η) by ring,
            show (999 / 1000 : ℝ) * (20 * (C_m + 1)) * (1 / (W * η)) =
              (999 / 1000 : ℝ) * (20 * (C_m + 1) / (W * η)) by ring]
        linarith [show (999 / 1000 : ℝ) * (α * Real.log (T : ℝ)) =
          (999 / 1000 : ℝ) * α * Real.log (T : ℝ) by ring]
      have h2 : 10 * C_m / (W * η) ≤ Real.log (a : ℝ) := h1.trans hloga_ge
      rw [div_le_iff₀ hloga_pos]
      rw [div_le_iff₀ (by positivity)] at h2
      linarith [show W * (η / 10) * Real.log (a : ℝ) = Real.log (a : ℝ) * (W * η) / 10 by ring]
    have hW_log := mul_le_mul_of_nonneg_left hlog_le hW_pos.le
    linarith [show W * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) =
      W * Real.log (β / ((999 / 1000 : ℝ) * α)) + W * (η / 10) by ring]
  -- Term 2
  have ht2 : cS * (b : ℝ) ≤ cW * (η / 10) * (T : ℝ) := by
    have hb_le_rpow : (b : ℝ) ≤ (T : ℝ) ^ β := by
      have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      calc (b : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4 := h_bhi
        _ ≤ (T : ℝ) ^ β / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ β := div_one _
    have h1 : (b : ℝ) ≤ W * (η / 10) * (T : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left h_bT.le (by positivity : 0 ≤ (T : ℝ) ^ β)
      rw [← Real.rpow_add hT_pos, show β + (1 - β) = 1 by ring, Real.rpow_one] at h2
      have h3 := (mul_le_mul_of_nonneg_right hb_le_rpow (by positivity : 0 ≤ 10 / (W * η))).trans h2
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ W * η / 10)
      have heq : (b : ℝ) * (10 / (W * η)) * (W * η / 10) = (b : ℝ) := by
        have : W * η ≠ 0 := by positivity
        field_simp [this]
      linarith [show (T : ℝ) * (W * η / 10) = W * (η / 10) * (T : ℝ) by ring]
    have hmul := mul_le_mul_of_nonneg_left h1 hcS_pos.le
    linarith [show cS * (W * (η / 10) * (T : ℝ)) = cW * (η / 10) * (T : ℝ) by dsimp only [cW]; ring]
  -- Term 3
  have ht3 : mS * (if has1 = true then (b : ℝ) ^ 2 else 0) ≤ cW * (η / 10) * (T : ℝ) := by
    cases has1 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; positivity
    | true =>
      simp only [↓reduceIte]
      have hβ2 : β ≤ 1 / 2 := h1S rfl
      have hb2 : (b : ℝ) ^ 2 ≤ (T : ℝ) / Real.log (T : ℝ) := by
        have h1' := pow_le_pow_left₀ hb_pos.le h_bhi 2
        rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ β), ← Real.rpow_mul hT_pos.le] at h1'
        have hT2b : (T : ℝ) ^ (β * (2 : ℕ)) ≤ (T : ℝ) := by
          calc (T : ℝ) ^ (β * (2 : ℕ)) ≤ (T : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T))
                  (by push_cast; linarith)
            _ = (T : ℝ) := Real.rpow_one _
        have hlog8 : Real.log (T : ℝ) ≤ ((Real.log (T : ℝ)) ^ 4) ^ 2 := by
          calc Real.log (T : ℝ) = (Real.log (T : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log (T : ℝ)) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
            _ = ((Real.log (T : ℝ)) ^ 4) ^ 2 := by ring
        exact h1'.trans (div_le_div₀ hT_pos.le hT2b hlogT_pos hlog8)
      have hdiv : mS / Real.log (T : ℝ) ≤ cW * (η / 10) := by
        rw [div_le_iff₀ hlogT_pos]
        rw [div_le_iff₀ (by positivity)] at h_log_m
        linarith [show cW * (η / 10) * Real.log (T : ℝ) = Real.log (T : ℝ) * (cW * η) / 10 by ring]
      calc mS * (b : ℝ) ^ 2 ≤ mS * ((T : ℝ) / Real.log (T : ℝ)) := mul_le_mul_of_nonneg_left hb2 hmS_nn
        _ = (mS / Real.log (T : ℝ)) * (T : ℝ) := by ring
        _ ≤ (cW * (η / 10)) * (T : ℝ) := mul_le_mul_of_nonneg_right hdiv hT_pos.le
  -- Term 4
  have ht4 : mS * (6 * (T : ℝ) / Real.sqrt (a : ℝ)) ≤ cW * (η / 10) * (T : ℝ) := by
    have hsq_ge : 60 * (mS + 1) / (cW * η) ≤ Real.sqrt (a : ℝ) := by
      rw [Real.le_sqrt (by positivity) ha_pos.le]
      have h1 : (60 * (mS + 1) / (cW * η)) ^ 2 ≤ (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 := by
        rw [le_div_iff₀ (by positivity)]; exact h_sqa.le
      linarith
    have hinv : 6 * mS / Real.sqrt (a : ℝ) ≤ cW * (η / 10) := by
      have hsq_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
      rw [div_le_iff₀ hsq_pos]
      have h1 : 60 * mS / (cW * η) ≤ Real.sqrt (a : ℝ) := by
        have : 60 * mS / (cW * η) ≤ 60 * (mS + 1) / (cW * η) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      rw [div_le_iff₀ (by positivity)] at h1
      linarith [show cW * (η / 10) * Real.sqrt (a : ℝ) = Real.sqrt (a : ℝ) * (cW * η) / 10 by ring]
    calc mS * (6 * (T : ℝ) / Real.sqrt (a : ℝ)) = (6 * mS / Real.sqrt (a : ℝ)) * (T : ℝ) := by ring
      _ ≤ (cW * (η / 10)) * (T : ℝ) := mul_le_mul_of_nonneg_right hinv hT_pos.le
  have ht5 := trip_fourier_window_ht5 hcW_pos hmS_nn hη_pos hT_pos h_log100 ha_pos hb_pos h_alo h_bhi h_ba
  have ht6 := trip_fourier_window_ht6 hD hD_exp hcW_pos hmS_nn hη_pos hT2 h_log100 hb_pos h_bhi h_log_D
  have hcomb : cS * (T : ℝ) *
        (W * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ)) ≤
      cW * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) := by
    have h1 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ cS * (T : ℝ))
    linarith [show cS * (T : ℝ) * (W * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10)) =
      cW * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) by dsimp only [cW]; ring]
  have hexpand : mS * ((if has1 = true then (b : ℝ) ^ 2 else 0) +
      6 * (T : ℝ) / Real.sqrt (a : ℝ) +
      2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2)) +
      2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) =
      mS * (if has1 = true then (b : ℝ) ^ 2 else 0) +
      mS * (6 * (T : ℝ) / Real.sqrt (a : ℝ)) +
      mS * (2 * (b : ℝ) * Real.sqrt ((T : ℝ) / (a : ℝ) * ((D : ℝ) * Real.log (T : ℝ) + 2))) +
      mS * (2 * (b : ℝ) * Real.sqrt ((b : ℝ) ^ (D - 1) * ((D : ℝ) * Real.log (T : ℝ) + 2))) := by
    ring
  have htarget : cW * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) +
      cW * (η / 10) * (T : ℝ) +
      (cW * (η / 10) * (T : ℝ) + cW * (η / 10) * (T : ℝ) +
        cW * (η / 10) * (T : ℝ) + cW * (η / 10) * (T : ℝ)) ≤
      cW * C_log * (T : ℝ) := by
    have hnn : 0 ≤ cW * (T : ℝ) * η := by positivity
    linarith [show cW * C_log * (T : ℝ) =
        cW * (T : ℝ) * Real.log (β / ((999 / 1000 : ℝ) * α)) + cW * (T : ℝ) * η by
      dsimp only [η]; ring,
      show cW * (T : ℝ) * (Real.log (β / ((999 / 1000 : ℝ) * α)) + η / 10) +
        cW * (η / 10) * (T : ℝ) +
        (cW * (η / 10) * (T : ℝ) + cW * (η / 10) * (T : ℝ) +
          cW * (η / 10) * (T : ℝ) + cW * (η / 10) * (T : ℝ)) =
        cW * (T : ℝ) * Real.log (β / ((999 / 1000 : ℝ) * α)) + (6 / 10 : ℝ) * (cW * (T : ℝ) * η) by ring]
  linarith

/-- Weighted asymptotic Fourier/Weyl window bound (handles both full-prime and AP-restricted windows). -/
@[category API, AMS 11]
private lemma trip_eventually_fourier_window {M Q₀ r₀ : ℕ} (hr1 : 1 ≤ r₀)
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
    {a b : ℕ → ℕ} {α β C_log W C_m : ℝ} {D : ℕ} {S : Finset ℕ}
    (P_pred : ℕ → Prop) [DecidablePred P_pred]
    (hW_pos : 0 < W) (hCm_nn : 0 ≤ C_m)
    (hmert : ∀ {A B : ℕ}, 2 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ P_pred p), (1 : ℝ) / (p : ℝ) ≤
        W * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C_m / Real.log (A : ℝ))
    (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hD : 2 ≤ D) (hS_sub : S ⊆ Finset.Icc 1 D)
    (h1S : 1 ∈ S → β ≤ 1 / 2)
    (hD_exp : ((D + 1 : ℕ) : ℝ) * β ≤ 2)
    (h2b : 2 * β < 1 + α)
    (hC : Real.log (β / ((999 / 1000 : ℝ) * α)) < C_log)
    (ha_lo : ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 ≤ (a T : ℝ))
    (hb_hi : ∀ᶠ T : ℕ in Filter.atTop, (b T : ℝ) ≤ (T : ℝ) ^ β / (Real.log (T : ℝ)) ^ 4)
    (hab : ∀ᶠ T : ℕ in Filter.atTop, a T ≤ b T)
    (i : Fin 6) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (a T) (b T)).filter (fun p => p.Prime ∧ P_pred p),
          ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ S.card) * W * C_log * (T : ℝ) := by
  set cS : ℝ := (102 / 199 : ℝ) ^ S.card
  set mS : ℝ := (4 * (M : ℝ)) ^ S.card
  set η : ℝ := C_log - Real.log (β / ((999 / 1000 : ℝ) * α))
  have hcS_pos : 0 < cS := by positivity
  have hmS_nn : 0 ≤ mS := by positivity
  have hη_pos : 0 < η := by linarith
  have hE_log : ∀ᶠ T : ℕ in Filter.atTop,
      max (100 : ℝ) (max ((10000 / α) ^ 2)
        (max (20 * (C_m + 1) / (W * α * η))
          (max (mS * 10 / ((cS * W) * η) + 1)
            ((100 * (mS + 1) * ((D : ℝ) + 2) / ((cS * W) * η)) ^ 2 + 1)))) ≤
      Real.log (T : ℝ) := trip_eventually_le_log _
  have hE_T2 : ∀ᶠ T : ℕ in Filter.atTop, 2 ≤ T := Filter.eventually_ge_atTop 2
  have hE_a_big : ∀ᶠ T : ℕ in Filter.atTop,
      (((max M 2000 : ℕ) : ℝ) + 1) * (Real.log (T : ℝ)) ^ 5 < (T : ℝ) ^ α :=
    trip_eventually_log_pow_lt_rpow 5 hα _
  have hE_b_T : ∀ᶠ T : ℕ in Filter.atTop,
      (10 / (W * η)) * (Real.log (T : ℝ)) ^ 0 < (T : ℝ) ^ (1 - β) :=
    trip_eventually_log_pow_lt_rpow 0 (by linarith) _
  have hE_sqrt_a : ∀ᶠ T : ℕ in Filter.atTop,
      (60 * (mS + 1) / ((cS * W) * η)) ^ 2 * (Real.log (T : ℝ)) ^ 5 < (T : ℝ) ^ α :=
    trip_eventually_log_pow_lt_rpow 5 hα _
  have hE_b_a : ∀ᶠ T : ℕ in Filter.atTop,
      ((20 * (mS + 1) / ((cS * W) * η)) ^ 2 * ((D : ℝ) + 2)) * (Real.log (T : ℝ)) ^ 1 <
        (T : ℝ) ^ (1 + α - 2 * β) :=
    trip_eventually_log_pow_lt_rpow 1 (by linarith) _
  filter_upwards [ha_lo, hb_hi, hab, hE_log, hE_T2, hE_a_big, hE_b_T, hE_sqrt_a, hE_b_a] with
    T h_alo h_bhi h_ab h_log hT2 h_abig h_bT h_sqa h_ba
  have hlogT_100 : (100 : ℝ) ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) h_log
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have ha_ge_max : max M 2000 ≤ a T := by
    have h1 : (((max M 2000 : ℕ) : ℝ) + 1) < (T : ℝ) ^ α / (Real.log (T : ℝ)) ^ 5 := by
      rw [lt_div_iff₀ (by positivity)]; exact h_abig
    exact_mod_cast (by linarith : ((max M 2000 : ℕ) : ℝ) ≤ (a T : ℝ))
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
  have ha2 : 2 ≤ a T := by
    have : 2000 ≤ a T := le_trans (le_max_right M 2000) ha_ge_max; omega
  have hmain := trip_fourier_range_sum_le hM_spec (P₀ := 2000) (le_refl 2000) hr1 hT2 hQdvd
    ha_ge_max h_ab hb_le_T hD S hS_sub i P_pred (hmert ha2 h_ab)
  have h_log_a : (10000 / α) ^ 2 ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h_log)
  have h_log_Cm : 20 * (C_m + 1) / (W * α * η) ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h_log))
  have h_log_m : mS * 10 / ((cS * W) * η) ≤ Real.log (T : ℝ) := by
    have := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h_log)))
    linarith
  have h_log_D : (100 * (mS + 1) * ((D : ℝ) + 2) / ((cS * W) * η)) ^ 2 ≤ Real.log (T : ℝ) := by
    have := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h_log)))
    linarith
  simp only [pow_zero, mul_one] at h_bT
  simp only [pow_one] at h_ba
  have halg := trip_fourier_window_algebra (has1 := decide (1 ∈ S)) (cS := cS) (mS := mS)
    (W := W) (C_m := C_m) hα hαβ hD (fun h => h1S (of_decide_eq_true h)) hD_exp
    hcS_pos hmS_nn hW_pos hCm_nn hC hT2 ha2 h_ab h_alo h_bhi hlogT_100
    h_log_a h_log_Cm h_log_m h_log_D h_bT h_sqa h_ba
  have hite : (if decide (1 ∈ S) = true then (b T : ℝ) ^ 2 else 0) =
      (if 1 ∈ S then (b T : ℝ) ^ 2 else 0) := by by_cases h1 : 1 ∈ S <;> simp [h1]
  rw [hite] at halg
  exact hmain.trans halg

/-- Asymptotic bound on the tiny strip `(P3 T, P3t T]` where `P3t T = ⌊√(40000 * Q₀ * T)⌋₊`. -/
@[category API, AMS 11]
private lemma trip_eventually_strip_window {Q₀ r₀ : ℕ} (hQ1 : 1 ≤ Q₀) (hr1 : 1 ≤ r₀)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000)
    (hP3_lo_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤
        (⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ))
    (hP3_2000 : ∀ᶠ T : ℕ in Filter.atTop,
      2000 ≤ ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊)
    (h33t_ev : ∀ᶠ T : ℕ in Filter.atTop,
      ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ ≤
        ⌊Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ))⌋₊)
    (i : Fin 6) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
          ⌊Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ))⌋₊).filter Nat.Prime,
          ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (1 / 1000 : ℝ) * (T : ℝ) := by
  filter_upwards [hP3_lo_ev, hP3_2000, h33t_ev,
    trip_eventually_le_log (max (10000000000 : ℝ) (100000 * Real.log (40000 * (Q₀ : ℝ)))),
    trip_eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 2)
      (10000 * Real.sqrt (40000 * (Q₀ : ℝ))),
    Filter.eventually_ge_atTop 2] with T hP3_lo hP3_ge h33t hlog hsq_dom hT2
  set P3T := ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  set P3tT := ⌊Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ))⌋₊
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT : (10000000000 : ℝ) ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlogQ : 100000 * Real.log (40000 * (Q₀ : ℝ)) ≤ Real.log (T : ℝ) := le_trans (le_max_right _ _) hlog
  have hP3_pos : (0 : ℝ) < (P3T : ℝ) := by exact_mod_cast (by omega : 0 < P3T)
  have hP3t_pos : (0 : ℝ) < (P3tT : ℝ) := by exact_mod_cast (by omega : 0 < P3tT)
  have hpt : ∀ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime,
      ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp.2 h; omega
    exact trip_card_badFactorSet_trivial hp.2 (by omega) hpQ hr1 (by omega) i
  have hcard_le : (((Finset.Ioc P3T P3tT).filter Nat.Prime).card : ℝ) ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
    have hc : ((Finset.Ioc P3T P3tT).filter Nat.Prime).card ≤ P3tT := by
      calc _ ≤ (Finset.Ioc P3T P3tT).card := Finset.card_filter_le _ _
        _ = P3tT - P3T := Nat.card_Ioc _ _
        _ ≤ P3tT := Nat.sub_le _ _
    have hfl : (P3tT : ℝ) ≤ Real.sqrt (40000 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      calc (P3tT : ℝ) ≤ Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) := Nat.floor_le (by positivity)
        _ = Real.sqrt (40000 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
    simp only [pow_zero, mul_one] at hsq_dom
    have hmul := mul_le_mul_of_nonneg_right hsq_dom.le (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).le
    rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hmul
    have hcR : (((Finset.Ioc P3T P3tT).filter Nat.Prime).card : ℝ) ≤ (P3tT : ℝ) := by exact_mod_cast hc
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
      rw [Real.mul_self_sqrt hlogT_pos.le] at hmul; linarith
    linarith
  have hlogP3t_le : Real.log (P3tT : ℝ) ≤ (5001 / 10000 : ℝ) * Real.log (T : ℝ) := by
    have hfl : (P3tT : ℝ) ≤ Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) := Nat.floor_le (by positivity)
    have h1 := Real.log_le_log hP3t_pos hfl
    rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) hT_pos.ne'] at h1
    linarith
  have hlogP3_pos : 0 < Real.log (P3T : ℝ) := by linarith
  have hlogP3t_pos : 0 < Real.log (P3tT : ℝ) :=
    lt_of_lt_of_le hlogP3_pos (Real.log_le_log hP3_pos (by exact_mod_cast h33t))
  have hrat : Real.log (P3tT : ℝ) / Real.log (P3T : ℝ) ≤ 5001 / 4999 := by
    have h1 := div_le_div₀ (by positivity) hlogP3t_le (by positivity) hlogP3_ge
    have h2 : ((5001 / 10000 : ℝ) * Real.log (T : ℝ)) / ((4999 / 10000 : ℝ) * Real.log (T : ℝ)) =
        5001 / 4999 := by field_simp [hlogT_pos.ne']
    linarith
  have hlog_rat : Real.log (Real.log (P3tT : ℝ) / Real.log (P3T : ℝ)) ≤ 5 / 10000 := by
    have h1 := Real.log_le_log (div_pos hlogP3t_pos hlogP3_pos) hrat
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5001 / 4999)
    linarith
  have h15 : 15 / Real.log (P3T : ℝ) ≤ 1 / 10000 := by rw [div_le_iff₀ hlogP3_pos]; linarith
  have hmert := mertens_second_upper (by omega : 2 ≤ P3T) h33t
  calc ∑ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime, ((T : ℝ) / (p : ℝ) + 1) :=
        Finset.sum_le_sum hpt
    _ = (T : ℝ) * (∑ p ∈ (Finset.Ioc P3T P3tT).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (((Finset.Ioc P3T P3tT).filter Nat.Prime).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ (T : ℝ) * (Real.log (Real.log (P3tT : ℝ) / Real.log (P3T : ℝ)) + 15 / Real.log (P3T : ℝ)) +
        (1 / 10000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmert hT_pos.le; linarith
    _ ≤ (T : ℝ) * (5 / 10000 + 1 / 10000) + (1 / 10000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          Real.log (Real.log (P3tT : ℝ) / Real.log (P3T : ℝ)) + 15 / Real.log (P3T : ℝ) ≤
            5 / 10000 + 1 / 10000) hT_pos.le
        linarith
    _ ≤ (1 / 1000 : ℝ) * (T : ℝ) := by linarith

/-- Asymptotic bound on the large AP-restricted range `(P2 T, 421 * Q₀ * T]` for a factor `i` and
reduced residue set `R` mod `q` of weight `W = |R| / φ(q)`: total `≤ W * (415 / 1000) * T`. -/
@[category API, AMS 11]
private lemma trip_eventually_large_ap_window {Q₀ r₀ q : ℕ} [NeZero q] (hQ1 : 1 ≤ Q₀) (hr1 : 1 ≤ r₀)
    (hQdvd : ∀ p : ℕ, p.Prime → p ∣ Q₀ → p ≤ 2000)
    (R : Finset ℕ) (hR : ∀ r ∈ R, r < q ∧ Nat.Coprime r q)
    {W : ℝ} (hW_pos : 0 < W) (hW_eq : (R.card : ℝ) / (q.totient : ℝ) = W)
    (hP2_lo_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤
        (⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ))
    (hP2_2000 : ∀ᶠ T : ℕ in Filter.atTop,
      2000 ≤ ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊)
    (h2max_ev : ∀ᶠ T : ℕ in Filter.atTop,
      ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ ≤ 421 * Q₀ * T)
    (i : Fin 6) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊ (421 * Q₀ * T)).filter
          (fun p => p.Prime ∧ p % q ∈ R),
          ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        W * (415 / 1000 : ℝ) * (T : ℝ) := by
  obtain ⟨C_R, hCR_nn, hmert_R⟩ := mertens_second_ap_set_upper (q := q) R hR
  filter_upwards [hP2_lo_ev, hP2_2000, h2max_ev,
    trip_eventually_le_log (max (10000000000 : ℝ)
      (max (1000 * Real.log (421 * (Q₀ : ℝ)))
        (max (2000 * (C_R + 1) / W) (50000 * (421 * (Q₀ : ℝ)) / W)))),
    trip_eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 2)
      ((1000 / W) * Real.sqrt (421 * (Q₀ : ℝ))),
    Filter.eventually_ge_atTop 2] with T hP2_lo hP2_ge h2max hlog hsq_dom hT2
  set P2T := ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  set PmaxT := 421 * Q₀ * T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT : (10000000000 : ℝ) ≤ Real.log (T : ℝ) := le_trans (le_max_left _ _) hlog
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlogQ : 1000 * Real.log (421 * (Q₀ : ℝ)) ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog)
  have hlogCR : 2000 * (C_R + 1) / W ≤ Real.log (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog))
  have hlog_pi : 50000 * (421 * (Q₀ : ℝ)) / W ≤ Real.log (T : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog))
  have hP2_pos : (0 : ℝ) < (P2T : ℝ) := by exact_mod_cast (by omega : 0 < P2T)
  have hPmax_ge : 2 ≤ PmaxT := by omega
  set S_ap := (Finset.Ioc P2T PmaxT).filter (fun p => p.Prime ∧ p % q ∈ R)
  have hpt : ∀ p ∈ S_ap, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) + 1 := by
    intro p hp
    simp only [S_ap, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpQ : ¬ p ∣ Q₀ := fun h => by have := hQdvd p hp.2.1 h; omega
    exact trip_card_badFactorSet_trivial hp.2.1 (by omega) hpQ hr1 (by omega) i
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
      rw [Real.mul_self_sqrt hlogT_pos.le] at hmul; linarith
    linarith
  have hlogPmax_le : Real.log (PmaxT : ℝ) ≤ (1001 / 1000 : ℝ) * Real.log (T : ℝ) := by
    have hcast : (PmaxT : ℝ) = (421 * (Q₀ : ℝ)) * (T : ℝ) := by dsimp only [PmaxT]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) hT_pos.ne']; linarith
  have hlogP2_pos : 0 < Real.log (P2T : ℝ) := by linarith
  have hlogPmax_pos : 0 < Real.log (PmaxT : ℝ) :=
    lt_of_lt_of_le hlogP2_pos (Real.log_le_log hP2_pos (by exact_mod_cast h2max))
  have hrat : Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ) ≤ 1001 / 666 := by
    have h1 := div_le_div₀ (by positivity) hlogPmax_le (by positivity) hlogP2_ge
    have h2 : ((1001 / 1000 : ℝ) * Real.log (T : ℝ)) / ((666 / 1000 : ℝ) * Real.log (T : ℝ)) =
        1001 / 666 := by field_simp [hlogT_pos.ne']
    linarith
  have hlog_rat : Real.log (Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ)) ≤ 41 / 100 := by
    have h1 := Real.log_le_log (div_pos hlogPmax_pos hlogP2_pos) hrat
    have h2 : Real.log (1001 / 666 : ℝ) ≤ 41 / 100 :=
      trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hCR_bd : C_R / Real.log (P2T : ℝ) ≤ W * (1 / 1000) := by
    rw [div_le_iff₀ hlogP2_pos]
    rw [div_le_iff₀ hW_pos] at hlogCR
    have h1 : 1000 * C_R ≤ (666 / 1000 : ℝ) * (Real.log (T : ℝ) * W) := by linarith
    have h2 : (666 / 1000 : ℝ) * (Real.log (T : ℝ) * W) ≤ Real.log (P2T : ℝ) * W := by
      have := mul_le_mul_of_nonneg_right hlogP2_ge hW_pos.le
      linarith [show (666 / 1000 : ℝ) * Real.log (T : ℝ) * W = (666 / 1000 : ℝ) * (Real.log (T : ℝ) * W) by ring]
    linarith [show W * (1 / 1000) * Real.log (P2T : ℝ) = Real.log (P2T : ℝ) * W / 1000 by ring]
  have hcard_le : (S_ap.card : ℝ) ≤ W * (2 / 1000 : ℝ) * (T : ℝ) := by
    have hsub : S_ap ⊆ Nat.primesLE PmaxT := by
      intro p hp
      simp only [S_ap, Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      exact ⟨by omega, hp.2.1⟩
    have hc : (S_ap.card : ℝ) ≤ Real.sqrt (PmaxT : ℝ) + 4 * (PmaxT : ℝ) / Real.log (PmaxT : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (primesLE_card_le hPmax_ge)
    have hPmax_cast : (PmaxT : ℝ) = 421 * (Q₀ : ℝ) * (T : ℝ) := by dsimp only [PmaxT]; push_cast; ring
    have hsq_term : Real.sqrt (PmaxT : ℝ) ≤ W * (1 / 1000 : ℝ) * (T : ℝ) := by
      rw [hPmax_cast, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
      simp only [pow_zero, mul_one] at hsq_dom
      have h1 := mul_le_mul_of_nonneg_right hsq_dom.le (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).le
      rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ W / 1000)
      have hcancel : (W / 1000) * ((1000 / W) * Real.sqrt (421 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ)) =
          Real.sqrt (421 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hW_pos.ne']
      linarith [show (W / 1000) * (T : ℝ) = W * (1 / 1000 : ℝ) * (T : ℝ) by ring]
    have hlog_ge_T : Real.log (T : ℝ) ≤ Real.log (PmaxT : ℝ) := by
      apply Real.log_le_log hT_pos
      dsimp only [PmaxT]; exact_mod_cast (by nlinarith : T ≤ 421 * Q₀ * T)
    have hdiv_term : 4 * (PmaxT : ℝ) / Real.log (PmaxT : ℝ) ≤ W * (1 / 1000 : ℝ) * (T : ℝ) := by
      have h1 : 4 * (PmaxT : ℝ) / Real.log (PmaxT : ℝ) ≤ 4 * (PmaxT : ℝ) / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogT_pos hlog_ge_T
      have h2 : 4 * (PmaxT : ℝ) / Real.log (T : ℝ) ≤ W * (1 / 1000 : ℝ) * (T : ℝ) := by
        rw [div_le_iff₀ hlogT_pos, hPmax_cast]
        rw [div_le_iff₀ hW_pos] at hlog_pi
        have hmul := mul_le_mul_of_nonneg_right hlog_pi hT_pos.le
        linarith [show W * (1 / 1000 : ℝ) * (T : ℝ) * Real.log (T : ℝ) =
            (Real.log (T : ℝ) * W * (T : ℝ)) / 1000 by ring,
          show 50000 * (421 * (Q₀ : ℝ)) * (T : ℝ) = 50000 * (421 * (Q₀ : ℝ) * (T : ℝ)) by ring]
      linarith
    linarith
  have hmert := hmert_R (by omega : 2 ≤ P2T) h2max
  rw [hW_eq] at hmert
  calc ∑ p ∈ S_ap, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ)
      ≤ ∑ p ∈ S_ap, ((T : ℝ) / (p : ℝ) + 1) := Finset.sum_le_sum hpt
    _ = (T : ℝ) * (∑ p ∈ S_ap, (1 : ℝ) / (p : ℝ)) + (S_ap.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ (T : ℝ) * (W * Real.log (Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ)) + C_R / Real.log (P2T : ℝ)) +
        W * (2 / 1000 : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmert hT_pos.le; linarith
    _ ≤ (T : ℝ) * (W * (41 / 100) + W * (1 / 1000)) + W * (2 / 1000 : ℝ) * (T : ℝ) := by
        have hW_log := mul_le_mul_of_nonneg_left hlog_rat hW_pos.le
        have := mul_le_mul_of_nonneg_left (by linarith :
          W * Real.log (Real.log (PmaxT : ℝ) / Real.log (P2T : ℝ)) + C_R / Real.log (P2T : ℝ) ≤
            W * (41 / 100) + W * (1 / 1000)) hT_pos.le
        linarith
    _ ≤ W * (415 / 1000 : ℝ) * (T : ℝ) := by
        have hWT : 0 ≤ W * (T : ℝ) := by positivity
        linarith [show (T : ℝ) * (W * (41 / 100) + W * (1 / 1000)) + W * (2 / 1000 : ℝ) * (T : ℝ) =
            (413 / 1000 : ℝ) * (W * (T : ℝ)) by ring,
          show W * (415 / 1000 : ℝ) * (T : ℝ) = (415 / 1000 : ℝ) * (W * (T : ℝ)) by ring]

open scoped Classical in
/-- Given concrete thresholds `P₀ ≤ Ph ≤ P7 ≤ P6 ≤ P5 ≤ P4 ≤ P3 ≤ P3t ≤ P2 ≤ Pmax` and range bounds
whose total bad-element count is strictly less than `T`, produce a surviving `x ≥ X₀` with
`x % 1800 = 898` and `tripN1 x, tripN2 x, tripN3 x ∈ CentralBinomDvdSet`. -/
@[category API, AMS 11]
private lemma exists_good_triple_of_bounds {P₀ Q₀ r₀ X₀ T Ph P7 P6 P5 P4 P3 P3t P2 Pmax : ℕ}
    (hP₀ : 2000 ≤ P₀) (h1800Q : 1800 ∣ Q₀) (hQ1 : 1 ≤ Q₀) (hrQ : r₀ < Q₀) (hr1 : 1 ≤ r₀)
    (hr1800 : r₀ % 1800 = 898)
    (havoid : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ P₀ → ∀ x : ℕ, 1 ≤ x → x % Q₀ = r₀ →
      ¬ p ∣ tripN1 x ∧ ¬ p ∣ tripN2 x ∧ ¬ p ∣ tripN3 x)
    (hTX : max X₀ 2 ≤ T)
    (h0 : P₀ ≤ Ph) (h1 : Ph ≤ P7) (h2 : P7 ≤ P6) (h3 : P6 ≤ P5) (h4 : P5 ≤ P4)
    (h5 : P4 ≤ P3) (h6 : P3 ≤ P3t) (h7 : P3t ≤ P2) (h8 : P2 ≤ Pmax)
    (hP3t_sq : ∀ p : ℕ, P3t < p → 40000 * Q₀ * T < p ^ 2)
    (hPmax_ge : 420 * Q₀ * T ≤ Pmax)
    (hsq_bd : (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
        (p ^ 2 ∣ tripN1 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN2 (Q₀ * t + r₀) ∨
          p ^ 2 ∣ tripN3 (Q₀ * t + r₀)))).card : ℝ) ≤
        (5 / 1000 : ℝ) * (T : ℝ))
    (hH_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P₀ Ph).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (8 / 1000 : ℝ) * (T : ℝ))
    (h7_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc Ph P7).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 7) * (57 / 100 : ℝ) * (T : ℝ))
    (h6_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P7 P6).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 6) * (145 / 1000 : ℝ) * (T : ℝ))
    (h5_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P6 P5).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 5) * (17 / 100 : ℝ) * (T : ℝ))
    (h4_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P5 P4).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 4) * (20 / 100 : ℝ) * (T : ℝ))
    (h3_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P4 P3).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((102 / 199 : ℝ) ^ 3) * (235 / 1000 : ℝ) * (T : ℝ))
    (hst_bd : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P3 P3t).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          (1 / 1000 : ℝ) * (T : ℝ))
    (h2_bd1 : ∑ p ∈ (Finset.Ioc P3t P2).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35),
        ((tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 6 : ℝ) * (30 / 100 : ℝ) * (T : ℝ))
    (h2_bd3 : ∑ p ∈ (Finset.Ioc P3t P2).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210),
        ((tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 3 : ℝ) * (30 / 100 : ℝ) * (T : ℝ))
    (h2_bd4 : ∑ p ∈ (Finset.Ioc P3t P2).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14),
        ((tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 3 : ℝ) * (30 / 100 : ℝ) * (T : ℝ))
    (hL_bd1 : ∑ p ∈ (Finset.Ioc P2 Pmax).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35),
        ((tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p).card : ℝ) ≤
        (1 / 6 : ℝ) * (415 / 1000 : ℝ) * (T : ℝ))
    (hL_bd3 : ∑ p ∈ (Finset.Ioc P2 Pmax).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210),
        ((tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (1 / 3 : ℝ) * (415 / 1000 : ℝ) * (T : ℝ))
    (hL_bd4 : ∑ p ∈ (Finset.Ioc P2 Pmax).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14),
        ((tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p).card : ℝ) ≤
        (1 / 3 : ℝ) * (415 / 1000 : ℝ) * (T : ℝ)) :
    ∃ x ≥ X₀, x % 1800 = 898 ∧
      tripN1 x ∈ CentralBinomDvdSet ∧ tripN2 x ∈ CentralBinomDvdSet ∧
        tripN3 x ∈ CentralBinomDvdSet := by
  have hT2 : 2 ≤ T := le_trans (le_max_right X₀ 2) hTX
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsplit_pred : ∀ (P_pred : ℕ → Prop) [DecidablePred P_pred] (a b c : ℕ) (f : ℕ → ℝ), a ≤ b → b ≤ c →
      ∑ p ∈ (Finset.Ioc a c).filter P_pred, f p =
        ∑ p ∈ (Finset.Ioc a b).filter P_pred, f p +
        ∑ p ∈ (Finset.Ioc b c).filter P_pred, f p := by
    intro P_pred _ a b c f hab hbc
    have hunion : (Finset.Ioc a c).filter P_pred =
        (Finset.Ioc a b).filter P_pred ∪ (Finset.Ioc b c).filter P_pred := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨ha, hc⟩, hp⟩
        by_cases hpb : p ≤ b
        · exact Or.inl ⟨⟨ha, hpb⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hc⟩, hp⟩
      · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨hb, hc⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc a b).filter P_pred) ((Finset.Ioc b c).filter P_pred) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2; omega
    rw [hunion, Finset.sum_union hdisj]
  set BadSq := (Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
    (p ^ 2 ∣ tripN1 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN2 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN3 (Q₀ * t + r₀)))
  set Bad6 := (Finset.univ : Finset (Fin 6)).biUnion (fun i =>
    ((Finset.Ioc P₀ P3t).filter Nat.Prime).biUnion (fun p => tripBadFactorSet Q₀ r₀ T i p))
  set BadHi1 := ((Finset.Ioc P3t Pmax).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35)).biUnion
    (fun p => tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p)
  set BadHi3 := ((Finset.Ioc P3t Pmax).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210)).biUnion
    (fun p => tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p)
  set BadHi4 := ((Finset.Ioc P3t Pmax).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14)).biUnion
    (fun p => tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p)
  set AllBad := (((BadSq ∪ Bad6) ∪ BadHi1) ∪ BadHi3) ∪ BadHi4
  have hBad6_card : (Bad6.card : ℝ) ≤
      6 * ((8 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 7) * (57 / 100) +
        ((102 / 199 : ℝ) ^ 6) * (145 / 1000) + ((102 / 199 : ℝ) ^ 5) * (17 / 100) +
        ((102 / 199 : ℝ) ^ 4) * (20 / 100) + ((102 / 199 : ℝ) ^ 3) * (235 / 1000) +
        (1 / 1000)) * (T : ℝ) := by
    have hnat : Bad6.card ≤ ∑ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P₀ P3t).filter Nat.Prime, (tripBadFactorSet Q₀ r₀ T i p).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have hR : (Bad6.card : ℝ) ≤ ∑ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P₀ P3t).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) := by
      exact_mod_cast hnat
    have hper : ∀ i : Fin 6,
        ∑ p ∈ (Finset.Ioc P₀ P3t).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
          ((8 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 7) * (57 / 100) +
            ((102 / 199 : ℝ) ^ 6) * (145 / 1000) + ((102 / 199 : ℝ) ^ 5) * (17 / 100) +
            ((102 / 199 : ℝ) ^ 4) * (20 / 100) + ((102 / 199 : ℝ) ^ 3) * (235 / 1000) +
            (1 / 1000)) * (T : ℝ) := by
      intro i
      rw [hsplit_pred Nat.Prime P₀ Ph P3t _ h0 (by omega),
        hsplit_pred Nat.Prime Ph P7 P3t _ h1 (by omega),
        hsplit_pred Nat.Prime P7 P6 P3t _ h2 (by omega),
        hsplit_pred Nat.Prime P6 P5 P3t _ h3 (by omega),
        hsplit_pred Nat.Prime P5 P4 P3t _ h4 (by omega),
        hsplit_pred Nat.Prime P4 P3 P3t _ h5 h6]
      have := hH_bd i; have := h7_bd i; have := h6_bd i; have := h5_bd i
      have := h4_bd i; have := h3_bd i; have := hst_bd i
      linarith
    calc (Bad6.card : ℝ) ≤ ∑ _i : Fin 6, _ := hR.trans (Finset.sum_le_sum fun i _ => hper i)
      _ = _ := by simp; ring
  have hBadHi1_card : (BadHi1.card : ℝ) ≤
      ((102 / 199 : ℝ) * (1 / 6) * (30 / 100) + (1 / 6) * (415 / 1000)) * (T : ℝ) := by
    have hR : (BadHi1.card : ℝ) ≤
        ∑ p ∈ (Finset.Ioc P3t Pmax).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35),
          ((tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : BadHi1.card ≤ _)
    rw [hsplit_pred _ P3t P2 Pmax _ h7 h8] at hR; linarith
  have hBadHi3_card : (BadHi3.card : ℝ) ≤
      ((102 / 199 : ℝ) * (1 / 3) * (30 / 100) + (1 / 3) * (415 / 1000)) * (T : ℝ) := by
    have hR : (BadHi3.card : ℝ) ≤
        ∑ p ∈ (Finset.Ioc P3t Pmax).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210),
          ((tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : BadHi3.card ≤ _)
    rw [hsplit_pred _ P3t P2 Pmax _ h7 h8] at hR; linarith
  have hBadHi4_card : (BadHi4.card : ℝ) ≤
      ((102 / 199 : ℝ) * (1 / 3) * (30 / 100) + (1 / 3) * (415 / 1000)) * (T : ℝ) := by
    have hR : (BadHi4.card : ℝ) ≤
        ∑ p ∈ (Finset.Ioc P3t Pmax).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14),
          ((tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : BadHi4.card ≤ _)
    rw [hsplit_pred _ P3t P2 Pmax _ h7 h8] at hR; linarith
  have hAllBad_lt : AllBad.card < (Finset.Ico T (2 * T)).card := by
    have hcard_ico : (Finset.Ico T (2 * T)).card = T := by rw [Nat.card_Ico]; omega
    rw [hcard_ico]
    have hnat : AllBad.card ≤ BadSq.card + Bad6.card + BadHi1.card + BadHi3.card + BadHi4.card := by
      dsimp only [AllBad]
      have h1 := Finset.card_union_le (((BadSq ∪ Bad6) ∪ BadHi1) ∪ BadHi3) BadHi4
      have h2 := Finset.card_union_le ((BadSq ∪ Bad6) ∪ BadHi1) BadHi3
      have h3 := Finset.card_union_le (BadSq ∪ Bad6) BadHi1
      have h4 := Finset.card_union_le BadSq Bad6
      omega
    have hR : (AllBad.card : ℝ) ≤ (BadSq.card : ℝ) + (Bad6.card : ℝ) + (BadHi1.card : ℝ) +
        (BadHi3.card : ℝ) + (BadHi4.card : ℝ) := by exact_mod_cast hnat
    have hBadSq_card : (BadSq.card : ℝ) ≤ (5 / 1000 : ℝ) * (T : ℝ) := hsq_bd
    set C_tot : ℝ := (5 / 1000 : ℝ) +
        6 * ((8 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 7) * (57 / 100) +
          ((102 / 199 : ℝ) ^ 6) * (145 / 1000) + ((102 / 199 : ℝ) ^ 5) * (17 / 100) +
          ((102 / 199 : ℝ) ^ 4) * (20 / 100) + ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) +
        ((102 / 199 : ℝ) * (1 / 6) * (30 / 100) + (1 / 6) * (415 / 1000)) +
        ((102 / 199 : ℝ) * (1 / 3) * (30 / 100) + (1 / 3) * (415 / 1000)) +
        ((102 / 199 : ℝ) * (1 / 3) * (30 / 100) + (1 / 3) * (415 / 1000))
    have hconst : C_tot < 1 := by dsimp only [C_tot]; norm_num
    have hsum_le : (AllBad.card : ℝ) ≤ C_tot * (T : ℝ) := by
      have hrew : C_tot * (T : ℝ) = (5 / 1000 : ℝ) * (T : ℝ) +
          6 * ((8 / 1000 : ℝ) + ((102 / 199 : ℝ) ^ 7) * (57 / 100) +
            ((102 / 199 : ℝ) ^ 6) * (145 / 1000) + ((102 / 199 : ℝ) ^ 5) * (17 / 100) +
            ((102 / 199 : ℝ) ^ 4) * (20 / 100) + ((102 / 199 : ℝ) ^ 3) * (235 / 1000) + (1 / 1000)) * (T : ℝ) +
          ((102 / 199 : ℝ) * (1 / 6) * (30 / 100) + (1 / 6) * (415 / 1000)) * (T : ℝ) +
          ((102 / 199 : ℝ) * (1 / 3) * (30 / 100) + (1 / 3) * (415 / 1000)) * (T : ℝ) +
          ((102 / 199 : ℝ) * (1 / 3) * (30 / 100) + (1 / 3) * (415 / 1000)) * (T : ℝ) := by
        dsimp only [C_tot]; ring
      rw [hrew]
      exact hR.trans (add_le_add (add_le_add (add_le_add (add_le_add hBadSq_card hBad6_card)
        hBadHi1_card) hBadHi3_card) hBadHi4_card)
    have hmul_lt := mul_lt_mul_of_pos_right hconst hT_pos
    rw [one_mul] at hmul_lt
    exact_mod_cast lt_of_le_of_lt hsum_le hmul_lt
  obtain ⟨t, ht_ico, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hAllBad_lt
  have ht_bounds : T ≤ t ∧ t < 2 * T := Finset.mem_Ico.mp ht_ico
  have ht_notSq : t ∉ BadSq := fun h => ht_not (by simp [AllBad, h])
  have ht_not6 : t ∉ Bad6 := fun h => ht_not (by simp [AllBad, h])
  have ht_notHi1 : t ∉ BadHi1 := fun h => ht_not (by simp [AllBad, h])
  have ht_notHi3 : t ∉ BadHi3 := fun h => ht_not (by simp [AllBad, h])
  have ht_notHi4 : t ∉ BadHi4 := fun h => ht_not (by simp [AllBad, h])
  set x := Q₀ * t + r₀
  have hx_ge : X₀ ≤ x := by
    have hTX0 : X₀ ≤ T := le_trans (le_max_left X₀ 2) hTX
    have hQt : T ≤ Q₀ * t := le_trans ht_bounds.1 (Nat.le_mul_of_pos_left t hQ1)
    omega
  have hx1 : 1 ≤ x := by omega
  have hx_modQ : x % Q₀ = r₀ := by dsimp only [x]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrQ]
  have hx1800 : x % 1800 = 898 := by
    have h1 : x % 1800 = (x % Q₀) % 1800 := (Nat.mod_mod_of_dvd x h1800Q).symm
    rw [h1, hx_modQ, hr1800]
  have hmod := trip_mod1800 hx1 hx1800
  have hx_le_2 : x ≤ 2 * Q₀ * T := by
    have h1 : Q₀ * t + Q₀ ≤ 2 * Q₀ * T := by
      calc Q₀ * t + Q₀ = Q₀ * (t + 1) := by ring
        _ ≤ Q₀ * (2 * T) := Nat.mul_le_mul_left Q₀ ht_bounds.2
        _ = 2 * Q₀ * T := by ring
    omega
  have hP3t_sq' : ∀ p : ℕ, P3t < p → 13000 * x < p ^ 2 := by
    intro p hp
    have hsqN := hP3t_sq p hp
    have h2 : 2 * Q₀ * T = 2 * (Q₀ * T) := by ring
    have h40 : 40000 * Q₀ * T = 40000 * (Q₀ * T) := by ring
    omega
  have hcarry_of_not_bad : ∀ (i : Fin 6) (p : ℕ), p ∣ tripLinFactor i x →
      t ∉ tripBadFactorSet Q₀ r₀ T i p →
      ∃ j ≥ 1, p ^ j ≤ 2 * ((tripValFactor i x / p) % p ^ j) := by
    intro i p hdvd hnot
    by_contra hnone; push Not at hnone; apply hnot
    simp only [tripBadFactorSet, Finset.mem_filter]
    exact ⟨ht_ico, hdvd, fun j hj => hnone j hj⟩
  have hnot_bad6 : ∀ (i : Fin 6) (p : ℕ), p.Prime → P₀ < p → p ≤ P3t →
      t ∉ tripBadFactorSet Q₀ r₀ T i p := by
    intro i p hp hgt hle hmem; apply ht_not6
    simp only [Bad6, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨i, p, ⟨⟨hgt, hle⟩, hp⟩, hmem⟩
  have hsqf : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ tripN1 x ∧ ¬ p ^ 2 ∣ tripN2 x ∧ ¬ p ^ 2 ∣ tripN3 x := by
    intro p hp
    by_cases h2 : p = 2
    · subst h2
      exact ⟨fun h => hmod.2.1 (dvd_trans (by decide : 2 ∣ 2 ^ 2) h),
        by simpa using hmod.2.2.2.1,
        fun h => hmod.2.2.2.2.1 (dvd_trans (by decide : 2 ∣ 2 ^ 2) h)⟩
    by_cases h3 : p = 3
    · subst h3
      exact ⟨by simpa using hmod.2.2.2.2.2.2.1,
        fun h => hmod.2.2.2.2.2.2.2.2.1 (dvd_trans (by decide : 3 ∣ 3 ^ 2) h),
        fun h => hmod.2.2.2.2.2.2.2.2.2.1 (dvd_trans (by decide : 3 ∣ 3 ^ 2) h)⟩
    by_cases h5 : p = 5
    · subst h5
      exact ⟨fun h => hmod.2.2.2.2.2.2.2.2.2.2.1 (dvd_trans (by decide : 5 ∣ 5 ^ 2) h),
        fun h => hmod.2.2.2.2.2.2.2.2.2.2.2.1 (dvd_trans (by decide : 5 ∣ 5 ^ 2) h),
        fun h => hmod.2.2.2.2.2.2.2.2.2.2.2.2 (dvd_trans (by decide : 5 ∣ 5 ^ 2) h)⟩
    by_cases hP₀_le : p ≤ P₀
    · have hp7 : 7 ≤ p := by
        have := hp.two_le
        by_cases h4 : p = 4; · subst h4; exact absurd hp (by decide)
        by_cases h6 : p = 6; · subst h6; exact absurd hp (by decide)
        omega
      have hav := havoid p hp hp7 hP₀_le x hx1 hx_modQ
      exact ⟨fun h => hav.1 (dvd_trans (dvd_pow_self p (by norm_num)) h),
        fun h => hav.2.1 (dvd_trans (dvd_pow_self p (by norm_num)) h),
        fun h => hav.2.2 (dvd_trans (dvd_pow_self p (by norm_num)) h)⟩
    · have hgt : P₀ < p := by omega
      exact ⟨fun h => ht_notSq (Finset.mem_filter.mpr ⟨ht_ico, p, hp, hgt, Or.inl h⟩),
        fun h => ht_notSq (Finset.mem_filter.mpr ⟨ht_ico, p, hp, hgt, Or.inr (Or.inl h)⟩),
        fun h => ht_notSq (Finset.mem_filter.mpr ⟨ht_ico, p, hp, hgt, Or.inr (Or.inr h)⟩)⟩
  have hgt_of_small : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≤ P₀ → 7 ≤ p := by
    intro p hp h2 h3 h5 _
    have := hp.two_le
    by_cases h4 : p = 4; · subst h4; exact absurd hp (by decide)
    by_cases h6 : p = 6; · subst h6; exact absurd hp (by decide)
    omega
  refine ⟨x, hx_ge, hx1800, ?_, ?_, ?_⟩
  · -- tripN1 x ∈ CentralBinomDvdSet
    have hN1_1 : 1 ≤ tripN1 x := by
      unfold tripN1; exact Nat.mul_pos (by omega) (by omega)
    apply trip_mem_centralBinomDvdSet_of_exists_carry hN1_1 (fun p hp => (hsqf p hp).1)
    intro p hp hdvd
    by_cases h2 : p = 2; · subst h2; exact absurd hdvd hmod.2.1
    by_cases h3 : p = 3
    · subst h3; refine ⟨1, le_refl 1, ?_⟩; simp only [pow_one, hmod.2.2.2.2.2.2.2.1]; norm_num
    by_cases h5 : p = 5; · subst h5; exact absurd hdvd hmod.2.2.2.2.2.2.2.2.2.2.1
    by_cases hP₀_le : p ≤ P₀
    · exact absurd hdvd (havoid p hp (hgt_of_small p hp h2 h3 h5 hP₀_le) hP₀_le x hx1 hx_modQ).1
    · have hgt : P₀ < p := by omega
      rcases hp.dvd_mul.mp hdvd with h6x | h35x
      · by_cases hle : p ≤ P3t
        · exact hcarry_of_not_bad ⟨0, by omega⟩ p h6x (hnot_bad6 ⟨0, by omega⟩ p hp hgt hle)
        · exact trip_auto_pass_0 hp (by omega) hx1 h6x (hP3t_sq' p (by omega))
      · by_cases hle : p ≤ P3t
        · exact hcarry_of_not_bad ⟨1, by omega⟩ p h35x (hnot_bad6 ⟨1, by omega⟩ p hp hgt hle)
        · by_cases hres : p % 35 ∈ failMod35
          · have hp_le_max : p ≤ Pmax := by
              have h1 : p ≤ 35 * x + 1 := Nat.le_of_dvd (by omega) h35x
              have h420 : 420 * Q₀ * T = 420 * (Q₀ * T) := by ring
              have h2' : 2 * Q₀ * T = 2 * (Q₀ * T) := by ring
              have hQT : 1 ≤ Q₀ * T := Nat.mul_pos hQ1 (by omega)
              omega
            have hnot : t ∉ tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p := by
              intro hmem; apply ht_notHi1
              simp only [BadHi1, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
              exact ⟨p, ⟨⟨by omega, hp_le_max⟩, hp, hres⟩, hmem⟩
            exact hcarry_of_not_bad ⟨1, by omega⟩ p h35x hnot
          · exact trip_auto_pass_1 hp (by omega) hx1 h35x (hP3t_sq' p (by omega)) hres
  · -- tripN2 x ∈ CentralBinomDvdSet
    have hN2_2 : 2 ≤ tripN2 x := by
      unfold tripN2
      calc 2 ≤ 1 * 181 := by norm_num
        _ ≤ x * (210 * x - 29) := Nat.mul_le_mul hx1 (by omega)
    apply trip_mem_centralBinomDvdSet_of_exists_carry (by omega) (fun p hp => (hsqf p hp).2.1)
    intro p hp hdvd
    by_cases h2 : p = 2; · subst h2; exact trip_exists_carry_two hN2_2 hdvd
    by_cases h3 : p = 3; · subst h3; exact absurd hdvd hmod.2.2.2.2.2.2.2.2.1
    by_cases h5 : p = 5; · subst h5; exact absurd hdvd hmod.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hP₀_le : p ≤ P₀
    · exact absurd hdvd (havoid p hp (hgt_of_small p hp h2 h3 h5 hP₀_le) hP₀_le x hx1 hx_modQ).2.1
    · have hgt : P₀ < p := by omega
      rcases hp.dvd_mul.mp hdvd with hx_d | h210x
      · by_cases hle : p ≤ P3t
        · exact hcarry_of_not_bad ⟨2, by omega⟩ p hx_d (hnot_bad6 ⟨2, by omega⟩ p hp hgt hle)
        · exact trip_auto_pass_2 hp (by omega) hx1 hx_d (hP3t_sq' p (by omega))
      · by_cases hle : p ≤ P3t
        · exact hcarry_of_not_bad ⟨3, by omega⟩ p h210x (hnot_bad6 ⟨3, by omega⟩ p hp hgt hle)
        · by_cases hres : p % 210 ∈ failMod210
          · have hp_le_max : p ≤ Pmax := by
              have h1 : p ≤ 210 * x - 29 := Nat.le_of_dvd (by omega) h210x
              have h420 : 420 * Q₀ * T = 420 * (Q₀ * T) := by ring
              have h2' : 2 * Q₀ * T = 2 * (Q₀ * T) := by ring
              omega
            have hnot : t ∉ tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p := by
              intro hmem; apply ht_notHi3
              simp only [BadHi3, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
              exact ⟨p, ⟨⟨by omega, hp_le_max⟩, hp, hres⟩, hmem⟩
            exact hcarry_of_not_bad ⟨3, by omega⟩ p h210x hnot
          · exact trip_auto_pass_3 hp (by omega) hx1 h210x (hP3t_sq' p (by omega)) hres
  · -- tripN3 x ∈ CentralBinomDvdSet
    have hN3_1 : 1 ≤ tripN3 x := by
      unfold tripN3; exact Nat.mul_pos (by omega) (by omega)
    apply trip_mem_centralBinomDvdSet_of_exists_carry hN3_1 (fun p hp => (hsqf p hp).2.2)
    intro p hp hdvd
    by_cases h2 : p = 2; · subst h2; exact absurd hdvd hmod.2.2.2.2.1
    by_cases h3 : p = 3; · subst h3; exact absurd hdvd hmod.2.2.2.2.2.2.2.2.2.1
    by_cases h5 : p = 5; · subst h5; exact absurd hdvd hmod.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hP₀_le : p ≤ P₀
    · exact absurd hdvd (havoid p hp (hgt_of_small p hp h2 h3 h5 hP₀_le) hP₀_le x hx1 hx_modQ).2.2
    · have hgt : P₀ < p := by omega
      rcases hp.dvd_mul.mp hdvd with h14x | h15x
      · by_cases hle : p ≤ P3t
        · exact hcarry_of_not_bad ⟨4, by omega⟩ p h14x (hnot_bad6 ⟨4, by omega⟩ p hp hgt hle)
        · by_cases hres : p % 14 ∈ failMod14
          · have hp_le_max : p ≤ Pmax := by
              have h1 : p ≤ 14 * x - 1 := Nat.le_of_dvd (by omega) h14x
              have h420 : 420 * Q₀ * T = 420 * (Q₀ * T) := by ring
              have h2' : 2 * Q₀ * T = 2 * (Q₀ * T) := by ring
              omega
            have hnot : t ∉ tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p := by
              intro hmem; apply ht_notHi4
              simp only [BadHi4, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
              exact ⟨p, ⟨⟨by omega, hp_le_max⟩, hp, hres⟩, hmem⟩
            exact hcarry_of_not_bad ⟨4, by omega⟩ p h14x hnot
          · exact trip_auto_pass_4 hp (by omega) hx1 h14x (hP3t_sq' p (by omega)) hres
      · by_cases hle : p ≤ P3t
        · exact hcarry_of_not_bad ⟨5, by omega⟩ p h15x (hnot_bad6 ⟨5, by omega⟩ p hp hgt hle)
        · exact trip_auto_pass_5 hp (by omega) hx1 h15x (hP3t_sq' p (by omega))

open scoped Classical in
/-- For every `X₀ : ℕ`, there exists `x ≥ X₀` with `x % 1800 = 898` such that all three consecutive
integers `tripN1 x`, `tripN2 x = tripN1 x + 1`, and `tripN3 x = tripN1 x + 2` belong to
`CentralBinomDvdSet`. -/
@[category API, AMS 11]
theorem exists_good_triple_ge (X₀ : ℕ) :
    ∃ x ≥ X₀, x % 1800 = 898 ∧
      tripN1 x ∈ CentralBinomDvdSet ∧ tripN2 x ∈ CentralBinomDvdSet ∧
        tripN3 x ∈ CentralBinomDvdSet := by
  obtain ⟨Q₀, r₀, h1800Q, hQ1, hrQ, hr1, hr1800, hQdvd, havoid⟩ :=
    exists_small_prime_avoidance_ap_trip 2000 (by norm_num)
  obtain ⟨M, _, hM_spec⟩ := exists_card_range_quad_digitSet_le
  -- Check the 3 failing residue sets and their AP weights
  have hR35 : ∀ r ∈ failMod35, r < 35 ∧ Nat.Coprime r 35 := by decide
  have hR210 : ∀ r ∈ failMod210, r < 210 ∧ Nat.Coprime r 210 := by decide
  have hR14 : ∀ r ∈ failMod14, r < 14 ∧ Nat.Coprime r 14 := by decide
  have hW35 : (failMod35.card : ℝ) / ((35 : ℕ).totient : ℝ) = 1 / 6 := by
    rw [show failMod35.card = 4 by decide, show Nat.totient 35 = 24 by decide]; norm_num
  have hW210 : (failMod210.card : ℝ) / ((210 : ℕ).totient : ℝ) = 1 / 3 := by
    rw [show failMod210.card = 16 by decide, show Nat.totient 210 = 48 by decide]; norm_num
  have hW14 : (failMod14.card : ℝ) / ((14 : ℕ).totient : ℝ) = 1 / 3 := by
    rw [show failMod14.card = 2 by decide, show Nat.totient 14 = 6 by decide]; norm_num
  obtain ⟨C35, hC35_nn, hmert35⟩ := mertens_second_ap_set_upper (q := 35) failMod35 hR35
  obtain ⟨C210, hC210_nn, hmert210⟩ := mertens_second_ap_set_upper (q := 210) failMod210 hR210
  obtain ⟨C14, hC14_nn, hmert14⟩ := mertens_second_ap_set_upper (q := 14) failMod14 hR14
  -- Define the 9 threshold functions of T
  let Ph : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 7 : ℝ)⌋₊
  let P7 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 4 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P6 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (2 / 7 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P5 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P4 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (2 / 5 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P3 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let P3t : ℕ → ℕ := fun T => ⌊Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ))⌋₊
  let P2 : ℕ → ℕ := fun T => ⌊(T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4⌋₊
  let Pmax : ℕ → ℕ := fun T => 421 * Q₀ * T
  have hfl_bounds : ∀ γ : ℝ, 0 < γ →
      (∀ᶠ T : ℕ in Filter.atTop,
        (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 5 ≤ (⌊(T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ)) ∧
      (∀ᶠ T : ℕ in Filter.atTop,
        (⌊(T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4⌋₊ : ℝ) ≤ (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4) := by
    intro γ hγ
    refine ⟨?_, ?_⟩
    · filter_upwards [trip_eventually_le_log 10, trip_eventually_log_pow_lt_rpow 4 hγ 2] with T hlog hdom
      have hlog_pos : 0 < Real.log (T : ℝ) := by linarith
      have h1 := Nat.sub_one_lt_floor ((T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4)
      have h2 : (2 : ℝ) < (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 := by
        rw [lt_div_iff₀ (by positivity)]; exact hdom
      have h3 : (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 / 2 := by
        rw [show (T : ℝ) ^ γ / (Real.log (T : ℝ)) ^ 4 / 2 = (T : ℝ) ^ γ / (2 * (Real.log (T : ℝ)) ^ 4) by ring]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Real.log (T : ℝ))
          (by positivity : 0 ≤ (Real.log (T : ℝ)) ^ 4)
        linarith [show (Real.log (T : ℝ)) ^ 5 = Real.log (T : ℝ) * (Real.log (T : ℝ)) ^ 4 by ring]
      linarith
    · filter_upwards [trip_eventually_le_log 1] with T _; exact Nat.floor_le (by positivity)
  have hfl_ord : ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ < γ₂ →
      ∀ᶠ T : ℕ in Filter.atTop,
        ⌊(T : ℝ) ^ γ₁ / (Real.log (T : ℝ)) ^ 4⌋₊ ≤ ⌊(T : ℝ) ^ γ₂ / (Real.log (T : ℝ)) ^ 4⌋₊ := by
    intro γ₁ γ₂ _ hlt
    filter_upwards [Filter.eventually_ge_atTop 2, trip_eventually_le_log 1] with T hT _
    apply Nat.floor_mono; apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) hlt.le
  have hPh_lo : ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ) ^ (1 / 7 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (Ph T : ℝ) := by
    filter_upwards [trip_eventually_le_log 10,
      trip_eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 7) 2] with T hlog hdom
    simp only [pow_zero, mul_one] at hdom
    have h1 : (T : ℝ) ^ (1 / 7 : ℝ) - 1 < (Ph T : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (T : ℝ) ^ (1 / 7 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ (1 / 7 : ℝ) / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      calc (2 : ℝ) ≤ 10 ^ 5 := by norm_num
        _ ≤ (Real.log (T : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog 5
    linarith
  have hP3t_lo : ∀ᶠ T : ℕ in Filter.atTop, (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (P3t T : ℝ) := by
    filter_upwards [trip_eventually_le_log 10, Filter.eventually_ge_atTop 4] with T hlog hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hQ1R : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ1
    have hsq_ge : Real.sqrt (T : ℝ) ≤ Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hsqrt_rpow : Real.sqrt (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hsq2 : (2 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hT_pos.le]; exact_mod_cast hT
    have h1 : Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) - 1 < (P3t T : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ (1 / 2 : ℝ) / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      calc (2 : ℝ) ≤ 10 ^ 5 := by norm_num
        _ ≤ (Real.log (T : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog 5
    linarith
  -- Orderings of all 9 thresholds
  have hord_2000_Ph : ∀ᶠ T : ℕ in Filter.atTop, 2000 ≤ Ph T := by
    filter_upwards [trip_eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 7) 2001] with T hdom
    simp only [pow_zero, mul_one] at hdom
    exact (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have hord_Ph_P7 : ∀ᶠ T : ℕ in Filter.atTop, Ph T ≤ P7 T := by
    filter_upwards [trip_eventually_log_pow_lt_rpow 4 (by norm_num : (0 : ℝ) < 1 / 4 - 1 / 7) 1,
      Filter.eventually_ge_atTop 2, trip_eventually_le_log 1] with T hdom hT _
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    apply Nat.floor_mono; rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (Real.log (T : ℝ)) ^ 4 ≤ (T : ℝ) ^ (1 / 4 - 1 / 7 : ℝ))
      (by positivity : 0 ≤ (T : ℝ) ^ (1 / 7 : ℝ))
    rw [← Real.rpow_add hT_pos, show (1 / 7 : ℝ) + (1 / 4 - 1 / 7) = 1 / 4 by ring] at h1
    exact h1
  have hord_P7_P6 : ∀ᶠ T : ℕ in Filter.atTop, P7 T ≤ P6 T := hfl_ord (1 / 4) (2 / 7) (by norm_num) (by norm_num)
  have hord_P6_P5 : ∀ᶠ T : ℕ in Filter.atTop, P6 T ≤ P5 T := hfl_ord (2 / 7) (1 / 3) (by norm_num) (by norm_num)
  have hord_P5_P4 : ∀ᶠ T : ℕ in Filter.atTop, P5 T ≤ P4 T := hfl_ord (1 / 3) (2 / 5) (by norm_num) (by norm_num)
  have hord_P4_P3 : ∀ᶠ T : ℕ in Filter.atTop, P4 T ≤ P3 T := hfl_ord (2 / 5) (1 / 2) (by norm_num) (by norm_num)
  have hord_P3_P3t : ∀ᶠ T : ℕ in Filter.atTop, P3 T ≤ P3t T := by
    filter_upwards [Filter.eventually_ge_atTop 2, trip_eventually_le_log 2] with T hT hlog
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hQ1R : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ1
    apply Nat.floor_mono
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    calc (T : ℝ) ^ (1 / 2 : ℝ) / (Real.log (T : ℝ)) ^ 4
        ≤ (T : ℝ) ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
      _ = Real.sqrt (T : ℝ) := by rw [div_one, Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
  have hord_P3t_P2 : ∀ᶠ T : ℕ in Filter.atTop, P3t T ≤ P2 T := by
    filter_upwards [trip_eventually_log_pow_lt_rpow 4 (by norm_num : (0 : ℝ) < 2 / 3 - 1 / 2)
        (Real.sqrt (40000 * (Q₀ : ℝ))),
      Filter.eventually_ge_atTop 2, trip_eventually_le_log 1] with T hdom hT _
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    apply Nat.floor_mono; rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) = Real.sqrt (40000 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
    rw [hsq, show Real.sqrt (40000 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) * (Real.log (T : ℝ)) ^ 4 =
      (T : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt (40000 * (Q₀ : ℝ)) * (Real.log (T : ℝ)) ^ 4) by ring]
    have h2 := mul_le_mul_of_nonneg_left hdom.le (by positivity : 0 ≤ (T : ℝ) ^ (1 / 2 : ℝ))
    rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (2 / 3 - 1 / 2) = 2 / 3 by ring] at h2
    exact h2
  have hord_P2_Pmax : ∀ᶠ T : ℕ in Filter.atTop, P2 T ≤ Pmax T := by
    filter_upwards [Filter.eventually_ge_atTop 2, trip_eventually_le_log 2] with T hT hlog
    have hlog4 : (1 : ℝ) ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have h1 : (P2 T : ℝ) ≤ (T : ℝ) := by
      calc (P2 T : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) / (Real.log (T : ℝ)) ^ 4 := Nat.floor_le (by positivity)
        _ ≤ (T : ℝ) ^ (2 / 3 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog4
        _ = (T : ℝ) ^ (2 / 3 : ℝ) := div_one _
        _ ≤ (T : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) (by norm_num)
        _ = (T : ℝ) := Real.rpow_one _
    have h2 : P2 T ≤ T := by exact_mod_cast h1
    dsimp only [Pmax]; nlinarith
  -- Full-prime Mertens wrapper for `P_pred := fun _ => True`
  have hmert_all : ∀ {A B : ℕ}, 2 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ True), (1 : ℝ) / (p : ℝ) ≤
        (1 : ℝ) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 15 / Real.log (A : ℝ) := by
    intro A B hA hAB; simpa using mertens_second_upper hA hAB
  -- Apply trip_eventually_fourier_window to all 5 full-prime windows D = 7, 6, 5, 4, 3
  have hF7 : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (Ph T) (P7 T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 7) * (57 / 100 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 7).card = 7 := by decide
    have hlog_c : Real.log ((1 / 4 : ℝ) / ((999 / 1000 : ℝ) * (1 / 7))) < 57 / 100 := by
      have h1 : Real.log ((1 / 4 : ℝ) / ((999 / 1000 : ℝ) * (1 / 7))) ≤ 565 / 1000 :=
        trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun _ => True) (W := 1) (C_m := 15)
      (by norm_num) (by norm_num) hmert_all
      (a := Ph) (b := P7) (α := 1 / 7) (β := 1 / 4) (C_log := 57 / 100) (D := 7) (S := Finset.Icc 1 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Finset.Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      hPh_lo (hfl_bounds (1 / 4) (by norm_num)).2 hord_Ph_P7 i
    simpa [hS] using h
  have hF6 : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P7 T) (P6 T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 6) * (145 / 1000 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 6).card = 6 := by decide
    have hlog_c : Real.log ((2 / 7 : ℝ) / ((999 / 1000 : ℝ) * (1 / 4))) < 145 / 1000 := by
      have h1 : Real.log ((2 / 7 : ℝ) / ((999 / 1000 : ℝ) * (1 / 4))) ≤ 14 / 100 :=
        trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun _ => True) (W := 1) (C_m := 15)
      (by norm_num) (by norm_num) hmert_all
      (a := P7) (b := P6) (α := 1 / 4) (β := 2 / 7) (C_log := 145 / 1000) (D := 6) (S := Finset.Icc 1 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Finset.Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (1 / 4) (by norm_num)).1 (hfl_bounds (2 / 7) (by norm_num)).2 hord_P7_P6 i
    simpa [hS] using h
  have hF5 : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P6 T) (P5 T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 5) * (17 / 100 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 5).card = 5 := by decide
    have hlog_c : Real.log ((1 / 3 : ℝ) / ((999 / 1000 : ℝ) * (2 / 7))) < 17 / 100 := by
      have h1 : Real.log ((1 / 3 : ℝ) / ((999 / 1000 : ℝ) * (2 / 7))) ≤ 16 / 100 :=
        trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun _ => True) (W := 1) (C_m := 15)
      (by norm_num) (by norm_num) hmert_all
      (a := P6) (b := P5) (α := 2 / 7) (β := 1 / 3) (C_log := 17 / 100) (D := 5) (S := Finset.Icc 1 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Finset.Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (2 / 7) (by norm_num)).1 (hfl_bounds (1 / 3) (by norm_num)).2 hord_P6_P5 i
    simpa [hS] using h
  have hF4 : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P5 T) (P4 T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 4) * (20 / 100 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 4).card = 4 := by decide
    have hlog_c : Real.log ((2 / 5 : ℝ) / ((999 / 1000 : ℝ) * (1 / 3))) < 20 / 100 := by
      have h1 : Real.log ((2 / 5 : ℝ) / ((999 / 1000 : ℝ) * (1 / 3))) ≤ 19 / 100 :=
        trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun _ => True) (W := 1) (C_m := 15)
      (by norm_num) (by norm_num) hmert_all
      (a := P5) (b := P4) (α := 1 / 3) (β := 2 / 5) (C_log := 20 / 100) (D := 4) (S := Finset.Icc 1 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Finset.Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (1 / 3) (by norm_num)).1 (hfl_bounds (2 / 5) (by norm_num)).2 hord_P5_P4 i
    simpa [hS] using h
  have hF3 : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P4 T) (P3 T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        ((102 / 199 : ℝ) ^ 3) * (235 / 1000 : ℝ) * (T : ℝ) := by
    intro i
    have hS : (Finset.Icc 1 3).card = 3 := by decide
    have hlog_c : Real.log ((1 / 2 : ℝ) / ((999 / 1000 : ℝ) * (2 / 5))) < 235 / 1000 := by
      have h1 : Real.log ((1 / 2 : ℝ) / ((999 / 1000 : ℝ) * (2 / 5))) ≤ 23 / 100 :=
        trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun _ => True) (W := 1) (C_m := 15)
      (by norm_num) (by norm_num) hmert_all
      (a := P4) (b := P3) (α := 2 / 5) (β := 1 / 2) (C_log := 235 / 1000) (D := 3) (S := Finset.Icc 1 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Finset.Subset.refl _)
      (fun _ => by norm_num) (by norm_num) (by norm_num) hlog_c
      (hfl_bounds (2 / 5) (by norm_num)).1 (hfl_bounds (1 / 2) (by norm_num)).2 hord_P4_P3 i
    simpa [hS] using h
  -- Apply trip_eventually_fourier_window to the 3 AP-restricted D = 2, S = {2} windows
  have hS2_sub : ({2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
  have hS2_card : ({2} : Finset ℕ).card = 1 := by decide
  have h1not2 : 1 ∉ ({2} : Finset ℕ) := by decide
  have hlog_c2 : Real.log ((2 / 3 : ℝ) / ((999 / 1000 : ℝ) * (1 / 2))) < 30 / 100 := by
    have h1 : Real.log ((2 / 3 : ℝ) / ((999 / 1000 : ℝ) * (1 / 2))) ≤ 29 / 100 :=
      trip_log_le_of_poly3 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hF2_1 : ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35),
          ((tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 6 : ℝ) * (30 / 100 : ℝ) * (T : ℝ) := by
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun p => p % 35 ∈ failMod35)
      (W := 1 / 6) (C_m := C35) (by norm_num) hC35_nn (fun {A B} hA hAB => by rw [← hW35]; exact hmert35 hA hAB)
      (a := P3t) (b := P2) (α := 1 / 2) (β := 2 / 3) (C_log := 30 / 100) (D := 2) (S := {2})
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS2_sub
      (fun h1 => absurd h1 h1not2) (by norm_num) (by norm_num) hlog_c2
      hP3t_lo (hfl_bounds (2 / 3) (by norm_num)).2 hord_P3t_P2 ⟨1, by omega⟩
    simpa [hS2_card] using h
  have hF2_3 : ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210),
          ((tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 3 : ℝ) * (30 / 100 : ℝ) * (T : ℝ) := by
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun p => p % 210 ∈ failMod210)
      (W := 1 / 3) (C_m := C210) (by norm_num) hC210_nn (fun {A B} hA hAB => by rw [← hW210]; exact hmert210 hA hAB)
      (a := P3t) (b := P2) (α := 1 / 2) (β := 2 / 3) (C_log := 30 / 100) (D := 2) (S := {2})
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS2_sub
      (fun h1 => absurd h1 h1not2) (by norm_num) (by norm_num) hlog_c2
      hP3t_lo (hfl_bounds (2 / 3) (by norm_num)).2 hord_P3t_P2 ⟨3, by omega⟩
    simpa [hS2_card] using h
  have hF2_4 : ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14),
          ((tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 3 : ℝ) * (30 / 100 : ℝ) * (T : ℝ) := by
    have h := trip_eventually_fourier_window hr1 hQdvd hM_spec (fun p => p % 14 ∈ failMod14)
      (W := 1 / 3) (C_m := C14) (by norm_num) hC14_nn (fun {A B} hA hAB => by rw [← hW14]; exact hmert14 hA hAB)
      (a := P3t) (b := P2) (α := 1 / 2) (β := 2 / 3) (C_log := 30 / 100) (D := 2) (S := {2})
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS2_sub
      (fun h1 => absurd h1 h1not2) (by norm_num) (by norm_num) hlog_c2
      hP3t_lo (hfl_bounds (2 / 3) (by norm_num)).2 hord_P3t_P2 ⟨4, by omega⟩
    simpa [hS2_card] using h
  -- Strip & Large AP windows
  have hP3_2000 : ∀ᶠ T : ℕ in Filter.atTop, 2000 ≤ P3 T := by
    filter_upwards [hord_2000_Ph, hord_Ph_P7, hord_P7_P6, hord_P6_P5, hord_P5_P4, hord_P4_P3] with
      T h0 h1 h2 h3 h4 h5; omega
  have hP2_2000 : ∀ᶠ T : ℕ in Filter.atTop, 2000 ≤ P2 T := by
    filter_upwards [hP3_2000, hord_P3_P3t, hord_P3t_P2] with T h0 h1 h2; omega
  have hStrip : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc (P3 T) (P3t T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (1 / 1000 : ℝ) * (T : ℝ) :=
    fun i => trip_eventually_strip_window hQ1 hr1 hQdvd (hfl_bounds (1 / 2) (by norm_num)).1
      hP3_2000 hord_P3_P3t i
  have hLarge1 := trip_eventually_large_ap_window (q := 35) hQ1 hr1 hQdvd failMod35 hR35
    (by norm_num : (0 : ℝ) < 1 / 6) hW35 (hfl_bounds (2 / 3) (by norm_num)).1 hP2_2000
    hord_P2_Pmax ⟨1, by omega⟩
  have hLarge3 := trip_eventually_large_ap_window (q := 210) hQ1 hr1 hQdvd failMod210 hR210
    (by norm_num : (0 : ℝ) < 1 / 3) hW210 (hfl_bounds (2 / 3) (by norm_num)).1 hP2_2000
    hord_P2_Pmax ⟨3, by omega⟩
  have hLarge4 := trip_eventually_large_ap_window (q := 14) hQ1 hr1 hQdvd failMod14 hR14
    (by norm_num : (0 : ℝ) < 1 / 3) hW14 (hfl_bounds (2 / 3) (by norm_num)).1 hP2_2000
    hord_P2_Pmax ⟨4, by omega⟩
  -- Bad squares eventually ≤ (5 / 1000) * T
  have hBadSq_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ 2000 < p ∧
        (p ^ 2 ∣ tripN1 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN2 (Q₀ * t + r₀) ∨
          p ^ 2 ∣ tripN3 (Q₀ * t + r₀)))).card : ℝ) ≤
        (5 / 1000 : ℝ) * (T : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      trip_eventually_log_pow_lt_rpow 0 (by norm_num : (0 : ℝ) < 1 / 2)
        (3000 * Real.sqrt (421 * (Q₀ : ℝ)))] with T hT2 hsq_dom
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hbd := trip_card_badSquares_le (P₀ := 2000) (T := T) (le_refl 2000) hQ1 hr1 hrQ (by omega) hQdvd
    simp only [pow_zero, mul_one] at hsq_dom
    have h1 := mul_le_mul_of_nonneg_right hsq_dom.le (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).le
    rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hsq : Real.sqrt (421 * (Q₀ : ℝ) * (T : ℝ)) = Real.sqrt (421 * (Q₀ : ℝ)) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T : ℝ)]
    rw [hsq] at hbd; linarith
  -- Hensel range eventually ≤ (8 / 1000) * T per factor
  have hHensel : ∀ i : Fin 6, ∀ᶠ T : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc 2000 (Ph T)).filter Nat.Prime, ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤
        (8 / 1000 : ℝ) * (T : ℝ) := by
    intro i
    filter_upwards [Filter.eventually_ge_atTop 2, trip_eventually_le_log 300000] with T hT2 hlog
    exact trip_hensel_range_sum_le hr1 hT2 hlog hQdvd i
  -- Combine all asymptotic events to pick a single large T ≥ max X₀ 2
  have hOrd_ev : ∀ᶠ T : ℕ in Filter.atTop,
      max X₀ 2 ≤ T ∧ 2000 ≤ Ph T ∧ Ph T ≤ P7 T ∧ P7 T ≤ P6 T ∧ P6 T ≤ P5 T ∧
      P5 T ≤ P4 T ∧ P4 T ≤ P3 T ∧ P3 T ≤ P3t T ∧ P3t T ≤ P2 T ∧ P2 T ≤ Pmax T := by
    filter_upwards [Filter.eventually_ge_atTop (max X₀ 2), hord_2000_Ph, hord_Ph_P7, hord_P7_P6,
      hord_P6_P5, hord_P5_P4, hord_P4_P3, hord_P3_P3t, hord_P3t_P2, hord_P2_Pmax] with
      T hTX h0 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨hTX, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hLow_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (((Finset.Ico T (2 * T)).filter (fun t => ∃ p : ℕ, p.Prime ∧ 2000 < p ∧
        (p ^ 2 ∣ tripN1 (Q₀ * t + r₀) ∨ p ^ 2 ∣ tripN2 (Q₀ * t + r₀) ∨
          p ^ 2 ∣ tripN3 (Q₀ * t + r₀)))).card : ℝ) ≤ (5 / 1000 : ℝ) * (T : ℝ) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc 2000 (Ph T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (8 / 1000 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc (Ph T) (P7 T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((102 / 199 : ℝ) ^ 7) * (57 / 100 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc (P7 T) (P6 T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((102 / 199 : ℝ) ^ 6) * (145 / 1000 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc (P6 T) (P5 T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((102 / 199 : ℝ) ^ 5) * (17 / 100 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc (P5 T) (P4 T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((102 / 199 : ℝ) ^ 4) * (20 / 100 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc (P4 T) (P3 T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ ((102 / 199 : ℝ) ^ 3) * (235 / 1000 : ℝ) * (T : ℝ)) ∧
      (∀ i : Fin 6, ∑ p ∈ (Finset.Ioc (P3 T) (P3t T)).filter Nat.Prime,
        ((tripBadFactorSet Q₀ r₀ T i p).card : ℝ) ≤ (1 / 1000 : ℝ) * (T : ℝ)) := by
    filter_upwards [hBadSq_ev, Filter.eventually_all.mpr hHensel, Filter.eventually_all.mpr hF7,
      Filter.eventually_all.mpr hF6, Filter.eventually_all.mpr hF5, Filter.eventually_all.mpr hF4,
      Filter.eventually_all.mpr hF3, Filter.eventually_all.mpr hStrip] with
      T hsq hH h7 h6 h5 h4 h3 hst
    exact ⟨hsq, hH, h7, h6, h5, h4, h3, hst⟩
  have hHi_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35),
        ((tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 6 : ℝ) * (30 / 100 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210),
        ((tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 3 : ℝ) * (30 / 100 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P3t T) (P2 T)).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14),
        ((tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p).card : ℝ) ≤
        (102 / 199 : ℝ) * (1 / 3 : ℝ) * (30 / 100 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P2 T) (Pmax T)).filter (fun p => p.Prime ∧ p % 35 ∈ failMod35),
        ((tripBadFactorSet Q₀ r₀ T ⟨1, by omega⟩ p).card : ℝ) ≤ (1 / 6 : ℝ) * (415 / 1000 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P2 T) (Pmax T)).filter (fun p => p.Prime ∧ p % 210 ∈ failMod210),
        ((tripBadFactorSet Q₀ r₀ T ⟨3, by omega⟩ p).card : ℝ) ≤ (1 / 3 : ℝ) * (415 / 1000 : ℝ) * (T : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc (P2 T) (Pmax T)).filter (fun p => p.Prime ∧ p % 14 ∈ failMod14),
        ((tripBadFactorSet Q₀ r₀ T ⟨4, by omega⟩ p).card : ℝ) ≤ (1 / 3 : ℝ) * (415 / 1000 : ℝ) * (T : ℝ)) := by
    filter_upwards [hF2_1, hF2_3, hF2_4, hLarge1, hLarge3, hLarge4] with T a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  have hAll_ev := hOrd_ev.and (hLow_ev.and hHi_ev)
  obtain ⟨T, ⟨hTX, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    ⟨hsq_bd, hH_bd, h7_bd, h6_bd, h5_bd, h4_bd, h3_bd, hst_bd⟩,
    ⟨h2_1, h2_3, h2_4, hL_1, hL_3, hL_4⟩⟩ := hAll_ev.exists
  have hP3t_sq : ∀ p : ℕ, P3t T < p → 40000 * Q₀ * T < p ^ 2 := by
    intro p hp
    have hfl : Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)) < (p : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (40000 * (Q₀ : ℝ) * (T : ℝ)))
      have hp' : (P3t T : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hsq : 40000 * (Q₀ : ℝ) * (T : ℝ) < (p : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hfl (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact_mod_cast hsq
  have hPmax_ge : 420 * Q₀ * T ≤ Pmax T := by dsimp only [Pmax]; nlinarith
  exact exists_good_triple_of_bounds (P₀ := 2000) (le_refl 2000) h1800Q hQ1 hrQ hr1 hr1800 havoid
    hTX h0 h1 h2 h3 h4 h5 h6 h7 h8 hP3t_sq hPmax_ge
    hsq_bd hH_bd h7_bd h6_bd h5_bd h4_bd h3_bd hst_bd h2_1 h2_3 h2_4 hL_1 hL_3 hL_4

/-! ### Section 4: Main Unconditional Theorems for $L = 3$ and $n = 6, 7$ -/

/-- Unconditional theorem: there exist infinitely many consecutive triples `(N, N + 1, N + 2)` all
belonging to the Pomerance–Ford–Konyagin set $\mathcal{A} = \{N \ge 1 \mid N \mid \binom{2N}{N}\}$. -/
@[category research solved, AMS 11]
theorem infinitely_many_consecutive_triple_centralBinomDvd :
    ∀ N₀ : ℕ, ∃ N ≥ N₀,
      N ∈ CentralBinomDvdSet ∧ N + 1 ∈ CentralBinomDvdSet ∧ N + 2 ∈ CentralBinomDvdSet := by
  intro N₀
  obtain ⟨x, hx, _, h1, h2, h3⟩ := exists_good_triple_ge (max N₀ 1)
  have hx1 : 1 ≤ x := le_trans (le_max_right N₀ 1) hx
  have hxN : N₀ ≤ x := le_trans (le_max_left N₀ 1) hx
  have hN1_ge : N₀ ≤ tripN1 x := by
    unfold tripN1
    have h6x : 1 ≤ 6 * x - 1 := by omega
    nlinarith
  refine ⟨tripN1 x, hN1_ge, h1, ?_, ?_⟩
  · rwa [tripN1_add_one hx1]
  · have hadd2 : tripN1 x + 2 = tripN3 x := by
      have := tripN1_add_one hx1; have := tripN2_add_one hx1; omega
    rwa [hadd2]

/-- Unconditional theorem: Erdős Problem 389 has infinitely many solutions $k \ge 1$ for $n = 6$. -/
@[category research solved, AMS 11]
theorem erdos389_six_infinitely_many :
    ∀ k₀ : ℕ, ∃ k ≥ k₀, Erdos389Dvd 6 k := by
  intro k₀
  obtain ⟨x, hx, hx1800, h1, h2, h3⟩ := exists_good_triple_ge (k₀ + 20)
  have hx1 : 1 ≤ x := by omega
  set M := tripN3 x
  have hM_ge : k₀ + 20 ≤ M := by
    dsimp only [M]; unfold tripN3
    have h14 : x ≤ 14 * x - 1 := by omega
    have h15 : 1 ≤ 15 * x - 1 := by omega
    nlinarith
  have h1800 : 1800 ∣ M + 1 := (trip_mod1800 hx1 hx1800).1
  refine ⟨M - 5, by omega, ?_⟩
  rw [erdos389Dvd_iff_small_primes_and_consecutive_A (m := 5) (k := M - 5) (by omega) (by omega)]
  refine ⟨erdos389AtPrime_small_of_dvd_1800 (Or.inl rfl) (by omega) h1800, fun d hd => ?_⟩
  have hd3 : d < 3 := by omega
  interval_cases d
  · have heq : 5 + (M - 5) - 0 = tripN3 x := by omega
    rw [heq]; exact centralBinomDvdSet_subset_above 5 h3
  · have heq : 5 + (M - 5) - 1 = tripN2 x := by have := tripN2_add_one hx1; omega
    rw [heq]; exact centralBinomDvdSet_subset_above 5 h2
  · have heq : 5 + (M - 5) - 2 = tripN1 x := by
      have := tripN1_add_one hx1; have := tripN2_add_one hx1; omega
    rw [heq]; exact centralBinomDvdSet_subset_above 5 h1

/-- Unconditional theorem: Erdős Problem 389 has infinitely many solutions $k \ge 1$ for $n = 7$. -/
@[category research solved, AMS 11]
theorem erdos389_seven_infinitely_many :
    ∀ k₀ : ℕ, ∃ k ≥ k₀, Erdos389Dvd 7 k := by
  intro k₀
  obtain ⟨x, hx, hx1800, h1, h2, h3⟩ := exists_good_triple_ge (k₀ + 20)
  have hx1 : 1 ≤ x := by omega
  set M := tripN3 x
  have hM_ge : k₀ + 20 ≤ M := by
    dsimp only [M]; unfold tripN3
    have h14 : x ≤ 14 * x - 1 := by omega
    have h15 : 1 ≤ 15 * x - 1 := by omega
    nlinarith
  have h1800 : 1800 ∣ M + 1 := (trip_mod1800 hx1 hx1800).1
  refine ⟨M - 6, by omega, ?_⟩
  rw [erdos389Dvd_iff_small_primes_and_consecutive_A (m := 6) (k := M - 6) (by omega) (by omega)]
  refine ⟨erdos389AtPrime_small_of_dvd_1800 (Or.inr rfl) (by omega) h1800, fun d hd => ?_⟩
  have hd3 : d < 3 := by omega
  interval_cases d
  · have heq : 6 + (M - 6) - 0 = tripN3 x := by omega
    rw [heq]; exact centralBinomDvdSet_subset_above 6 h3
  · have heq : 6 + (M - 6) - 1 = tripN2 x := by have := tripN2_add_one hx1; omega
    rw [heq]; exact centralBinomDvdSet_subset_above 6 h2
  · have heq : 6 + (M - 6) - 2 = tripN1 x := by
      have := tripN1_add_one hx1; have := tripN2_add_one hx1; omega
    rw [heq]; exact centralBinomDvdSet_subset_above 6 h1

/-- Explicit `FormalConjectures/ErdosProblems/389.lean`-predicate corollary for $n = 6$:
there are infinitely many $k$ satisfying
$\prod_{i < k} (6 + i) \mid \prod_{i < k} (6 + k + i)$. -/
@[category research solved, AMS 11]
theorem erdos_389_six_infinitely_many_explicit :
    ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i) :=
  erdos389_six_infinitely_many

/-- Explicit `FormalConjectures/ErdosProblems/389.lean`-predicate corollary for $n = 7$:
there are infinitely many $k$ satisfying
$\prod_{i < k} (7 + i) \mid \prod_{i < k} (7 + k + i)$. -/
@[category research solved, AMS 11]
theorem erdos_389_seven_infinitely_many_explicit :
    ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∏ i ∈ Finset.range k, (7 + i) ∣ ∏ i ∈ Finset.range k, (7 + k + i) :=
  erdos389_seven_infinitely_many

/-- Direct instantiation of the exact `FormalConjectures/ErdosProblems/389.lean` predicate for
$n \in \{4, 5, 6, 7\}$, each with infinitely many solutions $k \ge 1$. -/
@[category research solved, AMS 11]
theorem erdos_389_four_through_seven :
    ∀ n : ℕ, 4 ≤ n → n ≤ 7 →
      ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
        ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn4 hn7 k₀
  interval_cases n
  · exact erdos_389_four_infinitely_many_explicit (max k₀ 1)
  · exact erdos_389_five_infinitely_many_explicit (max k₀ 1)
  · exact erdos_389_six_infinitely_many_explicit (max k₀ 1)
  · exact erdos_389_seven_infinitely_many_explicit (max k₀ 1)

end Erdos389Proofs
