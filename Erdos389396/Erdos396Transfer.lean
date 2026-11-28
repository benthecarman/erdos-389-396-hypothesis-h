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

/-!
# Erdős Problem 396: small primes at the top of an Aurifeuillian run

*References:*
* [erdosproblems.com/396](https://www.erdosproblems.com/396)
* [erdosproblems.com/389](https://www.erdosproblems.com/389)

Problem 396 asks for `n` with `n (n - 1) ⋯ (n - k) ∣ C(2n, n)`. The Gemini session proves it from
Hypothesis H (branch `erdos-389-gemini`, `Erdos396.lean`). Its proof uses shift monotonicity for
the primes `p > k` and clears the primes `p ≤ k` with a run of length `k + 1 + D(k)`, where
`D(k)` is a product of prime powers, so that `D(k) ∣ n + 1`.

The Aurifeuillian construction already puts a block of `E = 2L + 4` digits equal to `r - 1` into
every run element, at every prime `r ∣ M₀`. This file shows that such a block clears the small
primes at the top `n` of a run of length `k + 1`, so no extra run length is needed.

* `le_padicValNat_centralBinom_of_block`: `E` digits `r - 1` give `E` carries.
* `padicValNat_descFactorial_le_of_block`: the small-prime condition from such a block.
* `padicValNat_descFactorial_le_of_valuations`: the same condition in the form of the Gemini
  session's `hsmall_carry`.
* `padicValNat_sub_le_descFactorial`, `descFactorial_dvd_centralBinom`: the assembly of the
  prime-by-prime conditions.
-/
@[expose] public section

namespace Erdos396.Transfer

/-- **A block of `E` digits `r - 1` gives `E` carries.** If
`n mod r^{2E} = r^{2E} - r^E + c` with `c < r^E`, then `E ≤ v_r(C(2n, n))`. -/
@[category API, AMS 11]
theorem le_padicValNat_centralBinom_of_block {r n c E : ℕ} (hr : r.Prime) (hc : c < r ^ E)
    (hn : n % r ^ (2 * E) = r ^ (2 * E) - r ^ E + c) : E ≤ padicValNat r n.centralBinom := by
  have := Fact.mk hr
  have hr1 := hr.one_lt
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · exact Nat.zero_le _
  have hn2 : r ^ (2 * E) ≤ 2 * n := by
    have h1 := Nat.mod_le n (r ^ (2 * E))
    have hA2 : 2 ≤ r ^ E := hr.two_le.trans (Nat.le_self_pow hE.ne' r)
    have hsq : r ^ (2 * E) = r ^ E * r ^ E := by rw [two_mul, pow_add]
    rw [hsq] at h1 hn ⊢
    generalize r ^ E = A at *
    have hAA : 2 * A ≤ A * A := Nat.mul_le_mul_right A hA2
    rw [hn] at h1
    omega
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_succ_self (Nat.log r (2 * n)))]
  have hsub : Finset.Ico (E + 1) (2 * E + 1) ⊆
      {i ∈ Finset.Ico 1 (Nat.log r (2 * n)).succ | r ^ i ≤ n % r ^ i + (2 * n - n) % r ^ i} := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.1 ht
    have hdvd : r ^ t ∣ r ^ (2 * E) := pow_dvd_pow r (by omega)
    have hmodt : n % r ^ t = r ^ t - r ^ E + c := by
      rw [← Nat.mod_mod_of_dvd n hdvd, hn]
      have hEt : r ^ E * r ≤ r ^ t := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right hr.pos ht1
      obtain ⟨s, hs⟩ := hdvd
      have hs1 : 1 ≤ s := by
        rcases s with _ | s
        · simp at hs; exact absurd hs.1 hr.ne_zero
        · omega
      have hlt : r ^ t - r ^ E + c < r ^ t := by
        have : r ^ E ≤ r ^ t := by nlinarith
        omega
      have heq : r ^ (2 * E) - r ^ E + c = r ^ t * (s - 1) + (r ^ t - r ^ E + c) := by
        have : r ^ E ≤ r ^ t := by nlinarith
        rw [hs]
        rcases s with _ | s
        · omega
        · simp only [Nat.add_sub_cancel, mul_add, mul_one]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, ?_⟩, ?_⟩
    · have hle : r ^ t ≤ 2 * n := (Nat.pow_le_pow_right hr.pos (by omega)).trans hn2
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hr1 hle)
    · rw [show 2 * n - n = n by omega, hmodt]
      have hEt : r ^ E * r ≤ r ^ t := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right hr.pos ht1
      have : 2 * r ^ E ≤ r ^ t := by nlinarith
      omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

/-- If `x ≡ y (mod r^E)`, `x ≠ 0`, `y ≠ 0` and `v_r(x) < E`, then `v_r(y) = v_r(x)`. -/
@[category API, AMS 11]
theorem padicValNat_eq_of_modEq {r x y E : ℕ} (hr : r.Prime) (hxy : x ≡ y [MOD r ^ E])
    (hx : x ≠ 0) (hy : y ≠ 0) (hv : padicValNat r x < E) : padicValNat r y = padicValNat r x := by
  have := Fact.mk hr
  have h1 : r ^ padicValNat r x ∣ y :=
    (hxy.dvd_iff (pow_dvd_pow r hv.le)).1 pow_padicValNat_dvd
  have h2 : ¬ r ^ (padicValNat r x + 1) ∣ y := by
    intro h
    have := (hxy.dvd_iff (pow_dvd_pow r (by omega))).2 h
    exact pow_succ_padicValNat_not_dvd hx this
  have h3 := (padicValNat_dvd_iff_le hy).1 h1
  have h4 : ¬ padicValNat r x + 1 ≤ padicValNat r y := fun h => h2 ((padicValNat_dvd_iff_le hy).2 h)
  omega

/-- Descending factorials respect congruences above `k`. -/
@[category API, AMS 11]
theorem descFactorial_modEq {n c m : ℕ} (k : ℕ) (hnc : n ≡ c [MOD m]) (hn : k ≤ n) (hc : k ≤ c) :
    n.descFactorial (k + 1) ≡ c.descFactorial (k + 1) [MOD m] := by
  induction k with
  | zero => simpa using hnc
  | succ k ih =>
    rw [Nat.descFactorial_succ n (k + 1), Nat.descFactorial_succ c (k + 1)]
    have hsub : n - (k + 1) ≡ c - (k + 1) [MOD m] := by
      refine Nat.ModEq.add_right_cancel' (k + 1) ?_
      rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hc]
    exact hsub.mul (ih (by omega) (by omega))

/-- **The small-prime condition from a block.** Let `n mod r^{2E} = r^{2E} - r^E + c` with
`k < c < E`. Then `v_r(n (n - 1) ⋯ (n - k)) ≤ v_r(C(2n, n))`. In the Gemini construction
`c ≤ 2L + 1` and `E = 2L + 4`, for every prime `r ∣ M₀`. -/
@[category API, AMS 11]
theorem padicValNat_descFactorial_le_of_block {r n c E k : ℕ} (hr : r.Prime) (hkc : k < c)
    (hcE : c < E) (hn : n % r ^ (2 * E) = r ^ (2 * E) - r ^ E + c) :
    padicValNat r (n.descFactorial (k + 1)) ≤ padicValNat r n.centralBinom := by
  have := Fact.mk hr
  have hcrE : c < r ^ E := hcE.trans (Nat.lt_pow_self hr.one_lt)
  have hblock := le_padicValNat_centralBinom_of_block hr hcrE hn
  have hEle : r ^ E ≤ r ^ (2 * E) := Nat.pow_le_pow_right hr.pos (by omega)
  have hnmod : n % r ^ E = c := by
    have hdvd : r ^ E ∣ r ^ (2 * E) := pow_dvd_pow r (by omega)
    rw [← Nat.mod_mod_of_dvd n hdvd, hn]
    obtain ⟨s, hs⟩ := hdvd
    have hs1 : 1 ≤ s := by
      rcases s with _ | s
      · simp at hs; exact absurd hs.1 hr.ne_zero
      · omega
    have heq : r ^ (2 * E) - r ^ E + c = r ^ E * (s - 1) + c := by
      rw [hs]
      rcases s with _ | s
      · omega
      · simp only [Nat.add_sub_cancel, mul_add, mul_one]
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hcrE]
  have hn_ge : c ≤ n := by have := Nat.mod_le n (r ^ E); omega
  have hcong : n ≡ c [MOD r ^ E] := by
    unfold Nat.ModEq; rw [hnmod, Nat.mod_eq_of_lt hcrE]
  have hdc := descFactorial_modEq k hcong (by omega) (by omega)
  have hc0 : c.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.2 (by omega)).ne'
  have hn0 : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.2 (by omega)).ne'
  -- `v_r(c (c - 1) ⋯ (c - k)) ≤ v_r(c!) ≤ c < E`.
  have hfac : padicValNat r (c.descFactorial (k + 1)) ≤ padicValNat r c.factorial := by
    rw [← Nat.factorial_mul_descFactorial (show k + 1 ≤ c by omega),
      padicValNat.mul (Nat.factorial_ne_zero _) hc0]
    omega
  have hleg : padicValNat r c.factorial ≤ c := by
    have h := sub_one_mul_padicValNat_factorial (p := r) c
    have hr2 := hr.two_le
    have : padicValNat r c.factorial ≤ (r - 1) * padicValNat r c.factorial :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [padicValNat_eq_of_modEq hr hdc.symm hc0 hn0 (by omega)]
  omega

/-- Descending factorials with matching valuations: if `v_r(n - i) = v_r(c - i)` for every
`i ≤ k`, with `k < n` and `k < c`, then `v_r(n (n - 1) ⋯ (n - k)) = v_r(c (c - 1) ⋯ (c - k))`. -/
@[category API, AMS 11]
theorem padicValNat_descFactorial_eq {r n c : ℕ} (hr : r.Prime) (k : ℕ) (hn : k < n) (hc : k < c)
    (h : ∀ i ≤ k, padicValNat r (n - i) = padicValNat r (c - i)) :
    padicValNat r (n.descFactorial (k + 1)) = padicValNat r (c.descFactorial (k + 1)) := by
  have := Fact.mk hr
  induction k with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    rw [Nat.descFactorial_succ n (k + 1), Nat.descFactorial_succ c (k + 1),
      padicValNat.mul (by omega) (Nat.descFactorial_pos.2 (by omega)).ne',
      padicValNat.mul (by omega) (Nat.descFactorial_pos.2 (by omega)).ne',
      h (k + 1) le_rfl, ih (by omega) (by omega) fun i hi => h i (by omega)]

/-- `v_r(c (c - 1) ⋯ (c - k)) ≤ c` for `k < c`. -/
@[category API, AMS 11]
theorem padicValNat_descFactorial_le_self {r c k : ℕ} (hr : r.Prime) (hkc : k < c) :
    padicValNat r (c.descFactorial (k + 1)) ≤ c := by
  have := Fact.mk hr
  have hc0 : c.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.2 (by omega)).ne'
  have hfac : padicValNat r (c.descFactorial (k + 1)) ≤ padicValNat r c.factorial := by
    rw [← Nat.factorial_mul_descFactorial (show k + 1 ≤ c by omega),
      padicValNat.mul (Nat.factorial_ne_zero _) hc0]
    omega
  have h := sub_one_mul_padicValNat_factorial (p := r) c
  have hr2 := hr.two_le
  have : padicValNat r c.factorial ≤ (r - 1) * padicValNat r c.factorial :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **Small primes at the top of a run, in the form of the Gemini session's `hsmall_carry`.**
Let `n = N_{L-1}` be the top of a run with `v_r(n - i) = v_r(c - i)` for `i ≤ k`, where
`c = 2L + β`, and let `E ≤ v_r(C(2n, n))` with `k < c ≤ E`. Then
`v_r(n (n - 1) ⋯ (n - k)) ≤ v_r(C(2n, n))`. -/
@[category API, AMS 11]
theorem padicValNat_descFactorial_le_of_valuations {r n c E k : ℕ} (hr : r.Prime) (hkn : k < n)
    (hkc : k < c) (hcE : c ≤ E) (hE : E ≤ padicValNat r n.centralBinom)
    (h : ∀ i ≤ k, padicValNat r (n - i) = padicValNat r (c - i)) :
    padicValNat r (n.descFactorial (k + 1)) ≤ padicValNat r n.centralBinom := by
  rw [padicValNat_descFactorial_eq hr k hkn hkc h]
  exact (padicValNat_descFactorial_le_self hr hkc).trans (hcE.trans hE)

/-- Each factor of a descending factorial has at most its valuation: for `i ≤ k < n`,
`v_p(n - i) ≤ v_p(n (n - 1) ⋯ (n - k))`. -/
@[category API, AMS 11]
theorem padicValNat_sub_le_descFactorial {p n k i : ℕ} (hp : p.Prime) (hi : i ≤ k)
    (hn : k + 1 ≤ n) : padicValNat p (n - i) ≤ padicValNat p (n.descFactorial (k + 1)) := by
  have := Fact.mk hp
  have hD0 : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.2 hn).ne'
  have hdvd : n - i ∣ n.descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
  exact (padicValNat_dvd_iff_le hD0).1 (pow_padicValNat_dvd.trans hdvd)

/-- **Assembly for Problem 396.** Let `k + 1 ≤ n`. Suppose that every prime `p ≤ k + 1`
satisfies `v_p(n (n - 1) ⋯ (n - k)) ≤ v_p(C(2n, n))`, and that every prime `p > k + 1` satisfies
`v_p(n - i) ≤ v_p(C(2n, n))` for each `i ≤ k`. Then `n (n - 1) ⋯ (n - k) ∣ C(2n, n)`. -/
@[category API, AMS 11]
theorem descFactorial_dvd_centralBinom {n k : ℕ} (hn : k + 1 ≤ n)
    (hsmall : ∀ p, p.Prime → p ≤ k + 1 →
      padicValNat p (n.descFactorial (k + 1)) ≤ padicValNat p n.centralBinom)
    (hlarge : ∀ p, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ padicValNat p n.centralBinom) :
    n.descFactorial (k + 1) ∣ n.centralBinom := by
  have hD0 : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.2 hn).ne'
  refine (Nat.factorization_prime_le_iff_dvd hD0 (Nat.centralBinom_ne_zero n)).1 fun p hp => ?_
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  rcases le_or_gt p (k + 1) with hpk | hpk
  · exact hsmall p hp hpk
  by_cases hdvd : p ∣ n.descFactorial (k + 1)
  · rw [Nat.descFactorial_eq_prod_range] at hdvd ⊢
    obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hik : i ≤ k := by have := Finset.mem_range.1 hi; omega
    have hrest : ¬ p ∣ ∏ i' ∈ (Finset.range (k + 1)).erase i, (n - i') := by
      intro h
      obtain ⟨i', hi', hpi'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      obtain ⟨hne, hi'r⟩ := Finset.mem_erase.1 hi'
      have hi'k : i' ≤ k := by have := Finset.mem_range.1 hi'r; omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : p ∣ (n - i') - (n - i) := Nat.dvd_sub hpi' hpi
        have h0 : 0 < (n - i') - (n - i) := by omega
        have := Nat.le_of_dvd h0 this
        omega
      · have : p ∣ (n - i) - (n - i') := Nat.dvd_sub hpi hpi'
        have h0 : 0 < (n - i) - (n - i') := by omega
        have := Nat.le_of_dvd h0 this
        omega
    have hrest0 : ∏ i' ∈ (Finset.range (k + 1)).erase i, (n - i') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i' hi' => by
        have := Finset.mem_range.1 (Finset.mem_erase.1 hi').2; omega
    rw [← Finset.mul_prod_erase _ _ hi, padicValNat.mul (by omega) hrest0,
      padicValNat.eq_zero_of_not_dvd hrest, add_zero]
    exact hlarge p hp hpk i hik
  · rw [padicValNat.eq_zero_of_not_dvd hdvd]; exact Nat.zero_le _

end Erdos396.Transfer
