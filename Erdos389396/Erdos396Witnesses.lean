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
# Erdős Problem 396: kernel-checked witnesses for `k ≤ 9`

*Reference:* [erdosproblems.com/396](https://www.erdosproblems.com/396)

`Erdos396.erdos_396` asks, for every `k`, for some `n` with `n (n - 1) ⋯ (n - k) ∣ C(2n, n)`.
This file proves the statement for every `k ≤ 9`. For `k ≥ 1` the witness `n` is the smallest
one, found by a computer search:

| `k` | 0, 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| `n` | 2 | 2480 | 8178 | 45153 | 3648841 | 7979090 | 101130029 | 339949252 | 1019547844 |

A certificate lists the prime factorization of `n (n - 1) ⋯ (n - k)`. The kernel checks the
product, the primality of each prime by trial division, and, for each prime power `p^e`, that
`n + n` has at least `e` carries in base `p` (Kummer's theorem). No `native_decide` is used.

* `CertOk`: the certificate conditions.
* `descFactorial_dvd_centralBinom_of_certOk`: a valid certificate gives the divisibility.
* `erdos_396_le_nine`: the statement of `Erdos396.erdos_396` for `k ≤ 9`.
-/

@[expose] public section

namespace Erdos396.Witnesses

/-- Trial division with fuel `f`: `true` if no `m` with `d ≤ m` and `m * m ≤ p` divides `p`. -/
def trialDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else p % d != 0 && trialDiv p f (d + 1)

/-- Trial division is sound: if no `m ∈ [2, d)` divides `p` and `trialDiv p f d`, then `p` is
prime. -/
@[category API, AMS 11]
theorem prime_of_trialDiv {p : ℕ} (hp : 2 ≤ p) {f d : ℕ} (hd : 2 ≤ d)
    (hsmall : ∀ m, 2 ≤ m → m < d → ¬ m ∣ p) (h : trialDiv p f d = true) : p.Prime := by
  induction f generalizing d with
  | zero => simp [trialDiv] at h
  | succ f ih =>
    unfold trialDiv at h
    split_ifs at h with hpd
    · by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
      have hlt : p.minFac < d := by
        by_contra hge
        have hge' : d ≤ p.minFac := not_lt.1 hge
        have : d * d ≤ p.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge' hge'
        omega
      exact hsmall _ hm2 hlt (Nat.minFac_dvd p)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      refine ih (by omega) (fun m hm2 hmd hdvd => ?_) h.2
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmd with hlt | rfl
      · exact hsmall m hm2 hlt hdvd
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)

/-- The number of carries in `n + n` in base `p` at the levels `1, …, b - 1`. -/
def kummerCount (p n b : ℕ) : ℕ :=
  ((Finset.Ico 1 b).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card

/-- Kummer's theorem: `e` carries in `n + n` in base `p` give `p^e ∣ C(2n, n)`. -/
@[category API, AMS 11]
theorem pow_dvd_centralBinom_of_le_kummerCount {p n b e : ℕ} (hp : p.Prime) (hb0 : 0 < b)
    (hb : 2 * n < 2 ^ b) (he : e ≤ kummerCount p n b) : p ^ e ∣ n.centralBinom := by
  have := Fact.mk hp
  have hlog : Nat.log p (n + n) < b := by
    refine Nat.log_lt_of_lt_pow' hb0.ne' ?_
    calc n + n = 2 * n := (two_mul n).symm
      _ < 2 ^ b := hb
      _ ≤ p ^ b := Nat.pow_le_pow_left hp.two_le b
  have hv := padicValNat_choose' (p := p) (n := n) (k := n) hlog
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact (pow_dvd_pow p (he.trans hv.symm.le)).trans pow_padicValNat_dvd

/-- A product of powers of distinct primes, each dividing `X`, divides `X`. -/
@[category API, AMS 11]
theorem prod_pow_dvd {X : ℕ} : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
    (∀ pe ∈ L, pe.1.Prime ∧ pe.1 ^ pe.2 ∣ X) → (L.map fun pe => pe.1 ^ pe.2).prod ∣ X
  | [], _, _ => by simp
  | (p, e) :: L, hnd, h => by
    simp only [List.map_cons, List.prod_cons, List.nodup_cons] at hnd ⊢
    have hrest := prod_pow_dvd L hnd.2 fun pe hpe => h pe (List.mem_cons_of_mem _ hpe)
    have hp := (h (p, e) List.mem_cons_self).1
    have hcop : Nat.Coprime (p ^ e) (L.map fun pe => pe.1 ^ pe.2).prod := by
      refine Nat.Coprime.pow_left _ (Nat.coprime_list_prod_right_iff.2 fun q hq => ?_)
      obtain ⟨⟨r, f⟩, hrf, rfl⟩ := List.mem_map.1 hq
      have hr := (h (r, f) (List.mem_cons_of_mem _ hrf)).1
      have hne : p ≠ r := fun hpr => hnd.1 (hpr ▸ List.mem_map_of_mem hrf)
      exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hr).2 hne)
    exact hcop.mul_dvd_of_dvd_of_dvd (h (p, e) List.mem_cons_self).2 hrest

/-- A certificate for `n (n - 1) ⋯ (n - k) ∣ C(2n, n)`: the prime factorization `L` of the
product, with distinct primes checked by trial division, `2n < 2^b`, and for each `p^e` in `L` at
least `e` carries in `n + n` in base `p`. -/
def CertOk (n k b : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (L.map fun pe => pe.1 ^ pe.2).prod = n.descFactorial (k + 1) ∧ (L.map Prod.fst).Nodup ∧
    0 < b ∧ 2 * n < 2 ^ b ∧
    ∀ pe ∈ L, 2 ≤ pe.1 ∧ trialDiv pe.1 pe.1 2 = true ∧ pe.2 ≤ kummerCount pe.1 n b

instance (n k b : ℕ) (L : List (ℕ × ℕ)) : Decidable (CertOk n k b L) := by
  unfold CertOk; infer_instance

/-- A valid certificate gives `n (n - 1) ⋯ (n - k) ∣ C(2n, n)`. -/
@[category API, AMS 11]
theorem descFactorial_dvd_centralBinom_of_certOk {n k b : ℕ} {L : List (ℕ × ℕ)}
    (h : CertOk n k b L) : n.descFactorial (k + 1) ∣ n.centralBinom := by
  obtain ⟨hprod, hnd, hb0, hb, hL⟩ := h
  rw [← hprod]
  refine prod_pow_dvd L hnd fun pe hpe => ?_
  obtain ⟨h2, ht, hc⟩ := hL pe hpe
  have hp := prime_of_trialDiv h2 le_rfl (fun m hm hm' _ => by omega) ht
  exact ⟨hp, pow_dvd_centralBinom_of_le_kummerCount hp hb0 hb hc⟩

/-- Erdős Problem 396 for `k = 0` with `n = 2`. -/
@[category research solved, AMS 11]
theorem erdos_396_zero : Nat.descFactorial 2 1 ∣ Nat.centralBinom 2 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 0) (b := 3) (L :=
      [(2, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 2`: `n = 2480` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_two : Nat.descFactorial 2480 3 ∣ Nat.centralBinom 2480 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 2) (b := 13) (L :=
      [(2, 5), (3, 1), (5, 1), (7, 1), (31, 1), (37, 1), (59, 1), (67, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 3`: `n = 8178` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_three : Nat.descFactorial 8178 4 ∣ Nat.centralBinom 8178 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 3) (b := 14) (L :=
      [(2, 5), (3, 2), (5, 2), (7, 1), (13, 1), (17, 1), (29, 1), (37, 1), (47, 1), (73, 1),
       (109, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 4`: `n = 45153` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_four : Nat.descFactorial 45153 5 ∣ Nat.centralBinom 45153 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 4) (b := 17) (L :=
      [(2, 6), (3, 3), (5, 2), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (43, 1), (83, 1),
       (151, 1), (163, 1), (173, 1), (277, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 5`: `n = 3648841` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_five : Nat.descFactorial 3648841 6 ∣ Nat.centralBinom 3648841 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 5) (b := 23) (L :=
      [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (41, 1), (53, 1), (61, 1),
       (127, 1), (157, 1), (383, 1), (1171, 1), (1187, 1), (1361, 1), (1427, 1), (2339, 1),
       (2557, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 6`: `n = 7979090` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_six : Nat.descFactorial 7979090 7 ∣ Nat.centralBinom 7979090 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 6) (b := 24) (L :=
      [(2, 8), (3, 3), (5, 2), (7, 1), (13, 1), (17, 1), (19, 1), (29, 1), (31, 1), (37, 1),
       (233, 1), (331, 1), (379, 1), (503, 1), (509, 1), (547, 1), (569, 1), (673, 1), (709, 1),
       (761, 1), (3677, 1), (3919, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 7`: `n = 101130029` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_seven : Nat.descFactorial 101130029 8 ∣ Nat.centralBinom 101130029 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 7) (b := 28) (L :=
      [(2, 7), (3, 2), (5, 2), (7, 3), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1), (37, 1),
       (41, 1), (43, 1), (83, 1), (113, 1), (149, 1), (167, 1), (347, 1), (1039, 1), (1187, 1),
       (1597, 1), (1657, 1), (2543, 1), (3259, 1), (5113, 1), (6047, 1), (12433, 1), (14083, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 8`: `n = 339949252` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_eight : Nat.descFactorial 339949252 9 ∣ Nat.centralBinom 339949252 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 8) (b := 30) (L :=
      [(2, 12), (3, 5), (5, 4), (7, 1), (11, 1), (13, 2), (23, 1), (29, 1), (41, 1), (73, 1),
       (79, 1), (191, 1), (331, 1), (491, 1), (541, 1), (701, 1), (743, 1), (859, 1), (1279, 1),
       (1583, 1), (2383, 1), (2539, 1), (4127, 1), (5417, 1), (6247, 1), (6997, 1), (20593, 1),
       (25643, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 9`: `n = 1019547844` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_nine : Nat.descFactorial 1019547844 10 ∣ Nat.centralBinom 1019547844 :=
  descFactorial_dvd_centralBinom_of_certOk (k := 9) (b := 31) (L :=
      [(2, 12), (3, 5), (5, 2), (7, 2), (11, 1), (13, 1), (23, 1), (29, 1), (31, 1), (37, 1),
       (61, 1), (67, 1), (137, 1), (179, 1), (181, 1), (199, 1), (409, 1), (557, 1), (653, 1),
       (751, 1), (811, 1), (1039, 1), (1217, 1), (1223, 1), (2731, 1), (2741, 1), (13127, 1),
       (15013, 1), (18839, 1), (19417, 1), (22637, 1), (34259, 1), (42979, 1)])
    (by decide +kernel)

/-- Erdős Problem 396 for `k = 1`: `n = 2` is the smallest witness (computer search). -/
@[category research solved, AMS 11]
theorem erdos_396_one : Nat.descFactorial 2 2 ∣ Nat.centralBinom 2 := by decide

/-- **Erdős Problem 396 for `k ≤ 9`:** for every `k ≤ 9` there is `n` with
`n (n - 1) ⋯ (n - k) ∣ C(2n, n)`. -/
@[category research solved, AMS 11]
theorem erdos_396_le_nine : ∀ k ≤ 9, ∃ n, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k hk
  interval_cases k
  · exact ⟨_, erdos_396_zero⟩
  · exact ⟨_, erdos_396_one⟩
  · exact ⟨_, erdos_396_two⟩
  · exact ⟨_, erdos_396_three⟩
  · exact ⟨_, erdos_396_four⟩
  · exact ⟨_, erdos_396_five⟩
  · exact ⟨_, erdos_396_six⟩
  · exact ⟨_, erdos_396_seven⟩
  · exact ⟨_, erdos_396_eight⟩
  · exact ⟨_, erdos_396_nine⟩

end Erdos396.Witnesses
