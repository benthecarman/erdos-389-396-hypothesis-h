/-
Copyright 2026 Ben Carman.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Erdos389396.Erdos389Aurifeuillian
public import Erdos389396.Erdos396
public import Erdos389396.Erdos396Witnesses

/-!
# Proofs of the Challenge statements

Each theorem is the corresponding result from `Erdos389Proofs` or
`Erdos396.Witnesses`, transported across the definitional equality of
`SchinzelHypothesisH` with `Erdos389Proofs.SchinzelHypothesisH`.
-/

@[expose] public section

namespace Erdos389396

/-- Same definition as in `Challenge`. -/
def SchinzelHypothesisH : Prop :=
  ∀ (fs : List (Polynomial ℤ)),
    (∀ P ∈ fs, Irreducible P ∧ 0 < P.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ ((p : ℤ) ∣ (fs.map (fun P => P.eval z)).prod)) →
    ∀ Z₀ : ℕ, ∃ z ≥ Z₀, ∀ P ∈ fs, 0 < P.eval (z : ℤ) ∧ (P.eval (z : ℤ)).natAbs.Prime

private theorem schinzelHypothesisH_iff :
    SchinzelHypothesisH ↔ Erdos389Proofs.SchinzelHypothesisH := by
  unfold SchinzelHypothesisH Erdos389Proofs.SchinzelHypothesisH
  rfl

theorem erdos_396_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ k N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n :=
  Erdos389Proofs.erdos_396_of_schinzel_H (schinzelHypothesisH_iff.mp hH)

theorem erdos_396_of_schinzel_H_statement (hH : SchinzelHypothesisH) :
    ∀ k : ℕ, ∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n :=
  Erdos389Proofs.erdos_396_of_schinzel_H_statement (schinzelHypothesisH_iff.mp hH)

theorem erdos_389_of_schinzel_H (hH : SchinzelHypothesisH) :
    ∀ n ≥ 1, ∀ k₀ : ℕ, ∃ k ≥ max k₀ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) :=
  Erdos389Proofs.erdos_389_of_schinzel_H (schinzelHypothesisH_iff.mp hH)

theorem erdos_389_of_schinzel_H_statement (hH : SchinzelHypothesisH) :
    ∀ n ≥ 1, ∃ k ≥ 1,
      ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) :=
  Erdos389Proofs.erdos_389_of_schinzel_H_statement (schinzelHypothesisH_iff.mp hH)

theorem erdos_396_zero_through_two :
    ∀ k ≤ 2, ∀ N₀ : ℕ, ∃ n ≥ max N₀ (k + 1),
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n :=
  Erdos389Proofs.erdos_396_zero_through_two

theorem erdos_396_le_nine :
    ∀ k ≤ 9, ∃ n, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n :=
  Erdos396.Witnesses.erdos_396_le_nine

end Erdos389396
