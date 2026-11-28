import Erdos389396.Erdos389Aurifeuillian
import Erdos389396.Erdos396
import FormalConjectures.ErdosProblems.«396»
import FormalConjectures.ErdosProblems.«389»

/-! Axiom and statement checks for the main theorems. -/

open Erdos389Proofs

#print axioms erdos_396_of_schinzel_H
#print axioms erdos_396_of_schinzel_H_statement
#print axioms erdos_389_of_schinzel_H
#print axioms erdos_389_of_schinzel_H_statement
#print axioms erdos_396_zero_through_two
#print axioms erdos_396_large_prime_barrier
#print axioms erdos_389_one_through_seven_infinitely_many

-- The conditional corollaries have exactly the types of the (open) statements
-- `Erdos396.erdos_396` and `Erdos389.erdos_389` from formal-conjectures.
open Erdos389Proofs in
example (hH : SchinzelHypothesisH) : type_of% Erdos396.erdos_396 :=
  erdos_396_of_schinzel_H_statement hH

open Erdos389Proofs in
example (hH : SchinzelHypothesisH) : type_of% Erdos389.erdos_389 :=
  erdos_389_of_schinzel_H_statement hH
