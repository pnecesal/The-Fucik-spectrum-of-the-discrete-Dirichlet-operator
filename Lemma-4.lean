import Mathlib

/-!
# Lemma 4: Turán identity for Chebyshev polynomials of the second kind

From: I. Looseová, P. Nečesal, "Linear Algebra and its Applications 553 (2018) 58–103"

## Setup

For all λ ∈ ℝ and k ∈ ℤ, define
  V_k^λ := U_k((2-λ)/2)
where U_k are the Chebyshev polynomials of the second kind.

## Lemma 4
For all λ ∈ ℝ and k ∈ ℤ:
  (V_k^λ)² - V_{k+1}^λ · V_{k-1}^λ = 1
-/

open Polynomial.Chebyshev Polynomial

/-- `V lam k` is the Chebyshev polynomial of the second kind `U_k` evaluated at `(2 - lam) / 2`. -/
noncomputable def V (lam : ℝ) (k : ℤ) : ℝ :=
  (U ℝ k).eval ((2 - lam) / 2)

/-
The polynomial-level Turán identity: `U_k ^ 2 - U_{k+1} * U_{k-1} = 1`.
-/
theorem chebyshev_U_sq_sub_mul {R : Type*} [CommRing R] (k : ℤ) :
    (U R k) ^ 2 - U R (k + 1) * U R (k - 1) = 1 := by
  have h_ind : ∀ (n : ℤ), (U R (n + 1) ^ 2 - U R (n + 2) * U R n = 1) → (U R n ^ 2 - U R (n + 1) * U R (n - 1) = 1) := by
    intro n hn;
    rw [ show n + 2 = n + 1 + 1 by ring, show n - 1 = n - 1 by ring, U_add_one, U_sub_one ] at *;
    rw [ show n + 1 + 1 = n + 2 by ring, U_add_two ] at hn; linear_combination' hn;
  have h_ind : ∀ (n : ℤ), (U R n ^ 2 - U R (n + 1) * U R (n - 1) = 1) → (U R (n + 1) ^ 2 - U R (n + 2) * U R n = 1) := by
    intro n hn;
    rw [ show U R ( n + 2 ) = 2 * Polynomial.X * U R ( n + 1 ) - U R n from U_add_two R n ] ; ring;
    grind +suggestions;
  induction' k using Int.induction_on with n ihn n ihn;
  · simp +decide;
  · convert h_ind n ihn using 1 ; ring;
  · grind

/-
**Lemma 4** (Looseová–Nečesal). For all `lam : ℝ` and `k : ℤ`,
  `(V lam k) ^ 2 - V lam (k + 1) * V lam (k - 1) = 1`.
-/
theorem lemma4 (lam : ℝ) (k : ℤ) :
    (V lam k) ^ 2 - V lam (k + 1) * V lam (k - 1) = 1 := by
  convert congr_arg ( Polynomial.eval ( ( 2 - lam ) / 2 ) ) ( chebyshev_U_sq_sub_mul k ) using 1 ; ring;
  · norm_num [ V ] ; ring;
  · norm_num