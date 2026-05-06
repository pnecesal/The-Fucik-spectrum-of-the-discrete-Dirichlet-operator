import Mathlib

/-!
# Formalization of Lemma 6

From: Looseová, Nečesal, "Fučík spectrum of the Dirichlet matrix",
Linear Algebra and its Applications 553 (2018) 58–103.

## Overview

Lemma 6 states that for a solution `u` of the linear recurrence
  `u(k+1) = c·u(k) - u(k-1)` (with `c = 2 - λ`),
the ratio `q_k = u(k)/u(k-1)` can be computed via the Möbius transformation
  `q_k = W^λ_k(q_0)`.

We formalize this over `ℕ` using the parameter `c = 2 - λ`. The key ingredients are:
- `chebyV c n` : Chebyshev-like sequence with V(0) = 0, V(1) = 1, V(n+2) = c·V(n+1) - V(n)
- `chebyV_turan` : Turán identity V(n+1)² - V(n+2)·V(n) = 1 (Lemma 4)
- `solution_formula` : u(n+1) = u(1)·V(n+1) - u(0)·V(n) (Equation 14)
- `lemma6` : u(n+1)/u(n) = W_n(u(1)/u(0)) (Lemma 6)
-/

set_option maxHeartbeats 800000

/-- Chebyshev-like sequence satisfying V(0) = 0, V(1) = 1, V(n+2) = c·V(n+1) - V(n).
    This equals `U_{n-1}(c/2)`, where `U_k` is the Chebyshev polynomial of the second kind.
    In the paper's notation with `λ` and `c = 2 - λ`: `chebyV c (n+1) = V^λ_n`. -/
def chebyV (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => c * chebyV c (n + 1) - chebyV c n

@[simp] lemma chebyV_zero (c : ℝ) : chebyV c 0 = 0 := rfl
@[simp] lemma chebyV_one (c : ℝ) : chebyV c 1 = 1 := rfl
@[simp] lemma chebyV_succ_succ (c : ℝ) (n : ℕ) :
    chebyV c (n + 2) = c * chebyV c (n + 1) - chebyV c n := rfl

/-
**Lemma 4** (Turán identity for Chebyshev polynomials of the second kind):
    `V(n+1)² - V(n+2)·V(n) = 1` for all `n`.
    This shows that the associated Möbius transformation has determinant 1.
-/
theorem chebyV_turan (c : ℝ) (n : ℕ) :
    chebyV c (n + 1) ^ 2 - chebyV c (n + 2) * chebyV c n = 1 := by
  induction n <;> simp_all +decide [ chebyV ] ; ring;
  rw [ add_comm 1 ] ; linarith

/-
**Solution formula** (Equation 14, the key content of Lemma 6):
    Any sequence satisfying `u(n+2) = c·u(n+1) - u(n)` satisfies
    `u(n+1) = u(1)·V(n+1) - u(0)·V(n)` for all `n`.
    This expresses the general term of the solution in terms of the initial conditions
    and the Chebyshev-like sequence.
-/
theorem solution_formula (c : ℝ) (u : ℕ → ℝ)
    (hu : ∀ n, u (n + 2) = c * u (n + 1) - u n) (n : ℕ) :
    u (n + 1) = u 1 * chebyV c (n + 1) - u 0 * chebyV c n := by
  induction' n using Nat.strong_induction_on with n ih;
  rcases n with ( _ | _ | n ) <;> norm_num at *;
  · linarith [ hu 0 ];
  · rw [ hu, ih _ le_rfl, ih _ ( Nat.le_succ _ ) ] ; ring;
    rw [ show 2 + n = n + 2 by ring, show 1 + n = n + 1 by ring ] ; rw [ chebyV_succ_succ ] ; ring;

/-- The Möbius transformation `W^λ_k` from Definition 5 of the paper.
    For `k ≥ 1`: `W(c, k, q) = (q·V(k+1) - V(k)) / (q·V(k) - V(k-1))`
    For `k = 0`: `W(c, 0, q) = q` (identity transformation).

    In the paper's notation: `moebiusW c k` corresponds to `W^λ_k` where `c = 2 - λ`. -/
noncomputable def moebiusW (c : ℝ) : ℕ → ℝ → ℝ
  | 0, q => q
  | (n + 1), q =>
    (q * chebyV c (n + 2) - chebyV c (n + 1)) /
    (q * chebyV c (n + 1) - chebyV c n)

/-
Auxiliary algebraic lemma: `(a*x - b*y) / (a*y - b*z) = ((a/b)*x - y) / ((a/b)*y - z)`
    when `b ≠ 0`. This converts between the "homogeneous" and "ratio" forms.
-/
lemma div_ratio_eq {a b x y z : ℝ} (hb : b ≠ 0) :
    (a * x - b * y) / (a * y - b * z) =
    ((a / b) * x - y) / ((a / b) * y - z) := by
  grind

/-
**Lemma 6**: The ratio `u(n+1)/u(n)` equals the Möbius transformation `W_n`
    applied to the initial ratio `u(1)/u(0)`.

    In the paper's notation: `q_{n+1} = W^λ_n(q_1)`, where `q_k = u(k)/u(k-1)`
    and `q_1 = u(1)/u(0)`.

    This is the ℕ-indexed version of Lemma 6 from the paper
    (which states `q_k = W^λ_k(q_0)` for `k ∈ ℤ`). The shift by 1 comes from
    using `q_1 = u(1)/u(0)` as the "seed" instead of `q_0 = u(0)/u(-1)`.

    **Hypotheses**: `u(n) ≠ 0` (so the ratio is defined) and `u(0) ≠ 0`
    (so the seed ratio `u(1)/u(0)` is defined; the case `u(0) = 0` corresponds
    to `q_1 = ∞` in the paper's extended real formulation).
-/
theorem lemma6 (c : ℝ) (u : ℕ → ℝ)
    (hu : ∀ n, u (n + 2) = c * u (n + 1) - u n) (n : ℕ)
    (hun : u n ≠ 0) (hu0 : u 0 ≠ 0) :
    u (n + 1) / u n = moebiusW c n (u 1 / u 0) := by
  induction' n with n ih;
  · rfl;
  · -- By the solution formula, we can write u (n + 2) and u (n + 1) in terms of chebyV.
    have h_sol : u (n + 2) = u 1 * chebyV c (n + 2) - u 0 * chebyV c (n + 1) ∧ u (n + 1) = u 1 * chebyV c (n + 1) - u 0 * chebyV c n := by
      exact ⟨ solution_formula c u hu _, solution_formula c u hu _ ⟩;
    convert div_ratio_eq hu0 using 1 ; aesop