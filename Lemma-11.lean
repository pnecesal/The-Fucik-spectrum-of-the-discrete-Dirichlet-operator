import Mathlib

open Polynomial.Chebyshev Polynomial Real

noncomputable section

/-! # Lemma 11 from Looseová–Nečesal (2018)

We formalize and prove Lemma 11 from:
I. Looseová, P. Nečesal, "The Fučík spectrum of the discrete Dirichlet operator",
Linear Algebra and its Applications 553 (2018), 58–103.

## Definitions

We introduce:
- `ChebyV l k`: the value V^λ_k = U_k((2 - λ)/2), where U_k is the k-th Chebyshev
  polynomial of the second kind.
- `MobiusW l k q`: the Möbius transformation W^λ_k(q) from Definition 5 of the paper.

## Main result

**Lemma 11**: For k ∈ ℕ, k ≥ 2, the Möbius transformation W^λ_k is the identity
if and only if there exists j ∈ {1, …, k − 1} such that (2 − λ)/2 = cos(jπ/k).
-/

/-- V^λ_k = U_k((2-λ)/2), where U_k is the k-th Chebyshev polynomial of the second kind. -/
def ChebyV (l : ℝ) (k : ℤ) : ℝ :=
  (U ℝ k).eval ((2 - l) / 2)

/-- The Möbius transformation W^λ_k from Definition 5 of the paper,
defined on ℝ (using Lean's junk value 0 for division by zero). -/
def MobiusW (l : ℝ) (k : ℤ) (q : ℝ) : ℝ :=
  (q * ChebyV l k - ChebyV l (k - 1)) / (q * ChebyV l (k - 1) - ChebyV l (k - 2))

/-- U₋₁ = 0, so ChebyV l (-1) = 0. -/
lemma chebyV_neg_one (l : ℝ) : ChebyV l (-1) = 0 := by
  simp [ChebyV, U_neg_one]

/-- U₀ = 1, so ChebyV l 0 = 1. -/
lemma chebyV_zero (l : ℝ) : ChebyV l 0 = 1 := by
  simp [ChebyV, U_zero]

/-
ChebyV satisfies the three-term recurrence from equation (13).
-/
lemma chebyV_recurrence (l : ℝ) (k : ℤ) :
    ChebyV l (k + 1) = (2 - l) * ChebyV l k - ChebyV l (k - 1) := by
  unfold ChebyV;
  convert congr_arg ( Polynomial.eval ( ( 2 - l ) / 2 ) ) ( Polynomial.Chebyshev.U_add_two ℝ ( k - 1 ) ) using 1 <;> norm_num ; ring;
  · rw [ show 1 + k = k + 1 by ring, show -1 + k = k - 1 by ring ] ; erw [ Polynomial.Chebyshev.U_add_one ] ; norm_num ; ring;
  · exact Or.inl <| by ring;

/-
The Turán-type identity (V^λ_k)² - V^λ_{k+1} · V^λ_{k-1} = 1 (Lemma 4).
-/
lemma chebyV_turan (l : ℝ) (k : ℤ) :
    ChebyV l k ^ 2 - ChebyV l (k + 1) * ChebyV l (k - 1) = 1 := by
  unfold ChebyV;
  induction' k using Int.induction_on with n ihn n ihn;
  · norm_num [ Polynomial.Chebyshev.U ];
  · erw [ show ( U ℝ ( n + 1 + 1 ) : Polynomial ℝ ) = 2 * Polynomial.X * U ℝ ( n + 1 ) - U ℝ n by exact mod_cast U_add_two ℝ ( n : ℤ ) ] ; norm_num ; ring;
    convert ihn using 1 ; ring;
    rw [ show ( 1 + n : ℤ ) = n + 1 by ring, show ( -1 + n : ℤ ) = n - 1 by ring ] ; erw [ show ( U ℝ ( n + 1 ) : Polynomial ℝ ) = 2 * Polynomial.X * U ℝ n - U ℝ ( n - 1 ) by exact mod_cast U_add_one ℝ n ] ; norm_num ; ring;
  · have := Polynomial.Chebyshev.U_add_two ℝ ( -n - 1 );
    have := Polynomial.Chebyshev.U_add_two ℝ ( -n - 2 ) ; ring_nf at * ; simp_all +decide [ Polynomial.Chebyshev.U ] ;
    grind

/-
When ChebyV l (k-1) = 0, we have ChebyV l (k-2) = -ChebyV l k.
-/
lemma chebyV_of_mid_zero (l : ℝ) (k : ℤ) (h : ChebyV l (k - 1) = 0) :
    ChebyV l (k - 2) = -ChebyV l k := by
  have := chebyV_recurrence l ( k - 1 ) ; ring_nf at *; aesop;

/-
When ChebyV l (k-1) = 0, we have (ChebyV l k)² = 1.
-/
lemma chebyV_sq_of_mid_zero (l : ℝ) (k : ℤ) (h : ChebyV l (k - 1) = 0) :
    ChebyV l k ^ 2 = 1 := by
  -- Apply the Turán-type identity with k-1: ChebyV l (k-1)^2 - ChebyV l k * ChebyV l (k-2) = 1.
  have h_turan : ChebyV l (k - 1) ^ 2 - ChebyV l k * ChebyV l (k - 2) = 1 := by
    convert chebyV_turan l ( k - 1 ) using 1 ; ring;
  rw [ ← h_turan, h, zero_pow two_ne_zero, zero_sub, chebyV_of_mid_zero _ _ h ] ; ring

/-
When ChebyV l (k-1) = 0, ChebyV l k ≠ 0.
-/
lemma chebyV_ne_zero_of_mid_zero (l : ℝ) (k : ℤ) (h : ChebyV l (k - 1) = 0) :
    ChebyV l k ≠ 0 := by
  exact fun h' => by simpa [ h', h ] using chebyV_sq_of_mid_zero l k h;

/-
**Key algebraic lemma**: W^λ_k = id on ℝ if and only if V^λ_{k-1} = 0.
This is the algebraic content underlying Lemma 11.
-/
lemma mobiusW_eq_id_iff_chebyV (l : ℝ) (k : ℤ) :
    (∀ q : ℝ, MobiusW l k q = q) ↔ ChebyV l (k - 1) = 0 := by
  constructor <;> intro h <;> simp_all +decide [ MobiusW ];
  · have := h 0; have := h 1; have := h 2; norm_num at *;
    grind +extAll;
  · intro q
    rw [chebyV_of_mid_zero l k h]
    field_simp [chebyV_ne_zero_of_mid_zero l k h]

/-
The Chebyshev polynomial U_{k-1} vanishes at cos(jπ/k) for j ∈ {1,...,k-1}.
-/
lemma chebyU_eval_cos_root (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    (U ℝ (↑k - 1)).eval (cos (↑j * π / ↑k)) = 0 := by
  have := @Polynomial.Chebyshev.U_real_cos;
  specialize this ( j * Real.pi / k ) ( k - 1 ) ; ring_nf at *;
  norm_num [ add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( zero_lt_two.trans_le hk ) ] at *;
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero ( ne_of_gt ( Real.sin_pos_of_pos_of_lt_pi ( by positivity ) ( mul_lt_of_lt_one_right Real.pi_pos ( by rw [ inv_mul_lt_iff₀ ( by positivity ) ] ; norm_cast; linarith [ Nat.sub_add_cancel ( by linarith : 1 ≤ k ) ] ) ) ) ) ( this.trans ( Real.sin_eq_zero_iff.mpr ⟨ j, by push_cast; ring ⟩ ) )

/-
The natural degree of U_n is n for n ≥ 0.
-/
lemma chebyU_natDegree (n : ℕ) : (U ℝ (n : ℤ)).natDegree = n := by
  rw [ Polynomial.natDegree_eq_of_degree_eq_some ];
  -- By definition of Chebyshev polynomials, we know that U n is a polynomial of degree n.
  have h_deg : ∀ n : ℕ, Polynomial.degree (U ℝ n) = n := by
    grind +suggestions;
  exact h_deg n

/-
The values cos(jπ/k) for j = 1,...,k-1 are pairwise distinct.
-/
lemma cos_jpi_div_k_injective (k : ℕ) (hk : 2 ≤ k) :
    Set.InjOn (fun j : ℕ => cos (↑j * π / ↑k)) (Set.Icc 1 (k - 1)) := by
  intros j hj j' hj' h_eq;
  exact_mod_cast ( by apply_fun Real.arccos at h_eq; erw [ Real.arccos_cos, Real.arccos_cos ] at h_eq <;> nlinarith [ show ( j : ℝ ) ≥ 1 by exact_mod_cast hj.1, show ( j : ℝ ) ≤ k - 1 by exact le_tsub_of_add_le_right <| by norm_cast; linarith [ hj.2, Nat.sub_add_cancel ( by linarith : 1 ≤ k ) ], show ( j' : ℝ ) ≥ 1 by exact_mod_cast hj'.1, show ( j' : ℝ ) ≤ k - 1 by exact le_tsub_of_add_le_right <| by norm_cast; linarith [ hj'.2, Nat.sub_add_cancel ( by linarith : 1 ≤ k ) ], Real.pi_pos, mul_div_cancel₀ ( ( j : ℝ ) * Real.pi ) ( by positivity : ( k : ℝ ) ≠ 0 ), mul_div_cancel₀ ( ( j' : ℝ ) * Real.pi ) ( by positivity : ( k : ℝ ) ≠ 0 ) ] : ( j : ℝ ) = j' )

/-
If U_{k-1}(x) = 0 (for k ≥ 2), then x = cos(jπ/k) for some j ∈ {1,...,k-1}.
This is the "completeness" direction for Chebyshev roots.
-/
lemma chebyU_roots_complete (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx : (U ℝ (↑k - 1)).eval x = 0) :
    ∃ j ∈ Finset.Icc 1 (k - 1), x = cos (↑j * π / ↑k) := by
  have h_distinct_roots : Finset.card (Finset.image (fun j : ℕ => Real.cos ((j : ℝ) * Real.pi / k)) (Finset.Icc 1 (k - 1))) = k - 1 := by
    rw [ Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_one_sub_one ];
    convert cos_jpi_div_k_injective k hk using 1;
    norm_num [ Set.ext_iff ];
  -- Since $U_{k-1}$ is a polynomial of degree $k-1$ with $k-1$ distinct roots, it must be that $x$ is one of these roots.
  have h_poly_roots : (U ℝ (k - 1)) ≠ 0 ∧ (Finset.image (fun j : ℕ => Real.cos ((j : ℝ) * Real.pi / k)) (Finset.Icc 1 (k - 1))) ⊆ (Polynomial.roots (U ℝ (k - 1))).toFinset := by
    refine' ⟨ _, _ ⟩;
    · exact Polynomial.Chebyshev.U_ne_zero ℝ _ ( by linarith );
    · simp_all +decide [ Finset.subset_iff ];
      exact fun x j hj₁ hj₂ hj₃ => ⟨ by exact Polynomial.Chebyshev.U_ne_zero ℝ ( k - 1 ) ( by linarith ), by simpa [ hj₃.symm ] using chebyU_eval_cos_root k hk j hj₁ hj₂ ⟩;
  have h_poly_roots_card : (Polynomial.roots (U ℝ (k - 1))).toFinset.card ≤ k - 1 := by
    refine' le_trans ( Multiset.toFinset_card_le _ ) ( le_trans ( Polynomial.card_roots' _ ) _ );
    convert chebyU_natDegree ( k - 1 ) |> le_of_eq using 1 ; cases k <;> aesop;
  have h_poly_roots_eq : (Polynomial.roots (U ℝ (k - 1))).toFinset = Finset.image (fun j : ℕ => Real.cos ((j : ℝ) * Real.pi / k)) (Finset.Icc 1 (k - 1)) := by
    rw [ Finset.eq_of_subset_of_card_le h_poly_roots.2 ( by aesop ) ];
  replace h_poly_roots_eq := Finset.ext_iff.mp h_poly_roots_eq x; aesop;

/-- Characterization of roots of V^λ_{k-1} = U_{k-1}((2-λ)/2): the polynomial
vanishes if and only if (2-λ)/2 = cos(jπ/k) for some j ∈ {1,...,k-1}. -/
lemma chebyV_zero_iff_cos (k : ℕ) (hk : 2 ≤ k) (l : ℝ) :
    ChebyV l (↑k - 1) = 0 ↔
    ∃ j ∈ Finset.Icc 1 (k - 1), (2 - l) / 2 = cos (↑j * π / ↑k) := by
  constructor
  · intro h
    exact chebyU_roots_complete k hk _ h
  · intro ⟨j, hj, hx⟩
    simp only [Finset.mem_Icc] at hj
    rw [ChebyV, hx]
    exact chebyU_eval_cos_root k hk j hj.1 hj.2

/-- **Lemma 11** (Looseová–Nečesal, 2018). For k ∈ ℕ, k ≥ 2, the Möbius transformation
W^λ_k is the identity on ℝ if and only if there exists j ∈ {1, …, k − 1} such that
(2 − λ)/2 = cos(jπ/k), equivalently π/ω_λ = k/j where ω_λ = arccos((2 − λ)/2). -/
theorem lemma_11 (k : ℕ) (hk : 2 ≤ k) (l : ℝ) :
    (∀ q : ℝ, MobiusW l (↑k) q = q) ↔
    ∃ j ∈ Finset.Icc 1 (k - 1), (2 - l) / 2 = cos (↑j * π / ↑k) := by
  rw [mobiusW_eq_id_iff_chebyV, chebyV_zero_iff_cos k hk l]

/-
Corollary: the condition in Lemma 11 can also be stated using arccos.
-/
theorem lemma_11' (k : ℕ) (hk : 2 ≤ k) (l : ℝ) :
    (∀ q : ℝ, MobiusW l (↑k) q = q) ↔
    ∃ j ∈ Finset.Icc 1 (k - 1), arccos ((2 - l) / 2) = ↑j * π / ↑k := by
  convert lemma_11 k hk l using 1;
  constructor <;> rintro ⟨ j, hj₁, hj₂ ⟩;
  · by_cases hl : ( 2 - l ) / 2 ∈ Set.Icc ( -1 ) 1;
    · exact ⟨ j, hj₁, by rw [ ← hj₂, Real.cos_arccos hl.1 hl.2 ] ⟩;
    · cases lt_or_gt_of_ne ( show ( 2 - l ) / 2 ≠ 1 by rintro h; exact hl ⟨ by linarith, by linarith ⟩ ) <;> cases lt_or_gt_of_ne ( show ( 2 - l ) / 2 ≠ -1 by rintro h; exact hl ⟨ by linarith, by linarith ⟩ ) <;> simp_all +decide [ Real.arccos_of_one_le, Real.arccos_of_le_neg_one ];
      · rw [ Real.arccos_of_le_neg_one ] at hj₂ <;> try linarith;
        rw [ eq_div_iff ] at hj₂ <;> nlinarith [ Real.pi_pos, show ( j : ℝ ) < k by norm_cast; omega ];
      · linarith [ hl ( by linarith ) ];
      · linarith;
      · rw [ Real.arccos_of_one_le ] at hj₂ <;> try linarith;
        exact absurd hj₂ ( by exact ne_of_lt ( div_pos ( mul_pos ( Nat.cast_pos.mpr hj₁.1 ) Real.pi_pos ) ( Nat.cast_pos.mpr ( by linarith ) ) ) );
  · exact ⟨ j, hj₁, by rw [ hj₂, Real.arccos_cos ] <;> nlinarith [ Real.pi_pos, show ( j : ℝ ) ≥ 1 by exact_mod_cast Finset.mem_Icc.mp hj₁ |>.1, show ( j : ℝ ) ≤ k - 1 by exact le_tsub_of_add_le_right ( by norm_cast; linarith [ Finset.mem_Icc.mp hj₁ |>.2, Nat.sub_add_cancel ( by linarith : 1 ≤ k ) ] ), mul_div_cancel₀ ( ( j : ℝ ) * Real.pi ) ( by positivity : ( k : ℝ ) ≠ 0 ) ] ⟩

end