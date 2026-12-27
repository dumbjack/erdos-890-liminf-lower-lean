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

public import Mathlib

/-!
# Erdős Problem 890 (Erdős–Selfridge 1967 Lower Bound)

Formalized in Lean 4 by **Gemini Neon** for `google-deepmind/formal-conjectures`.

We prove `Erdos890.erdos_890.variants.liminf_lower_bound`:
for every $k \in \mathbb{N}$,
$$\liminf_{n \to \infty} \sum_{i=0}^{k-1} \omega(n + i) \ge k + \pi(k) - 1.$$

The proof is completely self-contained and elementary:
1. Explicit hypergeometric Padé approximants $(A_n(z), B_n(z))$ to $(1 - z)^{1/3}$,
   with exact algebraic cancellation up to $z^{2n}$ via polynomial interpolation over
   $\nu \in \{-n, \dots, n\}$, analytic remainder bound via the binomial series, and
   non-vanishing Wronskian via the 3-term recurrence.
2. Thue's finiteness theorem for pure cubic equations $b y^3 - a x^3 = d$ ($a, b, d \ge 1$).
3. Pólya's theorem (1918) that $B$-smooth integers have unbounded gaps.
4. The Erdős–Selfridge (1967) counting argument splitting prime factors into $p \le k$
   and $p > k$.
-/

@[expose] public section

open Filter Finset Real Polynomial
open scoped Nat.Prime ArithmeticFunction.omega Topology

namespace Erdos890

section Helpers

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  rfl

/-! ### Section 1: Generalized binomial coefficients `Ring.choose` -/

private lemma descPochhammer_int_smeval (x : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval x = ∏ j ∈ range k, (x - (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, prod_range_succ, ih]
    simp [nsmul_eq_mul]

private lemma ringChoose_eq_prod (x : ℝ) (k : ℕ) :
    Ring.choose x k = (∏ j ∈ range k, (x - (j : ℝ))) / (k.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, div_eq_inv_mul, descPochhammer_int_smeval]

private lemma ringChoose_succ (x : ℝ) (k : ℕ) :
    Ring.choose x (k + 1) = Ring.choose x k * (x - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod, prod_range_succ, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma ringChoose_natCast_eq (r k : ℕ) :
    Ring.choose (r : ℝ) k = (Nat.choose r k : ℝ) := by
  rw [Ring.choose_natCast]

private lemma ringChoose_poly_exists (k : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ k ∧ ∀ x : ℝ, P.eval x = Ring.choose x k := by
  refine ⟨Polynomial.C ((k.factorial : ℝ)⁻¹) * descPochhammer ℝ k, ?_, ?_⟩
  · calc (Polynomial.C ((k.factorial : ℝ)⁻¹) * descPochhammer ℝ k).natDegree
        ≤ (Polynomial.C ((k.factorial : ℝ)⁻¹)).natDegree + (descPochhammer ℝ k).natDegree :=
          Polynomial.natDegree_mul_le
      _ = 0 + k := by simp [descPochhammer_natDegree]
      _ = k := zero_add k
  · intro x
    rw [Polynomial.eval_mul, Polynomial.eval_C, ringChoose_eq_prod, div_eq_inv_mul]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, prod_range_succ, ih]

private lemma poly_eq_zero_of_nat_roots {P : ℝ[X]} (h : ∀ r : ℕ, P.eval (r : ℝ) = 0) :
    P = 0 := by
  by_contra hne
  have hinf : Set.Infinite {x : ℝ | P.eval x = 0} := by
    refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ => (r : ℝ)) Nat.cast_injective ?_
    intro r
    exact h r
  exact hinf (P.roots.toFinset.finite_toSet.subset fun x hx => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hx)

private lemma poly_eq_zero_of_int_roots {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d)
    (h : ∀ r : ℤ, -(d : ℤ) ≤ r → r ≤ (d : ℤ) → P.eval (r : ℝ) = 0) :
    P = 0 := by
  by_contra hne
  have hcard : (Finset.Icc (-(d : ℤ)) (d : ℤ)).card ≤ P.roots.card := by
    have hinj : Set.InjOn (fun r : ℤ => (r : ℝ)) (Finset.Icc (-(d : ℤ)) (d : ℤ)) :=
      fun _ _ _ _ h' => Int.cast_injective h'
    calc (Finset.Icc (-(d : ℤ)) (d : ℤ)).card
        = ((Finset.Icc (-(d : ℤ)) (d : ℤ)).image (fun r : ℤ => (r : ℝ))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          rw [Finset.mem_Icc] at hr
          simp [Polynomial.mem_roots hne, h r hr.1 hr.2]
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle := Polynomial.card_roots' P
  have hIcc : (Finset.Icc (-(d : ℤ)) (d : ℤ)).card = 2 * d + 1 := by
    rw [Int.card_Icc]
    omega
  omega

private lemma ringChoose_add_real (x y : ℝ) (m : ℕ) :
    Ring.choose (x + y) m = ∑ k ∈ range (m + 1), Ring.choose x k * Ring.choose y (m - k) := by
  -- First prove for x = a : ℕ and all y : ℝ, then for all x, y : ℝ by polynomial identity
  have hnat_both : ∀ a b : ℕ,
      Ring.choose ((a : ℝ) + (b : ℝ)) m =
        ∑ k ∈ range (m + 1), Ring.choose (a : ℝ) k * Ring.choose (b : ℝ) (m - k) := by
    intro a b
    rw [← Nat.cast_add, ringChoose_natCast_eq]
    simp_rw [ringChoose_natCast_eq]
    have hvd := Nat.add_choose_eq a b m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)] at hvd
    exact_mod_cast hvd
  have hnat_x : ∀ a : ℕ, ∀ y : ℝ,
      Ring.choose ((a : ℝ) + y) m =
        ∑ k ∈ range (m + 1), Ring.choose (a : ℝ) k * Ring.choose y (m - k) := by
    intro a y
    obtain ⟨Pm, -, hPm⟩ := ringChoose_poly_exists m
    have hP : ∀ k, ∃ Pk : ℝ[X], ∀ t : ℝ, Pk.eval t = Ring.choose t k := fun k =>
      let ⟨Pk, _, hPk⟩ := ringChoose_poly_exists k; ⟨Pk, hPk⟩
    choose Pk hPk using hP
    set Q : ℝ[X] := Pm.comp (Polynomial.C (a : ℝ) + Polynomial.X) -
      ∑ k ∈ range (m + 1), Polynomial.C (Ring.choose (a : ℝ) k) * Pk (m - k)
    have hQ0 : Q = 0 := by
      refine poly_eq_zero_of_nat_roots fun b => ?_
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum, Polynomial.eval_mul,
        hPm, hPk, sub_eq_zero]
      exact hnat_both a b
    have := congr_arg (fun p => p.eval y) hQ0
    simp only [Q, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum,
      Polynomial.eval_mul, hPm, hPk, sub_eq_zero] at this
    exact this
  obtain ⟨Pm, -, hPm⟩ := ringChoose_poly_exists m
  have hP : ∀ k, ∃ Pk : ℝ[X], ∀ t : ℝ, Pk.eval t = Ring.choose t k := fun k =>
    let ⟨Pk, _, hPk⟩ := ringChoose_poly_exists k; ⟨Pk, hPk⟩
  choose Pk hPk using hP
  set Q : ℝ[X] := Pm.comp (Polynomial.X + Polynomial.C y) -
    ∑ k ∈ range (m + 1), Pk k * Polynomial.C (Ring.choose y (m - k))
  have hQ0 : Q = 0 := by
    refine poly_eq_zero_of_nat_roots fun a => ?_
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum, Polynomial.eval_mul,
      hPm, hPk, sub_eq_zero]
    exact hnat_x a y
  have := congr_arg (fun p => p.eval x) hQ0
  simp only [Q, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum,
    Polynomial.eval_mul, hPm, hPk, sub_eq_zero] at this
  exact this

private lemma abs_ringChoose_one_third_le_one (k : ℕ) :
    |Ring.choose (1 / 3 : ℝ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ringChoose_succ, abs_div, abs_mul]
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_pos hpos, div_le_one hpos]
    have h1 : |(1 / 3 : ℝ) - (k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [abs_le]
      push_cast
      constructor <;> linarith
    calc |Ring.choose (1 / 3 : ℝ) k| * |(1 / 3 : ℝ) - (k : ℝ)|
        ≤ 1 * ((k + 1 : ℕ) : ℝ) := mul_le_mul ih h1 (abs_nonneg _) zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) := one_mul _

private lemma abs_ringChoose_le_natChoose (n k : ℕ) (hk : k ≤ n) (ν : ℝ) (hν : |ν| ≤ 1) :
    |Ring.choose ((n : ℝ) + ν) k| ≤ (Nat.choose (n + 1) k : ℝ) := by
  rw [ringChoose_eq_prod, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k.factorial)]
  have hprod : |∏ j ∈ range k, ((n : ℝ) + ν - (j : ℝ))| ≤
      ∏ j ∈ range k, (((n + 1 : ℕ) : ℝ) - (j : ℝ)) := by
    rw [Finset.abs_prod]
    gcongr with j hj
    have hj' : j < k := mem_range.mp hj
    have hν' := abs_le.mp hν
    rw [abs_le]
    push_cast
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j ≤ n by omega)
    constructor <;> linarith
  have hnat : (∏ j ∈ range k, (((n + 1 : ℕ) : ℝ) - (j : ℝ))) / (k.factorial : ℝ) =
      (Nat.choose (n + 1) k : ℝ) := by
    rw [← ringChoose_eq_prod, ringChoose_natCast_eq]
  rw [← hnat]
  exact div_le_div_of_nonneg_right hprod (by positivity)

/-! ### Section 2: Integrality of `3^(2n) * Ring.choose (n + s/3) k` -/

private lemma factorial_factorization_three_le (k : ℕ) :
    k.factorial.factorization 3 ≤ k := by
  exact le_trans (Nat.factorization_factorial_le_div_pred Nat.prime_three k) (Nat.div_le_self k 2)

private lemma factorial_dvd_int_descProd (z : ℤ) (k : ℕ) :
    (k.factorial : ℤ) ∣ ∏ j ∈ range k, (z - (j : ℤ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    -- Prove by strong/two-way induction on z? Even simpler: use Int.choose or induction on z!
    -- For z ≥ k: ∏_{j<k+1} (z - j) = (k+1)! * choose z (k+1).
    -- For 0 ≤ z ≤ k: 0 is in the product!
    -- For z < 0: ∏_{j<k+1} (z - j) = (-1)^(k+1) * ∏_{j<k+1} ((-z + k) - j)!
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      have hprod : (∏ j ∈ range (k + 1), ((z : ℤ) - (j : ℤ))) =
          ((Nat.descFactorial z (k + 1) : ℕ) : ℤ) := by
        clear ih
        induction (k + 1) with
        | zero => simp
        | succ m ihm =>
          rw [prod_range_succ, Nat.descFactorial_succ, ihm]
          by_cases hmz : m ≤ z
          · push_cast [Nat.cast_sub hmz]; ring
          · have hlt : z < m := by omega
            have h0 : Nat.descFactorial z m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
            simp [h0]
      rw [hprod]
      exact_mod_cast Nat.factorial_dvd_descFactorial z (k + 1)
    · set w : ℕ := (-z).toNat + k
      have hw : (w : ℤ) = -z + k := by omega
      have hprod : (∏ j ∈ range (k + 1), (z - (j : ℤ))) =
          (-1 : ℤ) ^ (k + 1) * ∏ j ∈ range (k + 1), ((w : ℤ) - (j : ℤ)) := by
        have hneg : (-1 : ℤ) ^ (k + 1) = ∏ _j ∈ range (k + 1), (-1 : ℤ) := by simp
        rw [hneg]
        -- Reindex j ↦ k - j
        have hrev : (∏ j ∈ range (k + 1), ((w : ℤ) - (j : ℤ))) =
            ∏ j ∈ range (k + 1), ((w : ℤ) - ((k - j : ℕ) : ℤ)) := by
          refine Finset.prod_bij (fun j _ => k - j) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
            (fun j hj => ⟨k - j, ?_, ?_⟩) (fun j hj => ?_)
          · rw [mem_range] at hj ⊢; omega
          · rw [mem_range] at hj₁ hj₂; omega
          · rw [mem_range] at hj ⊢; omega
          · rw [mem_range] at hj; omega
          · have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
            rw [Nat.sub_sub_self hjk]
        rw [hrev, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [hw, Nat.cast_sub hjk]
        ring
      rw [hprod]
      refine dvd_mul_of_dvd_right ?_ _
      have hprod2 : (∏ j ∈ range (k + 1), ((w : ℤ) - (j : ℤ))) =
          ((Nat.descFactorial w (k + 1) : ℕ) : ℤ) := by
        clear ih hw hprod
        induction (k + 1) with
        | zero => simp
        | succ m ihm =>
          rw [prod_range_succ, Nat.descFactorial_succ, ihm]
          by_cases hmw : m ≤ w
          · push_cast [Nat.cast_sub hmw]; ring
          · have hlt : w < m := by omega
            have h0 : Nat.descFactorial w m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
            simp [h0]
      rw [hprod2]
      exact_mod_cast Nat.factorial_dvd_descFactorial w (k + 1)

private lemma int_modEq_finset_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma three_pow_mul_ringChoose_int (n k : ℕ) (hk : k ≤ n) (s : ℤ) :
    ∃ c : ℤ, (c : ℝ) = (3 : ℝ) ^ (2 * n) * Ring.choose ((n : ℝ) + (s : ℝ) / 3) k := by
  set e := k.factorial.factorization 3
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have h3e_dvd : 3 ^ e ∣ k.factorial := Nat.ordProj_dvd _ _
  obtain ⟨u, hu_eq⟩ := h3e_dvd
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hu_eq
    exact hfac_ne hu_eq
  have hcop : Nat.Coprime 3 u := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3u
    have hpow : 3 ^ (e + 1) ∣ k.factorial := by
      rw [hu_eq, pow_succ]
      exact mul_dvd_mul_left (3 ^ e) h3u
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hfac_ne).mp hpow
    omega
  obtain ⟨inv3, hinv3⟩ : ∃ inv3 : ℤ, (u : ℤ) ∣ 3 * inv3 - 1 := by
    refine ⟨Nat.gcdA 3 u, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab 3 u
    rw [hcop.gcd_eq_one] at hbez
    refine ⟨-Nat.gcdB 3 u, ?_⟩
    push_cast at hbez
    linarith
  set m : ℤ := s * inv3
  have hm_mod : (u : ℤ) ∣ 3 * m - s := by
    obtain ⟨t, ht⟩ := hinv3
    refine ⟨s * t, ?_⟩
    dsimp [m]
    linear_combination s * ht
  have hu_dvd_prod : (u : ℤ) ∣ ∏ j ∈ range k, (3 * (n : ℤ) + s - 3 * (j : ℤ)) := by
    have hcong : (∏ j ∈ range k, (3 * (n : ℤ) + s - 3 * (j : ℤ))) ≡
        (∏ j ∈ range k, (3 * ((n : ℤ) + m - (j : ℤ)))) [ZMOD (u : ℤ)] := by
      refine int_modEq_finset_prod _ _ _ _ fun j _ => ?_
      rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := hm_mod
      refine ⟨t, ?_⟩
      linarith
    have hprod_eq : (∏ j ∈ range k, (3 * ((n : ℤ) + m - (j : ℤ)))) =
        3 ^ k * ∏ j ∈ range k, ((n : ℤ) + m - (j : ℤ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, card_range]
    have hk_dvd : (k.factorial : ℤ) ∣ ∏ j ∈ range k, ((n : ℤ) + m - (j : ℤ)) :=
      factorial_dvd_int_descProd ((n : ℤ) + m) k
    have hu_dvd_k : (u : ℤ) ∣ (k.factorial : ℤ) := by
      exact_mod_cast (show u ∣ k.factorial from ⟨3 ^ e, by rw [hu_eq, mul_comm]⟩)
    have hu_dvd_rhs : (u : ℤ) ∣ ∏ j ∈ range k, (3 * ((n : ℤ) + m - (j : ℤ))) := by
      rw [hprod_eq]
      exact dvd_mul_of_dvd_right (hu_dvd_k.trans hk_dvd) _
    rw [Int.modEq_iff_dvd] at hcong
    obtain ⟨t, ht⟩ := hcong
    obtain ⟨q0, hq0⟩ := hu_dvd_rhs
    exact ⟨q0 - t, by linarith⟩
  obtain ⟨q, hq⟩ := hu_dvd_prod
  have he_le : e + k ≤ 2 * n := by
    have hek : e ≤ k := factorial_factorization_three_le k
    omega
  refine ⟨3 ^ (2 * n - (e + k)) * q, ?_⟩
  rw [ringChoose_eq_prod]
  have hprod_real : (∏ j ∈ range k, ((n : ℝ) + (s : ℝ) / 3 - (j : ℝ))) =
      ((∏ j ∈ range k, (3 * (n : ℤ) + s - 3 * (j : ℤ))) : ℤ) / (3 : ℝ) ^ k := by
    rw [Int.cast_prod, eq_div_iff (by positivity : (3 : ℝ) ^ k ≠ 0)]
    have h3k : (3 : ℝ) ^ k = ∏ _j ∈ range k, (3 : ℝ) := by simp
    rw [h3k, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hprod_real, hq, hu_eq]
  push_cast
  have hpow : (3 : ℝ) ^ (2 * n) = (3 : ℝ) ^ (2 * n - (e + k)) * (3 : ℝ) ^ e * (3 : ℝ) ^ k := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
  rw [hpow]
  field_simp

/-! ### Section 3: Explicit Padé Approximants to `(1 - z)^(1/3)` -/

private noncomputable def aCoeff (n : ℕ) (ν : ℝ) (k : ℕ) : ℝ :=
  Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ)

private noncomputable def bCoeff (n : ℕ) (ν : ℝ) (k : ℕ) : ℝ :=
  Ring.choose ((n : ℝ) - ν) k * (Nat.choose (2 * n - k) n : ℝ)

private noncomputable def padeA (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), aCoeff n (1 / 3) k * (-z) ^ k

private noncomputable def padeB (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), bCoeff n (1 / 3) k * (-z) ^ k

/-- Polynomial identity at integer parameters `0 ≤ r ≤ n`:
    `(1 + X)^r * ∑_{k=0}^{n-r} C(n-r, k) C(2n-k, n) X^k = ∑_{m=0}^n C(n+r, m) C(2n-m, n) X^m`. -/
private lemma nat_pade_poly_identity (n r : ℕ) (hr : r ≤ n) :
    (1 + Polynomial.X : ℝ[X]) ^ r *
      (∑ k ∈ range (n + 1), Polynomial.C ((Nat.choose (n - r) k * Nat.choose (2 * n - k) n : ℕ) : ℝ) *
        Polynomial.X ^ k) =
    ∑ m ∈ range (n + 1), Polynomial.C ((Nat.choose (n + r) m * Nat.choose (2 * n - m) n : ℕ) : ℝ) *
      Polynomial.X ^ m := by
  -- Compare evaluations at every real x = t - 1!
  suffices hval : ∀ t : ℝ,
      t ^ r * (∑ k ∈ range (n + 1), ((Nat.choose (n - r) k * Nat.choose (2 * n - k) n : ℕ) : ℝ) *
        (t - 1) ^ k) =
      ∑ m ∈ range (n + 1), ((Nat.choose (n + r) m * Nat.choose (2 * n - m) n : ℕ) : ℝ) *
        (t - 1) ^ m by
    have hdiff : ((1 + Polynomial.X : ℝ[X]) ^ r *
      (∑ k ∈ range (n + 1), Polynomial.C ((Nat.choose (n - r) k * Nat.choose (2 * n - k) n : ℕ) : ℝ) *
        Polynomial.X ^ k) -
      ∑ m ∈ range (n + 1), Polynomial.C ((Nat.choose (n + r) m * Nat.choose (2 * n - m) n : ℕ) : ℝ) *
        Polynomial.X ^ m) = 0 := by
      refine poly_eq_zero_of_nat_roots fun s => ?_
      have := hval ((s : ℝ) + 1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, eval_finset_sum, Polynomial.eval_C,
        sub_eq_zero]
      have h1 : (1 : ℝ) + (s : ℝ) = (s : ℝ) + 1 := add_comm _ _
      have h2 : (s : ℝ) + 1 - 1 = (s : ℝ) := by ring
      rw [h1]
      simpa [h2] using this
    exact sub_eq_zero.mp hdiff
  intro t
  -- Express both sides as [Y^n] of polynomials in Y over ℝ:
  -- LHS = t^r * [Y^n] ((1 + Y)^(n+r) * (Y + t)^(n-r))
  -- RHS = [Y^n] ((1 + Y)^(n-r) * (Y + t)^(n+r))
  have hkey : ∀ M : ℕ, M ≤ 2 * n →
      (∑ k ∈ range (M + 1), ((Nat.choose M k * Nat.choose (2 * n - k) n : ℕ) : ℝ) * (t - 1) ^ k) =
      ((1 + Polynomial.X : ℝ[X]) ^ (2 * n - M) * (Polynomial.X + Polynomial.C t) ^ M).coeff n := by
    intro M hM
    have hbin : (1 + Polynomial.X : ℝ[X]) ^ (2 * n - M) * (Polynomial.X + Polynomial.C t) ^ M =
        ∑ k ∈ range (M + 1), Polynomial.C ((Nat.choose M k : ℝ) * (t - 1) ^ k) *
          (1 + Polynomial.X : ℝ[X]) ^ (2 * n - k) := by
      have hsplit : Polynomial.X + Polynomial.C t =
          Polynomial.C (t - 1) + (1 + Polynomial.X : ℝ[X]) := by
        rw [map_sub, map_one]; ring
      rw [hsplit, add_pow (Polynomial.C (t - 1)) (1 + Polynomial.X : ℝ[X]) M]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [map_mul, ← map_pow]
      have hexp : 2 * n - M + (M - k) = 2 * n - k := by omega
      calc (1 + Polynomial.X : ℝ[X]) ^ (2 * n - M) *
            (Polynomial.C ((t - 1) ^ k) * (1 + Polynomial.X) ^ (M - k) * ↑(M.choose k))
          = Polynomial.C (M.choose k : ℝ) * Polynomial.C ((t - 1) ^ k) *
            ((1 + Polynomial.X) ^ (2 * n - M) * (1 + Polynomial.X) ^ (M - k)) := by
              simp only [Polynomial.C_eq_natCast]; ring
        _ = Polynomial.C (M.choose k : ℝ) * Polynomial.C ((t - 1) ^ k) *
            (1 + Polynomial.X) ^ (2 * n - k) := by
              rw [← pow_add, hexp]
    rw [hbin, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, add_comm (1 : ℝ[X]) Polynomial.X,
      Polynomial.coeff_X_add_one_pow]
    push_cast
    ring
  -- Apply hkey with M = n - r (for LHS) and M = n + r (for RHS)
  have hLHS : ∑ k ∈ range (n + 1),
      ((Nat.choose (n - r) k * Nat.choose (2 * n - k) n : ℕ) : ℝ) * (t - 1) ^ k =
      ((1 + Polynomial.X : ℝ[X]) ^ (n + r) * (Polynomial.X + Polynomial.C t) ^ (n - r)).coeff n := by
    have htrunc : ∑ k ∈ range (n + 1),
        ((Nat.choose (n - r) k * Nat.choose (2 * n - k) n : ℕ) : ℝ) * (t - 1) ^ k =
        ∑ k ∈ range (n - r + 1),
        ((Nat.choose (n - r) k * Nat.choose (2 * n - k) n : ℕ) : ℝ) * (t - 1) ^ k := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
      have hgt : n - r < k := by rw [mem_range] at hk; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [htrunc, hkey (n - r) (by omega)]
    have hexp : 2 * n - (n - r) = n + r := by omega
    rw [hexp]
  have hRHS : ∑ m ∈ range (n + 1),
      ((Nat.choose (n + r) m * Nat.choose (2 * n - m) n : ℕ) : ℝ) * (t - 1) ^ m =
      ((1 + Polynomial.X : ℝ[X]) ^ (n - r) * (Polynomial.X + Polynomial.C t) ^ (n + r)).coeff n := by
    have htrunc : ∑ m ∈ range (n + 1),
        ((Nat.choose (n + r) m * Nat.choose (2 * n - m) n : ℕ) : ℝ) * (t - 1) ^ m =
        ∑ m ∈ range (n + r + 1),
        ((Nat.choose (n + r) m * Nat.choose (2 * n - m) n : ℕ) : ℝ) * (t - 1) ^ m := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm1 hm => ?_
      have hlt : 2 * n - m < n := by rw [mem_range] at hm1 hm; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [htrunc, hkey (n + r) (by omega)]
    have hexp : 2 * n - (n + r) = n - r := by omega
    rw [hexp]
  rw [hLHS, hRHS]
  -- Now expand both [Y^n] via coeff_mul and match terms by Nat.choose_symm!
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
  have hcoeff1 : ∀ d k : ℕ, ((1 + Polynomial.X : ℝ[X]) ^ d).coeff k = (Nat.choose d k : ℝ) := by
    intro d k
    rw [add_comm (1 : ℝ[X]) Polynomial.X, Polynomial.coeff_X_add_one_pow]
  have hcoeff2 : ∀ d k : ℕ,
      ((Polynomial.X + Polynomial.C t : ℝ[X]) ^ d).coeff k =
        (Nat.choose d k : ℝ) * t ^ (d - k) := by
    intro d k
    rw [add_pow, coeff_finset_sum]
    by_cases hkd : k ≤ d
    · rw [Finset.sum_eq_single k]
      · rw [← Polynomial.C_pow, Polynomial.coeff_mul_natCast, mul_comm (Polynomial.X ^ k),
          Polynomial.coeff_C_mul_X_pow]
        simp [mul_comm]
      · intro j _ hjk
        rw [← Polynomial.C_pow, Polynomial.coeff_mul_natCast, mul_comm (Polynomial.X ^ j),
          Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hjk]
      · intro hk'; exact absurd (mem_range.mpr (by omega)) hk'
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j ≠ k := by rw [mem_range] at hj; omega
      rw [← Polynomial.C_pow, Polynomial.coeff_mul_natCast, mul_comm (Polynomial.X ^ j),
        Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hjk]
  simp_rw [hcoeff1, hcoeff2]
  have hL_sum : ∑ x ∈ HasAntidiagonal.antidiagonal n,
      t ^ r * ((Nat.choose (n + r) x.1 : ℝ) * ((Nat.choose (n - r) x.2 : ℝ) * t ^ (n - r - x.2))) =
      ∑ b ∈ range (n - r + 1),
        (Nat.choose (n + r) (n - b) : ℝ) * (Nat.choose (n - r) b : ℝ) * t ^ (n - b) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      t ^ r * ((Nat.choose (n + r) a : ℝ) * ((Nat.choose (n - r) b : ℝ) * t ^ (n - r - b))))]
    -- Reindex a ↦ b = n - a
    have hre : ∑ a ∈ range (n + 1),
        t ^ r * ((Nat.choose (n + r) a : ℝ) * ((Nat.choose (n - r) (n - a) : ℝ) * t ^ (n - r - (n - a)))) =
        ∑ b ∈ range (n + 1),
        t ^ r * ((Nat.choose (n + r) (n - b) : ℝ) * ((Nat.choose (n - r) b : ℝ) * t ^ (n - r - b))) := by
      refine Finset.sum_bij (fun a _ => n - a) (fun a ha => by rw [mem_range] at ha ⊢; omega)
        (fun a₁ ha₁ a₂ ha₂ h => by rw [mem_range] at ha₁ ha₂; omega)
        (fun b hb => ⟨n - b, by rw [mem_range] at hb ⊢; omega, by rw [mem_range] at hb; omega⟩)
        (fun a ha => by
          have han : a ≤ n := Nat.le_of_lt_succ (mem_range.mp ha)
          simp [Nat.sub_sub_self han])
    rw [hre]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n - r + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hbr : b ≤ n - r := Nat.le_of_lt_succ (mem_range.mp hb)
      have hexp : r + (n - r - b) = n - b := by omega
      calc t ^ r * ((Nat.choose (n + r) (n - b) : ℝ) * ((Nat.choose (n - r) b : ℝ) * t ^ (n - r - b)))
          = (Nat.choose (n + r) (n - b) : ℝ) * (Nat.choose (n - r) b : ℝ) * (t ^ r * t ^ (n - r - b)) := by ring
        _ = (Nat.choose (n + r) (n - b) : ℝ) * (Nat.choose (n - r) b : ℝ) * t ^ (n - b) := by
            rw [← pow_add, hexp]
    · intro b _ hb
      have hgt : n - r < b := by rw [mem_range] at hb; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  have hR_sum : ∑ x ∈ HasAntidiagonal.antidiagonal n,
      (Nat.choose (n - r) x.1 : ℝ) * ((Nat.choose (n + r) x.2 : ℝ) * t ^ (n + r - x.2)) =
      ∑ b ∈ range (n - r + 1),
        (Nat.choose (n + r) (n - b) : ℝ) * (Nat.choose (n - r) b : ℝ) * t ^ (n - b) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun c d =>
      (Nat.choose (n - r) c : ℝ) * ((Nat.choose (n + r) d : ℝ) * t ^ (n + r - d)))]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n - r + 1 ≤ n + 1))]
    · refine Finset.sum_bij (fun c _ => n - r - c)
        (fun c hc => by rw [mem_range] at hc ⊢; omega)
        (fun c₁ hc₁ c₂ hc₂ h => by rw [mem_range] at hc₁ hc₂; omega)
        (fun b hb => ⟨n - r - b, by rw [mem_range] at hb ⊢; omega, by rw [mem_range] at hb; omega⟩)
        (fun c hc => ?_)
      have hcr : c ≤ n - r := Nat.le_of_lt_succ (mem_range.mp hc)
      have h1 : Nat.choose (n - r) c = Nat.choose (n - r) (n - r - c) :=
        (Nat.choose_symm hcr).symm
      have h2 : Nat.choose (n + r) (n - c) = Nat.choose (n + r) (n - (n - r - c)) := by
        have hle : n - c ≤ n + r := by omega
        have heq : n + r - (n - c) = n - (n - r - c) := by omega
        rw [← Nat.choose_symm hle, heq]
      have h3 : n + r - (n - c) = n - (n - r - c) := by omega
      rw [h1, h2, h3]
      ring
    · intro c _ hc
      have hgt : n - r < c := by rw [mem_range] at hc; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hL_sum, hR_sum]

/-- Exact Padé cancellation identity for ALL `ν : ℝ` and `0 ≤ m ≤ 2 * n`. -/
private lemma pade_cancel_identity (n m : ℕ) (hm : m ≤ 2 * n) (ν : ℝ) :
    (∑ k ∈ range (m + 1), (if k ≤ n then bCoeff n ν k else 0) * Ring.choose ν (m - k)) =
      if m ≤ n then aCoeff n ν m else 0 := by
  -- Construct a polynomial P(ν) of degree ≤ m ≤ 2*n vanishing at all r ∈ [-n, n] ∩ ℤ!
  have hP_b : ∀ k, ∃ Pk : ℝ[X], Pk.natDegree ≤ k ∧
      ∀ x : ℝ, Pk.eval x = Ring.choose ((n : ℝ) - x) k := by
    intro k
    obtain ⟨Q, hQdeg, hQ⟩ := ringChoose_poly_exists k
    refine ⟨Q.comp (Polynomial.C (n : ℝ) - Polynomial.X), ?_, ?_⟩
    · calc (Q.comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree
          ≤ Q.natDegree * (Polynomial.C (n : ℝ) - Polynomial.X).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ k * 1 := Nat.mul_le_mul hQdeg (by
            calc (Polynomial.C (n : ℝ) - Polynomial.X).natDegree
                ≤ max (Polynomial.C (n : ℝ)).natDegree Polynomial.X.natDegree :=
                  Polynomial.natDegree_sub_le _ _
              _ ≤ 1 := by simp)
        _ = k := mul_one k
    · intro x; simp [hQ]
  have hP_a : ∀ k, ∃ Pk : ℝ[X], Pk.natDegree ≤ k ∧
      ∀ x : ℝ, Pk.eval x = Ring.choose ((n : ℝ) + x) k := by
    intro k
    obtain ⟨Q, hQdeg, hQ⟩ := ringChoose_poly_exists k
    refine ⟨Q.comp (Polynomial.C (n : ℝ) + Polynomial.X), ?_, ?_⟩
    · calc (Q.comp (Polynomial.C (n : ℝ) + Polynomial.X)).natDegree
          ≤ Q.natDegree * (Polynomial.C (n : ℝ) + Polynomial.X).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ k * 1 := Nat.mul_le_mul hQdeg (by
            calc (Polynomial.C (n : ℝ) + Polynomial.X).natDegree
                ≤ max (Polynomial.C (n : ℝ)).natDegree Polynomial.X.natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by simp)
        _ = k := mul_one k
    · intro x; simp [hQ]
  choose Pb hPb_deg hPb using hP_b
  choose Pa hPa_deg hPa using hP_a
  choose Pc hPc_deg hPc using ringChoose_poly_exists
  set P : ℝ[X] :=
    (∑ k ∈ range (m + 1),
      (if k ≤ n then Pb k * Polynomial.C (Nat.choose (2 * n - k) n : ℝ) else 0) * Pc (m - k)) -
    (if m ≤ n then Pa m * Polynomial.C (Nat.choose (2 * n - m) n : ℝ) else 0)
  have hP_eval : ∀ x : ℝ, P.eval x =
      (∑ k ∈ range (m + 1), (if k ≤ n then bCoeff n x k else 0) * Ring.choose x (m - k)) -
      (if m ≤ n then aCoeff n x m else 0) := by
    intro x
    simp only [P, Polynomial.eval_sub, eval_finset_sum, Polynomial.eval_mul, hPc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [bCoeff, hPb]
    · split_ifs <;> simp [aCoeff, hPa]
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      split_ifs with hkn
      · calc (Pb k * Polynomial.C (Nat.choose (2 * n - k) n : ℝ) * Pc (m - k)).natDegree
            ≤ (Pb k * Polynomial.C (Nat.choose (2 * n - k) n : ℝ)).natDegree +
              (Pc (m - k)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (Pb k).natDegree + (Polynomial.C (Nat.choose (2 * n - k) n : ℝ)).natDegree +
              (Pc (m - k)).natDegree := by gcongr; exact Polynomial.natDegree_mul_le
          _ ≤ k + 0 + (m - k) := by
              simp only [Polynomial.natDegree_C]
              have := hPb_deg k; have := hPc_deg (m - k); omega
          _ ≤ 2 * n := by omega
      · simp
    · split_ifs with hmn
      · calc (Pa m * Polynomial.C (Nat.choose (2 * n - m) n : ℝ)).natDegree
            ≤ (Pa m).natDegree + (Polynomial.C (Nat.choose (2 * n - m) n : ℝ)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ m + 0 := by simp [hPa_deg m]
          _ ≤ 2 * n := by omega
      · simp
  have hP_roots : ∀ r : ℤ, -(n : ℤ) ≤ r → r ≤ (n : ℤ) → P.eval (r : ℝ) = 0 := by
    intro r hr1 hr2
    rw [hP_eval, sub_eq_zero]
    -- Case 1: 0 ≤ r ≤ n
    by_cases hr0 : 0 ≤ r
    · lift r to ℕ using hr0
      simp only [Int.cast_natCast]
      have hrn : r ≤ n := by omega
      have hpoly := congr_arg (fun q : ℝ[X] => q.coeff m) (nat_pade_poly_identity n r hrn)
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hpoly
      dsimp only at hpoly
      have hR : (∑ j ∈ range (n + 1),
          Polynomial.C ((Nat.choose (n + r) j * Nat.choose (2 * n - j) n : ℕ) : ℝ) *
            Polynomial.X ^ j).coeff m =
          if m ≤ n then aCoeff n (r : ℝ) m else 0 := by
        rw [coeff_finset_sum]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        simp only [Finset.sum_ite_eq, mem_range, Nat.lt_succ_iff]
        split_ifs with hmn
        · simp only [aCoeff, Nat.cast_mul, ← Nat.cast_add, ringChoose_natCast_eq]
        · rfl
      rw [← hR, ← hpoly]
      refine Finset.sum_bij (fun k _ => m - k)
        (fun k hk => by rw [mem_range] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h => by rw [mem_range] at hk₁ hk₂; omega)
        (fun i hi => ⟨m - i, by rw [mem_range] at hi ⊢; omega, by rw [mem_range] at hi; omega⟩)
        (fun k hk => ?_)
      have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [Nat.sub_sub_self hkm]
      have hc1 : ((1 + Polynomial.X : ℝ[X]) ^ r).coeff (m - k) = Ring.choose (r : ℝ) (m - k) := by
        rw [add_comm (1 : ℝ[X]) Polynomial.X, Polynomial.coeff_X_add_one_pow,
          ringChoose_natCast_eq]
      have hc2 : (∑ j ∈ range (n + 1),
          Polynomial.C ((Nat.choose (n - r) j * Nat.choose (2 * n - j) n : ℕ) : ℝ) *
            Polynomial.X ^ j).coeff k =
          if k ≤ n then bCoeff n (r : ℝ) k else 0 := by
        rw [coeff_finset_sum]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        simp only [Finset.sum_ite_eq, mem_range, Nat.lt_succ_iff]
        split_ifs with hkn
        · simp only [bCoeff, Nat.cast_mul, ← Nat.cast_sub hrn, ringChoose_natCast_eq]
        · rfl
      rw [hc1, hc2, mul_comm]
    · -- Case 2: -n ≤ r < 0, set s = (-r).toNat ∈ [1, n]
      set s : ℕ := (-r).toNat
      have hrs : (r : ℝ) = -(s : ℝ) := by
        have : r = -(s : ℤ) := by omega
        rw [this]; push_cast; ring
      have hsn : s ≤ n := by omega
      rw [hrs]
      have hpos_s : ∀ j : ℕ,
          (∑ i ∈ range (j + 1), (if i ≤ n then aCoeff n (-(s : ℝ)) i else 0) *
            Ring.choose (s : ℝ) (j - i)) =
          if j ≤ n then bCoeff n (-(s : ℝ)) j else 0 := by
        intro j
        have hpoly := congr_arg (fun q : ℝ[X] => q.coeff j) (nat_pade_poly_identity n s hsn)
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hpoly
        dsimp only at hpoly
        have hR : (∑ l ∈ range (n + 1),
            Polynomial.C ((Nat.choose (n + s) l * Nat.choose (2 * n - l) n : ℕ) : ℝ) *
              Polynomial.X ^ l).coeff j =
            if j ≤ n then bCoeff n (-(s : ℝ)) j else 0 := by
          rw [coeff_finset_sum]
          simp_rw [Polynomial.coeff_C_mul_X_pow]
          simp only [Finset.sum_ite_eq, mem_range, Nat.lt_succ_iff]
          split_ifs with hjn
          · simp only [bCoeff, sub_neg_eq_add, Nat.cast_mul, ← Nat.cast_add, ringChoose_natCast_eq]
          · rfl
        rw [← hR, ← hpoly]
        refine Finset.sum_bij (fun i _ => j - i)
          (fun i hi => by rw [mem_range] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h => by rw [mem_range] at hi₁ hi₂; omega)
          (fun l hl => ⟨j - l, by rw [mem_range] at hl ⊢; omega, by rw [mem_range] at hl; omega⟩)
          (fun i hi => ?_)
        have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [Nat.sub_sub_self hij]
        have hc1 : ((1 + Polynomial.X : ℝ[X]) ^ s).coeff (j - i) = Ring.choose (s : ℝ) (j - i) := by
          rw [add_comm (1 : ℝ[X]) Polynomial.X, Polynomial.coeff_X_add_one_pow,
            ringChoose_natCast_eq]
        have hc2 : (∑ l ∈ range (n + 1),
            Polynomial.C ((Nat.choose (n - s) l * Nat.choose (2 * n - l) n : ℕ) : ℝ) *
              Polynomial.X ^ l).coeff i =
            if i ≤ n then aCoeff n (-(s : ℝ)) i else 0 := by
          rw [coeff_finset_sum]
          simp_rw [Polynomial.coeff_C_mul_X_pow]
          simp only [Finset.sum_ite_eq, mem_range, Nat.lt_succ_iff]
          split_ifs with hin
          · simp only [aCoeff, ← sub_eq_add_neg, Nat.cast_mul, ← Nat.cast_sub hsn, ringChoose_natCast_eq]
          · rfl
        rw [hc1, hc2, mul_comm]
      -- Now convolve hpos_s with Ring.choose (-s) (m - k) and use Chu-Vandermonde!
      calc (∑ k ∈ range (m + 1),
            (if k ≤ n then bCoeff n (-(s : ℝ)) k else 0) * Ring.choose (-(s : ℝ)) (m - k))
          = ∑ k ∈ range (m + 1),
            (∑ i ∈ range (k + 1),
              (if i ≤ n then aCoeff n (-(s : ℝ)) i else 0) * Ring.choose (s : ℝ) (k - i)) *
              Ring.choose (-(s : ℝ)) (m - k) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hpos_s k]
        _ = ∑ i ∈ range (m + 1),
            (if i ≤ n then aCoeff n (-(s : ℝ)) i else 0) *
              (∑ d ∈ range (m - i + 1),
                Ring.choose (s : ℝ) d * Ring.choose (-(s : ℝ)) (m - i - d)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩)
              (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun q hq => ?_) (fun p hp => ?_)
            · simp only [Finset.mem_sigma, mem_range] at hp ⊢; omega
            · rcases p₁ with ⟨a₁, b₁⟩
              rcases p₂ with ⟨a₂, b₂⟩
              simp only [Finset.mem_sigma, mem_range] at hp₁ hp₂
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              obtain ⟨hb, hab⟩ := h
              subst hb
              have : a₁ = a₂ := by omega
              subst this; rfl
            · rcases q with ⟨c, d⟩
              simp only [Finset.mem_sigma, mem_range] at hq
              refine ⟨⟨c + d, c⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, mem_range]; omega
              · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
            · simp only [Finset.mem_sigma, mem_range] at hp
              have : m - p.1 = m - p.2 - (p.1 - p.2) := by omega
              rw [this]
        _ = ∑ i ∈ range (m + 1),
            (if i ≤ n then aCoeff n (-(s : ℝ)) i else 0) *
              Ring.choose ((s : ℝ) + (-(s : ℝ))) (m - i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [ringChoose_add_real]
        _ = if m ≤ n then aCoeff n (-(s : ℝ)) m else 0 := by
            rw [Finset.sum_eq_single m]
            · simp [add_neg_cancel]
            · intro i hi him
              have hlt : i < m := by rw [mem_range] at hi; omega
              have h0 : Ring.choose ((s : ℝ) + -(s : ℝ)) (m - i) = 0 := by
                rw [add_neg_cancel]
                have := ringChoose_natCast_eq 0 (m - i)
                simp only [Nat.cast_zero] at this
                rw [this, Nat.choose_eq_zero_of_lt (by omega)]
                simp
              rw [h0, mul_zero]
            · intro hm'; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm'
  -- Now P has degree ≤ 2*n and 2*n + 1 roots in Icc (-n) n, hence P = 0!
  have hP0 : P = 0 := by
    by_contra hne
    have hcard : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card ≤ P.roots.card := by
      have hinj : Set.InjOn (fun r : ℤ => (r : ℝ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) :=
        fun _ _ _ _ h' => Int.cast_injective h'
      calc (Finset.Icc (-(n : ℤ)) (n : ℤ)).card
          = ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun r : ℤ => (r : ℝ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ P.roots.toFinset.card := by
            refine Finset.card_le_card fun x hx => ?_
            rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
            rw [Finset.mem_Icc] at hr
            simp [Polynomial.mem_roots hne, hP_roots r hr.1 hr.2]
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle := Polynomial.card_roots' P
    have hIcc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
      rw [Int.card_Icc]; omega
    omega
  have := hP_eval ν
  rw [hP0, Polynomial.eval_zero] at this
  linarith

/-! ### Section 4: Analytic Remainder Bound & 3-Term Recurrence Determinant -/

private lemma abs_bCoeff_le (n k : ℕ) (hk : k ≤ n) :
    |bCoeff n (1 / 3) k| ≤ (2 : ℝ) ^ (3 * n + 1) := by
  rw [bCoeff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.choose (2 * n - k) n : ℝ))]
  have h1 : |Ring.choose ((n : ℝ) - 1 / 3) k| ≤ (Nat.choose (n + 1) k : ℝ) := by
    have := abs_ringChoose_le_natChoose n k hk (-(1 / 3 : ℝ)) (by norm_num)
    simpa [sub_eq_add_neg] using this
  have h2 : (Nat.choose (n + 1) k : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.choose_le_two_pow (n + 1) k
  have h3 : (Nat.choose (2 * n - k) n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    have : Nat.choose (2 * n - k) n ≤ 2 ^ (2 * n - k) := Nat.choose_le_two_pow _ _
    have hpow : 2 ^ (2 * n - k) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this.trans hpow
  calc |Ring.choose ((n : ℝ) - 1 / 3) k| * (Nat.choose (2 * n - k) n : ℝ)
      ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n) :=
        mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega

private lemma abs_aCoeff_le (n k : ℕ) (hk : k ≤ n) :
    |aCoeff n (1 / 3) k| ≤ (2 : ℝ) ^ (3 * n + 1) := by
  rw [aCoeff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.choose (2 * n - k) n : ℝ))]
  have h1 : |Ring.choose ((n : ℝ) + 1 / 3) k| ≤ (Nat.choose (n + 1) k : ℝ) :=
    abs_ringChoose_le_natChoose n k hk (1 / 3 : ℝ) (by norm_num)
  have h2 : (Nat.choose (n + 1) k : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.choose_le_two_pow (n + 1) k
  have h3 : (Nat.choose (2 * n - k) n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    have : Nat.choose (2 * n - k) n ≤ 2 ^ (2 * n - k) := Nat.choose_le_two_pow _ _
    have hpow : 2 ^ (2 * n - k) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this.trans hpow
  calc |Ring.choose ((n : ℝ) + 1 / 3) k| * (Nat.choose (2 * n - k) n : ℝ)
      ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n) :=
        mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega

private lemma hasSum_one_sub_rpow_one_third {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ => Ring.choose (1 / 3 : ℝ) m * (-z) ^ m) ((1 - z) ^ (1 / 3 : ℝ)) := by
  have hball : (-z) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    simp only [Real.eNorm_eq_ofReal_abs, abs_neg]
    exact_mod_cast ENNReal.ofReal_lt_one.mpr hz
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 3 : ℝ))).hasSum hball
  have h0z : (1 : ℝ) + (0 + -z) = 1 - z := by ring
  rw [h0z] at hs
  refine hs.congr_fun fun m => ?_
  simp only [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]

private lemma pade_remainder_bound (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 1 / 2) :
    |padeA n z - (1 - z) ^ (1 / 3 : ℝ) * padeB n z| ≤
      (2 : ℝ) ^ (4 * n + 2) * z ^ (2 * n + 1) := by
  have hz1 : |z| < 1 := by rw [abs_of_pos hz0]; linarith
  have hseries := hasSum_one_sub_rpow_one_third hz1
  -- Define convolution coefficients c_m = ∑_{k ≤ m} (if k ≤ n then bCoeff n (1/3) k else 0) * choose(1/3, m-k)
  let c : ℕ → ℝ := fun m =>
    ∑ k ∈ range (m + 1), (if k ≤ n then bCoeff n (1 / 3) k else 0) * Ring.choose (1 / 3 : ℝ) (m - k)
  -- Show HasSum (fun m => c m * (-z)^m) ((1 - z)^(1/3) * padeB n z)
  have hprod_sum : HasSum (fun m : ℕ => c m * (-z) ^ m) ((1 - z) ^ (1 / 3 : ℝ) * padeB n z) := by
    -- Expand padeB n z as a finite sum over k ∈ range (n + 1)
    have hterm : ∀ k ∈ range (n + 1),
        HasSum (fun m : ℕ => (if k ≤ m then bCoeff n (1 / 3) k * Ring.choose (1 / 3 : ℝ) (m - k) else 0) * (-z) ^ m)
          ((1 - z) ^ (1 / 3 : ℝ) * (bCoeff n (1 / 3) k * (-z) ^ k)) := by
      intro k _
      have hshift : HasSum (fun j : ℕ => bCoeff n (1 / 3) k * Ring.choose (1 / 3 : ℝ) j * (-z) ^ (j + k))
          ((1 - z) ^ (1 / 3 : ℝ) * (bCoeff n (1 / 3) k * (-z) ^ k)) := by
        have hmul := hseries.mul_right (bCoeff n (1 / 3) k * (-z) ^ k)
        refine hmul.congr_fun fun j => ?_
        rw [pow_add]
        ring
      rw [← hasSum_nat_add_iff' k]
      -- Wait: `hasSum_nat_add_iff'` shifts by k!
      have hfin : ∑ m ∈ range k,
          (if k ≤ m then bCoeff n (1 / 3) k * Ring.choose (1 / 3 : ℝ) (m - k) else 0) * (-z) ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have : ¬ k ≤ m := by rw [mem_range] at hm; omega
        simp [this]
      rw [hfin, sub_zero]
      refine hshift.congr_fun fun j => ?_
      have : k ≤ j + k := Nat.le_add_left k j
      simp [this]
    have hfin_sum := hasSum_sum hterm
    rw [← Finset.mul_sum] at hfin_sum
    refine hfin_sum.congr_fun fun m => ?_
    simp only [c, Finset.sum_mul]
    have hset : (range (n + 1)).filter (fun k => k ≤ m) = (range (m + 1)).filter (fun k => k ≤ n) := by
      ext k; simp only [mem_filter, mem_range]; omega
    symm
    calc (∑ k ∈ range (n + 1),
          (if k ≤ m then bCoeff n (1 / 3) k * Ring.choose (1 / 3 : ℝ) (m - k) else 0) * (-z) ^ m)
        = ∑ k ∈ (range (n + 1)).filter (fun k => k ≤ m),
          bCoeff n (1 / 3) k * Ring.choose (1 / 3 : ℝ) (m - k) * (-z) ^ m := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ = ∑ k ∈ (range (m + 1)).filter (fun k => k ≤ n),
          bCoeff n (1 / 3) k * Ring.choose (1 / 3 : ℝ) (m - k) * (-z) ^ m := by
            rw [hset]
      _ = ∑ k ∈ range (m + 1),
          (if k ≤ n then bCoeff n (1 / 3) k else 0) * Ring.choose (1 / 3 : ℝ) (m - k) * (-z) ^ m := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  -- Now split off the first 2*n + 1 terms using pade_cancel_identity!
  have hhead : ∑ m ∈ range (2 * n + 1), c m * (-z) ^ m = padeA n z := by
    have hsub : ∑ m ∈ range (2 * n + 1), c m * (-z) ^ m =
        ∑ m ∈ range (2 * n + 1), (if m ≤ n then aCoeff n (1 / 3) m else 0) * (-z) ^ m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      dsimp only [c]
      rw [pade_cancel_identity n m (by rw [mem_range] at hm; omega) (1 / 3 : ℝ)]
    rw [hsub, padeA]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * n + 1))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
      simp [this]
    · intro m _ hm
      have : ¬ m ≤ n := by rw [mem_range] at hm; omega
      simp [this]
  have htail : HasSum (fun j : ℕ => c (j + (2 * n + 1)) * (-z) ^ (j + (2 * n + 1)))
      ((1 - z) ^ (1 / 3 : ℝ) * padeB n z - padeA n z) := by
    rw [← hhead]
    exact (hasSum_nat_add_iff' (2 * n + 1)).mpr hprod_sum
  -- Bound each tail term |c (j + 2n + 1) * (-z)^(j + 2n + 1)| ≤ 2^(4n+1) * z^(2n+1) * (1/2)^j
  have hc_bound : ∀ m : ℕ, |c m| ≤ (2 : ℝ) ^ (4 * n + 1) := by
    intro m
    calc |c m|
        ≤ ∑ k ∈ range (m + 1), |(if k ≤ n then bCoeff n (1 / 3) k else 0) * Ring.choose (1 / 3 : ℝ) (m - k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (range (m + 1)).filter (fun k => k ≤ n), (2 : ℝ) ^ (3 * n + 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hkn
          · rw [abs_mul]
            calc |bCoeff n (1 / 3) k| * |Ring.choose (1 / 3 : ℝ) (m - k)|
                ≤ (2 : ℝ) ^ (3 * n + 1) * 1 :=
                  mul_le_mul (abs_bCoeff_le n k hkn) (abs_ringChoose_one_third_le_one _)
                    (abs_nonneg _) (by positivity)
              _ = (2 : ℝ) ^ (3 * n + 1) := mul_one _
          · simp
      _ = (((range (m + 1)).filter (fun k => k ≤ n)).card : ℝ) * (2 : ℝ) ^ (3 * n + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * n + 1) := by
          gcongr
          have hsub : (range (m + 1)).filter (fun k => k ≤ n) ⊆ range (n + 1) := by
            intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n + 1) := by
          gcongr
          have hnat : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
          exact_mod_cast hnat
      _ = (2 : ℝ) ^ (4 * n + 1) := by rw [← pow_add]; congr 1; omega
  have hgeom : HasSum (fun j : ℕ => (2 : ℝ) ^ (4 * n + 1) * z ^ (2 * n + 1) * (1 / 2 : ℝ) ^ j)
      ((2 : ℝ) ^ (4 * n + 2) * z ^ (2 * n + 1)) := by
    have hg := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hmul := hg.mul_left ((2 : ℝ) ^ (4 * n + 1) * z ^ (2 * n + 1))
    convert hmul using 1
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h2]
    ring
  rw [abs_sub_comm]
  have hle_sum : |(1 - z) ^ (1 / 3 : ℝ) * padeB n z - padeA n z| ≤
      ∑' j : ℕ, |c (j + (2 * n + 1)) * (-z) ^ (j + (2 * n + 1))| := by
    rw [← htail.tsum_eq]
    exact norm_tsum_le_tsum_norm (htail.summable.norm)
  have hterm_le : ∀ j : ℕ,
      |c (j + (2 * n + 1)) * (-z) ^ (j + (2 * n + 1))| ≤
        (2 : ℝ) ^ (4 * n + 1) * z ^ (2 * n + 1) * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hz0, pow_add]
    calc |c (j + (2 * n + 1))| * (z ^ j * z ^ (2 * n + 1))
        ≤ (2 : ℝ) ^ (4 * n + 1) * ((1 / 2 : ℝ) ^ j * z ^ (2 * n + 1)) := by
          gcongr
          · exact hc_bound _
      _ = (2 : ℝ) ^ (4 * n + 1) * z ^ (2 * n + 1) * (1 / 2 : ℝ) ^ j := by ring
  calc |(1 - z) ^ (1 / 3 : ℝ) * padeB n z - padeA n z|
      ≤ ∑' j : ℕ, |c (j + (2 * n + 1)) * (-z) ^ (j + (2 * n + 1))| := hle_sum
    _ ≤ ∑' j : ℕ, (2 : ℝ) ^ (4 * n + 1) * z ^ (2 * n + 1) * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum hterm_le (htail.summable.norm) hgeom.summable
    _ = (2 : ℝ) ^ (4 * n + 2) * z ^ (2 * n + 1) := hgeom.tsum_eq

/-! ### Section 5: 3-Term Recurrence and Non-Vanishing Determinant -/

private lemma add_one_mul_choose (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.choose_zero_succ, mul_zero, zero_add]
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h3 := Nat.choose_succ_succ n k
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one] at h3 ⊢
      have h1 := ih k
      have h2 := ih (k + 1)
      nlinarith

/-- General coefficient recurrence for `c_n(k) = Ring.choose (n + ν) k * C(2n - k, n)`
    with `ν = ±1/3`. -/
private lemma coeff_recurrence (n : ℕ) (hn : 1 ≤ n) (ν : ℝ) (hν : ν ^ 2 = 1 / 9) (k : ℕ) :
    (if k ≤ n + 1 then Ring.choose ((n + 1 : ℕ) + ν) k * (Nat.choose (2 * (n + 1) - k) (n + 1) : ℝ) else 0) =
    (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) *
      (2 * (if k ≤ n then Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) else 0) +
       (if 1 ≤ k ∧ k - 1 ≤ n then Ring.choose ((n : ℝ) + ν) (k - 1) * (Nat.choose (2 * n - (k - 1)) n : ℝ) else 0)) -
    ((3 * (n : ℝ) - 1) * (3 * (n : ℝ) + 1)) / (9 * (n : ℝ) * ((n : ℝ) + 1)) *
      (if 2 ≤ k ∧ k - 2 ≤ n - 1 then Ring.choose (((n - 1 : ℕ) : ℝ) + ν) (k - 2) *
        (Nat.choose (2 * (n - 1) - (k - 2)) (n - 1) : ℝ) else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_le, ↓reduceIte, Ring.choose_zero_right, one_mul, Nat.sub_zero,
      Nat.not_le_of_lt Nat.zero_lt_one, false_and, add_zero,
      Nat.not_le_of_lt (by omega : 0 < 2), mul_zero, sub_zero]
    have hcb : ((Nat.choose (2 * (n + 1)) (n + 1) : ℕ) : ℝ) =
        2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      have h1 : (n + 1) * Nat.choose (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
        have ha := add_one_mul_choose (2 * n) n
        have hc : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) (n + 1) := by
          rw [Nat.choose_succ_succ, Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = n + (n + 1))]
          ring
        rw [hc]
        nlinarith
      have h1r : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
        exact_mod_cast h1
      rw [div_mul_eq_mul_div, eq_div_iff hn1_pos.ne']
      linarith
    rw [hcb]; ring
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [show 1 ≤ n + 1 by omega, ↓reduceIte, hn, le_refl, true_and, Nat.sub_self,
        Nat.zero_le, show ¬ (2 ≤ 1) by omega, false_and, mul_zero, sub_zero,
        Ring.choose_zero_right, one_mul, Ring.choose_one_right, Nat.sub_zero]
      have hc1 : (Nat.choose (2 * (n + 1) - 1) (n + 1) : ℝ) =
          (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
        have h1 : (n + 1) * Nat.choose (2 * n + 1) (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
          have := add_one_mul_choose (2 * n) n
          linarith
        have h1r : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1) - 1) (n + 1) : ℝ) =
            (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
          exact_mod_cast h1
        rw [div_mul_eq_mul_div, eq_div_iff hn1_pos.ne']
        linarith
      have hc2 : (Nat.choose (2 * n - 1) n : ℝ) = (Nat.choose (2 * n) n : ℝ) / 2 := by
        have h1 : 2 * Nat.choose (2 * n - 1) n = Nat.choose (2 * n) n := by
          have h2n : 2 * n = (2 * n - 1) + 1 := by omega
          have hnm : n = (n - 1) + 1 := by omega
          have hsym : Nat.choose (2 * n - 1) (n - 1) = Nat.choose (2 * n - 1) n := by
            have := Nat.choose_symm (show n ≤ 2 * n - 1 by omega)
            have heq : 2 * n - 1 - n = n - 1 := by omega
            rw [heq] at this
            exact this
          conv_rhs => rw [h2n, hnm]
          rw [Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one, ← hnm, hsym]
          omega
        have h1r : 2 * (Nat.choose (2 * n - 1) n : ℝ) = (Nat.choose (2 * n) n : ℝ) := by
          exact_mod_cast h1
        linarith
      rw [hc1, hc2]
      push_cast
      field_simp
      ring
    · by_cases hkn1 : n + 1 < k
      · have c1 : ¬ k ≤ n + 1 := by omega
        have c2 : ¬ k ≤ n := by omega
        have c3 : ¬ (1 ≤ k ∧ k - 1 ≤ n) := by omega
        have c4 : ¬ (2 ≤ k ∧ k - 2 ≤ n - 1) := by omega
        simp only [c1, c2, c3, c4, ↓reduceIte, mul_zero, add_zero, sub_zero]
      · by_cases hkeq : k = n + 1
        · subst hkeq
          have c1 : n + 1 ≤ n + 1 := le_rfl
          have c2 : ¬ n + 1 ≤ n := by omega
          have c3 : 1 ≤ n + 1 ∧ n + 1 - 1 ≤ n := by omega
          have c4 : 2 ≤ n + 1 ∧ n + 1 - 2 ≤ n - 1 := by omega
          simp only [c1, c2, c3, c4, ↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel]
          have hsub2 : n + 1 - 2 = n - 1 := by omega
          have h2n1 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
          have h2n0 : 2 * n - n = n := by omega
          have h2nm : 2 * (n - 1) - (n - 1) = n - 1 := by omega
          rw [hsub2, h2n1, h2n0, h2nm, Nat.choose_self, Nat.choose_self, Nat.choose_self]
          simp only [Nat.cast_one, mul_one]
          have hstep : ∀ m : ℕ, 1 ≤ m →
              Ring.choose ((m : ℝ) + ν) m = ((m : ℝ) + ν) / (m : ℝ) * Ring.choose (((m - 1 : ℕ) : ℝ) + ν) (m - 1) := by
            intro m hm
            rw [ringChoose_eq_prod, ringChoose_eq_prod]
            have hm1 : m = (m - 1) + 1 := by omega
            have hprod_eq : (∏ j ∈ range m, ((m : ℝ) + ν - (j : ℝ))) =
                (∏ j ∈ range (m - 1), (((m - 1 : ℕ) : ℝ) + ν - (j : ℝ))) * ((m : ℝ) + ν) := by
              calc (∏ j ∈ range m, ((m : ℝ) + ν - (j : ℝ)))
                  = ∏ j ∈ range ((m - 1) + 1), ((m : ℝ) + ν - (j : ℝ)) := by rw [← hm1]
                _ = (∏ j ∈ range (m - 1), ((m : ℝ) + ν - ((j + 1 : ℕ) : ℝ))) * ((m : ℝ) + ν - (0 : ℕ)) :=
                    prod_range_succ' _ _
                _ = (∏ j ∈ range (m - 1), (((m - 1 : ℕ) : ℝ) + ν - (j : ℝ))) * ((m : ℝ) + ν) := by
                    simp only [Nat.cast_zero, sub_zero]
                    congr 1
                    refine Finset.prod_congr rfl fun j _ => ?_
                    rw [Nat.cast_sub hm]; push_cast; ring
            have hfac_eq : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
              conv_lhs => rw [hm1, Nat.factorial_succ]
              rw [← hm1]; push_cast; ring
            rw [hprod_eq, hfac_eq]
            have hne1 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
            have hne2 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
            field_simp
          rw [hstep (n + 1) (by omega), Nat.add_sub_cancel, hstep n hn]
          simp only [le_refl, and_self, ↓reduceIte]
          push_cast
          field_simp
          linear_combination (Ring.choose (((n - 1 : ℕ) : ℝ) + ν) (n - 1)) * (9 * hν)
        · -- General case: 2 ≤ k ≤ n
          have hk2 : 2 ≤ k := by omega
          have hkn : k ≤ n := by omega
          have c1 : k ≤ n + 1 := by omega
          have c2 : k ≤ n := hkn
          have c3 : 1 ≤ k ∧ k - 1 ≤ n := by omega
          have c4 : 2 ≤ k ∧ k - 2 ≤ n - 1 := by omega
          simp only [c1, c2, c3, c4, ↓reduceIte]
          set R := Ring.choose (((n - 1 : ℕ) : ℝ) + ν) (k - 2)
          have hR_shift : ∀ m j : ℕ, 1 ≤ m → 1 ≤ j →
              Ring.choose ((m : ℝ) + ν) j =
                ((m : ℝ) + ν) / (j : ℝ) * Ring.choose (((m - 1 : ℕ) : ℝ) + ν) (j - 1) := by
            intro m j hm hj
            rw [ringChoose_eq_prod, ringChoose_eq_prod]
            have hj1 : j = (j - 1) + 1 := by omega
            have hprod_eq : (∏ i ∈ range j, ((m : ℝ) + ν - (i : ℝ))) =
                (∏ i ∈ range (j - 1), (((m - 1 : ℕ) : ℝ) + ν - (i : ℝ))) * ((m : ℝ) + ν) := by
              conv_lhs => rw [hj1]
              rw [prod_range_succ']
              simp only [Nat.cast_zero, sub_zero]
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Nat.cast_sub hm]; push_cast; ring
            have hfac_eq : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
              conv_lhs => rw [hj1, Nat.factorial_succ]
              rw [← hj1]; push_cast; ring
            rw [hprod_eq, hfac_eq]
            have hne1 : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
            have hne2 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
            field_simp
          have hRC1 : Ring.choose ((n : ℝ) + ν) (k - 1) =
              ((n : ℝ) + ν) / ((k - 1 : ℕ) : ℝ) * R := by
            have := hR_shift n (k - 1) hn (by omega)
            simpa [show k - 1 - 1 = k - 2 by omega] using this
          have hRC2 : Ring.choose ((n : ℝ) + ν) k =
              ((n : ℝ) + ν) * ((n : ℝ) + ν - ((k - 1 : ℕ) : ℝ)) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) * R := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, ringChoose_succ]
            rw [hRC1, ← hk_eq]
            have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
            have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - 1 ≠ 0 by omega)
            field_simp
          have hRC3 : Ring.choose (((n + 1 : ℕ) : ℝ) + ν) k =
              (((n + 1 : ℕ) : ℝ) + ν) * ((n : ℝ) + ν) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * R := by
            rw [hR_shift (n + 1) k (by omega) (by omega), Nat.add_sub_cancel, hRC1]
            have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
            have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - 1 ≠ 0 by omega)
            field_simp
          have h2nm : 2 * (n - 1) - (k - 2) = 2 * n - k := by omega
          set C0 : ℝ := (Nat.choose (2 * n - k) (n - 1) : ℝ)
          have hC1 : (Nat.choose (2 * n - k) n : ℝ) =
              ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) * C0 := by
            have hnat : n * Nat.choose (2 * n - k) n = (n - k + 1) * Nat.choose (2 * n - k) (n - 1) := by
              have := Nat.choose_succ_right_eq (2 * n - k) (n - 1)
              have h1 : n - 1 + 1 = n := by omega
              have h2 : 2 * n - k - (n - 1) = n - k + 1 := by omega
              rw [h1, h2] at this
              linarith
            have hr : (n : ℝ) * (Nat.choose (2 * n - k) n : ℝ) =
                ((n - k + 1 : ℕ) : ℝ) * C0 := by dsimp [C0]; exact_mod_cast hnat
            rw [div_mul_eq_mul_div, eq_div_iff hn_pos.ne']; linarith
          have hC2 : (Nat.choose (2 * n - (k - 1)) n : ℝ) =
              ((2 * n - k + 1 : ℕ) : ℝ) / (n : ℝ) * C0 := by
            have hnat : n * Nat.choose (2 * n - (k - 1)) n =
                (2 * n - k + 1) * Nat.choose (2 * n - k) (n - 1) := by
              have h1 : 2 * n - (k - 1) = (2 * n - k) + 1 := by omega
              have h2 : n = (n - 1) + 1 := by omega
              rw [h1]
              have := add_one_mul_choose (2 * n - k) (n - 1)
              rw [← h2] at this
              linarith
            have hr : (n : ℝ) * (Nat.choose (2 * n - (k - 1)) n : ℝ) =
                ((2 * n - k + 1 : ℕ) : ℝ) * C0 := by dsimp [C0]; exact_mod_cast hnat
            rw [div_mul_eq_mul_div, eq_div_iff hn_pos.ne']; linarith
          have hC3 : (Nat.choose (2 * (n + 1) - k) (n + 1) : ℝ) =
              ((2 * n - k + 2 : ℕ) : ℝ) * ((2 * n - k + 1 : ℕ) : ℝ) /
                (((n + 1 : ℕ) : ℝ) * (n : ℝ)) * C0 := by
            have hnat : (n + 1) * n * Nat.choose (2 * (n + 1) - k) (n + 1) =
                (2 * n - k + 2) * (2 * n - k + 1) * Nat.choose (2 * n - k) (n - 1) := by
              have h1 : 2 * (n + 1) - k = (2 * n - k + 1) + 1 := by omega
              have ha := add_one_mul_choose (2 * n - k + 1) n
              have hb := add_one_mul_choose (2 * n - k) (n - 1)
              have hn_eq : n - 1 + 1 = n := by omega
              rw [hn_eq] at hb
              rw [h1]
              nlinarith
            have hr : ((n + 1 : ℕ) : ℝ) * (n : ℝ) * (Nat.choose (2 * (n + 1) - k) (n + 1) : ℝ) =
                ((2 * n - k + 2 : ℕ) : ℝ) * ((2 * n - k + 1 : ℕ) : ℝ) * C0 := by
              dsimp [C0]; exact_mod_cast hnat
            rw [div_mul_eq_mul_div, eq_div_iff (by positivity : ((n + 1 : ℕ) : ℝ) * (n : ℝ) ≠ 0)]
            linarith
          rw [h2nm, hRC1, hRC2, hRC3, hC1, hC2, hC3]
          simp only [and_self, ↓reduceIte]
          change _ = _ - _ * (R * C0)
          have hne_k : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
          have hne_k1 : (k : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hkn,
            Nat.cast_sub (by omega : k ≤ 2 * n)]
          field_simp
          linear_combination
            (9 * R * (k : ℝ) * C0 * ((k : ℝ) - 1)) * hν

private lemma pade_poly_recurrence (n : ℕ) (hn : 1 ≤ n) (ν : ℝ) (hν : ν ^ 2 = 1 / 9) (z : ℝ) :
    (∑ k ∈ range (n + 2), Ring.choose (((n + 1 : ℕ) : ℝ) + ν) k *
      (Nat.choose (2 * (n + 1) - k) (n + 1) : ℝ) * (-z) ^ k) =
    (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (2 - z) *
      (∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) * (-z) ^ k) -
    ((3 * (n : ℝ) - 1) * (3 * (n : ℝ) + 1)) / (9 * (n : ℝ) * ((n : ℝ) + 1)) * z ^ 2 *
      (∑ k ∈ range n, Ring.choose (((n - 1 : ℕ) : ℝ) + ν) k *
        (Nat.choose (2 * (n - 1) - k) (n - 1) : ℝ) * (-z) ^ k) := by
  -- Express every sum over range (n + 2) and apply coeff_recurrence term by term!
  have hL : (∑ k ∈ range (n + 2), Ring.choose (((n + 1 : ℕ) : ℝ) + ν) k *
      (Nat.choose (2 * (n + 1) - k) (n + 1) : ℝ) * (-z) ^ k) =
      ∑ k ∈ range (n + 2),
        (if k ≤ n + 1 then Ring.choose (((n + 1 : ℕ) : ℝ) + ν) k *
          (Nat.choose (2 * (n + 1) - k) (n + 1) : ℝ) else 0) * (-z) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k ≤ n + 1 := Nat.le_of_lt_succ (mem_range.mp hk)
    simp [this]
  have hM1 : (∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) * (-z) ^ k) =
      ∑ k ∈ range (n + 2),
        (if k ≤ n then Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) else 0) * (-z) ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ n + 2))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      simp only [hkn, ↓reduceIte]
    · intro k _ hk; have : ¬ k ≤ n := by rw [mem_range] at hk; omega
      simp [this]
  have hM2 : (-z) * (∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) * (-z) ^ k) =
      ∑ k ∈ range (n + 2),
        (if 1 ≤ k ∧ k - 1 ≤ n then Ring.choose ((n : ℝ) + ν) (k - 1) *
          (Nat.choose (2 * n - (k - 1)) n : ℝ) else 0) * (-z) ^ k := by
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : ¬ (1 ≤ 0 ∧ 0 - 1 ≤ n) := by omega
    rw [ite_eq_right (fun h => absurd h h0), zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    split_ifs
    · rw [Nat.add_sub_cancel, pow_succ]; ring
    · exfalso; omega
  have hM3 : z ^ 2 * (∑ k ∈ range n, Ring.choose (((n - 1 : ℕ) : ℝ) + ν) k *
      (Nat.choose (2 * (n - 1) - k) (n - 1) : ℝ) * (-z) ^ k) =
      ∑ k ∈ range (n + 2),
        (if 2 ≤ k ∧ k - 2 ≤ n - 1 then Ring.choose (((n - 1 : ℕ) : ℝ) + ν) (k - 2) *
          (Nat.choose (2 * (n - 1) - (k - 2)) (n - 1) : ℝ) else 0) * (-z) ^ k := by
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.not_le_of_lt (by omega : 0 < 2), Nat.not_le_of_lt (by omega : 1 < 2),
      false_and, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n - 1 := by rw [mem_range] at hk; omega
    have hsub : k + 1 + 1 - 2 = k := by omega
    split_ifs
    · rw [hsub, pow_succ, pow_succ]; ring
    · exfalso; omega
  rw [hL]
  have hsplit : (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (2 - z) *
      (∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) * (-z) ^ k) =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) *
        (2 * (∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) * (-z) ^ k) +
         (-z) * (∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + ν) k * (Nat.choose (2 * n - k) n : ℝ) * (-z) ^ k)) := by
    ring
  rw [hsplit, hM2, hM1, mul_assoc (((3 * (n : ℝ) - 1) * (3 * (n : ℝ) + 1)) / _), hM3]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_recurrence n hn ν hν k]
  ring

private lemma padeA_recurrence (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    padeA (n + 1) z =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (2 - z) * padeA n z -
      ((3 * (n : ℝ) - 1) * (3 * (n : ℝ) + 1)) / (9 * (n : ℝ) * ((n : ℝ) + 1)) * z ^ 2 *
        padeA (n - 1) z := by
  have h := pade_poly_recurrence n hn (1 / 3 : ℝ) (by norm_num) z
  have hnm : n - 1 + 1 = n := by omega
  simpa only [padeA, aCoeff, hnm] using h

private lemma padeB_recurrence (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    padeB (n + 1) z =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (2 - z) * padeB n z -
      ((3 * (n : ℝ) - 1) * (3 * (n : ℝ) + 1)) / (9 * (n : ℝ) * ((n : ℝ) + 1)) * z ^ 2 *
        padeB (n - 1) z := by
  have h := pade_poly_recurrence n hn (-(1 / 3 : ℝ)) (by norm_num) z
  have hnm : n - 1 + 1 = n := by omega
  simpa only [padeB, bCoeff, ← sub_eq_add_neg, hnm] using h

private lemma pade_det_ne_zero (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    padeA n z * padeB (n + 1) z - padeA (n + 1) z * padeB n z ≠ 0 := by
  induction n with
  | zero =>
    have hA0 : padeA 0 z = 1 := by simp [padeA, aCoeff]
    have hB0 : padeB 0 z = 1 := by simp [padeB, bCoeff]
    have hA1 : padeA 1 z = 2 - 4 / 3 * z := by
      simp only [padeA, aCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Ring.choose_zero_right, Ring.choose_one_right, Nat.cast_one]
      norm_num; ring
    have hB1 : padeB 1 z = 2 - 2 / 3 * z := by
      simp only [padeB, bCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Ring.choose_zero_right, Ring.choose_one_right, Nat.cast_one]
      norm_num; ring
    rw [hA0, hB0, hA1, hB1]
    intro h0
    apply hz
    linarith
  | succ n ih =>
    rw [padeA_recurrence (n + 1) (by omega), padeB_recurrence (n + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    have hident :
        padeA (n + 1) z *
          ((2 * ((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 1) * (2 - z) * padeB (n + 1) z -
            (3 * ((n + 1 : ℕ) : ℝ) - 1) * (3 * ((n + 1 : ℕ) : ℝ) + 1) /
              (9 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) * z ^ 2 * padeB n z) -
        ((2 * ((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 1) * (2 - z) * padeA (n + 1) z -
          (3 * ((n + 1 : ℕ) : ℝ) - 1) * (3 * ((n + 1 : ℕ) : ℝ) + 1) /
            (9 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) * z ^ 2 * padeA n z) *
          padeB (n + 1) z =
        (3 * ((n + 1 : ℕ) : ℝ) - 1) * (3 * ((n + 1 : ℕ) : ℝ) + 1) /
          (9 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) * z ^ 2 *
          (padeA n z * padeB (n + 1) z - padeA (n + 1) z * padeB n z) := by
      ring
    rw [hident]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 hz)) ih
    have h1 : (0 : ℝ) < 3 * ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have h2 : (0 : ℝ) < 3 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < 9 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    exact ne_of_gt (div_pos (mul_pos h1 h2) h3)

/-! ### Section 6: Thue's Theorem for Pure Cubic Equations `b * y^3 = a * x^3 + d` -/

private lemma padeA_scaled_int (n : ℕ) (M d : ℕ) (hM : 0 < M) :
    ∃ P : ℤ, (P : ℝ) = (3 : ℝ) ^ (2 * n) * (M : ℝ) ^ n * padeA n ((d : ℝ) / (M : ℝ)) := by
  have hterm : ∀ k ∈ range (n + 1),
      ∃ c : ℤ, (c : ℝ) = (3 : ℝ) ^ (2 * n) * (M : ℝ) ^ n * (aCoeff n (1 / 3) k * (-((d : ℝ) / (M : ℝ))) ^ k) := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    obtain ⟨c0, hc0⟩ := three_pow_mul_ringChoose_int n k hkn 1
    refine ⟨c0 * (Nat.choose (2 * n - k) n : ℤ) * (- (d : ℤ)) ^ k * (M : ℤ) ^ (n - k), ?_⟩
    push_cast
    rw [hc0, aCoeff]
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hMpow : (M : ℝ) ^ n = (M : ℝ) ^ (n - k) * (M : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hMpow, ← neg_div, div_pow]
    simp only [Int.cast_one]
    field_simp
  choose cf hcf using hterm
  refine ⟨∑ k ∈ range (n + 1), if hk : k ∈ range (n + 1) then cf k hk else 0, ?_⟩
  rw [Int.cast_sum, padeA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hk, ↓reduceDIte]
  exact hcf k hk

private lemma padeB_scaled_int (n : ℕ) (M d : ℕ) (hM : 0 < M) :
    ∃ Q : ℤ, (Q : ℝ) = (3 : ℝ) ^ (2 * n) * (M : ℝ) ^ n * padeB n ((d : ℝ) / (M : ℝ)) := by
  have hterm : ∀ k ∈ range (n + 1),
      ∃ c : ℤ, (c : ℝ) = (3 : ℝ) ^ (2 * n) * (M : ℝ) ^ n * (bCoeff n (1 / 3) k * (-((d : ℝ) / (M : ℝ))) ^ k) := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    obtain ⟨c0, hc0⟩ := three_pow_mul_ringChoose_int n k hkn (-1)
    refine ⟨c0 * (Nat.choose (2 * n - k) n : ℤ) * (- (d : ℤ)) ^ k * (M : ℤ) ^ (n - k), ?_⟩
    push_cast
    rw [hc0, bCoeff]
    have h1 : (n : ℝ) + (-1 : ℤ) / 3 = (n : ℝ) - 1 / 3 := by push_cast; ring
    rw [h1]
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hMpow : (M : ℝ) ^ n = (M : ℝ) ^ (n - k) * (M : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hMpow, ← neg_div, div_pow]
    field_simp
  choose cf hcf using hterm
  refine ⟨∑ k ∈ range (n + 1), if hk : k ∈ range (n + 1) then cf k hk else 0, ?_⟩
  rw [Int.cast_sum, padeB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hk, ↓reduceDIte]
  exact hcf k hk

private lemma abs_padeB_le (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 1 / 2) :
    |padeB n z| ≤ (2 : ℝ) ^ (4 * n + 1) := by
  calc |padeB n z|
      ≤ ∑ k ∈ range (n + 1), |bCoeff n (1 / 3) k * (-z) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range (n + 1), (2 : ℝ) ^ (3 * n + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_of_pos hz0]
        have hzk : z ^ k ≤ 1 := pow_le_one₀ hz0.le (by linarith)
        calc |bCoeff n (1 / 3) k| * z ^ k
            ≤ (2 : ℝ) ^ (3 * n + 1) * 1 :=
              mul_le_mul (abs_bCoeff_le n k (Nat.le_of_lt_succ (mem_range.mp hk))) hzk
                (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (3 * n + 1) := mul_one _
    _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * n + 1) := by simp
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n + 1) := by
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
    _ = (2 : ℝ) ^ (4 * n + 1) := by rw [← pow_add]; congr 1; omega

private lemma cubic_approx_bound {a b d x y : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 < x) (hsol : b * y ^ 3 = a * x ^ 3 + d) :
    |(y : ℝ) - ((a : ℝ) / (b : ℝ)) ^ (1 / 3 : ℝ) * (x : ℝ)| ≤ (d : ℝ) / (x : ℝ) ^ 2 := by
  set θ : ℝ := ((a : ℝ) / (b : ℝ)) ^ (1 / 3 : ℝ)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by positivity) _
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hθ3 : θ ^ 3 = (a : ℝ) / (b : ℝ) := by
    dsimp [θ]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsol_r : (b : ℝ) * (y : ℝ) ^ 3 = (a : ℝ) * (x : ℝ) ^ 3 + (d : ℝ) := by
    exact_mod_cast hsol
  have hcube : ((y : ℝ) - θ * (x : ℝ)) * ((y : ℝ) ^ 2 + (y : ℝ) * (θ * (x : ℝ)) + (θ * (x : ℝ)) ^ 2) =
      (d : ℝ) / (b : ℝ) := by
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hdiff3 : (y : ℝ) ^ 3 - (θ * (x : ℝ)) ^ 3 = (d : ℝ) / (b : ℝ) := by
      rw [mul_pow, hθ3]
      field_simp
      linarith
    linarith
  have hden_pos : 0 < (y : ℝ) ^ 2 + (y : ℝ) * (θ * (x : ℝ)) + (θ * (x : ℝ)) ^ 2 := by
    positivity
  have hdiff_pos : 0 < (y : ℝ) - θ * (x : ℝ) := by
    have hprod_pos : 0 < ((y : ℝ) - θ * (x : ℝ)) *
        ((y : ℝ) ^ 2 + (y : ℝ) * (θ * (x : ℝ)) + (θ * (x : ℝ)) ^ 2) := by
      rw [hcube]; positivity
    exact pos_of_mul_pos_left hprod_pos hden_pos.le
  rw [abs_of_pos hdiff_pos]
  have hba : (1 : ℝ) ≤ (b : ℝ) * θ ^ 2 := by
    have h3 : (1 : ℝ) ≤ ((b : ℝ) * θ ^ 2) ^ 3 := by
      rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hθ3]
      have hb_ne : (b : ℝ) ≠ 0 := by positivity
      have hsimp : (b : ℝ) ^ 3 * ((a : ℝ) / (b : ℝ)) ^ 2 = (b : ℝ) * (a : ℝ) ^ 2 := by
        field_simp
      rw [hsimp]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ (b : ℝ) * θ ^ 2 := by positivity
    have hlt3 : ((b : ℝ) * θ ^ 2) ^ 3 < 1 := by
      calc ((b : ℝ) * θ ^ 2) ^ 3 = ((b : ℝ) * θ ^ 2) * ((b : ℝ) * θ ^ 2) * ((b : ℝ) * θ ^ 2) := by ring
        _ < 1 * 1 * 1 := by nlinarith
        _ = 1 := by ring
    linarith
  have hden_ge : (x : ℝ) ^ 2 / (b : ℝ) ≤ (y : ℝ) ^ 2 + (y : ℝ) * (θ * (x : ℝ)) + (θ * (x : ℝ)) ^ 2 := by
    have h1 : (x : ℝ) ^ 2 / (b : ℝ) ≤ (θ * (x : ℝ)) ^ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))]
      nlinarith [sq_nonneg (x : ℝ)]
    nlinarith [sq_nonneg (y : ℝ), mul_nonneg (Nat.cast_nonneg y) (mul_nonneg hθ_pos.le hx_pos.le)]
  have h1 : (y : ℝ) - θ * (x : ℝ) =
      ((d : ℝ) / (b : ℝ)) / ((y : ℝ) ^ 2 + (y : ℝ) * (θ * (x : ℝ)) + (θ * (x : ℝ)) ^ 2) := by
    rw [eq_div_iff hden_pos.ne']; exact hcube
  rw [h1]
  calc ((d : ℝ) / (b : ℝ)) / ((y : ℝ) ^ 2 + (y : ℝ) * (θ * (x : ℝ)) + (θ * (x : ℝ)) ^ 2)
      ≤ ((d : ℝ) / (b : ℝ)) / ((x : ℝ) ^ 2 / (b : ℝ)) := by gcongr
    _ = (d : ℝ) / (x : ℝ) ^ 2 := by
        have hb_ne : (b : ℝ) ≠ 0 := by positivity
        field_simp

set_option maxHeartbeats 800000 in
private lemma thue_cubic_finite (a b d : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    {p : ℕ × ℕ | b * p.2 ^ 3 = a * p.1 ^ 3 + d}.Finite := by
  -- It suffices to show x = p.1 is bounded, since y = p.2 is uniquely determined by x.
  -- Either all solutions satisfy b * y^3 ≤ (4200 * d^2)^2, or there is a large base solution (x₀, y₀).
  set M_thresh : ℕ := (4200 * d ^ 2) ^ 2 + 2 * d + 1
  by_cases hbig : ∃ p₀ : ℕ × ℕ, b * p₀.2 ^ 3 = a * p₀.1 ^ 3 + d ∧ M_thresh < b * p₀.2 ^ 3
  · obtain ⟨⟨x₀, y₀⟩, hsol₀, hM_gt⟩ := hbig
    set M : ℕ := b * y₀ ^ 3
    have hM_pos : 0 < M := by omega
    have hy₀_pos : 0 < y₀ := by
      by_contra h0
      have hy0 : y₀ = 0 := by omega
      dsimp [M] at hM_pos
      rw [hy0] at hM_pos
      simp at hM_pos
    have hx₀_pos : 0 < x₀ := by
      by_contra h0; have hx0 : x₀ = 0 := by omega
      simp [hx0] at hsol₀
      have : b * y₀ ^ 3 = d := hsol₀
      omega
    set z : ℝ := (d : ℝ) / (M : ℝ)
    have hz_pos : 0 < z := by positivity
    have hz_le : z ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      have : 2 * d ≤ M := by omega
      exact_mod_cast (by omega : d * 2 ≤ 1 * M)
    set θ : ℝ := ((a : ℝ) / (b : ℝ)) ^ (1 / 3 : ℝ)
    have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by positivity) _
    have h1z : (1 - z) ^ (1 / 3 : ℝ) = θ * ((x₀ : ℝ) / (y₀ : ℝ)) := by
      have h1z_eq : 1 - z = ((a : ℝ) / (b : ℝ)) * ((x₀ : ℝ) / (y₀ : ℝ)) ^ 3 := by
        have hsol_r : (b : ℝ) * (y₀ : ℝ) ^ 3 = (a : ℝ) * (x₀ : ℝ) ^ 3 + (d : ℝ) := by
          exact_mod_cast hsol₀
        have hM_r : (M : ℝ) = (b : ℝ) * (y₀ : ℝ) ^ 3 := by exact_mod_cast rfl
        have hb_ne : (b : ℝ) ≠ 0 := by positivity
        have hy_ne : (y₀ : ℝ) ≠ 0 := by positivity
        dsimp [z]
        rw [hM_r]
        field_simp
        linarith
      rw [h1z_eq, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast ((x₀ : ℝ) / (y₀ : ℝ)) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    -- Build integer approximations p_n, q_n for every n : ℕ
    have hpq : ∀ n : ℕ, ∃ p q : ℤ,
        (p : ℝ) = (3 : ℝ) ^ (2 * n) * (M : ℝ) ^ n * padeA n z * (y₀ : ℝ) ∧
        (q : ℝ) = (3 : ℝ) ^ (2 * n) * (M : ℝ) ^ n * padeB n z * (x₀ : ℝ) := by
      intro n
      obtain ⟨P, hP⟩ := padeA_scaled_int n M d hM_pos
      obtain ⟨Q, hQ⟩ := padeB_scaled_int n M d hM_pos
      refine ⟨P * (y₀ : ℤ), Q * (x₀ : ℤ), ?_, ?_⟩
      · push_cast; rw [hP]
      · push_cast; rw [hQ]
    choose pn qn hpn hqn using hpq
    -- Show every solution (x, y) has x bounded!
    -- Constants: B_q = 144 * M, C_q = 2 * x₀, C_p = 4 * y₀ * d / M, base = 144 * d^2 / M
    set Bq : ℝ := 144 * (M : ℝ)
    have hBq_gt1 : 1 < Bq := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      dsimp [Bq]; linarith
    -- Key ratio ρ = sqrt(Bq) * 144 * d^2 / M < 1/2!
    set ρ : ℝ := Real.sqrt Bq * (144 * (d : ℝ) ^ 2) / (M : ℝ)
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt : ρ < 1 / 2 := by
      have hsq : (Real.sqrt Bq * (144 * (d : ℝ) ^ 2)) ^ 2 < ((M : ℝ) / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Bq)]
        have hM_ge : ((4200 * d ^ 2 : ℕ) : ℝ) ^ 2 < (M : ℝ) := by
          have : (4200 * d ^ 2) ^ 2 < M := by omega
          exact_mod_cast this
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hM_r : (0 : ℝ) < (M : ℝ) := by positivity
        dsimp [Bq]
        -- 144 * M * (144 * d^2)^2 < M^2 / 4  <=>  4 * 144^3 * d^4 < M
        -- 4 * 144^3 = 11,943,936 < 17,640,000 = 4200^2!
        push_cast at hM_ge
        nlinarith [sq_nonneg ((d : ℝ) ^ 2)]
      have h1 : Real.sqrt Bq * (144 * (d : ℝ) ^ 2) < (M : ℝ) / 2 := by
        nlinarith [Real.sqrt_nonneg Bq, show (0 : ℝ) < (M : ℝ) by positivity]
      dsimp [ρ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
      linarith
    -- Pick R₀ large enough that C_err * ρ^R₀ < 1/4!
    set C_err : ℝ := 4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ)) * Bq
    have hR₀_ex : ∃ R₀ : ℕ, C_err * ρ ^ R₀ < 1 / 4 := by
      have htend : Tendsto (fun r : ℕ => C_err * ρ ^ r) atTop (𝓝 (C_err * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le (by linarith)).const_mul C_err
      rw [mul_zero] at htend
      exact (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
    obtain ⟨R₀, hR₀⟩ := hR₀_ex
    -- Show every solution (x, y) has x^2 ≤ 8 * d * x₀ * Bq ^ (R₀ + 2)!
    have hbound : ∃ X : ℕ, ∀ p : ℕ × ℕ, b * p.2 ^ 3 = a * p.1 ^ 3 + d → p.1 ≤ X := by
      obtain ⟨X, hX⟩ := exists_nat_gt (Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (R₀ + 2)))
      refine ⟨X, fun ⟨x, y⟩ hsol => ?_⟩
      by_contra hx_gt
      have hx_real : Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (R₀ + 2)) < (x : ℝ) :=
        lt_of_lt_of_le hX (by exact_mod_cast (show X ≤ x by omega))
      have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hx_real
      have hx_sq_gt : 8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (R₀ + 2) < (x : ℝ) ^ 2 := by
        have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (R₀ + 2))
        nlinarith [Real.sqrt_nonneg (8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (R₀ + 2))]
      -- Find r ≥ R₀ such that Bq^(r+1) ≤ x^2 / (8*d*x₀) < Bq^(r+2)
      set T : ℝ := (x : ℝ) ^ 2 / (8 * (d : ℝ) * (x₀ : ℝ))
      have hT_gt : Bq ^ (R₀ + 2) < T := by
        dsimp [T]; rw [lt_div_iff₀ (by positivity)]; linarith
      have hex_k : ∃ k : ℕ, T < Bq ^ k := by
        have htend : Tendsto (fun k : ℕ => Bq ^ k) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hBq_gt1
        exact (htend.eventually_gt_atTop T).exists
      set k := Nat.find hex_k
      have hk_spec : T < Bq ^ k := Nat.find_spec hex_k
      have hk_ge : R₀ + 2 ≤ k := by
        by_contra hlt
        have : Bq ^ k ≤ Bq ^ (R₀ + 2) := pow_le_pow_right₀ hBq_gt1.le (by omega)
        linarith
      set r : ℕ := k - 2
      have hr_ge : R₀ ≤ r := by omega
      have hr_upper : T < Bq ^ (r + 2) := by
        have : r + 2 = k := by omega
        rw [this]; exact hk_spec
      have hr_lower : Bq ^ (r + 1) ≤ T := by
        have hlt : r + 1 < k := by omega
        exact le_of_not_gt (Nat.find_min hex_k hlt)
      -- Non-degeneracy: either pn r * x - qn r * y ≠ 0 or pn (r+1) * x - qn (r+1) * y ≠ 0
      have hdet : (pn r : ℝ) * (qn (r + 1) : ℝ) - (pn (r + 1) : ℝ) * (qn r : ℝ) ≠ 0 := by
        rw [hpn r, hqn (r + 1), hpn (r + 1), hqn r]
        have hfac :
            (3 : ℝ) ^ (2 * r) * (M : ℝ) ^ r * padeA r z * (y₀ : ℝ) *
              ((3 : ℝ) ^ (2 * (r + 1)) * (M : ℝ) ^ (r + 1) * padeB (r + 1) z * (x₀ : ℝ)) -
            (3 : ℝ) ^ (2 * (r + 1)) * (M : ℝ) ^ (r + 1) * padeA (r + 1) z * (y₀ : ℝ) *
              ((3 : ℝ) ^ (2 * r) * (M : ℝ) ^ r * padeB r z * (x₀ : ℝ)) =
            (3 : ℝ) ^ (2 * r) * (M : ℝ) ^ r * (3 : ℝ) ^ (2 * (r + 1)) * (M : ℝ) ^ (r + 1) *
              (x₀ : ℝ) * (y₀ : ℝ) * (padeA r z * padeB (r + 1) z - padeA (r + 1) z * padeB r z) := by
          ring
        rw [hfac]
        exact mul_ne_zero (by positivity) (pade_det_ne_zero r hz_pos.ne')
      have hne_or : pn r * (x : ℤ) - qn r * (y : ℤ) ≠ 0 ∨
          pn (r + 1) * (x : ℤ) - qn (r + 1) * (y : ℤ) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        obtain ⟨h1, h2⟩ := hboth
        have h1r : (pn r : ℝ) * (x : ℝ) = (qn r : ℝ) * (y : ℝ) := by
          have : ((pn r * (x : ℤ) - qn r * (y : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast h1
          push_cast at this; linarith
        have h2r : (pn (r + 1) : ℝ) * (x : ℝ) = (qn (r + 1) : ℝ) * (y : ℝ) := by
          have : ((pn (r + 1) * (x : ℤ) - qn (r + 1) * (y : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast h2
          push_cast at this; linarith
        apply hdet
        have : ((pn r : ℝ) * (qn (r + 1) : ℝ) - (pn (r + 1) : ℝ) * (qn r : ℝ)) * (x : ℝ) = 0 := by
          linear_combination (qn (r + 1) : ℝ) * h1r - (qn r : ℝ) * h2r
        exact (mul_eq_zero.mp this).resolve_right hx_pos.ne'
      -- Now for whichever s ∈ {r, r + 1} has |pn s * x - qn s * y| ≥ 1, derive contradiction!
      have hcontra : ∀ s : ℕ, r ≤ s → s ≤ r + 1 → pn s * (x : ℤ) - qn s * (y : ℤ) ≠ 0 → False := by
        intro s hs1 hs2 hne
        have hge1 : (1 : ℝ) ≤ |(pn s : ℝ) * (x : ℝ) - (qn s : ℝ) * (y : ℝ)| := by
          have hint : (1 : ℤ) ≤ |pn s * (x : ℤ) - qn s * (y : ℤ)| := Int.one_le_abs hne
          exact_mod_cast hint
        have hx_nat_pos : 0 < x := by exact_mod_cast hx_pos
        have hy_diff : |(y : ℝ) - θ * (x : ℝ)| ≤ (d : ℝ) / (x : ℝ) ^ 2 :=
          cubic_approx_bound ha hb hd hx_nat_pos hsol
        -- Bound |qn s| ≤ 2 * x₀ * Bq ^ s
        have hq_le : |(qn s : ℝ)| ≤ 2 * (x₀ : ℝ) * Bq ^ s := by
          rw [hqn s, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 * s)),
            abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ s), abs_of_pos (by positivity : (0 : ℝ) < (x₀ : ℝ))]
          have hB := abs_padeB_le s hz_pos hz_le
          have h144 : (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (4 * s + 1) = 2 * (144 : ℝ) ^ s := by
            rw [pow_succ, pow_mul, pow_mul]
            have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
            have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
            rw [h9, h16]
            calc (9 : ℝ) ^ s * ((16 : ℝ) ^ s * 2) = 2 * ((9 : ℝ) * 16) ^ s := by rw [mul_pow]; ring
              _ = 2 * (144 : ℝ) ^ s := by norm_num
          calc (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * |padeB s z| * (x₀ : ℝ)
              ≤ (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (2 : ℝ) ^ (4 * s + 1) * (x₀ : ℝ) := by gcongr
            _ = ((3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (4 * s + 1)) * (M : ℝ) ^ s * (x₀ : ℝ) := by ring
            _ = 2 * (144 : ℝ) ^ s * (M : ℝ) ^ s * (x₀ : ℝ) := by rw [h144]
            _ = 2 * (x₀ : ℝ) * Bq ^ s := by dsimp [Bq]; rw [mul_pow]; ring
        -- Bound |pn s - θ * qn s| ≤ 4 * y₀ * d / M * (144 * d^2 / M)^s
        have hp_err : |(pn s : ℝ) - θ * (qn s : ℝ)| ≤
            4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ s := by
          have hrew : (pn s : ℝ) - θ * (qn s : ℝ) =
              (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (y₀ : ℝ) * (padeA s z - (1 - z) ^ (1 / 3 : ℝ) * padeB s z) := by
            rw [hpn s, hqn s, h1z]
            have hy_ne : (y₀ : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (y₀ : ℝ))]
          have hpow_eq : (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (y₀ : ℝ) *
              ((2 : ℝ) ^ (4 * s + 2) * z ^ (2 * s + 1)) =
              4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ s := by
            dsimp [z]
            have hMne : (M : ℝ) ≠ 0 := by positivity
            have h144 : (3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (4 * s + 2) = 4 * (144 : ℝ) ^ s := by
              rw [pow_add, pow_mul, pow_mul]
              have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
              have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
              have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
              rw [h9, h16, h4]
              calc (9 : ℝ) ^ s * ((16 : ℝ) ^ s * 4) = 4 * ((9 : ℝ) * 16) ^ s := by rw [mul_pow]; ring
                _ = 4 * (144 : ℝ) ^ s := by norm_num
            have hdm : ((d : ℝ) / (M : ℝ)) ^ (2 * s + 1) =
                ((d : ℝ) / (M : ℝ)) * (((d : ℝ) ^ 2 / (M : ℝ) ^ 2) ^ s) := by
              rw [pow_succ, div_pow, pow_mul, pow_mul, div_pow]; ring
            rw [hdm]
            calc (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (y₀ : ℝ) *
                  ((2 : ℝ) ^ (4 * s + 2) * ((d : ℝ) / (M : ℝ) * ((d : ℝ) ^ 2 / (M : ℝ) ^ 2) ^ s))
                = ((3 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (4 * s + 2)) * (y₀ : ℝ) * ((d : ℝ) / (M : ℝ)) *
                  ((M : ℝ) ^ s * ((d : ℝ) ^ 2 / (M : ℝ) ^ 2) ^ s) := by ring
              _ = 4 * (144 : ℝ) ^ s * (y₀ : ℝ) * ((d : ℝ) / (M : ℝ)) *
                  ((M : ℝ) * ((d : ℝ) ^ 2 / (M : ℝ) ^ 2)) ^ s := by rw [h144, ← mul_pow]
              _ = 4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) *
                  (144 * ((M : ℝ) * ((d : ℝ) ^ 2 / (M : ℝ) ^ 2))) ^ s := by rw [mul_pow]; ring
              _ = 4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ s := by
                  congr 2; field_simp
          calc (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (y₀ : ℝ) * |padeA s z - (1 - z) ^ (1 / 3 : ℝ) * padeB s z|
              ≤ (3 : ℝ) ^ (2 * s) * (M : ℝ) ^ s * (y₀ : ℝ) * ((2 : ℝ) ^ (4 * s + 2) * z ^ (2 * s + 1)) := by
                gcongr
                exact pade_remainder_bound s hz_pos hz_le
            _ = 4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ s := hpow_eq
        -- Triangle inequality:
        have htri : |(pn s : ℝ) * (x : ℝ) - (qn s : ℝ) * (y : ℝ)| ≤
            (x : ℝ) * |(pn s : ℝ) - θ * (qn s : ℝ)| + |(qn s : ℝ)| * |(y : ℝ) - θ * (x : ℝ)| := by
          have hsplit : (pn s : ℝ) * (x : ℝ) - (qn s : ℝ) * (y : ℝ) =
              (x : ℝ) * ((pn s : ℝ) - θ * (qn s : ℝ)) - (qn s : ℝ) * ((y : ℝ) - θ * (x : ℝ)) := by ring
          rw [hsplit]
          calc |(x : ℝ) * ((pn s : ℝ) - θ * (qn s : ℝ)) - (qn s : ℝ) * ((y : ℝ) - θ * (x : ℝ))|
              ≤ |(x : ℝ) * ((pn s : ℝ) - θ * (qn s : ℝ))| + |(qn s : ℝ) * ((y : ℝ) - θ * (x : ℝ))| :=
                abs_sub _ _
            _ = (x : ℝ) * |(pn s : ℝ) - θ * (qn s : ℝ)| + |(qn s : ℝ)| * |(y : ℝ) - θ * (x : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_pos hx_pos]
        -- Term 2 ≤ 1/4:
        have hT2 : |(qn s : ℝ)| * |(y : ℝ) - θ * (x : ℝ)| ≤ 1 / 4 := by
          have hBqs : Bq ^ s ≤ Bq ^ (r + 1) := pow_le_pow_right₀ hBq_gt1.le hs2
          have hx2 : 8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (r + 1) ≤ (x : ℝ) ^ 2 := by
            dsimp [T] at hr_lower
            rw [le_div_iff₀ (by positivity)] at hr_lower
            linarith
          calc |(qn s : ℝ)| * |(y : ℝ) - θ * (x : ℝ)|
              ≤ (2 * (x₀ : ℝ) * Bq ^ s) * ((d : ℝ) / (x : ℝ) ^ 2) :=
                mul_le_mul hq_le hy_diff (abs_nonneg _) (by positivity)
            _ ≤ (2 * (x₀ : ℝ) * Bq ^ (r + 1)) * ((d : ℝ) / (x : ℝ) ^ 2) := by gcongr
            _ ≤ 1 / 4 := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (x : ℝ) ^ 2)]
                linarith
        -- Term 1 < 1/4:
        have hT1 : (x : ℝ) * |(pn s : ℝ) - θ * (qn s : ℝ)| < 1 / 4 := by
          have hx_lt : (x : ℝ) < Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ)) * Bq * (Real.sqrt Bq) ^ r := by
            have hx2_lt : (x : ℝ) ^ 2 < 8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (r + 2) := by
              dsimp [T] at hr_upper
              rw [div_lt_iff₀ (by positivity)] at hr_upper
              linarith
            have hrhs_sq : (Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ)) * Bq * (Real.sqrt Bq) ^ r) ^ 2 =
                8 * (d : ℝ) * (x₀ : ℝ) * Bq ^ (r + 2) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2, pow_mul,
                Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Bq)]
              ring
            have hrhs_nn : 0 ≤ Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ)) * Bq * (Real.sqrt Bq) ^ r := by
              positivity
            nlinarith
          have hbase_le : (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ s ≤ (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ r := by
            refine pow_le_pow_of_le_one (by positivity) ?_ hs1
            have : (144 * (d : ℝ) ^ 2) < (M : ℝ) := by
              have hd2 : 1 ≤ d ^ 2 := by nlinarith
              have h144_lt : 144 * d ^ 2 < (4200 * d ^ 2) ^ 2 := by nlinarith
              exact_mod_cast (by omega : 144 * d ^ 2 < M)
            exact (div_le_one (by positivity)).mpr this.le
          have hρ_le1 : ρ ≤ 1 := by linarith
          calc (x : ℝ) * |(pn s : ℝ) - θ * (qn s : ℝ)|
              ≤ (x : ℝ) * (4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ s) := by
                gcongr
            _ ≤ (x : ℝ) * (4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ r) := by
                gcongr
            _ < (Real.sqrt (8 * (d : ℝ) * (x₀ : ℝ)) * Bq * (Real.sqrt Bq) ^ r) *
                  (4 * (y₀ : ℝ) * (d : ℝ) / (M : ℝ) * (144 * (d : ℝ) ^ 2 / (M : ℝ)) ^ r) := by
                gcongr
            _ = C_err * ρ ^ r := by
                dsimp [C_err, ρ]
                rw [mul_div_assoc (Real.sqrt Bq), mul_pow]
                ring
            _ ≤ C_err * ρ ^ R₀ :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ_pos.le hρ_le1 hr_ge) (by positivity)
            _ < 1 / 4 := hR₀
        linarith
      rcases hne_or with h1 | h2
      · exact hcontra r le_rfl (by omega) h1
      · exact hcontra (r + 1) (by omega) le_rfl h2
    obtain ⟨X, hX⟩ := hbound
    -- Map each solution (x, y) injectively into range (X + 1) via p ↦ p.1!
    refine Set.Finite.of_finite_image (f := Prod.fst) ?_ ?_
    · refine (Finset.range (X + 1)).finite_toSet.subset ?_
      rintro x ⟨⟨x', y'⟩, hsol, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (hX (x', y') hsol)
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hxeq : x₁ = x₂)
      subst hxeq
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      have hy3 : y₁ ^ 3 = y₂ ^ 3 := Nat.eq_of_mul_eq_mul_left hb (h₁.trans h₂.symm)
      have hy : y₁ = y₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hy3 (ne_of_lt (Nat.pow_lt_pow_left hlt (by norm_num)))
        · exact absurd hy3 (ne_of_gt (Nat.pow_lt_pow_left hgt (by norm_num)))
      rw [hy]
  · -- No large solution exists: b * y^3 ≤ M_thresh for all solutions, so y ≤ M_thresh and x ≤ M_thresh!
    push Not at hbig
    refine Set.Finite.of_finite_image (f := Prod.fst) ?_ ?_
    · refine (Finset.range (M_thresh + 1)).finite_toSet.subset ?_
      rintro x ⟨⟨x', y'⟩, hsol, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio]
      simp only [Set.mem_ofPred_eq] at hsol
      have hle := hbig (x', y') hsol
      have hx3 : x' ≤ a * x' ^ 3 := by
        calc x' ≤ x' ^ 3 := Nat.le_self_pow (by norm_num) x'
          _ = 1 * x' ^ 3 := (one_mul _).symm
          _ ≤ a * x' ^ 3 := Nat.mul_le_mul_right _ ha
      dsimp only at hsol hle
      omega
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hxeq : x₁ = x₂)
      subst hxeq
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      have hy3 : y₁ ^ 3 = y₂ ^ 3 := Nat.eq_of_mul_eq_mul_left hb (h₁.trans h₂.symm)
      have hy : y₁ = y₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hy3 (ne_of_lt (Nat.pow_lt_pow_left hlt (by norm_num)))
        · exact absurd hy3 (ne_of_gt (Nat.pow_lt_pow_left hgt (by norm_num)))
      rw [hy]

/-! ### Section 7: Pólya's Theorem (1918) on Unbounded Gaps of `B`-Smooth Numbers -/

private def IsSmooth (B m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, p ≤ B

private instance instDecidableIsSmooth (B m : ℕ) : Decidable (IsSmooth B m) := by
  unfold IsSmooth
  infer_instance

private lemma smooth_cube_decomp {B m : ℕ} (hm : 0 < m) (hsm : IsSmooth B m) :
    ∃ a x : ℕ, 0 < a ∧ a ≤ (∏ p ∈ (range (B + 1)).filter Nat.Prime, p ^ 2) ∧ m = a * x ^ 3 := by
  set P := (range (B + 1)).filter Nat.Prime
  set a := ∏ p ∈ P, p ^ (m.factorization p % 3)
  set x := ∏ p ∈ P, p ^ (m.factorization p / 3)
  have ha_pos : 0 < a := Finset.prod_pos fun p hp =>
    pow_pos (Finset.mem_filter.mp hp).2.pos _
  have ha_le : a ≤ ∏ p ∈ P, p ^ 2 := by
    refine Finset.prod_le_prod fun p hp => ?_
    exact Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos (by omega)
  have hmul : m = a * x ^ 3 := by
    dsimp [a, x]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hprod : (∏ p ∈ P, p ^ (m.factorization p % 3) * (p ^ (m.factorization p / 3)) ^ 3) =
        ∏ p ∈ P, p ^ (m.factorization p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add, Nat.mod_add_div' (m.factorization p) 3]
    rw [hprod]
    have hsub : m.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization] at hp
      rw [Finset.mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (hsm p hp), Nat.prime_of_mem_primeFactors hp⟩
    have hfp : m.factorization.prod (fun p k => p ^ k) = ∏ p ∈ P, p ^ (m.factorization p) :=
      Finsupp.prod_of_support_subset m.factorization hsub (fun p k => p ^ k) (fun _ _ => pow_zero _)
    rw [← hfp]
    exact (Nat.prod_factorization_pow_eq_self hm.ne').symm
  exact ⟨a, x, ha_pos, ha_le, hmul⟩

private lemma polya_smooth_gaps_finite (B d : ℕ) (hd : 0 < d) :
    {m : ℕ | 0 < m ∧ IsSmooth B m ∧ IsSmooth B (m + d)}.Finite := by
  set M₀ := ∏ p ∈ (range (B + 1)).filter Nat.Prime, p ^ 2
  set S_ab : Finset (ℕ × ℕ) := Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 M₀
  refine (Set.Finite.biUnion S_ab.finite_toSet (t := fun ab =>
    (fun p : ℕ × ℕ => ab.1 * p.1 ^ 3) '' {p : ℕ × ℕ | ab.2 * p.2 ^ 3 = ab.1 * p.1 ^ 3 + d}) ?_).subset ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, S_ab, Finset.mem_product, Finset.mem_Icc] at hab
    exact (thue_cubic_finite a b d (by omega) (by omega) hd).image _
  · intro m ⟨hm_pos, hsm1, hsm2⟩
    obtain ⟨a, x, ha_pos, ha_le, hma⟩ := smooth_cube_decomp hm_pos hsm1
    obtain ⟨b, y, hb_pos, hb_le, hmb⟩ := smooth_cube_decomp (by omega : 0 < m + d) hsm2
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, S_ab,
      Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨a, b⟩, ⟨⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩, ⟨x, y⟩, ?_, hma.symm⟩
    dsimp only
    omega

/-! ### Section 8: Erdős–Selfridge Counting Argument -/

private lemma exists_smooth_gap_threshold (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((range k).filter (fun i => IsSmooth k (n + i))).card ≤ 1 := by
  have hfin : (⋃ d ∈ Finset.Ico 1 k,
      {m : ℕ | 0 < m ∧ IsSmooth k m ∧ IsSmooth k (m + d)}).Finite := by
    refine Set.Finite.biUnion (Finset.Ico 1 k).finite_toSet fun d hd => ?_
    exact polya_smooth_gaps_finite k d (Finset.mem_Ico.mp hd).1
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  simp only [Finset.mem_filter, mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmem : n + i ∈ ⋃ d ∈ Finset.Ico 1 k,
        {m : ℕ | 0 < m ∧ IsSmooth k m ∧ IsSmooth k (m + d)} := by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Ico]
      exact ⟨j - i, ⟨by omega, by omega⟩, by omega, hi.2, by rw [show n + i + (j - i) = n + j by omega]; exact hj.2⟩
    have := hN₀ hmem
    omega
  · have hmem : n + j ∈ ⋃ d ∈ Finset.Ico 1 k,
        {m : ℕ | 0 < m ∧ IsSmooth k m ∧ IsSmooth k (m + d)} := by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Ico]
      exact ⟨i - j, ⟨by omega, by omega⟩, by omega, hj.2, by rw [show n + j + (i - j) = n + i by omega]; exact hi.2⟩
    have := hN₀ hmem
    omega

private lemma sum_omega_ge_of_large (k : ℕ) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, k + π k - 1 ≤ ∑ i ∈ range k, ω (n + i) := by
  obtain ⟨N₀, hN₀⟩ := exists_smooth_gap_threshold k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hsm_le : ((range k).filter (fun i => IsSmooth k (n + i))).card ≤ 1 :=
    hN₀ n (le_trans (le_max_left _ _) hn)
  -- Split each ω (n + i) into primes ≤ k and primes > k
  have hsplit : ∀ i ∈ range k,
      ω (n + i) = ((n + i).primeFactors.filter (· ≤ k)).card +
        ((n + i).primeFactors.filter (fun p => ¬ p ≤ k)).card := by
    intro i _
    have hω : ω (n + i) = (n + i).primeFactors.card := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
        Nat.primeFactors, List.card_toFinset]
    rw [hω]
    exact (Finset.card_filter_add_card_filter_not (s := (n + i).primeFactors) (p := (· ≤ k))).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Part 1: ∑_{i<k} |{p ∣ n+i | p ≤ k}| ≥ π k
  have hpart1 : π k ≤ ∑ i ∈ range k, ((n + i).primeFactors.filter (· ≤ k)).card := by
    have hpi : π k = ((range (k + 1)).filter Nat.Prime).card := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [hpi, ← Finset.card_sigma]
    -- Every prime p ≤ k divides n + i for some i < k!
    have hex : ∀ p ∈ (range (k + 1)).filter Nat.Prime,
        ∃ i ∈ range k, p ∈ (n + i).primeFactors.filter (· ≤ k) := by
      intro p hp
      rw [Finset.mem_filter, mem_range] at hp
      obtain ⟨hpk, hprime⟩ := hp
      have hp_pos : 0 < p := hprime.pos
      set i := (p - n % p) % p
      have hi_lt : i < k := by
        have : i < p := Nat.mod_lt _ hp_pos
        omega
      refine ⟨i, mem_range.mpr hi_lt, ?_⟩
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hprime, ?_, by omega⟩, by omega⟩
      have hmod : (n + i) % p = 0 := by
        dsimp [i]
        by_cases h0 : n % p = 0
        · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_mod, h0, Nat.zero_mod, zero_add, Nat.zero_mod]
        · have hlt : n % p < p := Nat.mod_lt n hp_pos
          have hsub_lt : p - n % p < p := by omega
          rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_mod, Nat.mod_eq_of_lt hsub_lt,
            Nat.add_sub_of_le hlt.le, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod
    choose f hf_mem hf_in using hex
    refine Finset.card_le_card_of_injOn (fun p => if hp : p ∈ (range (k + 1)).filter Nat.Prime then
        ⟨f p hp, p⟩ else ⟨0, 0⟩) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      simp only [hp, ↓reduceDIte, Finset.mem_sigma]
      exact ⟨hf_mem p hp, hf_in p hp⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe] at hp₁ hp₂
      simp only [hp₁, hp₂, ↓reduceDIte, Sigma.mk.inj_iff] at heq
      exact eq_of_heq heq.2
  -- Part 2: ∑_{i<k} |{p ∣ n+i | p > k}| ≥ k - 1
  have hpart2 : k - 1 ≤ ∑ i ∈ range k, ((n + i).primeFactors.filter (fun p => ¬ p ≤ k)).card := by
    have hge1 : ∀ i ∈ (range k).filter (fun i => ¬ IsSmooth k (n + i)),
        1 ≤ ((n + i).primeFactors.filter (fun p => ¬ p ≤ k)).card := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hne : ((n + i).primeFactors.filter (fun p => ¬ p ≤ k)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hi.2
        intro p hp
        by_contra hnot
        have : p ∈ (n + i).primeFactors.filter (fun p => ¬ p ≤ k) :=
          Finset.mem_filter.mpr ⟨hp, hnot⟩
        rw [hemp] at this
        exact Finset.notMem_empty p this
      exact Finset.one_le_card.mpr hne
    have hcard_nsm : k - 1 ≤ ((range k).filter (fun i => ¬ IsSmooth k (n + i))).card := by
      have htot := Finset.card_filter_add_card_filter_not (s := range k)
        (p := fun i => IsSmooth k (n + i))
      rw [card_range] at htot
      omega
    calc k - 1
        ≤ ((range k).filter (fun i => ¬ IsSmooth k (n + i))).card := hcard_nsm
      _ = ∑ _i ∈ (range k).filter (fun i => ¬ IsSmooth k (n + i)), 1 := by simp
      _ ≤ ∑ i ∈ (range k).filter (fun i => ¬ IsSmooth k (n + i)),
            ((n + i).primeFactors.filter (fun p => ¬ p ≤ k)).card :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ i ∈ range k, ((n + i).primeFactors.filter (fun p => ¬ p ≤ k)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

end Helpers

/--
A question of Erdős and Selfridge [ErSe67], who observe that
$\liminf_{n\to \infty}\sum_{0\leq i < k}\omega(n+i)\geq k+\pi(k)-1$ for every $k$. This follows from
Pólya's theorem that the set of $k$-smooth integers has unbounded gaps - indeed,
$n(n+1)\cdots (n+k-1)$ is divisible by all primes $\leq k$ and, provided $n$ is large, all but at
most one of $n,n+1,\ldots,n+k-1$ has a prime factor $>k$ by Pólya's theorem.
-/
theorem erdos_890.variants.liminf_lower_bound (k : ℕ) :
    liminf (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal))) atTop ≥ k + π k - 1 := by
  by_cases hk : k = 0
  · subst hk
    simp only [range_zero, sum_empty, Nat.cast_zero, Nat.primeCounting_zero, zero_add, ge_iff_le]
    rw [Filter.liminf_const]
    norm_num
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    obtain ⟨N₀, hN₀⟩ := sum_omega_ge_of_large k hk1
    rw [ge_iff_le]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    have hnat : k + π k - 1 ≤ ∑ i ∈ range k, ω (n + i) := hN₀ n hn
    have hcast : ((k + π k - 1 : ℕ) : EReal) = (k : EReal) + (π k : EReal) - 1 := by
      have h1 : 1 ≤ k + π k := by omega
      have hreal : ((k + π k - 1 : ℕ) : ℝ) = (k : ℝ) + (π k : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      have : ((k + π k - 1 : ℕ) : EReal) = (((k + π k - 1 : ℕ) : ℝ) : EReal) := rfl
      rw [this, hreal, EReal.coe_sub, EReal.coe_add]
      rfl
    rw [← hcast]
    have hsum_cast : (∑ i ∈ range k, (ω (n + i) : EReal)) = ((∑ i ∈ range k, ω (n + i) : ℕ) : EReal) := by
      simp
    rw [hsum_cast]
    exact_mod_cast hnat

end Erdos890
