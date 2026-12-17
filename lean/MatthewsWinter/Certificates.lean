/-
  MatthewsWinter.Certificates
  Constructive pure-Init verification of all 7 exact rational certificates
  (Certs 1-7) matching verify/certificates.json digit-for-digit.
  Zero native_decide, zero Classical.choice, zero Mathlib.
-/

import MatthewsWinter.MainTheorems

namespace MatthewsWinter
open Q

/-- Exact helper for building positive-denominator rationals cleanly. -/
def q (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q := ⟨n, d, hd⟩

/-- Cert 1 (d=4, K=2, c*=3, feasible): x = (1, 2, 6, 20)/21, T(2; lam) = 1321/1323 < 1. -/
theorem cert1_d4_K2_feasible :
    let x1 : Int := 1; let x2 : Int := 2; let x3 : Int := 6; let x4 : Int := 20; let D : Int := 21
    x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = D * D ∧
    x1 + x2 + x3 ≤ x4 ∧
    (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) = 841 ∧
    D * D = 441 ∧
    (2 * 841 - 441) + 2 * ((x1 + x2 + x3) * (x1 + x2 + x3) - (x1 * x1 + x2 * x2 + x3 * x3)) = 1321 ∧
    3 * 441 = 1323 ∧
    q 1321 1323 <q one := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only [lt, q, one, ofNat]; omega

/-- Cert 2 (d=4, K=2, C*=5/4 -> C_min=2): x = (1, 5, 5, 25)/26.
    Fails at C=1 (T = 514/507 > 1), succeeds at C=2 (T = 831/845 < 1). -/
theorem cert2_d4_K2_catalysis_Cmin2 :
    let S12 := q 324 169
    let delta := q 35 338
    1 * 1 + 5 * 5 + 5 * 5 + 25 * 25 = 26 * 26 ∧
    1 + 5 + 5 ≤ 25 ∧
    ¬(delta ≤q ofNat 1 *q (ofNat 2 -q S12)) ∧
    (delta ≤q ofNat 2 *q (ofNat 2 -q S12)) ∧
    divPos ((ofNat 2 *q S12 -q one) +q ofNat 2 *q delta) (ofNat 3) (ofNat_pos (by omega)) ≈ q 514 507 ∧
    divPos ((ofNat 8 *q S12 -q one) +q ofNat 4 *q delta) (ofNat 15) (ofNat_pos (by omega)) ≈ q 831 845 := by
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro h; dsimp only [le, q, sub, add, neg, mul, ofNat] at h; omega
  · dsimp only [le, q, sub, add, neg, mul, ofNat]; omega
  · rfl
  · rfl

/-- Cert 3 (d=4, K=2, C*=72/25 -> C_min=3 + Refutation of Matthews-Winter Lemma 10):
    x = (2, 3, 6, 24)/25.
    T(2; lam) = 1969/1875 > 24/25 = (2^S12 - 1)/(K - 1) (excess 169/1875),
    while T(2; lam) <= 97/75 = ((K+1) 2^S12 - 2)/(K^2 - 1).
    Catalysis fails at C=2 (T = 9463/9375 > 1) and succeeds at C=3 (T = 21857/21875 < 1). -/
theorem cert3_d4_K2_lemma10_refutation_Cmin3 :
    let S12 := q 49 25
    let delta := q 72 625
    let T_val := q 1969 1875
    let mw_lemma7 := q 24 25
    let corr_ub := q 97 75
    2 * 2 + 3 * 3 + 6 * 6 + 24 * 24 = 25 * 25 ∧
    2 + 3 + 6 ≤ 24 ∧
    mw_lemma7 <q T_val ∧
    T_val -q mw_lemma7 ≈ q 169 1875 ∧
    T_val ≤q corr_ub ∧
    ¬(delta ≤q ofNat 2 *q (ofNat 2 -q S12)) ∧
    (delta ≤q ofNat 3 *q (ofNat 2 -q S12)) ∧
    divPos ((ofNat 8 *q S12 -q one) +q ofNat 4 *q delta) (ofNat 15) (ofNat_pos (by omega)) ≈ q 9463 9375 ∧
    divPos ((ofNat 18 *q S12 -q one) +q ofNat 6 *q delta) (ofNat 35) (ofNat_pos (by omega)) ≈ q 21857 21875 := by
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lt, q]; omega
  · rfl
  · dsimp only [le, q]; omega
  · intro h; dsimp only [le, q, sub, add, neg, mul, ofNat] at h; omega
  · dsimp only [le, q, sub, add, neg, mul, ofNat]; omega
  · rfl
  · rfl

/-- Cert 4 (d=4, K=2, Exact Integer Catalyst Boundary C* = C_min = 112):
    x = (4, 4, 5, 28)/29, 2^S12 = 1681/841, delta = 112/841, T(2; lam) = 915/841.
    Fails at C = 111, attains EXACT equality T = 1 at C = 112, succeeds strictly at C = 113. -/
theorem cert4_d4_K2_exact_integer_C112 :
    let S12 := q 1681 841
    let delta := q 112 841
    4 * 4 + 4 * 4 + 5 * 5 + 28 * 28 = 29 * 29 ∧
    4 + 4 + 5 ≤ 28 ∧
    ¬(delta ≤q ofNat 111 *q (ofNat 2 -q S12)) ∧
    (delta ≈ ofNat 112 *q (ofNat 2 -q S12)) ∧
    (delta <q ofNat 113 *q (ofNat 2 -q S12)) ∧
    divPos ((ofNat (112 * 112 * 2) *q S12 -q one) +q ofNat (112 * 2) *q delta)
           (ofNat (112 * 112 * 4 - 1)) (ofNat_pos (by omega)) ≈ one := by
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro h; dsimp only [le, q, sub, add, neg, mul, ofNat] at h; omega
  · rfl
  · dsimp only [lt, q, sub, add, neg, mul, ofNat]; omega
  · rfl

/-- Cert 5 (d=5, K=3, Interior Threshold c* = 4 with 1+d-K = 3 < 4 < 5 = d):
    x = (1, 1, 5, 5, 12)/14, 2^S12 = 144/49 < 3, T(3; lam) = 199/196 > 1,
    C* = 5/3 -> C_min = 2, and at C = 2, T(6; lam otimes u_2) = 1709/1715 < 1. -/
theorem cert5_d5_K3_interior_c4_Cmin2 :
    let S12 := q 144 49
    let delta := q 5 49
    1 * 1 + 1 * 1 + 5 * 5 + 5 * 5 + 12 * 12 = 14 * 14 ∧
    5 < 1 + 1 + 5 ∧
    1 + 1 + 5 + 5 ≤ 2 * 12 ∧
    ¬(delta ≤q ofNat 1 *q (ofNat 3 -q S12)) ∧
    (delta ≤q ofNat 2 *q (ofNat 3 -q S12)) ∧
    divPos ((ofNat 3 *q S12 -q one) +q ofNat 3 *q delta) (ofNat 8) (ofNat_pos (by omega)) ≈ q 199 196 ∧
    divPos ((ofNat 12 *q S12 -q one) +q ofNat 6 *q delta) (ofNat 35) (ofNat_pos (by omega)) ≈ q 1709 1715 := by
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro h; dsimp only [le, q, sub, add, neg, mul, ofNat] at h; omega
  · dsimp only [le, q, sub, add, neg, mul, ofNat]; omega
  · rfl
  · rfl

/-- Cert 6 (d=2 < K=3, Rank-0 Boundary Obstruction):
    x = (3, 4)/5, T(3; lam) = 61/100.
    For EVERY nonzero integer vector (v1, v2) != (0, 0),
    (3 v1 + 4 v2)^2 < 3 * (9 v1^2 + 16 v2^2), so Z* = 0 (rank 0) is strictly unique! -/
theorem cert6_d2_K3_rank0_obstruction :
    let m11 := q 9 100
    let m22 := q 4 25
    let m12 := neg (divPos (q 3 5 *q q 4 5) (ofNat 8) (ofNat_pos (by omega)))
    3 * 3 + 4 * 4 = 5 * 5 ∧
    divPos (ofNat 3 *q q 49 25 -q one) (ofNat 8) (ofNat_pos (by omega)) ≈ q 61 100 ∧
    m12 ≈ neg (q 3 50) ∧
    (m11 *q m22 -q m12 *q m12) ≈ q 27 2500 ∧
    zero <q (m11 *q m22 -q m12 *q m12) ∧
    (∀ (v1 v2 : Int), (v1 ≠ 0 ∨ v2 ≠ 0) →
      (3 * v1 + 4 * v2) * (3 * v1 + 4 * v2) < 3 * (9 * v1 * v1 + 16 * v2 * v2)) := by
  intro m11 m22 m12
  have hm12 : m12 ≈ neg (q 3 50) := rfl
  have hdet_red : m11 *q m22 -q neg (q 3 50) *q neg (q 3 50) ≈ q 27 2500 := by
    dsimp only [m11, m22, eqv, sub, add, neg, mul, q]; omega
  have hdet : m11 *q m22 -q m12 *q m12 ≈ q 27 2500 :=
    eqv_trans (sub_congr (eqv_refl _) (mul_congr hm12 hm12)) hdet_red
  have hdet_pos : zero <q m11 *q m22 -q m12 *q m12 :=
    lt_of_eqv_right (by dsimp only [lt, zero, ofNat, q]; omega : zero <q q 27 2500) (eqv_symm hdet)
  refine ⟨by omega, rfl, hm12, hdet, hdet_pos, ?_⟩
  intro v1 v2 hnz
  have hid : 3 * (9 * v1 * v1 + 16 * v2 * v2) - (3 * v1 + 4 * v2) * (3 * v1 + 4 * v2) =
             2 * ((3 * v1 - 2 * v2) * (3 * v1 - 2 * v2)) + 24 * (v2 * v2) := by
    have e0 : 9 * v1 * v1 = 9 * (v1 * v1) := by ac_rfl
    have e0b : 16 * v2 * v2 = 16 * (v2 * v2) := by ac_rfl
    have e1 : (3 * v1 + 4 * v2) * (3 * v1 + 4 * v2) = 9 * (v1 * v1) + 24 * (v1 * v2) + 16 * (v2 * v2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : 3 * v1 * (3 * v1) = 9 * (v1 * v1) := by ac_rfl
      have a2 : 3 * v1 * (4 * v2) = 12 * (v1 * v2) := by ac_rfl
      have a3 : 4 * v2 * (3 * v1) = 12 * (v1 * v2) := by ac_rfl
      have a4 : 4 * v2 * (4 * v2) = 16 * (v2 * v2) := by ac_rfl
      rw [a1, a2, a3, a4]; omega
    have e2 : (3 * v1 - 2 * v2) * (3 * v1 - 2 * v2) = 9 * (v1 * v1) - 12 * (v1 * v2) + 4 * (v2 * v2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : 3 * v1 * (3 * v1) = 9 * (v1 * v1) := by ac_rfl
      have a2 : 3 * v1 * (2 * v2) = 6 * (v1 * v2) := by ac_rfl
      have a3 : 2 * v2 * (3 * v1) = 6 * (v1 * v2) := by ac_rfl
      have a4 : 2 * v2 * (2 * v2) = 4 * (v2 * v2) := by ac_rfl
      rw [a1, a2, a3, a4]; omega
    rw [e0, e0b, e1, e2]; omega
  have hsq1 : 0 ≤ (3 * v1 - 2 * v2) * (3 * v1 - 2 * v2) := int_sq_nonneg _
  have hsq2 : 0 ≤ v2 * v2 := int_sq_nonneg _
  cases hnz with
  | inl hv1 =>
    if hv2 : v2 = 0 then
      have hpos : 0 < (3 * v1 - 2 * v2) * (3 * v1 - 2 * v2) := by
        rw [hv2]; simp only [Int.mul_zero, Int.sub_zero]
        have h9 : (3 * v1) * (3 * v1) = 9 * (v1 * v1) := by ac_rfl
        rw [h9]
        have hv1sq : 0 < v1 * v1 := by
          match Int.le_total 0 v1 with
          | Or.inl h => exact Int.mul_pos (by omega) (by omega)
          | Or.inr h =>
            have hn : 0 < -v1 := by omega
            have h2 := Int.mul_pos hn hn
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2
        omega
      omega
    else
      have hv2sq : 0 < v2 * v2 := by
        match Int.le_total 0 v2 with
        | Or.inl h => exact Int.mul_pos (by omega) (by omega)
        | Or.inr h =>
          have hn : 0 < -v2 := by omega
          have h2 := Int.mul_pos hn hn
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2
      omega
  | inr hv2 =>
    have hv2sq : 0 < v2 * v2 := by
      match Int.le_total 0 v2 with
      | Or.inl h => exact Int.mul_pos (by omega) (by omega)
      | Or.inr h =>
        have hn : 0 < -v2 := by omega
        have h2 := Int.mul_pos hn hn
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2
    omega

/-- Cert 7 (d=4, K=2, Full Saturation c*=d=4): x = (1, 2, 2, 4)/5, T(2; lam) = 56/25 = 2^S12 - 1. -/
theorem cert7_d4_K2_full_saturation_c4 :
    let S12 := q 81 25
    let delta := q 31 50
    1 * 1 + 2 * 2 + 2 * 2 + 4 * 4 = 5 * 5 ∧
    4 < 1 + 2 + 2 ∧
    divPos ((ofNat 2 *q S12 -q one) +q ofNat 2 *q delta) (ofNat 3) (ofNat_pos (by omega)) ≈ q 56 25 ∧
    q 56 25 ≈ S12 -q one := by
  refine ⟨by omega, by omega, rfl, rfl⟩

end MatthewsWinter
