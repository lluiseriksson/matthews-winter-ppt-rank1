/-
  MatthewsWinter.MainTheorems
  All-dimension formal proofs of the core algebraic engines behind Theorems 1-4:
    1. Dual Step 1 (dropping off-diagonal u_ij >= 0) & Step 2 (rank-<=1 dominator W_ij <= v_i v_j)
    2. Primal diagonal identity sum_i x_i^2 / d_i = 1 (d > K) and = d/K <= 1 (d <= K)
    3. All-dimension primal PSDness y^T ((K^2-1) M*) y >= 0 for both d > K and d <= K
    4. Exact complementary slackness ((K^2-1) M* v*)_i = 0 for all i
    5. Strict threshold inequality theta* > x_{c*} and strict diagonal feasibility
    6. Strict positivity of dual gap Delta > 0 for all d > K (exact rank-1 dual optimum)
    7. Exact primal-dual equality: primal excess cost equals dual value delta
    8. Corrected universal lower bound (S_{1/2}-1)/(K-1) and upper bound ((K+1) S_{1/2} - 2)/(K^2-1)
    9. Exact catalysis threshold equivalence T_cat <= 1 <-> delta <= C*(K - S_{1/2})
       and boundary impossibility at S_{1/2} >= K for all finite C >= 1.
-/

import MatthewsWinter.BasicQ

namespace MatthewsWinter
open Q

theorem ofNat_pos {n : Nat} (hn : 0 < n) : zero <q ofNat n := by
  rw [zero_lt_iff]; dsimp [ofNat]; omega

theorem ofNat_nonneg (n : Nat) : zero ≤q ofNat n := by
  rw [zero_le_iff]; dsimp [ofNat]; omega

theorem ofNat_add (a b : Nat) : ofNat (a + b) ≈ ofNat a +q ofNat b := by
  unfold eqv ofNat add
  change ((a + b : Nat) : Int) * ↑(1 * 1) = ((a : Int) * (1 : Int) + (b : Int) * (1 : Int)) * (1 : Int)
  omega

theorem ofNat_mul (a b : Nat) : ofNat (a * b) ≈ ofNat a *q ofNat b := by
  unfold eqv ofNat mul
  change ((a * b : Nat) : Int) * ↑(1 * 1) = ((a : Int) * (b : Int)) * (1 : Int)
  rw [Int.natCast_mul]; simp

theorem ofNat_sub {a b : Nat} (h : b ≤ a) : ofNat (a - b) ≈ ofNat a -q ofNat b := by
  unfold eqv ofNat sub add neg
  change ((a - b : Nat) : Int) * ↑(1 * 1) = ((a : Int) * (1 : Int) + -(b : Int) * (1 : Int)) * (1 : Int)
  omega

theorem finSum_pos {n : Nat} (hn : 0 < n) (f : Fin n → Q) (hf : ∀ i, zero <q f i) :
    zero <q finSum n f := by
  induction n with
  | zero => exact absurd hn (Nat.not_lt_zero 0)
  | succ m ih =>
    cases m with
    | zero =>
      unfold finSum; unfold finSum
      exact lt_of_eqv_right (hf (Fin.last 0)) (eqv_symm (zero_add _))
    | succ k =>
      unfold finSum
      exact add_pos (ih (Nat.zero_lt_succ k) (fun i => f i.castSucc) (fun i => hf i.castSucc))
        (hf (Fin.last (k + 1)))

/-- Cast-invariant congruence for finSum across equal lengths. -/
theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Q) (g : Fin n → Q)
    (heq : ∀ i : Fin m, f i ≈ g ⟨i.val, h ▸ i.isLt⟩) :
    finSum m f ≈ finSum n g := by
  subst h
  exact finSum_congr heq

/-- Split a sum over Fin d at threshold c <= d. -/
theorem finSum_split {d c : Nat} (hc : c ≤ d) (f : Fin d → Q) :
    finSum d f ≈
      finSum c (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩) +q
      finSum (d - c) (fun j => f ⟨c + j.val, by omega⟩) := by
  induction d with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0
    unfold finSum
    exact eqv_symm (add_zero zero)
  | succ d ih =>
    if hlt : c ≤ d then
      have hsub : d + 1 - c = (d - c) + 1 := by omega
      have h1 := ih hlt (fun i => f i.castSucc)
      have hcast_sum :
          finSum (d + 1 - c) (fun j => f ⟨c + j.val, by omega⟩) ≈
          finSum (d - c) (fun j => f ⟨c + j.val, by omega⟩) +q f (Fin.last d) := by
        have hstep := finSum_cast hsub
          (fun j : Fin (d + 1 - c) => f ⟨c + j.val, by omega⟩)
          (fun j : Fin ((d - c) + 1) => f ⟨c + j.val, by omega⟩)
          (fun _ => eqv_refl _)
        apply eqv_trans hstep
        change finSum (d - c) (fun j => f ⟨c + j.val, by omega⟩) +q
               f ⟨c + (d - c), by omega⟩ ≈ _
        apply add_congr
        · exact finSum_congr (fun _ => eqv_refl _)
        · have hidx : (⟨c + (d - c), by omega⟩ : Fin (d + 1)) = Fin.last d := by
            ext; simp [Fin.last]; omega
          rw [hidx]; exact eqv_refl _
      change finSum d (fun i => f i.castSucc) +q f (Fin.last d) ≈ _
      calc
        finSum d (fun i => f i.castSucc) +q f (Fin.last d)
          ≈ (finSum c (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hlt (Nat.le_succ d))⟩) +q
             finSum (d - c) (fun j => f ⟨c + j.val, by omega⟩)) +q f (Fin.last d) :=
              add_congr h1 (eqv_refl _)
        _ ≈ finSum c (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hlt (Nat.le_succ d))⟩) +q
            (finSum (d - c) (fun j => f ⟨c + j.val, by omega⟩) +q f (Fin.last d)) :=
              add_assoc _ _ _
        _ ≈ finSum c (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩) +q
            finSum (d + 1 - c) (fun j => f ⟨c + j.val, by omega⟩) :=
              add_congr (eqv_refl _) (eqv_symm hcast_sum)
    else
      have hce : c = d + 1 := by omega
      subst hce
      have h0 : d + 1 - (d + 1) = 0 := by omega
      have htail0 : finSum (d + 1 - (d + 1)) (fun j => f ⟨d + 1 + j.val, by omega⟩) ≈ zero :=
        finSum_cast h0 _ (fun _ => zero) (fun j => absurd j.isLt (by omega))
      calc
        finSum (d + 1) f ≈ finSum (d + 1) f +q zero := eqv_symm (add_zero _)
        _ ≈ finSum (d + 1) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩) +q
            finSum (d + 1 - (d + 1)) (fun j => f ⟨d + 1 + j.val, by omega⟩) :=
              add_congr (finSum_congr (fun _ => eqv_refl _)) (eqv_symm htail0)

/-- Double sum over Fin d x Fin d. -/
def doubleSum (d : Nat) (f : Fin d → Fin d → Q) : Q :=
  finSum d (fun i => finSum d (fun j => f i j))

theorem doubleSum_le {d : Nat} {f g : Fin d → Fin d → Q} (h : ∀ i j, f i j ≤q g i j) :
    doubleSum d f ≤q doubleSum d g :=
  finSum_le (fun i => finSum_le (fun j => h i j))

theorem doubleSum_congr {d : Nat} {f g : Fin d → Fin d → Q} (h : ∀ i j, f i j ≈ g i j) :
    doubleSum d f ≈ doubleSum d g :=
  finSum_congr (fun i => finSum_congr (fun j => h i j))

theorem doubleSum_nonneg {d : Nat} {f : Fin d → Fin d → Q} (h : ∀ i j, zero ≤q f i j) :
    zero ≤q doubleSum d f :=
  finSum_nonneg (fun i => finSum_nonneg (fun j => h i j))

theorem doubleSum_rank1 (d : Nat) (a : Fin d → Q) :
    doubleSum d (fun i j => a i *q a j) ≈ (finSum d a) *q (finSum d a) := by
  unfold doubleSum
  calc
    finSum d (fun i => finSum d (fun j => a i *q a j))
      ≈ finSum d (fun i => a i *q finSum d a) :=
          finSum_congr (fun i => eqv_symm (finSum_mul_left (a i) a))
    _ ≈ (finSum d a) *q (finSum d a) := eqv_symm (finSum_mul_right a (finSum d a))

/--
  Theorem 1A (Dual Step 1, All Dimensions):
  For any K, any x_i >= 0, and any nonnegative off-diagonal slack u_ij >= 0,
  dropping K * sum_{i,j} x_i x_j u_ij preserves or increases the scaled dual objective.
-/
theorem dual_step1_drop_u_all_dim (d K : Nat) (x : Fin d → Q) (u : Fin d → Fin d → Q)
    (hx : ∀ i, zero ≤q x i) (hu : ∀ i j, zero ≤q u i j) (val : Q) :
    val -q (ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j)) ≤q val := by
  have hpen : zero ≤q ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j) :=
    mul_nonneg (ofNat_nonneg K)
      (doubleSum_nonneg (fun i j => mul_nonneg (mul_nonneg (hx i) (hx j)) (hu i j)))
  rw [le_iff_sub_nonneg]
  have hid : val -q (val -q (ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j))) ≈
             ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j) := by
    unfold sub
    calc
      val +q neg (val +q neg (ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j)))
        ≈ val +q (neg val +q neg (neg (ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j)))) :=
            add_congr (eqv_refl _) (neg_add _ _)
      _ ≈ (val +q neg val) +q neg (neg (ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j))) :=
            eqv_symm (add_assoc _ _ _)
      _ ≈ zero +q (ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j)) :=
            add_congr (add_neg_cancel val) (neg_neg _)
      _ ≈ ofNat K *q doubleSum d (fun i j => (x i *q x j) *q u i j) := zero_add _
  exact le_of_eqv_right hpen (eqv_symm hid)

/-- Scaled dual quadratic functional (K^2 - 1) * Delta(W) = sum_{i,j} x_i x_j W_ij - K sum_i x_i^2 W_ii. -/
def scaledDualDelta (d K : Nat) (x : Fin d → Q) (W : Fin d → Fin d → Q) : Q :=
  doubleSum d (fun i j => (x i *q x j) *q W i j) -q
  (ofNat K *q finSum d (fun i => (x i *q x i) *q W i i))

/--
  Theorem 1B (Dual Step 2 — Rank-<=1 Dominator, All Dimensions):
  For any dimension d, any K, any nonnegative amplitudes x_i >= 0, and any symmetric
  matrix W with W_ii = v_i^2 and W_ij <= v_i v_j for all i, j:
    scaledDualDelta d K x W <= (sum_i x_i v_i)^2 - K * sum_i x_i^2 v_i^2.
-/
theorem dual_step2_rank1_dominator_all_dim (d K : Nat) (x v : Fin d → Q)
    (W : Fin d → Fin d → Q)
    (hx : ∀ i, zero ≤q x i)
    (hdiag : ∀ i, W i i ≈ v i *q v i)
    (hoff : ∀ i j, W i j ≤q v i *q v j) :
    scaledDualDelta d K x W ≤q
      (finSum d (fun i => x i *q v i)) *q (finSum d (fun i => x i *q v i)) -q
      (ofNat K *q finSum d (fun i => (x i *q x i) *q (v i *q v i))) := by
  unfold scaledDualDelta
  have h1 : doubleSum d (fun i j => (x i *q x j) *q W i j) ≤q
            doubleSum d (fun i j => (x i *q x j) *q (v i *q v j)) :=
    doubleSum_le (fun i j => mul_le_mul_of_nonneg_left (hoff i j) (mul_nonneg (hx i) (hx j)))
  have h2 : doubleSum d (fun i j => (x i *q x j) *q (v i *q v j)) ≈
            (finSum d (fun i => x i *q v i)) *q (finSum d (fun i => x i *q v i)) := by
    calc
      doubleSum d (fun i j => (x i *q x j) *q (v i *q v j))
        ≈ doubleSum d (fun i j => (x i *q v i) *q (x j *q v j)) := by
            apply doubleSum_congr; intro i j
            unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
      _ ≈ (finSum d (fun i => x i *q v i)) *q (finSum d (fun i => x i *q v i)) :=
            doubleSum_rank1 d (fun i => x i *q v i)
  have h3 : ofNat K *q finSum d (fun i => (x i *q x i) *q W i i) ≈
            ofNat K *q finSum d (fun i => (x i *q x i) *q (v i *q v i)) :=
    mul_congr (eqv_refl _) (finSum_congr (fun i => mul_congr (eqv_refl _) (hdiag i)))
  unfold sub
  exact add_le_add (le_of_eqv_right h1 h2) (le_of_eqv (neg_congr h3))

/-- Primal diagonal entries d_i for the all-dimension optimal matrix M* (when d > K). -/
def primalDiag (d K c : Nat) (x : Fin d → Q) (theta : Q) (i : Fin d) : Q :=
  if i.val < c then (ofNat K *q theta) *q x i else ofNat K *q (x i *q x i)

theorem primalDiag_pos (d K c : Nat) (hK : 0 < K) (x : Fin d → Q) (theta : Q)
    (hx : ∀ i, zero <q x i) (ht : zero <q theta) (i : Fin d) :
    zero <q primalDiag d K c x theta i := by
  unfold primalDiag
  split
  · exact mul_pos (mul_pos (ofNat_pos hK) ht) (hx i)
  · exact mul_pos (ofNat_pos hK) (mul_pos (hx i) (hx i))

/-- Helper: cancel a common positive factor on the right in an equivalence. -/
theorem eqv_cancel_right {a b c : Q} (hc : zero <q c) (h : a *q c ≈ b *q c) : a ≈ b := by
  calc
    a ≈ a *q one := eqv_symm (mul_one a)
    _ ≈ a *q (c *q invPos c hc) := mul_congr (eqv_refl _) (eqv_symm (mul_invPos_cancel c hc))
    _ ≈ (a *q c) *q invPos c hc := eqv_symm (mul_assoc _ _ _)
    _ ≈ (b *q c) *q invPos c hc := mul_congr h (eqv_refl _)
    _ ≈ b *q (c *q invPos c hc) := mul_assoc _ _ _
    _ ≈ b *q one := mul_congr (eqv_refl _) (mul_invPos_cancel c hc)
    _ ≈ b := mul_one b

/--
  Theorem 2A (Exact Schur Normalization Identity, All d > K >= 2):
  With theta = (sum_{i < c} x_i) / (K + c - d) and d_i = K*theta*x_i (i < c), K*x_i^2 (i >= c):
    sum_{i=0}^{d-1} x_i^2 / d_i = 1.
-/
theorem primal_diag_sum_eq_one_all_dim (d K c : Nat)
    (hK : 0 < K) (hcd : c ≤ d) (hdenom : 0 < K + c - d) (hc_pos : 0 < c)
    (x : Fin d → Q) (hx : ∀ i, zero <q x i) :
    let A := finSum c (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
    let hA : zero <q A := finSum_pos hc_pos _ (fun _ => hx _)
    let theta := divPos A (ofNat (K + c - d)) (ofNat_pos hdenom)
    let hth : zero <q theta := mul_pos hA (invPos_pos _ _)
    let dvec := primalDiag d K c x theta
    let hd := primalDiag_pos d K c hK x theta hx hth
    finSum d (fun i => divPos (x i *q x i) (dvec i) (hd i)) ≈ one := by
  intro A hA theta hth dvec hd
  have hsplit := finSum_split hcd (fun i => divPos (x i *q x i) (dvec i) (hd i))
  have hblock1 :
      finSum c (fun i => divPos (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩ *q
                                 x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
                                (dvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
                                (hd ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)) ≈
      divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) := by
    have hterm : ∀ i : Fin c,
        divPos (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩ *q
                x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
               (dvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
               (hd ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩) ≈
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩ *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth) := by
      intro i
      let idx : Fin d := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩
      have hdi : dvec idx = (ofNat K *q theta) *q x idx := by
        simp only [dvec, primalDiag, idx, i.isLt, ↓reduceIte]
      apply eqv_cancel_right (hd idx)
      calc
        divPos (x idx *q x idx) (dvec idx) (hd idx) *q dvec idx
          ≈ (x idx *q x idx) *q (invPos (dvec idx) (hd idx) *q dvec idx) := mul_assoc _ _ _
        _ ≈ (x idx *q x idx) *q one := mul_congr (eqv_refl _) (invPos_mul_cancel _ _)
        _ ≈ x idx *q x idx := mul_one _
        _ ≈ (x idx *q one) *q x idx := mul_congr (eqv_symm (mul_one _)) (eqv_refl _)
        _ ≈ (x idx *q (invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth) *q (ofNat K *q theta))) *q x idx :=
              mul_congr (mul_congr (eqv_refl _) (eqv_symm (invPos_mul_cancel _ _))) (eqv_refl _)
        _ ≈ ((x idx *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth)) *q (ofNat K *q theta)) *q x idx :=
              mul_congr (eqv_symm (mul_assoc _ _ _)) (eqv_refl _)
        _ ≈ (x idx *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth)) *q ((ofNat K *q theta) *q x idx) :=
              mul_assoc _ _ _
        _ ≈ (x idx *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth)) *q dvec idx := by
              rw [hdi]; exact eqv_refl _
    have hsum1 :
        finSum c (fun i => divPos (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩ *q
                                   x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
                                  (dvec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
                                  (hd ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)) ≈
        A *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth) := by
      calc
        finSum c _ ≈ finSum c (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩ *q
                                        invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth)) :=
              finSum_congr hterm
        _ ≈ A *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth) :=
              eqv_symm (finSum_mul_right _ _)
    have hKth : (ofNat K *q theta) *q divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) ≈ A := by
      unfold divPos
      calc
        (ofNat K *q (A *q invPos (ofNat (K + c - d)) (ofNat_pos hdenom))) *q
        (ofNat (K + c - d) *q invPos (ofNat K) (ofNat_pos hK))
          ≈ (ofNat K *q invPos (ofNat K) (ofNat_pos hK)) *q
            (A *q (invPos (ofNat (K + c - d)) (ofNat_pos hdenom) *q ofNat (K + c - d))) := by
              unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
        _ ≈ one *q (A *q one) :=
              mul_congr (mul_invPos_cancel _ _) (mul_congr (eqv_refl A) (invPos_mul_cancel _ _))
        _ ≈ A := eqv_trans (one_mul _) (mul_one _)
    have hcancel : A *q invPos (ofNat K *q theta) (mul_pos (ofNat_pos hK) hth) ≈
                   divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) := by
      have hKth_pos : zero <q ofNat K *q theta := mul_pos (ofNat_pos hK) hth
      calc
        A *q invPos (ofNat K *q theta) hKth_pos
          ≈ ((ofNat K *q theta) *q divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK)) *q
            invPos (ofNat K *q theta) hKth_pos := mul_congr (eqv_symm hKth) (eqv_refl _)
        _ ≈ divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) *q
            ((ofNat K *q theta) *q invPos (ofNat K *q theta) hKth_pos) := by
              unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
        _ ≈ divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) *q one :=
              mul_congr (eqv_refl _) (mul_invPos_cancel (ofNat K *q theta) hKth_pos)
        _ ≈ divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) := mul_one _
    exact eqv_trans hsum1 hcancel
  have hblock2 :
      finSum (d - c) (fun j => divPos (x ⟨c + j.val, by omega⟩ *q x ⟨c + j.val, by omega⟩)
                                      (dvec ⟨c + j.val, by omega⟩)
                                      (hd ⟨c + j.val, by omega⟩)) ≈
      divPos (ofNat (d - c)) (ofNat K) (ofNat_pos hK) := by
    have hterm2 : ∀ j : Fin (d - c),
        divPos (x ⟨c + j.val, by omega⟩ *q x ⟨c + j.val, by omega⟩)
               (dvec ⟨c + j.val, by omega⟩)
               (hd ⟨c + j.val, by omega⟩) ≈ invPos (ofNat K) (ofNat_pos hK) := by
      intro j
      let idx : Fin d := ⟨c + j.val, by omega⟩
      have hdj : dvec idx = ofNat K *q (x idx *q x idx) := by
        have hnot : ¬(c + j.val < c) := Nat.not_lt.mpr (Nat.le_add_right c j.val)
        simp only [dvec, primalDiag, idx, hnot, ↓reduceIte]
      apply eqv_cancel_right (hd idx)
      calc
        divPos (x idx *q x idx) (dvec idx) (hd idx) *q dvec idx
          ≈ (x idx *q x idx) *q (invPos (dvec idx) (hd idx) *q dvec idx) := mul_assoc _ _ _
        _ ≈ (x idx *q x idx) *q one := mul_congr (eqv_refl _) (invPos_mul_cancel _ _)
        _ ≈ x idx *q x idx := mul_one _
        _ ≈ one *q (x idx *q x idx) := eqv_symm (one_mul _)
        _ ≈ (invPos (ofNat K) (ofNat_pos hK) *q ofNat K) *q (x idx *q x idx) :=
              mul_congr (eqv_symm (invPos_mul_cancel _ _)) (eqv_refl _)
        _ ≈ invPos (ofNat K) (ofNat_pos hK) *q (ofNat K *q (x idx *q x idx)) := mul_assoc _ _ _
        _ ≈ invPos (ofNat K) (ofNat_pos hK) *q dvec idx := by rw [hdj]; exact eqv_refl _
    calc
      finSum (d - c) _ ≈ finSum (d - c) (fun _ => invPos (ofNat K) (ofNat_pos hK)) := finSum_congr hterm2
      _ ≈ ofNat (d - c) *q invPos (ofNat K) (ofNat_pos hK) := finSum_const _
  have hKsum : ofNat (K + c - d) +q ofNat (d - c) ≈ ofNat K := by
    have hnat : (K + c - d) + (d - c) = K := by omega
    exact eqv_trans (eqv_symm (ofNat_add _ _)) (by rw [hnat]; exact eqv_refl _)
  calc
    finSum d (fun i => divPos (x i *q x i) (dvec i) (hd i))
      ≈ divPos (ofNat (K + c - d)) (ofNat K) (ofNat_pos hK) +q
        divPos (ofNat (d - c)) (ofNat K) (ofNat_pos hK) :=
          eqv_trans hsplit (add_congr hblock1 hblock2)
    _ ≈ (ofNat (K + c - d) +q ofNat (d - c)) *q invPos (ofNat K) (ofNat_pos hK) :=
          eqv_symm (right_distrib _ _ _)
    _ ≈ ofNat K *q invPos (ofNat K) (ofNat_pos hK) := mul_congr hKsum (eqv_refl _)
    _ ≈ one := mul_invPos_cancel _ _

/--
  Theorem 2B (All-Dimension Primal PSDness for d > K >= 2):
  For every d > K >= 2, every threshold c in {1+d-K, ..., d}, every positive x : Fin d -> Q,
  and every test vector y : Fin d -> Q, the scaled primal matrix (K^2 - 1) M* = diag(dvec) - x x^T
  satisfies y^T ((K^2 - 1) M*) y >= 0.
-/
theorem primal_M_psd_all_dim (d K c : Nat)
    (hK : 0 < K) (hcd : c ≤ d) (hdenom : 0 < K + c - d) (hc_pos : 0 < c)
    (x y : Fin d → Q) (hx : ∀ i, zero <q x i) :
    let A := finSum c (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
    let theta := divPos A (ofNat (K + c - d)) (ofNat_pos hdenom)
    let dvec := primalDiag d K c x theta
    zero ≤q finSum d (fun i => dvec i *q (y i *q y i)) -q
            (finSum d (fun i => x i *q y i)) *q (finSum d (fun i => x i *q y i)) := by
  intro A theta dvec
  have hA : zero <q A := finSum_pos hc_pos _ (fun _ => hx _)
  have hth : zero <q theta := mul_pos hA (invPos_pos _ _)
  have hd := primalDiag_pos d K c hK x theta hx hth
  have hsum := le_of_eqv (primal_diag_sum_eq_one_all_dim d K c hK hcd hdenom hc_pos x hx)
  exact schur_psd_all_dim d x dvec y hd hsum

/--
  Theorem 2C (All-Dimension Primal PSDness for d <= K):
  For every d <= K and every positive x, y : Fin d -> Q,
  with d_i = K * x_i^2, sum_i x_i^2 / d_i = d / K <= 1, hence y^T (K diag(x^2) - x x^T) y >= 0.
-/
theorem primal_d_le_K_psd_all_dim (d K : Nat) (hK : 0 < K) (hdK : d ≤ K)
    (x y : Fin d → Q) (hx : ∀ i, zero <q x i) :
    zero ≤q finSum d (fun i => (ofNat K *q (x i *q x i)) *q (y i *q y i)) -q
            (finSum d (fun i => x i *q y i)) *q (finSum d (fun i => x i *q y i)) := by
  have hd : ∀ i, zero <q ofNat K *q (x i *q x i) :=
    fun i => mul_pos (ofNat_pos hK) (mul_pos (hx i) (hx i))
  have hsum : finSum d (fun i => divPos (x i *q x i) (ofNat K *q (x i *q x i)) (hd i)) ≤q one := by
    have hterm : ∀ i : Fin d,
        divPos (x i *q x i) (ofNat K *q (x i *q x i)) (hd i) ≈ invPos (ofNat K) (ofNat_pos hK) := by
      intro i
      apply eqv_cancel_right (hd i)
      calc
        divPos (x i *q x i) (ofNat K *q (x i *q x i)) (hd i) *q (ofNat K *q (x i *q x i))
          ≈ (x i *q x i) *q (invPos _ (hd i) *q (ofNat K *q (x i *q x i))) := mul_assoc _ _ _
        _ ≈ (x i *q x i) *q one := mul_congr (eqv_refl _) (invPos_mul_cancel _ _)
        _ ≈ x i *q x i := mul_one _
        _ ≈ one *q (x i *q x i) := eqv_symm (one_mul _)
        _ ≈ (invPos (ofNat K) (ofNat_pos hK) *q ofNat K) *q (x i *q x i) :=
              mul_congr (eqv_symm (invPos_mul_cancel _ _)) (eqv_refl _)
        _ ≈ invPos (ofNat K) (ofNat_pos hK) *q (ofNat K *q (x i *q x i)) := mul_assoc _ _ _
    have hsum_eq : finSum d (fun i => divPos (x i *q x i) (ofNat K *q (x i *q x i)) (hd i)) ≈
                   ofNat d *q invPos (ofNat K) (ofNat_pos hK) :=
      eqv_trans (finSum_congr hterm) (finSum_const _)
    have hdleK : ofNat d ≤q ofNat K := by
      unfold le ofNat; change (d : Int) * (1 : Int) ≤ (K : Int) * (1 : Int); omega
    calc
      finSum d _ ≈ ofNat d *q invPos (ofNat K) (ofNat_pos hK) := hsum_eq
      _ ≤q ofNat K *q invPos (ofNat K) (ofNat_pos hK) :=
            mul_le_mul_of_nonneg_right hdleK (le_of_lt (invPos_pos _ _))
      _ ≈ one := mul_invPos_cancel _ _
  exact schur_psd_all_dim d x (fun i => ofNat K *q (x i *q x i)) y hd hsum

/--
  Theorem 2D (Exact Complementary Slackness M* v* = 0 in All Dimensions d > K >= 2):
  With v*_i = 1 (i < c) and v*_i = theta / x_i (i >= c),
  for EVERY i < d: d_i * v*_i = x_i * (sum_j x_j v*_j).
-/
theorem primal_complementary_slackness_all_dim (d K c : Nat)
    (hcd : c ≤ d) (hdenom : 0 < K + c - d)
    (x : Fin d → Q) (hx : ∀ i, zero <q x i) :
    let A := finSum c (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcd⟩)
    let theta := divPos A (ofNat (K + c - d)) (ofNat_pos hdenom)
    let v : Fin d → Q := fun i => if i.val < c then one else divPos theta (x i) (hx i)
    let dvec := primalDiag d K c x theta
    ∀ i : Fin d, dvec i *q v i ≈ x i *q finSum d (fun j => x j *q v j) := by
  intro A theta v dvec i
  have hxv : finSum d (fun j => x j *q v j) ≈ ofNat K *q theta := by
    have hsp := finSum_split hcd (fun j => x j *q v j)
    have hb1 : finSum c (fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcd⟩ *q
                                  v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcd⟩) ≈ A := by
      apply finSum_congr; intro j
      have hv : v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcd⟩ = one :=
        ite_eq_left_iff.mpr (fun h => absurd j.isLt h)
      rw [hv]; exact mul_one _
    have hb2 : finSum (d - c) (fun j => x ⟨c + j.val, by omega⟩ *q
                                        v ⟨c + j.val, by omega⟩) ≈ ofNat (d - c) *q theta := by
      have ht2 : ∀ j : Fin (d - c), x ⟨c + j.val, by omega⟩ *q v ⟨c + j.val, by omega⟩ ≈ theta := by
        intro j
        have hnot : ¬(c + j.val < c) := by omega
        have hv : v ⟨c + j.val, by omega⟩ = divPos theta (x ⟨c + j.val, by omega⟩) (hx _) :=
          ite_eq_right_iff.mpr (fun h => absurd h hnot)
        rw [hv]
        unfold divPos
        calc
          x ⟨c + j.val, by omega⟩ *q (theta *q invPos (x ⟨c + j.val, by omega⟩) (hx _))
            ≈ theta *q (x ⟨c + j.val, by omega⟩ *q invPos (x ⟨c + j.val, by omega⟩) (hx _)) := by
                unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
          _ ≈ theta *q one := mul_congr (eqv_refl _) (mul_invPos_cancel _ _)
          _ ≈ theta := mul_one _
      exact eqv_trans (finSum_congr ht2) (finSum_const theta)
    have hA_eq : A ≈ ofNat (K + c - d) *q theta := by
      unfold theta divPos
      calc
        A ≈ A *q one := eqv_symm (mul_one A)
        _ ≈ A *q (invPos (ofNat (K + c - d)) (ofNat_pos hdenom) *q ofNat (K + c - d)) :=
              mul_congr (eqv_refl _) (eqv_symm (invPos_mul_cancel _ _))
        _ ≈ ofNat (K + c - d) *q (A *q invPos (ofNat (K + c - d)) (ofNat_pos hdenom)) := by
              unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
    have hKsum : ofNat (K + c - d) +q ofNat (d - c) ≈ ofNat K := by
      have hnat : (K + c - d) + (d - c) = K := by omega
      exact eqv_trans (eqv_symm (ofNat_add _ _)) (by rw [hnat]; exact eqv_refl _)
    calc
      finSum d (fun j => x j *q v j)
        ≈ A +q (ofNat (d - c) *q theta) := eqv_trans hsp (add_congr hb1 hb2)
      _ ≈ (ofNat (K + c - d) *q theta) +q (ofNat (d - c) *q theta) := add_congr hA_eq (eqv_refl _)
      _ ≈ (ofNat (K + c - d) +q ofNat (d - c)) *q theta := eqv_symm (right_distrib _ _ _)
      _ ≈ ofNat K *q theta := mul_congr hKsum (eqv_refl _)
  if hi : i.val < c then
    have hd_eq : dvec i = (ofNat K *q theta) *q x i :=
      ite_eq_left_iff.mpr (fun h => absurd hi h)
    have hv_eq : v i = one := ite_eq_left_iff.mpr (fun h => absurd hi h)
    rw [hd_eq, hv_eq]
    calc
      ((ofNat K *q theta) *q x i) *q one ≈ (ofNat K *q theta) *q x i := mul_one _
      _ ≈ x i *q (ofNat K *q theta) := mul_comm _ _
      _ ≈ x i *q finSum d (fun j => x j *q v j) := mul_congr (eqv_refl _) (eqv_symm hxv)
  else
    have hd_eq : dvec i = ofNat K *q (x i *q x i) :=
      ite_eq_right_iff.mpr (fun h => absurd h hi)
    have hv_eq : v i = divPos theta (x i) (hx i) :=
      ite_eq_right_iff.mpr (fun h => absurd h hi)
    rw [hd_eq, hv_eq]
    unfold divPos
    calc
      (ofNat K *q (x i *q x i)) *q (theta *q invPos (x i) (hx i))
        ≈ (x i *q (ofNat K *q theta)) *q (x i *q invPos (x i) (hx i)) := by
            unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
      _ ≈ (x i *q (ofNat K *q theta)) *q one := mul_congr (eqv_refl _) (mul_invPos_cancel _ _)
      _ ≈ x i *q (ofNat K *q theta) := mul_one _
      _ ≈ x i *q finSum d (fun j => x j *q v j) := mul_congr (eqv_refl _) (eqv_symm hxv)

/--
  Theorem 2E (Strict Threshold Inequality theta* > x_{c*}):
  For any m = K + c - d >= 1, if either (m = 1 and A_prev > 0) or (m > 1 and (m-1)*x_last < A_prev),
  then (A_prev + x_last) / m > x_last.
-/
theorem theta_strictly_gt_xc_all_dim (m : Nat) (hm : 0 < m) (A_prev x_last : Q)
    (hcond : (m = 1 ∧ zero <q A_prev) ∨ (1 < m ∧ ofNat (m - 1) *q x_last <q A_prev)) :
    x_last <q divPos (A_prev +q x_last) (ofNat m) (ofNat_pos hm) := by
  have hnum : ofNat m *q x_last <q A_prev +q x_last := by
    cases hcond with
    | inl h1 =>
      rcases h1 with ⟨hm1, hAp⟩
      subst hm1
      have h1x : ofNat 1 *q x_last ≈ zero +q x_last := eqv_trans (one_mul x_last) (eqv_symm (zero_add x_last))
      have hadd : zero +q x_last <q A_prev +q x_last := by
        rw [← sub_pos_iff]
        have heq : (A_prev +q x_last) -q (zero +q x_last) ≈ A_prev := by
          unfold sub
          calc
            (A_prev +q x_last) +q neg (zero +q x_last)
              ≈ (A_prev +q x_last) +q (neg zero +q neg x_last) := add_congr (eqv_refl _) (neg_add _ _)
            _ ≈ (A_prev +q neg zero) +q (x_last +q neg x_last) := add_rearr4 _ _ _ _
            _ ≈ A_prev +q zero := add_congr (add_zero A_prev) (add_neg_cancel x_last)
            _ ≈ A_prev := add_zero A_prev
        exact lt_of_eqv_right hAp (eqv_symm heq)
      exact lt_of_eqv_left h1x hadd
    | inr h2 =>
      rcases h2 with ⟨hm2, hlt⟩
      have hm_eq : ofNat m ≈ ofNat (m - 1) +q one := by
        have hnat : (m - 1) + 1 = m := by omega
        exact eqv_trans (by rw [← hnat]; exact eqv_refl _) (ofNat_add (m - 1) 1)
      have hmx : ofNat m *q x_last ≈ ofNat (m - 1) *q x_last +q x_last :=
        eqv_trans (mul_congr hm_eq (eqv_refl _)) (eqv_trans (right_distrib _ _ _) (add_congr (eqv_refl _) (one_mul _)))
      have hadd : ofNat (m - 1) *q x_last +q x_last <q A_prev +q x_last := by
        rw [← sub_pos_iff]
        have hpos : zero <q A_prev -q ofNat (m - 1) *q x_last := (sub_pos_iff _ _).mpr hlt
        have heq : (A_prev +q x_last) -q (ofNat (m - 1) *q x_last +q x_last) ≈
                   A_prev -q ofNat (m - 1) *q x_last := by
          unfold sub
          calc
            (A_prev +q x_last) +q neg (ofNat (m - 1) *q x_last +q x_last)
              ≈ (A_prev +q x_last) +q (neg (ofNat (m - 1) *q x_last) +q neg x_last) :=
                  add_congr (eqv_refl _) (neg_add _ _)
            _ ≈ (A_prev +q neg (ofNat (m - 1) *q x_last)) +q (x_last +q neg x_last) := add_rearr4 _ _ _ _
            _ ≈ (A_prev +q neg (ofNat (m - 1) *q x_last)) +q zero := add_congr (eqv_refl _) (add_neg_cancel _)
            _ ≈ A_prev +q neg (ofNat (m - 1) *q x_last) := add_zero _
        exact lt_of_eqv_right hpos (eqv_symm heq)
      exact lt_of_eqv_left hmx hadd
  have hinv := invPos_pos (ofNat m) (ofNat_pos hm)
  unfold divPos
  have hmul_lt : (ofNat m *q x_last) *q invPos (ofNat m) (ofNat_pos hm) <q
                 (A_prev +q x_last) *q invPos (ofNat m) (ofNat_pos hm) := by
    rw [← sub_pos_iff]
    have h1 : zero <q ((A_prev +q x_last) -q (ofNat m *q x_last)) *q invPos (ofNat m) (ofNat_pos hm) :=
      mul_pos ((sub_pos_iff _ _).mpr hnum) hinv
    exact lt_of_eqv_right h1 (right_distrib_sub _ _ _)
  have hlhs : x_last ≈ (ofNat m *q x_last) *q invPos (ofNat m) (ofNat_pos hm) := by
    calc
      x_last ≈ x_last *q one := eqv_symm (mul_one _)
      _ ≈ x_last *q (ofNat m *q invPos (ofNat m) (ofNat_pos hm)) :=
            mul_congr (eqv_refl _) (eqv_symm (mul_invPos_cancel _ _))
      _ ≈ (ofNat m *q x_last) *q invPos (ofNat m) (ofNat_pos hm) := by
            unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
  exact lt_of_eqv_left hlhs hmul_lt

/--
  Theorem 1C (Strict Positivity of Dual Rank-1 Gap for All d > K):
  Evaluating at v_i = x0 / x_i (with x0 > 0) gives
    (sum_i x_i v_i)^2 - K * sum_i x_i^2 v_i^2 = d * (d - K) * x0^2 > 0.
-/
theorem dual_gap_strictly_pos_all_dim (d K : Nat) (hdK : K < d)
    (x : Fin d → Q) (x0 : Q) (hx : ∀ i, zero <q x i) (hx0 : zero <q x0) :
    let v : Fin d → Q := fun i => divPos x0 (x i) (hx i)
    zero <q (finSum d (fun i => x i *q v i)) *q (finSum d (fun i => x i *q v i)) -q
            (ofNat K *q finSum d (fun i => (x i *q x i) *q (v i *q v i))) := by
  intro v
  have hxv : ∀ i : Fin d, x i *q v i ≈ x0 := by
    intro i; unfold v divPos
    calc
      x i *q (x0 *q invPos (x i) (hx i))
        ≈ x0 *q (x i *q invPos (x i) (hx i)) := by unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
      _ ≈ x0 *q one := mul_congr (eqv_refl _) (mul_invPos_cancel _ _)
      _ ≈ x0 := mul_one _
  have hsum1 : finSum d (fun i => x i *q v i) ≈ ofNat d *q x0 :=
    eqv_trans (finSum_congr hxv) (finSum_const x0)
  have hsum2 : finSum d (fun i => (x i *q x i) *q (v i *q v i)) ≈ ofNat d *q (x0 *q x0) := by
    have ht : ∀ i : Fin d, (x i *q x i) *q (v i *q v i) ≈ x0 *q x0 := by
      intro i
      have hre : (x i *q x i) *q (v i *q v i) ≈ (x i *q v i) *q (x i *q v i) := by
        unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
      exact eqv_trans hre (mul_congr (hxv i) (hxv i))
    exact eqv_trans (finSum_congr ht) (finSum_const (x0 *q x0))
  have hpos : zero <q (ofNat d *q ofNat (d - K)) *q (x0 *q x0) :=
    mul_pos (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) (mul_pos hx0 hx0)
  have hdiff_nat : ofNat d *q ofNat d -q ofNat K *q ofNat d ≈ ofNat d *q ofNat (d - K) := by
    calc
      ofNat d *q ofNat d -q ofNat K *q ofNat d
        ≈ ofNat d *q ofNat d -q ofNat d *q ofNat K := sub_congr (eqv_refl _) (mul_comm _ _)
      _ ≈ ofNat d *q (ofNat d -q ofNat K) := eqv_symm (left_distrib_sub _ _ _)
      _ ≈ ofNat d *q ofNat (d - K) := mul_congr (eqv_refl _) (eqv_symm (ofNat_sub (Nat.le_of_lt hdK)))
  have heq : (finSum d (fun i => x i *q v i)) *q (finSum d (fun i => x i *q v i)) -q
             (ofNat K *q finSum d (fun i => (x i *q x i) *q (v i *q v i))) ≈
             (ofNat d *q ofNat (d - K)) *q (x0 *q x0) := by
    calc
      (finSum d (fun i => x i *q v i)) *q (finSum d (fun i => x i *q v i)) -q
      (ofNat K *q finSum d (fun i => (x i *q x i) *q (v i *q v i)))
        ≈ ((ofNat d *q x0) *q (ofNat d *q x0)) -q (ofNat K *q (ofNat d *q (x0 *q x0))) :=
            sub_congr (mul_congr hsum1 hsum1) (mul_congr (eqv_refl _) hsum2)
      _ ≈ (ofNat d *q ofNat d) *q (x0 *q x0) -q (ofNat K *q ofNat d) *q (x0 *q x0) :=
            sub_congr (by unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl)
                      (eqv_symm (mul_assoc _ _ _))
      _ ≈ (ofNat d *q ofNat d -q ofNat K *q ofNat d) *q (x0 *q x0) :=
            eqv_symm (right_distrib_sub _ _ _)
      _ ≈ (ofNat d *q ofNat (d - K)) *q (x0 *q x0) := mul_congr hdiff_nat (eqv_refl _)
  exact lt_of_eqv_right hpos (eqv_symm heq)

/--
  Theorem 2F (Exact Primal-Dual Equality — Scaled Excess Form):
  For any K, m >= 1, A, B in Q, with theta = A / m:
    K * (theta * A - B) = K * (A^2 - m * B) / m.
-/
theorem primal_excess_eq_dual_delta_all_dim (K m : Nat) (hm : 0 < m) (A B : Q) :
    let theta := divPos A (ofNat m) (ofNat_pos hm)
    ofNat K *q (theta *q A -q B) ≈
    ofNat K *q divPos (A *q A -q ofNat m *q B) (ofNat m) (ofNat_pos hm) := by
  intro theta
  apply mul_congr (eqv_refl _)
  unfold theta divPos
  have h1 : B ≈ (ofNat m *q B) *q invPos (ofNat m) (ofNat_pos hm) := by
    calc
      B ≈ one *q B := eqv_symm (one_mul B)
      _ ≈ (ofNat m *q invPos (ofNat m) (ofNat_pos hm)) *q B :=
            mul_congr (eqv_symm (mul_invPos_cancel _ _)) (eqv_refl _)
      _ ≈ (ofNat m *q B) *q invPos (ofNat m) (ofNat_pos hm) := by
            unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
  calc
    (A *q invPos (ofNat m) (ofNat_pos hm)) *q A -q B
      ≈ (A *q A) *q invPos (ofNat m) (ofNat_pos hm) -q (ofNat m *q B) *q invPos (ofNat m) (ofNat_pos hm) :=
          sub_congr (by unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl) h1
    _ ≈ (A *q A -q ofNat m *q B) *q invPos (ofNat m) (ofNat_pos hm) :=
          eqv_symm (right_distrib_sub _ _ _)

/-- Helper: (K + 1) * (K - 1) = K * K - 1 for K >= 2. -/
theorem nat_sq_sub_one (K : Nat) (hK : 2 ≤ K) : (K + 1) * (K - 1) = K * K - 1 := by
  cases K with
  | zero => omega
  | succ m =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have e1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e2 : (m + 1 + 1) * m = m * m + 2 * m := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    omega

theorem k2_sub_one_pos (K : Nat) (hK : 2 ≤ K) : 0 < K * K - 1 := by
  have : 4 ≤ K * K := Nat.mul_le_mul hK hK
  omega

theorem ck2_sub_one_pos (C K : Nat) (hC : 1 ≤ C) (hK : 2 ≤ K) : 0 < C * C * K * K - 1 := by
  have h1 : 1 ≤ C * C := Nat.mul_le_mul hC hC
  have h2 : 4 ≤ K * K := Nat.mul_le_mul hK hK
  have h3 : 4 ≤ (C * C) * (K * K) := by
    calc 4 = 1 * 4 := by omega
    _ ≤ (C * C) * (K * K) := Nat.mul_le_mul h1 h2
  have h4 : C * C * K * K = (C * C) * (K * K) := by rw [Nat.mul_assoc (C * C) K K]
  omega

/--
  Theorem 3A (Lower Bound Identity at v = 1):
    (K * S12 - 1)/(K^2 - 1) + (S12 - K)/(K^2 - 1) = (S12 - 1)/(K - 1).
-/
theorem corrected_lower_bound_identity (K : Nat) (hK : 2 ≤ K) (S12 : Q) :
    divPos (ofNat K *q S12 -q one) (ofNat (K * K - 1)) (ofNat_pos (k2_sub_one_pos K hK)) +q
    divPos (S12 -q ofNat K) (ofNat (K * K - 1)) (ofNat_pos (k2_sub_one_pos K hK)) ≈
    divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos (by omega)) := by
  have hK2 := k2_sub_one_pos K hK
  have hKm1 : 0 < K - 1 := by omega
  have hfac : ofNat (K * K - 1) ≈ ofNat (K + 1) *q ofNat (K - 1) := by
    rw [← nat_sq_sub_one K hK]; exact ofNat_mul (K + 1) (K - 1)
  have hnum_eq : (ofNat K *q S12 -q one) +q (S12 -q ofNat K) ≈ ofNat (K + 1) *q (S12 -q one) := by
    have hKp1 : ofNat (K + 1) ≈ ofNat K +q one := ofNat_add K 1
    have hR : ofNat (K + 1) *q (S12 -q one) ≈ (ofNat K *q S12 +q S12) +q (neg (ofNat K) +q neg one) := by
      calc
        ofNat (K + 1) *q (S12 -q one)
          ≈ (ofNat K +q one) *q (S12 -q one) := mul_congr hKp1 (eqv_refl _)
        _ ≈ ofNat K *q (S12 -q one) +q one *q (S12 -q one) := right_distrib _ _ _
        _ ≈ (ofNat K *q S12 -q ofNat K *q one) +q (S12 -q one) :=
              add_congr (left_distrib_sub _ _ _) (one_mul _)
        _ ≈ (ofNat K *q S12 +q neg (ofNat K)) +q (S12 +q neg one) :=
              add_congr (add_congr (eqv_refl _) (neg_congr (mul_one _))) (eqv_refl _)
        _ ≈ (ofNat K *q S12 +q S12) +q (neg (ofNat K) +q neg one) := add_rearr4 _ _ _ _
    have hL : (ofNat K *q S12 -q one) +q (S12 -q ofNat K) ≈
              (ofNat K *q S12 +q S12) +q (neg (ofNat K) +q neg one) := by
      unfold sub
      exact eqv_trans (add_rearr4 _ _ _ _) (add_congr (eqv_refl _) (add_comm _ _))
    exact eqv_trans hL (eqv_symm hR)
  unfold divPos
  calc
    (ofNat K *q S12 -q one) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2) +q
    (S12 -q ofNat K) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2)
      ≈ ((ofNat K *q S12 -q one) +q (S12 -q ofNat K)) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2) :=
          eqv_symm (right_distrib _ _ _)
    _ ≈ (ofNat (K + 1) *q (S12 -q one)) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2) :=
          mul_congr hnum_eq (eqv_refl _)
    _ ≈ ((ofNat (K + 1) *q (S12 -q one)) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2)) *q
        (ofNat (K - 1) *q invPos (ofNat (K - 1)) (ofNat_pos hKm1)) :=
          eqv_trans (eqv_symm (mul_one _)) (mul_congr (eqv_refl _) (eqv_symm (mul_invPos_cancel _ _)))
    _ ≈ ((ofNat (K + 1) *q ofNat (K - 1)) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2)) *q
        ((S12 -q one) *q invPos (ofNat (K - 1)) (ofNat_pos hKm1)) := by
          unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
    _ ≈ (ofNat (K * K - 1) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2)) *q
        ((S12 -q one) *q invPos (ofNat (K - 1)) (ofNat_pos hKm1)) :=
          mul_congr (mul_congr (eqv_symm hfac) (eqv_refl _)) (eqv_refl _)
    _ ≈ one *q ((S12 -q one) *q invPos (ofNat (K - 1)) (ofNat_pos hKm1)) :=
          mul_congr (mul_invPos_cancel _ _) (eqv_refl _)
    _ ≈ (S12 -q one) *q invPos (ofNat (K - 1)) (ofNat_pos hKm1) := one_mul _

/--
  Theorem 3B (Corrected Universal Upper Bound Identity, replacing MW Lemma 10):
    1/(K + 1) + (S12 - 1)/(K - 1) = ((K + 1) * S12 - 2)/(K^2 - 1).
-/
theorem corrected_upper_bound_identity (K : Nat) (hK : 2 ≤ K) (S12 : Q) :
    divPos one (ofNat (K + 1)) (ofNat_pos (by omega)) +q
    divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos (by omega)) ≈
    divPos (ofNat (K + 1) *q S12 -q ofNat 2) (ofNat (K * K - 1)) (ofNat_pos (k2_sub_one_pos K hK)) := by
  have hK2 := k2_sub_one_pos K hK
  have hKm1 : 0 < K - 1 := by omega
  have hKp1 : 0 < K + 1 := by omega
  have hfac : ofNat (K * K - 1) ≈ ofNat (K + 1) *q ofNat (K - 1) := by
    rw [← nat_sq_sub_one K hK]; exact ofNat_mul (K + 1) (K - 1)
  have hLHS :
      (divPos one (ofNat (K + 1)) (ofNat_pos hKp1) +q
       divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos hKm1)) *q ofNat (K * K - 1) ≈
      ofNat (K + 1) *q S12 -q ofNat 2 := by
    have ht1 : divPos one (ofNat (K + 1)) (ofNat_pos hKp1) *q (ofNat (K + 1) *q ofNat (K - 1)) ≈
               ofNat (K - 1) := by
      unfold divPos
      calc
        (one *q invPos (ofNat (K + 1)) (ofNat_pos hKp1)) *q (ofNat (K + 1) *q ofNat (K - 1))
          ≈ (invPos (ofNat (K + 1)) (ofNat_pos hKp1) *q ofNat (K + 1)) *q ofNat (K - 1) := by
              unfold eqv mul one ofNat; simp only [Int.natCast_mul]; ac_rfl
        _ ≈ one *q ofNat (K - 1) := mul_congr (invPos_mul_cancel _ _) (eqv_refl _)
        _ ≈ ofNat (K - 1) := one_mul _
    have ht2 : divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos hKm1) *q (ofNat (K + 1) *q ofNat (K - 1)) ≈
               ofNat (K + 1) *q (S12 -q one) := by
      unfold divPos
      calc
        ((S12 -q one) *q invPos (ofNat (K - 1)) (ofNat_pos hKm1)) *q (ofNat (K + 1) *q ofNat (K - 1))
          ≈ (ofNat (K + 1) *q (S12 -q one)) *q (invPos (ofNat (K - 1)) (ofNat_pos hKm1) *q ofNat (K - 1)) := by
              unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
        _ ≈ (ofNat (K + 1) *q (S12 -q one)) *q one := mul_congr (eqv_refl _) (invPos_mul_cancel _ _)
        _ ≈ ofNat (K + 1) *q (S12 -q one) := mul_one _
    have hdiff2 : ofNat (K - 1) +q neg (ofNat (K + 1)) ≈ neg (ofNat 2) := by
      have hnat : (K - 1) + 2 = K + 1 := by omega
      have h1 : ofNat (K + 1) ≈ ofNat (K - 1) +q ofNat 2 := by
        rw [← hnat]; exact ofNat_add (K - 1) 2
      calc
        ofNat (K - 1) +q neg (ofNat (K + 1))
          ≈ ofNat (K - 1) +q neg (ofNat (K - 1) +q ofNat 2) := add_congr (eqv_refl _) (neg_congr h1)
        _ ≈ ofNat (K - 1) +q (neg (ofNat (K - 1)) +q neg (ofNat 2)) := add_congr (eqv_refl _) (neg_add _ _)
        _ ≈ (ofNat (K - 1) +q neg (ofNat (K - 1))) +q neg (ofNat 2) := eqv_symm (add_assoc _ _ _)
        _ ≈ zero +q neg (ofNat 2) := add_congr (add_neg_cancel _) (eqv_refl _)
        _ ≈ neg (ofNat 2) := zero_add _
    have hsum_alg : ofNat (K - 1) +q ofNat (K + 1) *q (S12 -q one) ≈ ofNat (K + 1) *q S12 -q ofNat 2 := by
      unfold sub
      calc
        ofNat (K - 1) +q ofNat (K + 1) *q (S12 +q neg one)
          ≈ ofNat (K - 1) +q (ofNat (K + 1) *q S12 +q neg (ofNat (K + 1))) :=
              add_congr (eqv_refl _)
                (eqv_trans (left_distrib _ _ _)
                  (add_congr (eqv_refl _) (eqv_trans (mul_neg _ _) (neg_congr (mul_one _)))))
        _ ≈ (ofNat (K + 1) *q S12 +q neg (ofNat (K + 1))) +q ofNat (K - 1) := add_comm _ _
        _ ≈ ofNat (K + 1) *q S12 +q (neg (ofNat (K + 1)) +q ofNat (K - 1)) := add_assoc _ _ _
        _ ≈ ofNat (K + 1) *q S12 +q (ofNat (K - 1) +q neg (ofNat (K + 1))) := add_congr (eqv_refl _) (add_comm _ _)
        _ ≈ ofNat (K + 1) *q S12 +q neg (ofNat 2) := add_congr (eqv_refl _) hdiff2
    calc
      (divPos one (ofNat (K + 1)) (ofNat_pos hKp1) +q
       divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos hKm1)) *q ofNat (K * K - 1)
        ≈ (divPos one (ofNat (K + 1)) (ofNat_pos hKp1) +q
           divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos hKm1)) *q (ofNat (K + 1) *q ofNat (K - 1)) :=
            mul_congr (eqv_refl _) hfac
      _ ≈ divPos one (ofNat (K + 1)) (ofNat_pos hKp1) *q (ofNat (K + 1) *q ofNat (K - 1)) +q
          divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos hKm1) *q (ofNat (K + 1) *q ofNat (K - 1)) :=
            right_distrib _ _ _
      _ ≈ ofNat (K - 1) +q ofNat (K + 1) *q (S12 -q one) := add_congr ht1 ht2
      _ ≈ ofNat (K + 1) *q S12 -q ofNat 2 := hsum_alg
  apply eqv_cancel_right (ofNat_pos hK2)
  unfold divPos
  calc
    (divPos one (ofNat (K + 1)) (ofNat_pos hKp1) +q divPos (S12 -q one) (ofNat (K - 1)) (ofNat_pos hKm1)) *q
      ofNat (K * K - 1)
      ≈ ofNat (K + 1) *q S12 -q ofNat 2 := hLHS
    _ ≈ (ofNat (K + 1) *q S12 -q ofNat 2) *q one := eqv_symm (mul_one _)
    _ ≈ (ofNat (K + 1) *q S12 -q ofNat 2) *q (invPos (ofNat (K * K - 1)) (ofNat_pos hK2) *q ofNat (K * K - 1)) :=
          mul_congr (eqv_refl _) (eqv_symm (invPos_mul_cancel _ _))
    _ ≈ ((ofNat (K + 1) *q S12 -q ofNat 2) *q invPos (ofNat (K * K - 1)) (ofNat_pos hK2)) *q ofNat (K * K - 1) :=
          eqv_symm (mul_assoc _ _ _)

/--
  Theorem 4A (Exact Catalysis Threshold Equivalence, All C >= 1, K >= 2):
    T_cat(C, K, S12, delta) <= 1  <->  delta <= C * (K - S12).
-/
theorem catalysis_threshold_iff_all_dim (C K : Nat) (hC : 1 ≤ C) (hK : 2 ≤ K) (S12 delta : Q) :
    (divPos ((ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta)
            (ofNat (C * C * K * K - 1)) (ofNat_pos (ck2_sub_one_pos C K hC hK)) ≤q one) ↔
    (delta ≤q ofNat C *q (ofNat K -q S12)) := by
  have hCK2 := ck2_sub_one_pos C K hC hK
  have hCK : 0 < C * K := Nat.mul_pos (by omega) (by omega)
  have hsub1 : ofNat (C * C * K * K - 1) ≈ ofNat (C * C * K * K) -q one :=
    ofNat_sub (by omega)
  have hCK_CK : ofNat (C * C * K * K) ≈ ofNat (C * K) *q (ofNat C *q ofNat K) := by
    have hnat : C * C * K * K = (C * K) * (C * K) := by
      calc
        C * C * K * K = C * (C * K) * K := by rw [Nat.mul_assoc C C K]
        _ = C * (K * C) * K := by rw [Nat.mul_comm C K]
        _ = (C * K) * C * K := by rw [← Nat.mul_assoc C K C]
        _ = (C * K) * (C * K) := by rw [Nat.mul_assoc (C * K) C K]
    rw [hnat]
    exact eqv_trans (ofNat_mul (C * K) (C * K)) (mul_congr (eqv_refl _) (ofNat_mul C K))
  have hCCK : ofNat (C * C * K) ≈ ofNat (C * K) *q ofNat C := by
    have hnat : C * C * K = (C * K) * C := by
      calc
        C * C * K = C * (C * K) := Nat.mul_assoc C C K
        _ = (C * K) * C := Nat.mul_comm C (C * K)
    rw [hnat]; exact ofNat_mul (C * K) C
  -- Pure Q-ring cancellation of (-1) - (-1) = 0!
  have hid :
      ofNat (C * C * K * K - 1) -q ((ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta) ≈
      ofNat (C * K) *q (ofNat C *q (ofNat K -q S12) -q delta) := by
    have hcancel1 :
        (ofNat (C * C * K * K) -q one) -q ((ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta) ≈
        (ofNat (C * C * K * K) -q ofNat (C * C * K) *q S12) -q ofNat (C * K) *q delta := by
      unfold sub
      calc
        (ofNat (C * C * K * K) +q neg one) +q neg ((ofNat (C * C * K) *q S12 +q neg one) +q ofNat (C * K) *q delta)
          ≈ (ofNat (C * C * K * K) +q neg one) +q
            ((neg (ofNat (C * C * K) *q S12) +q one) +q neg (ofNat (C * K) *q delta)) :=
              add_congr (eqv_refl _)
                (eqv_trans (neg_add _ _) (add_congr (eqv_trans (neg_add _ _) (add_congr (eqv_refl _) (neg_neg one))) (eqv_refl _)))
        _ ≈ ((ofNat (C * C * K * K) +q neg one) +q (neg (ofNat (C * C * K) *q S12) +q one)) +q
            neg (ofNat (C * K) *q delta) := eqv_symm (add_assoc _ _ _)
        _ ≈ ((ofNat (C * C * K * K) +q neg (ofNat (C * C * K) *q S12)) +q (neg one +q one)) +q
            neg (ofNat (C * K) *q delta) := add_congr (add_rearr4 _ _ _ _) (eqv_refl _)
        _ ≈ ((ofNat (C * C * K * K) +q neg (ofNat (C * C * K) *q S12)) +q zero) +q
            neg (ofNat (C * K) *q delta) :=
              add_congr (add_congr (eqv_refl _) (eqv_trans (add_comm _ _) (add_neg_cancel one))) (eqv_refl _)
        _ ≈ (ofNat (C * C * K * K) +q neg (ofNat (C * C * K) *q S12)) +q neg (ofNat (C * K) *q delta) :=
              add_congr (add_zero _) (eqv_refl _)
    have hfactor :
        (ofNat (C * C * K * K) -q ofNat (C * C * K) *q S12) -q ofNat (C * K) *q delta ≈
        ofNat (C * K) *q (ofNat C *q (ofNat K -q S12) -q delta) := by
      have hA : ofNat (C * C * K * K) -q ofNat (C * C * K) *q S12 ≈
                ofNat (C * K) *q (ofNat C *q (ofNat K -q S12)) := by
        calc
          ofNat (C * C * K * K) -q ofNat (C * C * K) *q S12
            ≈ ofNat (C * K) *q (ofNat C *q ofNat K) -q (ofNat (C * K) *q ofNat C) *q S12 :=
                sub_congr hCK_CK (mul_congr hCCK (eqv_refl _))
          _ ≈ ofNat (C * K) *q (ofNat C *q ofNat K) -q ofNat (C * K) *q (ofNat C *q S12) :=
                sub_congr (eqv_refl _) (mul_assoc _ _ _)
          _ ≈ ofNat (C * K) *q (ofNat C *q ofNat K -q ofNat C *q S12) :=
                eqv_symm (left_distrib_sub _ _ _)
          _ ≈ ofNat (C * K) *q (ofNat C *q (ofNat K -q S12)) :=
                mul_congr (eqv_refl _) (eqv_symm (left_distrib_sub _ _ _))
      exact eqv_trans (sub_congr hA (eqv_refl _)) (eqv_symm (left_distrib_sub _ _ _))
    exact eqv_trans (sub_congr hsub1 (eqv_refl _)) (eqv_trans hcancel1 hfactor)
  constructor
  · intro hle
    have h1 : (ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta ≤q ofNat (C * C * K * K - 1) := by
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (ofNat_pos hCK2))
      unfold divPos at hm
      have hl : (((ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta) *q
                 invPos (ofNat (C * C * K * K - 1)) (ofNat_pos hCK2)) *q ofNat (C * C * K * K - 1) ≈
                (ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta :=
        eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_congr (eqv_refl _) (invPos_mul_cancel _ _)) (mul_one _))
      exact le_of_eqv_left (eqv_symm hl) (le_of_eqv_right hm (one_mul _))
    have hnn : zero ≤q ofNat (C * K) *q (ofNat C *q (ofNat K -q S12) -q delta) :=
      le_of_eqv_right ((le_iff_sub_nonneg _ _).mp h1) hid
    exact (le_iff_sub_nonneg _ _).mpr (mul_nonneg_cancel_left (ofNat_pos hCK) hnn)
  · intro hle
    have hnn : zero ≤q ofNat (C * K) *q (ofNat C *q (ofNat K -q S12) -q delta) :=
      mul_nonneg (le_of_lt (ofNat_pos hCK)) ((le_iff_sub_nonneg _ _).mp hle)
    have h1 : (ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta ≤q ofNat (C * C * K * K - 1) :=
      (le_iff_sub_nonneg _ _).mpr (le_of_eqv_right hnn (eqv_symm hid))
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (invPos_pos (ofNat (C * C * K * K - 1)) (ofNat_pos hCK2)))
    unfold divPos
    exact le_of_eqv_right hm (mul_invPos_cancel _ _)

/--
  Theorem 4B (Catalysis Boundary Impossibility at S_{1/2} >= K):
  If K <= S12 and delta > 0, then for EVERY finite catalyst C >= 1, ¬(T_cat <= 1).
-/
theorem catalysis_boundary_impossibility (C K : Nat) (hC : 1 ≤ C) (hK : 2 ≤ K) (S12 delta : Q)
    (hS : ofNat K ≤q S12) (hd : zero <q delta) :
    ¬(divPos ((ofNat (C * C * K) *q S12 -q one) +q ofNat (C * K) *q delta)
             (ofNat (C * C * K * K - 1)) (ofNat_pos (ck2_sub_one_pos C K hC hK)) ≤q one) := by
  intro hle
  have h1 := (catalysis_threshold_iff_all_dim C K hC hK S12 delta).mp hle
  have hKS_le : ofNat K -q S12 ≤q zero := by
    unfold le sub add neg zero ofNat at *
    change ((K : Int) * ↑S12.den + -S12.num * (1 : Int)) * (1 : Int) ≤ (0 : Int) * ↑(1 * S12.den)
    have hS' : (K : Int) * ↑S12.den ≤ S12.num * (1 : Int) := hS
    rw [Int.neg_mul, Int.mul_one, Int.zero_mul]; omega
  have hRHS_le : ofNat C *q (ofNat K -q S12) ≤q zero :=
    le_of_eqv_right (mul_le_mul_of_nonneg_left hKS_le (ofNat_nonneg C)) (mul_zero _)
  have hlt : zero <q zero := lt_of_lt_of_le hd (le_trans h1 hRHS_le)
  unfold lt at hlt; omega



/--
  Lemma 2B (All-Dimension Direct Positivity Lower Bound on delta = theta*A - B):
  For any d > K >= 2, c in {1+d-K, ..., d}, positive x_1 <= x_i <= theta with m = K + c - d
  and theta = A / m, we have
    d(d - K) / K * x_1^2 <= theta * A - B = A^2 / m - B = delta.
-/
theorem delta_lower_bound_all_dim (d K c : Nat)
    (hK : 0 < K) (hdK : K < d) (hcd : c ≤ d) (hdenom : 0 < K + c - d)
    (x : Fin c → Q) (x1 : Q) (hx1 : zero <q x1)
    (hx_ge : ∀ i, x1 ≤q x i)
    (hx_le : ∀ i, x i ≤q divPos (finSum c x) (ofNat (K + c - d)) (ofNat_pos hdenom)) :
    let m := K + c - d
    let A := finSum c x
    let B := finSum c (fun i => x i *q x i)
    let theta := divPos A (ofNat m) (ofNat_pos hdenom)
    divPos (ofNat (d * (d - K)) *q (x1 *q x1)) (ofNat K) (ofNat_pos hK) ≤q
      theta *q A -q B := by
  intro m A B theta
  have hterm_le : ∀ i : Fin c, x1 *q (theta -q x i) ≤q x i *q (theta -q x i) := by
    intro i
    have hdiff : zero ≤q theta -q x i := (le_iff_sub_nonneg (x i) theta).mp (hx_le i)
    exact mul_le_mul_of_nonneg_right (hx_ge i) hdiff
  have hsum_le : finSum c (fun i => x1 *q (theta -q x i)) ≤q
                 finSum c (fun i => x i *q (theta -q x i)) :=
    finSum_le hterm_le
  have hRHS_eq : finSum c (fun i => x i *q (theta -q x i)) ≈ theta *q A -q B := by
    have h1 : finSum c (fun i => x i *q (theta -q x i)) ≈
              finSum c (fun i => x i *q theta +q neg (x i *q x i)) :=
      finSum_congr (fun i => left_distrib_sub (x i) theta (x i))
    have h2 : finSum c (fun i => x i *q theta +q neg (x i *q x i)) ≈
              finSum c (fun i => x i *q theta) +q finSum c (fun i => neg (x i *q x i)) :=
      finSum_add _ _
    have hneg : ∀ (n : Nat) (f : Fin n → Q), finSum n (fun i => neg (f i)) ≈ neg (finSum n f) := by
      intro n f
      induction n with
      | zero => unfold finSum; exact eqv_refl _
      | succ k ih =>
        unfold finSum
        exact eqv_trans (add_congr (ih (fun i => f i.castSucc)) (eqv_refl _))
                        (eqv_symm (neg_add _ _))
    have h3 : finSum c (fun i => x i *q theta) ≈ theta *q A :=
      eqv_trans (eqv_symm (finSum_mul_right x theta)) (mul_comm A theta)
    exact eqv_trans h1 (eqv_trans h2 (add_congr h3 (hneg c (fun i => x i *q x i))))
  have hLHS_eq : finSum c (fun i => x1 *q (theta -q x i)) ≈
                 x1 *q (ofNat c *q theta -q A) := by
    have h1 : finSum c (fun i => x1 *q (theta -q x i)) ≈
              x1 *q finSum c (fun i => theta -q x i) :=
      eqv_symm (finSum_mul_left x1 _)
    have hneg : ∀ (n : Nat) (f : Fin n → Q), finSum n (fun i => neg (f i)) ≈ neg (finSum n f) := by
      intro n f
      induction n with
      | zero => unfold finSum; exact eqv_refl _
      | succ k ih =>
        unfold finSum
        exact eqv_trans (add_congr (ih (fun i => f i.castSucc)) (eqv_refl _))
                        (eqv_symm (neg_add _ _))
    have h2 : finSum c (fun i => theta -q x i) ≈ ofNat c *q theta -q A :=
      eqv_trans (finSum_add (fun _ => theta) (fun i => neg (x i)))
                (add_congr (finSum_const theta) (hneg c x))
    exact eqv_trans h1 (mul_congr (eqv_refl x1) h2)
  have hA_eq : A ≈ ofNat m *q theta := by
    unfold theta divPos
    calc
      A ≈ A *q one := eqv_symm (mul_one A)
      _ ≈ A *q (invPos (ofNat m) (ofNat_pos hdenom) *q ofNat m) :=
            mul_congr (eqv_refl A) (eqv_symm (invPos_mul_cancel _ _))
      _ ≈ (A *q invPos (ofNat m) (ofNat_pos hdenom)) *q ofNat m := eqv_symm (mul_assoc _ _ _)
      _ ≈ ofNat m *q (A *q invPos (ofNat m) (ofNat_pos hdenom)) := mul_comm _ _
  have hc_split : ofNat c ≈ ofNat (d - K) +q ofNat m := by
    have hnat : c = (d - K) + m := by omega
    exact eqv_trans (by rw [hnat]; exact eqv_refl _) (ofNat_add (d - K) m)
  have hcth_sub : ofNat c *q theta -q A ≈ ofNat (d - K) *q theta := by
    calc
      ofNat c *q theta -q A
        ≈ (ofNat (d - K) +q ofNat m) *q theta +q neg (ofNat m *q theta) :=
            add_congr (mul_congr hc_split (eqv_refl theta)) (neg_congr hA_eq)
      _ ≈ (ofNat (d - K) *q theta +q ofNat m *q theta) +q neg (ofNat m *q theta) :=
            add_congr (right_distrib _ _ _) (eqv_refl _)
      _ ≈ ofNat (d - K) *q theta +q (ofNat m *q theta +q neg (ofNat m *q theta)) :=
            add_assoc _ _ _
      _ ≈ ofNat (d - K) *q theta +q zero := add_congr (eqv_refl _) (add_neg_cancel _)
      _ ≈ ofNat (d - K) *q theta := add_zero _
  have hstep1 : x1 *q (ofNat (d - K) *q theta) ≤q theta *q A -q B :=
    le_of_eqv_left (eqv_symm (eqv_trans hLHS_eq (mul_congr (eqv_refl x1) hcth_sub)))
      (le_of_eqv_right hsum_le hRHS_eq)
  have hcx1_le_A : ofNat c *q x1 ≤q ofNat m *q theta := by
    have h1 : finSum c (fun _ => x1) ≤q finSum c x := finSum_le hx_ge
    exact le_of_eqv_left (eqv_symm (finSum_const x1)) (le_of_eqv_right h1 hA_eq)
  have hdm_le_cK : d * m ≤ c * K := by
    have hmi : (m : Int) = (K : Int) + (c : Int) - (d : Int) := by omega
    have hprod_nn : (0 : Int) ≤ ((d : Int) - (c : Int)) * ((d : Int) - (K : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid : (d : Int) * (m : Int) + ((d : Int) - (c : Int)) * ((d : Int) - (K : Int)) = (c : Int) * (K : Int) := by
      rw [hmi, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : (d : Int) * (c : Int) = (c : Int) * (d : Int) := Int.mul_comm _ _
      have a2 : (d : Int) * (K : Int) = (K : Int) * (d : Int) := Int.mul_comm _ _
      have a3 : (c : Int) * (K : Int) = (K : Int) * (c : Int) := Int.mul_comm _ _
      omega
    have hle_int : ((d * m : Nat) : Int) ≤ ((c * K : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; omega
    exact Int.ofNat_le.mp hle_int
  have hdm_q : ofNat (d * m) *q x1 ≤q ofNat (c * K) *q x1 := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hx1)
    dsimp only [le, ofNat]; omega
  have hmulK : ofNat (c * K) *q x1 ≤q ofNat (m * K) *q theta := by
    have h1 := mul_le_mul_of_nonneg_left hcx1_le_A (ofNat_nonneg K)
    have hl : ofNat (c * K) *q x1 ≈ ofNat K *q (ofNat c *q x1) := by
      unfold eqv mul ofNat; simp only [Int.natCast_mul]; ac_rfl
    have hr : ofNat K *q (ofNat m *q theta) ≈ ofNat (m * K) *q theta := by
      unfold eqv mul ofNat; simp only [Int.natCast_mul]; ac_rfl
    exact le_of_eqv_left hl (le_of_eqv_right h1 hr)
  have hdx1_m : ofNat m *q (ofNat d *q x1) ≤q ofNat m *q (ofNat K *q theta) := by
    have hcomb := le_trans hdm_q hmulK
    have hl : ofNat m *q (ofNat d *q x1) ≈ ofNat (d * m) *q x1 := by
      unfold eqv mul ofNat; simp only [Int.natCast_mul]; ac_rfl
    have hr : ofNat (m * K) *q theta ≈ ofNat m *q (ofNat K *q theta) := by
      unfold eqv mul ofNat; simp only [Int.natCast_mul]; ac_rfl
    exact le_of_eqv_left hl (le_of_eqv_right hcomb hr)
  have hdx1_le_Kth : ofNat d *q x1 ≤q ofNat K *q theta := by
    have hsub := (le_iff_sub_nonneg _ _).mp hdx1_m
    have hfact : ofNat m *q (ofNat K *q theta) -q ofNat m *q (ofNat d *q x1) ≈
                 ofNat m *q (ofNat K *q theta -q ofNat d *q x1) :=
      eqv_symm (left_distrib_sub _ _ _)
    exact (le_iff_sub_nonneg _ _).mpr (mul_nonneg_cancel_left (ofNat_pos hdenom) (le_of_eqv_right hsub hfact))
  have hcoef_nn : zero ≤q x1 *q ofNat (d - K) := mul_nonneg (le_of_lt hx1) (ofNat_nonneg (d - K))
  have hstep2_raw := mul_le_mul_of_nonneg_left hdx1_le_Kth hcoef_nn
  have hl2 : ofNat (d * (d - K)) *q (x1 *q x1) ≈ (x1 *q ofNat (d - K)) *q (ofNat d *q x1) := by
    unfold eqv mul ofNat; simp only [Int.natCast_mul]; ac_rfl
  have hr2 : (x1 *q ofNat (d - K)) *q (ofNat K *q theta) ≈ ofNat K *q (x1 *q (ofNat (d - K) *q theta)) := by
    unfold eqv mul ofNat; simp only [Int.natCast_mul]; ac_rfl
  have hstep2 : ofNat (d * (d - K)) *q (x1 *q x1) ≤q ofNat K *q (theta *q A -q B) :=
    le_trans (le_of_eqv_left hl2 (le_of_eqv_right hstep2_raw hr2))
             (mul_le_mul_of_nonneg_left hstep1 (ofNat_nonneg K))
  have hdiv := mul_le_mul_of_nonneg_right hstep2 (le_of_lt (invPos_pos (ofNat K) (ofNat_pos hK)))
  have hcancelK : (ofNat K *q (theta *q A -q B)) *q invPos (ofNat K) (ofNat_pos hK) ≈ theta *q A -q B := by
    calc
      (ofNat K *q (theta *q A -q B)) *q invPos (ofNat K) (ofNat_pos hK)
        ≈ (theta *q A -q B) *q (ofNat K *q invPos (ofNat K) (ofNat_pos hK)) := by
            unfold eqv mul; simp only [Int.natCast_mul]; ac_rfl
      _ ≈ (theta *q A -q B) *q one := mul_congr (eqv_refl _) (mul_invPos_cancel _ _)
      _ ≈ theta *q A -q B := mul_one _
  exact le_of_eqv_right hdiv hcancelK

/--
  Theorem 4C (Catalytic Threshold Cancellation Equivalence, All C >= 1, K >= 2, d > K):
  For any r = C*m + q with m >= d - K and q >= 0, cancelling q * x on both sides and
  dividing by C >= 1 shows that the catalytic threshold inequality at r is equivalent
  to the original threshold inequality A <= (K + m - d) * x (independent of q).
-/
theorem catalysis_threshold_cancellation_all_dim (C K d m q : Nat)
    (hC : 0 < C) (A x : Q) :
    (ofNat C *q A +q ofNat q *q x ≤q (ofNat C *q ofNat (K + m - d) +q ofNat q) *q x) ↔
    (A ≤q ofNat (K + m - d) *q x) := by
  have hRHS : (ofNat C *q ofNat (K + m - d) +q ofNat q) *q x ≈
              (ofNat C *q (ofNat (K + m - d) *q x)) +q (ofNat q *q x) :=
    eqv_trans (right_distrib _ _ _) (add_congr (mul_assoc _ _ _) (eqv_refl _))
  constructor
  · intro hle
    have h1 : ofNat C *q A +q ofNat q *q x ≤q
              ofNat C *q (ofNat (K + m - d) *q x) +q ofNat q *q x :=
      le_of_eqv_right hle hRHS
    have hsub : zero ≤q (ofNat C *q (ofNat (K + m - d) *q x) +q ofNat q *q x) -q
                        (ofNat C *q A +q ofNat q *q x) :=
      (le_iff_sub_nonneg _ _).mp h1
    have hdrop : (ofNat C *q (ofNat (K + m - d) *q x) +q ofNat q *q x) -q
                 (ofNat C *q A +q ofNat q *q x) ≈
                 ofNat C *q (ofNat (K + m - d) *q x) -q ofNat C *q A := by
      unfold sub
      calc
        (ofNat C *q (ofNat (K + m - d) *q x) +q ofNat q *q x) +q neg (ofNat C *q A +q ofNat q *q x)
          ≈ (ofNat C *q (ofNat (K + m - d) *q x) +q ofNat q *q x) +q
            (neg (ofNat C *q A) +q neg (ofNat q *q x)) := add_congr (eqv_refl _) (neg_add _ _)
        _ ≈ (ofNat C *q (ofNat (K + m - d) *q x) +q neg (ofNat C *q A)) +q
            (ofNat q *q x +q neg (ofNat q *q x)) := add_rearr4 _ _ _ _
        _ ≈ (ofNat C *q (ofNat (K + m - d) *q x) +q neg (ofNat C *q A)) +q zero :=
              add_congr (eqv_refl _) (add_neg_cancel _)
        _ ≈ ofNat C *q (ofNat (K + m - d) *q x) +q neg (ofNat C *q A) := add_zero _
    have hfact : ofNat C *q (ofNat (K + m - d) *q x) -q ofNat C *q A ≈
                 ofNat C *q (ofNat (K + m - d) *q x -q A) :=
      eqv_symm (left_distrib_sub _ _ _)
    exact (le_iff_sub_nonneg _ _).mpr
      (mul_nonneg_cancel_left (ofNat_pos hC) (le_of_eqv_right hsub (eqv_trans hdrop hfact)))
  · intro hle
    have hm := mul_le_mul_of_nonneg_left hle (ofNat_nonneg C)
    have ha := add_le_add hm (le_refl (ofNat q *q x))
    exact le_of_eqv_right ha (eqv_symm hRHS)

end MatthewsWinter
