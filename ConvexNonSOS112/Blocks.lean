import ConvexNonSOS112.Core

/-!
# Blocks: the dual functional is nonnegative on squares of quadratic forms

The 1583 connected blocks of the 6328 x 6328 moment matrix are grouped by the orthogonal group of the four full slices.
Three forms remain (`Mpair TK`, `Mpair TM`, `Mtr`), each with 121 classes and twelve block types.
-/

set_option linter.style.longLine false
open Finset
namespace ConvexNonSOS112

/-! ## Kernel evaluations: every block equals the block of its type, and each type passes elimination -/

lemma repK : ∀ c < 121, rows (Mpair TK) (blk c) = rows (Mpair TK) (blk (rp c)) := by decide +kernel
lemma repM : ∀ c < 121, rows (Mpair TM) (blk c) = rows (Mpair TM) (blk (rp c)) := by decide +kernel
lemma elK : ∀ c ∈ reps, psd 25 (rows (Mpair TK) (blk c)) = true := by decide +kernel
lemma elM : ∀ c ∈ reps, psd 25 (rows (Mpair TM) (blk c)) = true := by decide +kernel
lemma repZ : ∀ c < 121, rows Mtr (blkB c) = rows Mtr (blkB (rp c)) := by decide +kernel
lemma elZ : ∀ c ∈ reps, psd 50 (rows Mtr (blkB c)) = true := by decide +kernel

/-! ## Part D. The functional is nonnegative on squares of quadratic forms -/

/-- sum over four positions -/
def S4 (f : S → S → S → S → ℝ) : ℝ := ∑ s1, ∑ s2, ∑ s3, ∑ s4, f s1 s2 s3 s4
lemma S4_add (f g : S → S → S → S → ℝ) : S4 f + S4 g = S4 fun a b c d => f a b c d + g a b c d := by
  simp only [S4, sum_add_distrib]
lemma S4_mul (r : ℝ) (f : S → S → S → S → ℝ) : r * S4 f = S4 fun a b c d => r * f a b c d := by
  simp only [S4, mul_sum]
/-- trace-type contraction of a table with two matrices -/
def LF (T : ℕ) (C E : S → S → ℝ) : ℝ := S4 fun s1 s2 s3 s4 => (Wt T s1 s2 s3 s4 : ℝ) * (C s1 s2 * E s3 s4)
/-- crossed contraction of a table with one matrix -/
def QF (T : ℕ) (C : S → S → ℝ) : ℝ :=
  S4 fun s1 s2 s3 s4 => (Wt T s1 s2 s3 s4 : ℝ) * (C s1 s3 * C s2 s4 + C s1 s4 * C s2 s3)

lemma cross_form (T : ℕ) (C : S → S → ℝ) :
    S4 (fun x y z w => ((Wt T x z y w : ℝ) + Wt T x z w y) * (C x y * C z w)) = QF T C := by
  have h1 : ∑ x, ∑ y, ∑ z, ∑ w, (Wt T x z y w : ℝ) * (C x y * C z w) =
      ∑ x, ∑ z, ∑ y, ∑ w, (Wt T x z y w : ℝ) * (C x y * C z w) := sum_congr rfl fun x _ => sum_comm
  have h2 : ∑ x, ∑ y, ∑ z, ∑ w, (Wt T x z w y : ℝ) * (C x y * C z w) =
      ∑ x, ∑ z, ∑ w, ∑ y, (Wt T x z w y : ℝ) * (C x y * C z w) := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_comm
  simp only [add_mul, sum_add_distrib, h1, h2, S4, QF, mul_add]

lemma pair_form (T : ℕ) (C : S → S → ℝ) :
    ∑ p : SS, ∑ q : SS, (Mpair T p q : ℝ) * (C p.1 p.2 * C q.1 q.2) = QF T C := by
  rw [← cross_form]
  simp only [Fintype.sum_prod_type, Mpair, Int.cast_add, S4]

lemma posK (C : S → S → ℝ) : 0 ≤ QF TK C := by
  rw [← pair_form]
  refine psd_blocks (Mpair TK) (fun p => cl2 p.1 p.2) 121 25 blk (fun c _ => blk_spec c) (fun p => cl2_lt _ _)
    (fun p q h => ?_) (fun c hc => ?_) fun p => C p.1 p.2
  · have := Wt_off TK _ _ _ _ h; simp only [Mpair]; rw [this.2.1, this.2.2]; rfl
  · rw [repK c hc]; exact elK _ (rp_mem c hc)
lemma posM (C : S → S → ℝ) : 0 ≤ QF TM C := by
  rw [← pair_form]
  refine psd_blocks (Mpair TM) (fun p => cl2 p.1 p.2) 121 25 blk (fun c _ => blk_spec c) (fun p => cl2_lt _ _)
    (fun p q h => ?_) (fun c hc => ?_) fun p => C p.1 p.2
  · have := Wt_off TM _ _ _ _ h; simp only [Mpair]; rw [this.2.1, this.2.2]; rfl
  · rw [repM c hc]; exact elM _ (rp_mem c hc)

lemma posZ (t u : S → S → ℝ) :
    0 ≤ 12 * LF TK t t + 3 * QF TK t + 24 * LF TM u t + 4 * LF TN u u + 4 * QF TN u := by
  have h := psd_blocks Mtr (fun p => cl2 p.2.1 p.2.2) 121 50 blkB (fun c _ => blkB_spec c) (fun p => cl2_lt _ _)
    (fun p q h => ?_) (fun c hc => ?_) fun p => if p.1 then u p.2.1 p.2.2 else t p.2.1 p.2.2
  · convert h using 1
    simp only [← cross_form, LF, S4_add, S4_mul]
    have e (g : Bool × SS → Bool × SS → ℝ) : ∑ p, ∑ q, g p q =
        S4 fun x y z w => g (true, x, y) (true, z, w) + g (true, x, y) (false, z, w)
          + g (false, x, y) (true, z, w) + g (false, x, y) (false, z, w) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, S4, sum_add_distrib]; ring
    rw [e]
    congr 1; funext x y z w
    simp only [Mtr, ite_true, Bool.false_eq_true, ite_false]
    push_cast; ring
  · obtain ⟨b, x, y⟩ := p; obtain ⟨b', z, w⟩ := q
    have k := Wt_off TK _ _ _ _ h; have m := Wt_off TM _ _ _ _ h; have n := Wt_off TN _ _ _ _ h
    simp only at k m n
    cases b <;> cases b' <;> simp [Mtr, k, m, n]
  · rw [repZ c hc]; exact elZ _ (rp_mem c hc)

/-- four times the sum of a crossed form dominates the form of the sum -/
lemma QF_cauchy (T : ℕ) (A B C D : S → S → ℝ) :
    QF T (fun x y => A x y + B x y + C x y + D x y) + QF T (fun x y => A x y - B x y) + QF T (fun x y => A x y - C x y)
     + QF T (fun x y => A x y - D x y) + QF T (fun x y => B x y - C x y) + QF T (fun x y => B x y - D x y)
     + QF T (fun x y => C x y - D x y) = 4 * (QF T A + QF T B + QF T C + QF T D) := by
  simp only [QF, S4_add, S4_mul]
  congr 1; funext a b c d; ring

/-- the reduced form of the functional on a square, written with the slices `C a a'` of the Gram matrix -/
lemma reduce_sq (C : Fin 5 → Fin 5 → S → S → ℝ) (t : S → S → ℝ)
    (ht : t = fun x y => C 1 1 x y + C 2 2 x y + C 3 3 x y + C 4 4 x y) :
    ∑ s1, ∑ s2, ∑ s3, ∑ s4, ∑ a, ∑ a', (mw a a' s1 s2 s3 s4 : ℝ) *
      (8 * (C a a s1 s2 * C a' a' s3 s4 + C a a' s1 s3 * C a a' s2 s4 + C a a' s1 s4 * C a a' s2 s3)) =
    8 * (3 * LF TK t t + 6 * LF TM (C 0 0) t + LF TN (C 0 0) (C 0 0) + QF TN (C 0 0)
      + 6 * (QF TM (C 0 1) + QF TM (C 0 2) + QF TM (C 0 3) + QF TM (C 0 4))
      + 3 * (QF TK (C 1 1) + QF TK (C 2 2) + QF TK (C 3 3) + QF TK (C 4 4))
      + 3 * (QF TK (C 1 2) + QF TK (C 1 3) + QF TK (C 1 4) + QF TK (C 2 1) + QF TK (C 2 3) + QF TK (C 2 4)
        + QF TK (C 3 1) + QF TK (C 3 2) + QF TK (C 3 4) + QF TK (C 4 1) + QF TK (C 4 2) + QF TK (C 4 3))) := by
  subst ht
  simp only [LF, QF, S4_add, S4_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  have e1 : (1 : Fin 5) ≠ 0 := by decide
  have e2 : (2 : Fin 5) ≠ 0 := by decide
  have e3 : (3 : Fin 5) ≠ 0 := by decide
  have e4 : (4 : Fin 5) ≠ 0 := by decide
  simp only [Fin.sum_univ_five, mw, e1, e2, e3, e4, ite_true, ite_false]
  push_cast
  ring

theorem Lf_sq_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Cell → V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) : 0 ≤ Lf w (fun x => B x x ^ 2) := by
  simp only [Lf, D4_sq B hB]
  rw [collapse (fun c1 c2 c3 c4 => 8 * (B (w c1) (w c2) * B (w c3) (w c4) + B (w c1) (w c3) * B (w c2) (w c4)
    + B (w c1) (w c4) * B (w c2) (w c3)))]
  let C : Fin 5 → Fin 5 → S → S → ℝ := fun a a' x y => B (w (a, x)) (w (a', y))
  have h := reduce_sq C _ rfl
  simp only [C] at h
  rw [h]
  have z := posZ (fun x y => C 1 1 x y + C 2 2 x y + C 3 3 x y + C 4 4 x y) (C 0 0)
  have q := QF_cauchy TK (C 1 1) (C 2 2) (C 3 3) (C 4 4)
  simp only [C] at z q
  have p (A : S → S → ℝ) := posK A
  linarith [posM (C 0 1), posM (C 0 2), posM (C 0 3), posM (C 0 4), posK (C 1 2), posK (C 1 3), posK (C 1 4),
    posK (C 2 1), posK (C 2 3), posK (C 2 4), posK (C 3 1), posK (C 3 2), posK (C 3 4), posK (C 4 1), posK (C 4 2),
    posK (C 4 3), posK (fun x y => C 1 1 x y - C 2 2 x y), posK (fun x y => C 1 1 x y - C 3 3 x y),
    posK (fun x y => C 1 1 x y - C 4 4 x y), posK (fun x y => C 2 2 x y - C 3 3 x y),
    posK (fun x y => C 2 2 x y - C 4 4 x y), posK (fun x y => C 3 3 x y - C 4 4 x y)]

#print axioms posK
#print axioms posM
#print axioms posZ
#print axioms Lf_sq_nonneg

end ConvexNonSOS112
