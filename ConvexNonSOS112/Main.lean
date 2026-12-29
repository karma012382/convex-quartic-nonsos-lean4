import ConvexNonSOS112.Blocks
import ConvexNonSOS112.Value
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.SumsOfSquares

/-!
# A convex quartic form in 112 real variables that is not a sum of squares

Let `X` be a real `5 x 5 x 5` array whose slice `a = 0` is zero outside the cells `j < 3, k < 4`. That leaves
`100 + 12 = 112` coordinates. With `P₁, P₂, P₃` the squared norms of the Gram matrices of the three unfoldings and
`T = ∑ x_ajk x_alm x_bjm x_blk`, put `F = 9|X|⁴ - 4(P₁ + P₂ + P₃) + 8T`.

* `convex_nonSOS_112`: `F` is a quartic form, convex on `ℝ¹¹²`, and not a finite sum of squares of real polynomials.
* `convex_nonSOS_ge`: the same in every number of variables `n ≥ 112`.
* `lower112`: `F ≥ 3 |x|⁴`.

Convexity is `CubeConvex.convex_restrict`; the other half is the integer dual of `data/convex112_dual.json`.
No statement about fewer than 112 variables is made here.
-/

set_option linter.style.longLine false
open Finset
namespace ConvexNonSOS112

/-! ## Part H. From arbitrary polynomials to quadratic forms -/
section poly
open MvPolynomial
variable {σ : Type*}

/-- restriction of a polynomial to the line through `x` -/
noncomputable def line (x : σ → ℝ) : MvPolynomial σ ℝ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C fun i => Polynomial.C (x i) * Polynomial.X
lemma line_C (x : σ → ℝ) (a : ℝ) : line x (C a) = Polynomial.C a := by simp [line]
lemma line_X (x : σ → ℝ) (i : σ) : line x (X i) = Polynomial.C (x i) * Polynomial.X := by simp [line]
lemma line_eval (x : σ → ℝ) (t : ℝ) (p : MvPolynomial σ ℝ) : (line x p).eval t = eval (t • x) p := by
  have h : (Polynomial.evalRingHom t).comp (line x) = eval (t • x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [line_C]
    · intro i; simp [line_X]; ring
  exact DFunLike.congr_fun h p

/-- the first three coefficients on a line are a constant, a linear form and a quadratic form -/
lemma jet (p : MvPolynomial σ ℝ) : ∃ (c : ℝ) (u : (σ → ℝ) →ₗ[ℝ] ℝ) (q : QuadraticForm ℝ (σ → ℝ)),
    ∀ x, (line x p).coeff 0 = c ∧ (line x p).coeff 1 = u x ∧ (line x p).coeff 2 = q x := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, fun x => by simp [line_C, Polynomial.coeff_C]⟩
  | add p s hp hs =>
    obtain ⟨a, u, q, h⟩ := hp; obtain ⟨b, v, r, h'⟩ := hs
    exact ⟨a + b, u + v, q + r, fun x => by simp [h x, h' x]⟩
  | mul_X p i hp =>
    obtain ⟨a, u, q, h⟩ := hp
    let z : (σ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    refine ⟨0, a • z, QuadraticMap.linMulLin u z, fun x => ?_⟩
    rw [map_mul, line_X, ← mul_assoc]
    simp only [Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, h x, z,
      LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.linMulLin_apply]
    simp

/-- the leading coefficient of a sum of squares that is a multiple of `t⁴` -/
lemma recover {ι : Type*} [Fintype ι] (p : ι → Polynomial ℝ) (c : ℝ)
    (h : Polynomial.C c * Polynomial.X ^ 4 = ∑ i, p i ^ 2) : c = ∑ i, (p i).coeff 2 ^ 2 := by
  have hh (j : ℕ) : (if j = 4 then c else 0) = ∑ i, (p i ^ 2).coeff j := by
    rw [← Polynomial.finsetSum_coeff, ← h, Polynomial.coeff_C_mul_X_pow]
  have vanish (j : ℕ) (a : ∑ i, (p i).coeff j ^ 2 = 0) (i : ι) : (p i).coeff j = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ((p k).coeff j)).mp a i (mem_univ i))
  have z : ∀ i, (p i).coeff 0 = 0 := by
    apply vanish; simpa [sq] using (hh 0).symm
  have w : ∀ i, (p i).coeff 1 = 0 := by
    apply vanish
    have a : antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
    simpa [sq, Polynomial.coeff_mul, a, z] using (hh 2).symm
  have a : antidiagonal (4 : ℕ) = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  simpa [sq, Polynomial.coeff_mul, a, z, w] using hh 4

/-- If a function that is homogeneous of degree four is a finite sum of squares of real polynomials of any degrees,
then it is a sum of squares of symmetric bilinear forms on the diagonal. -/
theorem to_quadratic (f : (σ → ℝ) → ℝ) (hf : ∀ (t : ℝ) x, f (t • x) = t ^ 4 * f x) {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ ℝ) (h : ∀ x, f x = ∑ i, eval x (p i) ^ 2) :
    ∃ B : ι → (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ, (∀ i x y, B i x y = B i y x) ∧ ∀ x, f x = ∑ i, B i x x ^ 2 := by
  choose c u q hq using fun i => jet (p i)
  refine ⟨fun i => QuadraticMap.associated (q i), fun i x y => ?_, fun x => ?_⟩
  · exact QuadraticMap.associated_isSymm ℝ (q i) x y
  · have e : Polynomial.C (f x) * Polynomial.X ^ 4 = ∑ i, line x (p i) ^ 2 := by
      apply Polynomial.funext; intro t
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, line_eval]
      rw [← h, hf]; ring
    rw [recover _ _ e]
    refine sum_congr rfl fun i _ => ?_
    rw [(hq i x).2.2, QuadraticMap.associated_eq_self_apply]
end poly

/-! ## Part I. The coordinate forms and the polynomial -/
section coords
open MvPolynomial

/-- the coordinate forms: `x_i` at a kept cell, `0` at a deleted one -/
def crd (c : Cell) : (Fin 112 → ℝ) →ₗ[ℝ] ℝ := if c ∈ deleted then 0 else LinearMap.proj (idx c)
/-- the tensor with the given 112 coordinates and zeros at the deleted cells -/
def emb : (Fin 112 → ℝ) →ₗ[ℝ] (Fin 5 → Fin 5 → Fin 5 → ℝ) :=
  LinearMap.pi fun a => LinearMap.pi fun j => LinearMap.pi fun k => crd (a, (j, k))
lemma emb_eq (x : Fin 112 → ℝ) : emb x = ten crd x := rfl
theorem emb_cell (x : Fin 112 → ℝ) (i : Fin 112) : emb x (cell i).1 (cell i).2.1 (cell i).2.2 = x i := by
  change crd (cell i) x = x i
  rw [crd, ite_eq_right (idx_cell i).2, LinearMap.proj_apply, (idx_cell i).1]
theorem emb_deleted (x : Fin 112 → ℝ) (c : Cell) (h : c ∈ deleted) : emb x c.1 c.2.1 c.2.2 = 0 := by
  change crd c x = 0
  rw [crd, ite_eq_left h]; rfl

/-- a tensor of linear polynomials -/
noncomputable def Xp (a j k : Fin 5) : MvPolynomial (Fin 112) ℝ := if (a, (j, k)) ∈ deleted then 0 else X (idx (a, (j, k)))
/-- the quartic `9|X|⁴ - 4(P₁+P₂+P₃) + 8T` in 112 variables -/
noncomputable def poly112 : MvPolynomial (Fin 112) ℝ :=
  C 9 * (∑ x, ∑ y, ∑ z, Xp x y z ^ 2) ^ 2
  - C 4 * ((∑ x, ∑ u, (∑ y, ∑ z, Xp x y z * Xp u y z) ^ 2) + (∑ y, ∑ v, (∑ x, ∑ z, Xp x y z * Xp x v z) ^ 2)
    + (∑ z, ∑ w, (∑ x, ∑ y, Xp x y z * Xp x y w) ^ 2))
  + C 8 * ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, ∑ w, Xp x y z * Xp x v w * Xp u y w * Xp u v z

lemma eval_Xp (x : Fin 112 → ℝ) (a j k : Fin 5) : eval x (Xp a j k) = emb x a j k := by
  change _ = crd (a, (j, k)) x
  unfold Xp crd; split_ifs <;> simp
/-- the real function on 112 variables -/
def F112 (x : Fin 112 → ℝ) : ℝ := CubeConvex.F (emb x)
theorem eval_poly112 (x : Fin 112 → ℝ) : eval x poly112 = F112 x := by
  unfold F112 poly112
  rw [CubeConvex.F_formula]
  simp only [map_add, map_sub, map_mul, map_sum, map_pow, eval_C, eval_Xp]

lemma hom_Xp (a j k : Fin 5) : (Xp a j k).IsHomogeneous 1 := by
  unfold Xp; split_ifs
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _
theorem hom_poly112 : poly112.IsHomogeneous 4 := by
  have h2 (a j k a' j' k' : Fin 5) : (Xp a j k * Xp a' j' k').IsHomogeneous 2 := (hom_Xp a j k).mul (hom_Xp a' j' k')
  have hC (r : ℝ) {p : MvPolynomial (Fin 112) ℝ} (hp : p.IsHomogeneous 4) : (C r * p).IsHomogeneous 4 := by
    simpa using (isHomogeneous_C (Fin 112) r).mul hp
  unfold poly112
  refine IsHomogeneous.add (IsHomogeneous.sub (hC _ ?_) (hC _ (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_))) (hC _ ?_)
  · refine IsHomogeneous.pow (m := 2) (IsHomogeneous.sum _ _ _ fun x _ => IsHomogeneous.sum _ _ _ fun y _ => IsHomogeneous.sum _ _ _ fun z _ => ?_) 2
    exact (hom_Xp x y z).pow 2
  · exact IsHomogeneous.sum _ _ _ fun x _ => IsHomogeneous.sum _ _ _ fun u _ => IsHomogeneous.pow (m := 2)
      (IsHomogeneous.sum _ _ _ fun y _ => IsHomogeneous.sum _ _ _ fun z _ => h2 _ _ _ _ _ _) 2
  · exact IsHomogeneous.sum _ _ _ fun x _ => IsHomogeneous.sum _ _ _ fun u _ => IsHomogeneous.pow (m := 2)
      (IsHomogeneous.sum _ _ _ fun y _ => IsHomogeneous.sum _ _ _ fun z _ => h2 _ _ _ _ _ _) 2
  · exact IsHomogeneous.sum _ _ _ fun x _ => IsHomogeneous.sum _ _ _ fun u _ => IsHomogeneous.pow (m := 2)
      (IsHomogeneous.sum _ _ _ fun y _ => IsHomogeneous.sum _ _ _ fun z _ => h2 _ _ _ _ _ _) 2
  · refine IsHomogeneous.sum _ _ _ fun x _ => IsHomogeneous.sum _ _ _ fun y _ => IsHomogeneous.sum _ _ _ fun z _ =>
      IsHomogeneous.sum _ _ _ fun u _ => IsHomogeneous.sum _ _ _ fun v _ => IsHomogeneous.sum _ _ _ fun w _ => ?_
    rw [mul_assoc]
    exact (h2 _ _ _ _ _ _).mul (h2 _ _ _ _ _ _)

/-- basis vector of a cell, zero when the cell is deleted -/
def bas (c : Cell) : Fin 112 → ℝ := if c ∈ deleted then 0 else Pi.single (idx c) 1
lemma crd_bas (c d : Cell) : crd d (bas c) = if c = d then (kap d : ℝ) else 0 := by
  unfold crd bas; rw [kap_eq]
  by_cases hc : c ∈ deleted <;> by_cases hd : d ∈ deleted
  · simp [hc, hd]
  · simp [hc, hd]; rintro rfl; exact hd hc
  · simp [hc, hd]
  · by_cases h : c = d
    · subst h; simp [hc]
    · have : idx d ≠ idx c := fun e => h (by rw [← cell_idx c hc, ← cell_idx d hd, e])
      simp [hc, hd, h, this]

lemma nsq_emb (x : Fin 112 → ℝ) : CubeConvex.nsq (emb x) = ∑ i, x i ^ 2 := by
  have h : CubeConvex.nsq (emb x) = ∑ c : Cell, (crd c x) ^ 2 := by simp only [Fintype.sum_prod_type]; rfl
  rw [h, ← sum_subset (subset_univ (univ.filter fun c : Cell => c ∉ deleted))]
  · refine (sum_nbij' cell idx (fun i _ => by simpa using (idx_cell i).2) (fun _ _ => mem_univ _)
      (fun i _ => (idx_cell i).1) (fun c hc => cell_idx c (by simpa using hc)) fun i _ => ?_).symm
    rw [show crd (cell i) x = x i from emb_cell x i]
  · intro c _ hc
    have : c ∈ deleted := by simpa using hc
    simp [crd, this]
end coords

/-! ## Part J. The main theorems -/
section main
open MvPolynomial

lemma F112_smul (t : ℝ) (x : Fin 112 → ℝ) : F112 (t • x) = t ^ 4 * F112 x := by
  unfold F112
  rw [map_smul, CubeConvex.F_eq, CubeConvex.F_eq, CubeConvex.nsq_smul, CubeConvex.R_smul]; ring

/-- the dual functional takes the value `24 · (-80072)` on the quartic -/
theorem dual_value : Lf bas F112 = 24 * (-80072) := by
  have h := Lf_F bas crd crd_bas
  rw [gv_sum, value] at h
  have e : F112 = fun x => CubeConvex.F (ten crd x) := rfl
  rw [e, h]; norm_num

/-- convexity on the whole space, from `CubeConvex.convex_restrict` -/
theorem convex112 : ConvexOn ℝ Set.univ (fun x => eval x poly112) := by
  simp only [eval_poly112]
  exact CubeConvex.convex_restrict emb

/-- no representation as a finite sum of squares of real polynomials, of any degrees and any number -/
theorem not_sos112 {ι : Type*} [Fintype ι] (p : ι → MvPolynomial (Fin 112) ℝ)
    (h : ∀ x, eval x poly112 = ∑ i, eval x (p i) ^ 2) : False := by
  obtain ⟨B, hB, hF⟩ := to_quadratic F112 F112_smul p (fun x => by rw [← eval_poly112, h])
  have a : Lf bas F112 = ∑ i, Lf bas fun x => B i x x ^ 2 := by
    rw [← Lf_sum]; congr 1; funext x; exact hF x
  have b : 0 ≤ ∑ i, Lf bas fun x => B i x x ^ 2 := sum_nonneg fun i _ => Lf_sq_nonneg bas (B i) (hB i)
  rw [← a, dual_value] at b
  norm_num at b

theorem poly112_ne_zero : poly112 ≠ 0 := by
  intro h
  exact not_sos112 (fun i : Fin 0 => 0) fun x => by simp [h]

theorem degree112 : poly112.totalDegree = 4 := hom_poly112.totalDegree poly112_ne_zero

/-- the quartic dominates `3 (∑ xᵢ²)²`; in particular it is positive away from the origin -/
theorem lower112 (x : Fin 112 → ℝ) : 3 * (∑ i, x i ^ 2) ^ 2 ≤ eval x poly112 := by
  have k := CubeConvex.key (emb x)
  rw [nsq_emb] at k
  rw [eval_poly112, F112, CubeConvex.F_eq, nsq_emb, CubeConvex.R]
  linarith

/-- the quartic in plain sums, in terms of the array `emb x` -/
theorem formula112 (x : Fin 112 → ℝ) : eval x poly112 = 9 * (∑ i, x i ^ 2) ^ 2
    - 4 * ((∑ a, ∑ b, (∑ j, ∑ k, emb x a j k * emb x b j k) ^ 2) + (∑ j, ∑ l, (∑ a, ∑ k, emb x a j k * emb x a l k) ^ 2)
      + (∑ k, ∑ m, (∑ a, ∑ j, emb x a j k * emb x a j m) ^ 2))
    + 8 * ∑ a, ∑ j, ∑ k, ∑ b, ∑ l, ∑ m, emb x a j k * emb x a l m * emb x b j m * emb x b l k := by
  rw [eval_poly112, F112, ← nsq_emb]; exact CubeConvex.F_formula _

/-- **Main theorem.** An explicit quartic form in 112 real variables that is convex on `ℝ¹¹²` and is not a sum of
squares of real polynomials. No hypotheses. -/
theorem convex_nonSOS_112 :
    poly112.IsHomogeneous 4 ∧ poly112.totalDegree = 4 ∧
    (∀ x, eval x poly112 = F112 x) ∧
    ConvexOn ℝ Set.univ (fun x => eval x poly112) ∧
    ∀ (ι : Type*) [Fintype ι] (p : ι → MvPolynomial (Fin 112) ℝ),
      (∀ x, eval x poly112 = ∑ i, (eval x (p i)) ^ 2) → False :=
  ⟨hom_poly112, degree112, eval_poly112, convex112, fun _ _ p h => not_sos112 p h⟩

theorem not_isSumSq112 : ¬ IsSumSq poly112 := by
  intro h
  have : ∀ P : MvPolynomial (Fin 112) ℝ, IsSumSq P → ∃ (n : ℕ) (q : Fin n → MvPolynomial (Fin 112) ℝ), P = ∑ i, q i ^ 2 := by
    intro P h
    induction h with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨n, q, rfl⟩ := ih
      exact ⟨n + 1, Fin.cons a q, by simp [Fin.sum_univ_succ, sq]⟩
  obtain ⟨n, q, e⟩ := this _ h
  exact not_sos112 q fun x => by rw [e]; simp

/-- the same in every larger number of variables -/
theorem convex_nonSOS_ge (n : ℕ) (hn : 112 ≤ n) : ∃ P : MvPolynomial (Fin n) ℝ,
    P.IsHomogeneous 4 ∧ P.totalDegree = 4 ∧ ConvexOn ℝ Set.univ (fun x => eval x P) ∧
    ∀ (ι : Type*) [Fintype ι] (p : ι → MvPolynomial (Fin n) ℝ),
      (∀ x, eval x P = ∑ i, (eval x (p i)) ^ 2) → False := by
  let f : Fin 112 → Fin n := Fin.castLE hn
  have hf : Function.Injective f := Fin.castLE_injective hn
  have ev (x : Fin n → ℝ) : eval x (rename f poly112) = eval (x ∘ f) poly112 := by rw [eval_rename]
  have hh : (rename f poly112).IsHomogeneous 4 := hom_poly112.rename_isHomogeneous
  have h0 : rename f poly112 ≠ 0 := fun h => poly112_ne_zero (rename_injective f hf (by rw [h, map_zero]))
  refine ⟨rename f poly112, hh, hh.totalDegree h0, ?_, fun ι _ p h => ?_⟩
  · simp only [ev]
    have c := convex112.comp_linearMap (LinearMap.funLeft ℝ ℝ f)
    rw [Set.preimage_univ] at c
    exact c
  · let g : Fin n → MvPolynomial (Fin 112) ℝ := fun j => if h : j.1 < 112 then X ⟨j.1, h⟩ else 0
    refine not_sos112 (fun i => bind₁ g (p i)) fun y => ?_
    have a (q : MvPolynomial (Fin n) ℝ) : eval y (bind₁ g q) = eval (fun j => eval y (g j)) q := by
      rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]; exact aeval_bind₁ _ _ _
    simp only [a]
    rw [← h, ev]
    congr 2; funext i
    simp [g, f]
end main
#print axioms convex_nonSOS_112
#print axioms convex_nonSOS_ge
#print axioms not_isSumSq112
#print axioms cells_partition
#print axioms lower112
#print axioms dual_value
#print axioms formula112
#print axioms emb_cell
#print axioms emb_deleted

end ConvexNonSOS112
