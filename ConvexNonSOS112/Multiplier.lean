import ConvexNonSOS112.Main

/-!
# Multiplier: one factor `∑ xᵢ²` turns the 112-variable quartic into a sum of squares

`poly112` is not a sum of squares, but `(∑ xᵢ²) * poly112` is a sum of squares of cubic forms. The squares come from the
identity behind `CubeConvex.sextic`, stated here as an equality (`sextic_eq`) for tensors of every finite size.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open Finset
namespace CubeSquares
open CubeConvex
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- sum of squares along the first axis -/
def axS (X : ι → κ → μ → ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3 → ι, ∑ y, ∑ z, (∑ p, ∑ q, w p q * half X p q i y z) ^ 2
/-- sum of squares of a combination of the five cubic covariants -/
def cvS (X : ι → κ → μ → ℝ) (a b c d e : ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, (a * cub X 0 0 0 x y z + b * cub X 1 0 0 x y z + c * cub X 0 1 0 x y z
    + d * cub X 0 0 1 x y z + e * cub X 0 1 2 x y z) ^ 2

lemma cvS_eq (X : ι → κ → μ → ℝ) (a b c d e : ℝ) : cvS X a b c d e = a^2 * dot X 0 0 0 0 0 0 + b^2 * dot X 1 0 0 1 0 0
    + c^2 * dot X 0 1 0 0 1 0 + d^2 * dot X 0 0 1 0 0 1 + e^2 * dot X 0 1 2 0 1 2
    + 2*a*b * dot X 0 0 0 1 0 0 + 2*a*c * dot X 0 0 0 0 1 0 + 2*a*d * dot X 0 0 0 0 0 1
    + 2*a*e * dot X 0 0 0 0 1 2 + 2*b*c * dot X 1 0 0 0 1 0 + 2*b*d * dot X 1 0 0 0 0 1
    + 2*b*e * dot X 1 0 0 0 1 2 + 2*c*d * dot X 0 1 0 0 0 1 + 2*c*e * dot X 0 1 0 0 1 2
    + 2*d*e * dot X 0 0 1 0 1 2 := by
  simp only [cvS, dot, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

def w1 : Fin 3 → Fin 3 → ℝ := ![![-2, 0, 1], ![0, 2, -1], ![1, -1, 0]]
def w2 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
def w3 : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, -1], ![-1, 1, 0]]
/-- the three weighted squares of one axis -/
def ax (X : ι → κ → μ → ℝ) : ℝ := 3 * axS X w1 + 4 * axS X w2 + axS X w3

lemma ax_eq (X : ι → κ → μ → ℝ) : ax X = 8 * (3 * dot X 0 1 0 0 0 1 - 3 * dot X 1 0 0 0 1 0 - 3 * dot X 1 0 0 0 0 1
    - 3 * dot X 1 0 0 1 0 0 + 3 * dot X 0 0 0 1 0 0 + 6 * dot X 1 0 0 0 1 2
    - dot X 0 1 0 0 1 2 - dot X 0 0 1 0 1 2 - dot X 0 1 2 0 1 2) := by
  unfold ax axS
  rw [gram_sq, gram_sq, gram_sq]
  simp only [w1, w2, w3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val, zero_mul, mul_zero, add_zero, zero_add, g0000, g0001, g0002, g0010, g0011, g0012, g0020, g0021, g0100, g0101, g0102, g0111, g0112, g0120, g0121, g0200, g0201, g0202, g0210, g0211, g0212, g0220, g0221, g1000, g1001, g1002, g1010, g1011, g1012, g1020, g1021, g1100, g1101, g1102, g1110, g1111, g1112, g1120, g1121, g1200, g1201, g1202, g1210, g1211, g1212, g1220, g1221, g2000, g2001, g2002, g2010, g2011, g2012, g2020, g2021, g2100, g2101, g2102, g2110, g2111, g2112, g2120, g2121]
  ring

/-- the explicit sum of squares, for every finite size -/
theorem sextic_eq (X : ι → κ → μ → ℝ) : 12 * (nsq X * (3 * nsq X ^ 2 - 2 * (P1 X + P2 X + P3 X - 2 * T X))) =
    ax X + ax (sw12 X) + ax (sw13 X) + 4 * cvS X (-3) 2 2 2 (-2) + 8 * cvS X 0 0 0 0 1
      + 4 * (cvS X 0 1 (-1) 0 0 + cvS X 0 1 0 (-1) 0 + cvS X 0 0 1 (-1) 0) := by
  have a1 := ax_eq X
  have a2 := ax_eq (sw12 X)
  simp only [dot12, hperm12] at a2
  rw [dot_comm X 1 0 2 0 1 2, hperm12] at a2
  have a3 := ax_eq (sw13 X)
  simp only [dot13, hperm13] at a3
  rw [dot_comm X 2 1 0 0 1 2, hperm13] at a3
  have n0 := dotN X 0 0 0; have n1 := dotN X 1 0 0; have n2 := dotN X 0 1 0
  have n3 := dotN X 0 0 1; have n4 := dotN X 0 1 2
  rw [inN] at n0; rw [in1] at n1; rw [in2] at n2; rw [in3] at n3; rw [inH] at n4
  have c1 := dot_comm X 1 0 0 0 1 0
  have c2 := dot_comm X 1 0 0 0 0 1
  have c3 := dot_comm X 0 1 0 0 0 1
  rw [a1, a2, a3]
  simp only [cvS_eq]
  linarith [n0, n1, n2, n3, n4, c1, c2, c3]
end CubeSquares

namespace ConvexNonSOS112
open MvPolynomial CubeSquares
abbrev Fn := (Fin 112 → ℝ) → ℝ
/-- a real polynomial function -/
def PF (f : Fn) : Prop := ∃ p : MvPolynomial (Fin 112) ℝ, ∀ x, f x = eval x p
/-- a finite sum of squares of real polynomial functions -/
def SQ (f : Fn) : Prop := ∃ (n : ℕ) (q : Fin n → MvPolynomial (Fin 112) ℝ), ∀ x, f x = ∑ i, eval x (q i) ^ 2

lemma PF.mul {f g : Fn} (hf : PF f) (hg : PF g) : PF fun x => f x * g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun x => by simp [hp x, hq x]⟩
lemma PF.cmul (c : ℝ) {f : Fn} (hf : PF f) : PF fun x => c * f x := by
  obtain ⟨p, hp⟩ := hf; exact ⟨C c * p, fun x => by simp [hp x]⟩
lemma PF.add {f g : Fn} (hf : PF f) (hg : PF g) : PF fun x => f x + g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun x => by simp [hp x, hq x]⟩
lemma PF.sum {ι : Type*} (s : Finset ι) {f : ι → Fn} (h : ∀ i, PF (f i)) : PF fun x => ∑ i ∈ s, f i x := by
  choose p hp using h; exact ⟨∑ i ∈ s, p i, fun x => by simp [hp]⟩
lemma PF.prod {ι : Type*} (s : Finset ι) {f : ι → Fn} (h : ∀ i, PF (f i)) : PF fun x => ∏ i ∈ s, f i x := by
  choose p hp using h; exact ⟨∏ i ∈ s, p i, fun x => by simp [hp]⟩
lemma SQ.of_sq {f : Fn} (h : PF f) : SQ fun x => f x ^ 2 := by
  obtain ⟨p, hp⟩ := h; exact ⟨1, fun _ => p, fun x => by simp [hp x]⟩
lemma SQ.add {f g : Fn} (hf : SQ f) (hg : SQ g) : SQ fun x => f x + g x := by
  obtain ⟨m, p, hp⟩ := hf; obtain ⟨n, q, hq⟩ := hg
  exact ⟨m + n, Fin.append p q, fun x => by simp [Fin.sum_univ_add, hp x, hq x]⟩
lemma SQ.sum {ι : Type*} (s : Finset ι) {f : ι → Fn} (h : ∀ i, SQ (f i)) : SQ fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun x => by simp⟩
  | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih
lemma SQ.cmul {c : ℝ} (hc : 0 ≤ c) {f : Fn} (hf : SQ f) : SQ fun x => c * f x := by
  obtain ⟨n, p, hp⟩ := hf
  exact ⟨n, fun i => C (Real.sqrt c) * p i, fun x => by simp [hp x, mul_pow, Real.sq_sqrt hc, mul_sum]⟩

section family
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] {X : (Fin 112 → ℝ) → ι → κ → μ → ℝ}
  (hX : ∀ a b c, PF fun x => X x a b c)
include hX
lemma SQ_ax : SQ fun x => ax (X x) := by
  have h (w : Fin 3 → Fin 3 → ℝ) : SQ fun x => axS (X x) w :=
    SQ.sum _ fun i => SQ.sum _ fun y => SQ.sum _ fun z => SQ.of_sq <| PF.sum _ fun p => PF.sum _ fun q => PF.cmul _ <|
      PF.sum _ fun u => PF.sum _ fun v => PF.prod _ fun c => hX _ _ _
  exact ((SQ.cmul (by norm_num) (h w1)).add (SQ.cmul (by norm_num) (h w2))).add (h w3)
lemma SQ_cvS (a b c d e : ℝ) : SQ fun x => cvS (X x) a b c d e := by
  have h (p q r : Fin 3) (i : ι) (j : κ) (k : μ) : PF fun x => CubeConvex.cub (X x) p q r i j k :=
    PF.sum _ fun u => PF.sum _ fun v => PF.sum _ fun w => PF.prod _ fun c => hX _ _ _
  exact SQ.sum _ fun i => SQ.sum _ fun j => SQ.sum _ fun k => SQ.of_sq <|
    ((((PF.cmul _ (h _ _ _ _ _ _)).add (PF.cmul _ (h _ _ _ _ _ _))).add (PF.cmul _ (h _ _ _ _ _ _))).add
      (PF.cmul _ (h _ _ _ _ _ _))).add (PF.cmul _ (h _ _ _ _ _ _))
end family

/-- **One multiplier suffices.** `poly112` is not a sum of squares (`not_sos112`), but `(∑ xᵢ²) * poly112` is. -/
theorem multiplier112 : ∃ (n : ℕ) (q : Fin n → MvPolynomial (Fin 112) ℝ), (∑ i, X i ^ 2) * poly112 = ∑ i, q i ^ 2 := by
  have hX (a b c : Fin 5) : PF fun x => emb x a b c := ⟨Xp a b c, fun x => (eval_Xp x a b c).symm⟩
  have n2 : SQ fun x => (∑ i, x i ^ 2) ^ 3 := by
    have hx (i : Fin 112) : PF fun x => x i * ∑ j, x j ^ 2 := ⟨X i * ∑ j, X j ^ 2, fun x => by simp⟩
    have := SQ.sum univ fun i => SQ.of_sq (hx i)
    have e : (fun x : Fin 112 → ℝ => (∑ i, x i ^ 2) ^ 3) = fun x => ∑ i, (x i * ∑ j, x j ^ 2) ^ 2 := by
      funext x; simp only [mul_pow, ← sum_mul]; ring
    rw [e]; exact this
  have big : SQ fun x => 3 * (∑ i, x i ^ 2) ^ 3 + 1 / 6 * (ax (emb x) + ax (CubeConvex.sw12 (emb x)) + ax (CubeConvex.sw13 (emb x))
      + 4 * cvS (emb x) (-3) 2 2 2 (-2) + 8 * cvS (emb x) 0 0 0 0 1
      + 4 * (cvS (emb x) 0 1 (-1) 0 0 + cvS (emb x) 0 1 0 (-1) 0 + cvS (emb x) 0 0 1 (-1) 0)) :=
    (n2.cmul (by norm_num)).add <| SQ.cmul (by norm_num) <|
      ((((SQ_ax hX).add (SQ_ax (X := fun x => CubeConvex.sw12 (emb x)) fun a b c => hX b a c)).add
        (SQ_ax (X := fun x => CubeConvex.sw13 (emb x)) fun a b c => hX c b a)).add ((SQ_cvS hX _ _ _ _ _).cmul (by norm_num))
        |>.add ((SQ_cvS hX _ _ _ _ _).cmul (by norm_num))).add
        ((((SQ_cvS hX _ _ _ _ _).add (SQ_cvS hX _ _ _ _ _)).add (SQ_cvS hX _ _ _ _ _)).cmul (by norm_num))
  obtain ⟨n, q, h⟩ := big
  refine ⟨n, q, MvPolynomial.funext fun x => ?_⟩
  have s := sextic_eq (emb x)
  have hh := h x
  beta_reduce at hh
  rw [← s, nsq_emb] at hh
  simp only [map_mul, map_sum, map_pow, eval_X]
  rw [← hh, eval_poly112, F112, CubeConvex.F_eq, nsq_emb, CubeConvex.R]
  ring
#print axioms multiplier112
#print axioms CubeSquares.sextic_eq
end ConvexNonSOS112
