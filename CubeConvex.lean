import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# A dimension-free sum-of-squares identity for three-axis tensors, and a convex quartic

For a real tensor `X : ι → κ → μ → ℝ` of any finite size let `P₁, P₂, P₃` be the squared norms of the
Gram matrices of the three unfoldings and `T = ∑ x_ijk x_ilm x_njm x_nlk`.

* `sextic` : `0 ≤ |X|² (3|X|⁴ - 2(P₁+P₂+P₃-2T))`, from an explicit list of squares of cubic
  covariants (no singular value decomposition, no diagonalisation).
* `key` : `2(P₁+P₂+P₃-2T) ≤ 3|X|⁴`.
* `R_second` : `P₁+P₂+P₃-2T` is convex (six squares).
* `convex_F` : `9|X|⁴ - 4(P₁+P₂+P₃) + 8T` is convex on all of `ι → κ → μ → ℝ`.

Not proved in this file: that the quartic is not a sum of squares on `5 × 5 × 5` (written proof in the paper)
or on the 112-variable coordinate subspace (proved in `ConvexNonSOS112/Main.lean`).
-/

open Finset
namespace CubeConvex
set_option linter.unusedSimpArgs false
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-! ### part A -/
section
variable {V : Type*} [Fintype V]
/-- Contraction network: vertex `v` carries the tensor `W v`; along the three axes it sits on the
edges labelled `a v`, `b v`, `c v`. -/
def net {n : ℕ} (W : V → ι → κ → μ → ℝ) (a b c : V → Fin n) : ℝ :=
  ∑ i : Fin n → ι, ∑ j : Fin n → κ, ∑ k : Fin n → μ, ∏ v, W v (i (a v)) (j (b v)) (k (c v))

lemma sum_perm {n : ℕ} {α : Type*} [Fintype α] (σ : Equiv.Perm (Fin n)) (f : (Fin n → α) → ℝ) :
    ∑ i : Fin n → α, f (i ∘ σ) = ∑ i, f i :=
  (Equiv.arrowCongr σ.symm (Equiv.refl α)).sum_comp f

lemma net_relabel {n : ℕ} (W : V → ι → κ → μ → ℝ) (a b c : V → Fin n)
    (σ τ ρ : Equiv.Perm (Fin n)) (π : Equiv.Perm V) :
    net (W ∘ π) (σ ∘ a ∘ π) (τ ∘ b ∘ π) (ρ ∘ c ∘ π) = net W a b c := by
  have h (i : Fin n → ι) (j : Fin n → κ) (k : Fin n → μ) :
      ∏ v, (W ∘ π) v (i ((σ ∘ a ∘ π) v)) (j ((τ ∘ b ∘ π) v)) (k ((ρ ∘ c ∘ π) v)) =
      ∏ v, W v ((i ∘ σ) (a v)) ((j ∘ τ) (b v)) ((k ∘ ρ) (c v)) :=
    Equiv.prod_comp π (fun v => W v (i (σ (a v))) (j (τ (b v))) (k (ρ (c v))))
  unfold net
  simp only [h]
  rw [sum_perm σ (fun i => ∑ j : Fin n → κ, ∑ k : Fin n → μ,
    ∏ v, W v (i (a v)) ((j ∘ τ) (b v)) ((k ∘ ρ) (c v)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_perm τ (fun j => ∑ k : Fin n → μ, ∏ v, W v (i (a v)) (j (b v)) ((k ∘ ρ) (c v)))]
  refine sum_congr rfl fun j _ => ?_
  exact sum_perm ρ (fun k => ∏ v, W v (i (a v)) (j (b v)) (k (c v)))

/-- relabelling with witnesses checked by `decide` -/
lemma net_eq {n : ℕ} {W W' : V → ι → κ → μ → ℝ} {a b c a' b' c' : V → Fin n}
    (σ τ ρ : Equiv.Perm (Fin n)) (π : Equiv.Perm V) (hW : W' = W ∘ π)
    (ha : ∀ v, a' v = σ (a (π v))) (hb : ∀ v, b' v = τ (b (π v))) (hc : ∀ v, c' v = ρ (c (π v))) :
    net W' a' b' c' = net W a b c := by
  rw [← net_relabel W a b c σ τ ρ π, hW]
  congr 1 <;> funext v <;> simp [ha, hb, hc]

lemma sum3 {α : Type*} [Fintype α] (f : (Fin 3 → α) → ℝ) :
    ∑ i, f i = ∑ x, ∑ y, ∑ z, f ![x, y, z] := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_unique]
  rfl

lemma sum2 {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ i, f i = ∑ x, ∑ y, f ![x, y] := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_unique]
  rfl

/-- one free axis (three legs), one leg on each of the other axes -/
lemma sq_axis (F : (Fin 3 → ι) → κ → μ → κ → μ → ℝ) (F' : (Fin 3 → ι) → κ → μ → κ → μ → ℝ) :
    ∑ i, ∑ y, ∑ z, (∑ u, ∑ v, F i y z u v) * (∑ u, ∑ v, F' i y z u v) =
    ∑ i, ∑ j : Fin 3 → κ, ∑ k : Fin 3 → μ,
      F i (j 0) (k 0) (j 1) (k 1) * F' i (j 0) (k 0) (j 2) (k 2) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [sum3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine sum_congr rfl fun y _ => ?_
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]

/-- one leg on every axis -/
lemma sq_full (F F' : ι → κ → μ → ι → κ → μ → ℝ) :
    ∑ x, ∑ y, ∑ z, (∑ u, ∑ v, ∑ w, F x y z u v w) * (∑ u, ∑ v, ∑ w, F' x y z u v w) =
    ∑ i : Fin 3 → ι, ∑ j : Fin 3 → κ, ∑ k : Fin 3 → μ,
      F (i 0) (j 0) (k 0) (i 1) (j 1) (k 1) * F' (i 0) (j 0) (k 0) (i 2) (j 2) (k 2) := by
  simp only [sum3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_mul_sum]
  calc _ = ∑ y, ∑ u, ∑ u', ∑ z, ∑ v, ∑ v', ∑ w, ∑ w', F x y z u v w * F' x y z u' v' w' := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
    _ = ∑ u, ∑ u', ∑ y, ∑ z, ∑ v, ∑ v', ∑ w, ∑ w', F x y z u v w * F' x y z u' v' w' := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm]
end

/-! ### part B -/
/-- product of three copies of `X`: the axis legs `i` are free, `y` sits on copy `p`, `z` on copy `q` -/
def half (X : ι → κ → μ → ℝ) (p q : Fin 3) (i : Fin 3 → ι) (y : κ) (z : μ) : ℝ :=
  ∑ u, ∑ v, ∏ c : Fin 3, X (i c) (if c = p then y else u) (if c = q then z else v)
/-- cubic covariants: one leg per axis, on the copies `p`, `q`, `r` -/
def cub (X : ι → κ → μ → ℝ) (p q r : Fin 3) (x : ι) (y : κ) (z : μ) : ℝ :=
  ∑ u, ∑ v, ∑ w, ∏ c : Fin 3, X (if c = p then x else u) (if c = q then y else v) (if c = r then z else w)
def gr (X : ι → κ → μ → ℝ) (p q p' q' : Fin 3) : ℝ :=
  ∑ i, ∑ y, ∑ z, half X p q i y z * half X p' q' i y z
def dot (X : ι → κ → μ → ℝ) (p q r p' q' r' : Fin 3) : ℝ :=
  ∑ x, ∑ y, ∑ z, cub X p q r x y z * cub X p' q' r' x y z
def lab (p p' : Fin 3) : Fin 3 ⊕ Fin 3 → Fin 3 :=
  Sum.elim (fun c => if c = p then 0 else 1) (fun c => if c = p' then 0 else 2)

lemma gr_net (X : ι → κ → μ → ℝ) (p q p' q' : Fin 3) :
    gr X p q p' q' = net (fun _ => X) (Sum.elim id id) (lab p p') (lab q q') := by
  unfold gr half
  rw [sq_axis (fun i y z u v => ∏ c : Fin 3, X (i c) (if c = p then y else u) (if c = q then z else v))
    (fun i y z u v => ∏ c : Fin 3, X (i c) (if c = p' then y else u) (if c = q' then z else v))]
  simp only [net, lab, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, id, apply_ite]
lemma dot_net (X : ι → κ → μ → ℝ) (p q r p' q' r' : Fin 3) :
    dot X p q r p' q' r' = net (fun _ => X) (lab p p') (lab q q') (lab r r') := by
  unfold dot cub
  rw [sq_full (fun x y z u v w => ∏ c : Fin 3, X (if c = p then x else u) (if c = q then y else v) (if c = r then z else w))
    (fun x y z u v w => ∏ c : Fin 3, X (if c = p' then x else u) (if c = q' then y else v) (if c = r' then z else w))]
  simp only [net, lab, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, apply_ite]

section
variable (X : ι → κ → μ → ℝ)
lemma g0000 : gr X 0 0 0 0 = dot X 0 0 0 1 0 0 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (Equiv.swap 0 1) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 1, .inl 0, .inr 0] ![.inl 2, .inr 1, .inr 2], Sum.elim ![.inl 1, .inl 0, .inr 0] ![.inl 2, .inr 1, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0001 : gr X 0 0 0 1 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (Equiv.swap 0 2) (1)
    ⟨Sum.elim ![.inr 1, .inl 2, .inl 1] ![.inr 2, .inl 0, .inr 0], Sum.elim ![.inr 1, .inl 2, .inl 1] ![.inr 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0002 : gr X 0 0 0 2 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (Equiv.swap 0 2) (1)
    ⟨Sum.elim ![.inr 1, .inl 1, .inl 2] ![.inr 2, .inr 0, .inl 0], Sum.elim ![.inr 2, .inl 1, .inl 2] ![.inr 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0010 : gr X 0 0 1 0 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inr 1, .inl 2, .inl 1] ![.inr 2, .inl 0, .inr 0], Sum.elim ![.inr 1, .inl 2, .inl 1] ![.inr 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0011 : gr X 0 0 1 1 = dot X 1 0 0 1 0 0 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (Equiv.swap 1 2) (Equiv.swap 1 2)
    ⟨Sum.elim ![.inl 0, .inr 2, .inr 1] ![.inl 2, .inr 0, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inr 1, .inl 2, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0012 : gr X 0 0 1 2 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inr 1, .inl 2, .inl 1] ![.inr 2, .inl 0, .inr 0], Sum.elim ![.inr 1, .inl 2, .inl 1] ![.inr 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0020 : gr X 0 0 2 0 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inr 1, .inl 1, .inl 2] ![.inr 2, .inr 0, .inl 0], Sum.elim ![.inr 2, .inl 1, .inl 2] ![.inr 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0021 : gr X 0 0 2 1 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inr 1, .inl 1, .inl 2] ![.inr 2, .inr 0, .inl 0], Sum.elim ![.inr 2, .inl 1, .inl 2] ![.inr 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0100 : gr X 0 1 0 0 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (finRotate 3) (finRotate 3)
    ⟨Sum.elim ![.inr 1, .inr 0, .inl 0] ![.inr 2, .inl 1, .inl 2], Sum.elim ![.inl 2, .inr 1, .inr 2] ![.inl 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0101 : gr X 0 1 0 1 = dot X 0 1 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inr 1, .inl 2, .inl 0] ![.inr 2, .inl 1, .inr 0], Sum.elim ![.inl 2, .inr 1, .inl 1] ![.inr 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0102 : gr X 0 1 0 2 = dot X 0 0 1 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) ((finRotate 3)⁻¹) (finRotate 3)
    ⟨Sum.elim ![.inl 1, .inr 0, .inr 2] ![.inl 2, .inl 0, .inr 1], Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inl 1, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0111 : gr X 0 1 1 1 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (Equiv.swap 1 2) (finRotate 3)
    ⟨Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0112 : gr X 0 1 1 2 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) ((finRotate 3)⁻¹) (finRotate 3)
    ⟨Sum.elim ![.inl 2, .inr 0, .inr 2] ![.inl 1, .inl 0, .inr 1], Sum.elim ![.inr 1, .inr 0, .inl 0] ![.inl 1, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0120 : gr X 0 1 2 0 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 0, .inr 1, .inl 1] ![.inr 0, .inr 2, .inl 2], Sum.elim ![.inl 0, .inl 2, .inr 2] ![.inr 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0121 : gr X 0 1 2 1 = dot X 0 1 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inr 0, .inl 1, .inr 1] ![.inl 0, .inl 2, .inr 2], Sum.elim ![.inr 0, .inl 1, .inr 1] ![.inl 0, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0200 : gr X 0 2 0 0 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (finRotate 3) (finRotate 3)
    ⟨Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inr 2, .inl 2, .inl 1], Sum.elim ![.inl 1, .inr 2, .inr 1] ![.inl 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0201 : gr X 0 2 0 1 = dot X 0 0 1 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) ((finRotate 3)⁻¹) (finRotate 3)
    ⟨Sum.elim ![.inl 1, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 0], Sum.elim ![.inr 2, .inl 0, .inr 0] ![.inl 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0202 : gr X 0 2 0 2 = dot X 0 1 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inr 1, .inl 0, .inl 2] ![.inr 2, .inr 0, .inl 1], Sum.elim ![.inl 1, .inr 2, .inl 2] ![.inr 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0210 : gr X 0 2 1 0 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 0, .inl 1, .inr 1] ![.inr 0, .inl 2, .inr 2], Sum.elim ![.inl 0, .inl 1, .inr 1] ![.inr 0, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0211 : gr X 0 2 1 1 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (Equiv.swap 1 2) (finRotate 3)
    ⟨Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0212 : gr X 0 2 1 2 = dot X 0 1 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inr 0, .inr 1, .inl 1] ![.inl 0, .inr 2, .inl 2], Sum.elim ![.inr 0, .inl 2, .inr 2] ![.inl 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0220 : gr X 0 2 2 0 = gr X 0 1 1 0 := by
  rw [gr_net, gr_net]
  exact net_eq (Equiv.swap 1 2) (1) (1)
    ⟨Sum.elim ![.inl 0, .inl 2, .inl 1] ![.inr 0, .inr 2, .inr 1], Sum.elim ![.inl 0, .inl 2, .inl 1] ![.inr 0, .inr 2, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g0221 : gr X 0 2 2 1 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) ((finRotate 3)⁻¹) (finRotate 3)
    ⟨Sum.elim ![.inl 2, .inr 2, .inr 0] ![.inl 1, .inr 1, .inl 0], Sum.elim ![.inr 2, .inr 0, .inl 0] ![.inl 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1000 : gr X 1 0 0 0 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (finRotate 3) (finRotate 3)
    ⟨Sum.elim ![.inr 1, .inr 0, .inl 0] ![.inr 2, .inl 1, .inl 2], Sum.elim ![.inl 2, .inr 1, .inr 2] ![.inl 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1001 : gr X 1 0 0 1 = gr X 0 1 1 0 := by
  rw [gr_net, gr_net]
  exact net_eq (Equiv.swap 1 2) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 0, .inr 2, .inr 1] ![.inr 0, .inl 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 1] ![.inr 0, .inl 2, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1002 : gr X 1 0 0 2 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 1], Sum.elim ![.inl 0, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1010 : gr X 1 0 1 0 = dot X 0 1 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 1, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 0], Sum.elim ![.inr 2, .inl 0, .inr 0] ![.inl 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1011 : gr X 1 0 1 1 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) (Equiv.swap 1 2)
    ⟨Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1012 : gr X 1 0 1 2 = dot X 0 0 1 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (1) ((finRotate 3)⁻¹) (finRotate 3)
    ⟨Sum.elim ![.inr 0, .inl 1, .inr 2] ![.inl 0, .inl 2, .inr 1], Sum.elim ![.inr 0, .inl 1, .inr 1] ![.inl 0, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1020 : gr X 1 0 2 0 = dot X 0 1 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 1, .inr 0, .inr 1] ![.inl 2, .inl 0, .inr 2], Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inl 1, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1021 : gr X 1 0 2 1 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 1, .inr 0, .inr 1] ![.inl 2, .inl 0, .inr 2], Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inl 1, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1100 : gr X 1 1 0 0 = dot X 1 0 0 1 0 0 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (Equiv.swap 0 1) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inl 1, .inr 0] ![.inl 2, .inr 1, .inr 2], Sum.elim ![.inl 0, .inl 1, .inr 0] ![.inl 2, .inr 1, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1101 : gr X 1 1 0 1 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 1, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 0], Sum.elim ![.inr 2, .inl 0, .inl 2] ![.inr 0, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1102 : gr X 1 1 0 2 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (1)
    ⟨Sum.elim ![.inl 1, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 0], Sum.elim ![.inr 2, .inl 0, .inl 2] ![.inr 0, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1110 : gr X 1 1 1 0 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 1, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 0], Sum.elim ![.inr 2, .inl 0, .inl 2] ![.inr 0, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1111 : gr X 1 1 1 1 = dot X 0 0 0 1 0 0 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (Equiv.swap 0 1) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inl 1, .inr 0] ![.inr 1, .inl 2, .inr 2], Sum.elim ![.inl 0, .inl 1, .inr 1] ![.inl 2, .inr 0, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1112 : gr X 1 1 1 2 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (1)
    ⟨Sum.elim ![.inl 1, .inr 1, .inl 2] ![.inr 0, .inr 2, .inl 0], Sum.elim ![.inr 2, .inl 0, .inl 2] ![.inr 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1120 : gr X 1 1 2 0 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 1, .inr 1, .inl 2] ![.inr 0, .inr 2, .inl 0], Sum.elim ![.inr 2, .inl 0, .inl 2] ![.inr 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1121 : gr X 1 1 2 1 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 1, .inr 1, .inl 2] ![.inr 0, .inr 2, .inl 0], Sum.elim ![.inr 2, .inl 0, .inl 2] ![.inr 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1200 : gr X 1 2 0 0 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (finRotate 3) (finRotate 3) (Equiv.swap 1 2)
    ⟨Sum.elim ![.inr 1, .inr 0, .inl 0] ![.inr 2, .inl 1, .inl 2], Sum.elim ![.inl 2, .inr 1, .inr 2] ![.inl 1, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1201 : gr X 1 2 0 1 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 1, .inl 0, .inr 1] ![.inl 2, .inr 0, .inr 2], Sum.elim ![.inl 1, .inl 0, .inr 0] ![.inr 1, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1202 : gr X 1 2 0 2 = dot X 0 1 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 1], Sum.elim ![.inl 0, .inr 2, .inl 2] ![.inr 0, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1210 : gr X 1 2 1 0 = dot X 0 0 1 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 0, .inl 2, .inr 1] ![.inr 0, .inl 1, .inr 2], Sum.elim ![.inl 0, .inr 1, .inl 1] ![.inr 0, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1211 : gr X 1 2 1 1 = dot X 1 0 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) (finRotate 3)
    ⟨Sum.elim ![.inl 0, .inr 1, .inr 0] ![.inl 2, .inr 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1212 : gr X 1 2 1 2 = dot X 0 1 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inr 1, .inl 2] ![.inr 0, .inr 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inl 2] ![.inr 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1220 : gr X 1 2 2 0 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 2, .inr 2, .inl 0] ![.inl 1, .inr 1, .inr 0], Sum.elim ![.inl 2, .inr 0, .inl 0] ![.inr 2, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g1221 : gr X 1 2 2 1 = gr X 0 1 1 0 := by
  rw [gr_net, gr_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 0, .inl 2, .inr 1] ![.inr 0, .inr 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inl 1] ![.inr 0, .inl 2, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2000 : gr X 2 0 0 0 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (finRotate 3) (finRotate 3)
    ⟨Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inr 2, .inl 2, .inl 1], Sum.elim ![.inl 1, .inr 2, .inr 1] ![.inl 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2001 : gr X 2 0 0 1 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inl 2, .inr 2] ![.inr 0, .inl 1, .inr 1], Sum.elim ![.inl 0, .inr 1, .inl 1] ![.inr 0, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2002 : gr X 2 0 0 2 = gr X 0 1 1 0 := by
  rw [gr_net, gr_net]
  exact net_eq (1) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 0, .inr 1, .inr 2] ![.inr 0, .inl 1, .inl 2], Sum.elim ![.inl 0, .inr 1, .inr 2] ![.inr 0, .inl 1, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2010 : gr X 2 0 1 0 = dot X 0 1 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 1, .inr 1, .inr 0] ![.inl 2, .inr 2, .inl 0], Sum.elim ![.inr 2, .inl 0, .inr 0] ![.inl 2, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2011 : gr X 2 0 1 1 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) (Equiv.swap 1 2)
    ⟨Sum.elim ![.inl 0, .inr 1, .inr 0] ![.inl 2, .inr 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2012 : gr X 2 0 1 2 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 1, .inr 1, .inr 0] ![.inl 2, .inr 2, .inl 0], Sum.elim ![.inr 2, .inl 0, .inr 0] ![.inl 2, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2020 : gr X 2 0 2 0 = dot X 0 1 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (finRotate 3) ((finRotate 3)⁻¹)
    ⟨Sum.elim ![.inl 1, .inr 0, .inr 2] ![.inl 2, .inl 0, .inr 1], Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inl 1, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2021 : gr X 2 0 2 1 = dot X 0 0 1 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) ((finRotate 3)⁻¹) (finRotate 3)
    ⟨Sum.elim ![.inr 0, .inr 2, .inl 1] ![.inl 0, .inr 1, .inl 2], Sum.elim ![.inr 0, .inl 2, .inr 2] ![.inl 0, .inr 1, .inl 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2100 : gr X 2 1 0 0 = dot X 1 0 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 2) (finRotate 3) (Equiv.swap 1 2)
    ⟨Sum.elim ![.inr 1, .inl 0, .inr 0] ![.inr 2, .inl 2, .inl 1], Sum.elim ![.inl 1, .inr 2, .inr 1] ![.inl 2, .inl 0, .inr 0], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2101 : gr X 2 1 0 1 = dot X 0 1 0 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inl 2, .inr 2] ![.inr 0, .inl 1, .inr 1], Sum.elim ![.inl 0, .inr 1, .inl 1] ![.inr 0, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2102 : gr X 2 1 0 2 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 1, .inr 1, .inl 0] ![.inl 2, .inr 2, .inr 0], Sum.elim ![.inl 2, .inl 0, .inr 0] ![.inr 2, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2110 : gr X 2 1 1 0 = dot X 0 1 2 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 0 1) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 2, .inl 0, .inr 2] ![.inl 1, .inr 0, .inr 1], Sum.elim ![.inl 1, .inr 0, .inl 0] ![.inr 1, .inr 2, .inl 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2111 : gr X 2 1 1 1 = dot X 1 0 0 0 1 0 := by
  rw [gr_net, dot_net]
  exact net_eq ((finRotate 3)⁻¹) (finRotate 3) (finRotate 3)
    ⟨Sum.elim ![.inl 0, .inr 1, .inr 0] ![.inl 2, .inr 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inr 0] ![.inl 2, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2112 : gr X 2 1 1 2 = gr X 0 1 1 0 := by
  rw [gr_net, gr_net]
  exact net_eq (1) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 0, .inr 1, .inl 2] ![.inr 0, .inl 1, .inr 2], Sum.elim ![.inl 0, .inr 1, .inl 2] ![.inr 0, .inl 1, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2120 : gr X 2 1 2 0 = dot X 0 0 1 0 1 2 := by
  rw [gr_net, dot_net]
  exact net_eq (Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 0 2)
    ⟨Sum.elim ![.inl 0, .inr 1, .inl 2] ![.inr 0, .inr 2, .inl 1], Sum.elim ![.inl 0, .inr 2, .inl 2] ![.inr 0, .inl 1, .inr 1], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
lemma g2121 : gr X 2 1 2 1 = dot X 0 1 0 0 0 1 := by
  rw [gr_net, dot_net]
  exact net_eq (1) (Equiv.swap 0 2) (Equiv.swap 0 1)
    ⟨Sum.elim ![.inl 0, .inl 2, .inr 1] ![.inr 0, .inl 1, .inr 2], Sum.elim ![.inl 0, .inr 1, .inl 1] ![.inr 0, .inl 2, .inr 2], by decide, by decide⟩ rfl (by decide) (by decide) (by decide)


end

/-! ### part C -/
section
variable (X : ι → κ → μ → ℝ)
lemma gr_comm (p q p' q' : Fin 3) : gr X p q p' q' = gr X p' q' p q := by
  unfold gr; simp only [mul_comm]
lemma dot_comm (p q r p' q' r' : Fin 3) : dot X p q r p' q' r' = dot X p' q' r' p q r := by
  unfold dot; simp only [mul_comm]

/-- Gram expansion of a weighted square -/
lemma gram_sq (w : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ y, ∑ z, (∑ p, ∑ q, w p q * half X p q i y z) ^ 2 =
    ∑ p, ∑ q, ∑ p', ∑ q', w p q * w p' q' * gr X p q p' q' := by
  have h (i : Fin 3 → ι) (y : κ) (z : μ) : (∑ p, ∑ q, w p q * half X p q i y z) ^ 2 =
      ∑ p, ∑ q, ∑ p', ∑ q', w p q * w p' q' * (half X p q i y z * half X p' q' i y z) := by
    simp only [Fin.sum_univ_three]; ring
  simp only [h, gr, mul_sum]
  simp only [Fin.sum_univ_three, sum_add_distrib]

lemma gram_pos (w : Fin 3 → Fin 3 → ℝ) :
    0 ≤ ∑ p, ∑ q, ∑ p', ∑ q', w p q * w p' q' * gr X p q p' q' := by
  rw [← gram_sq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- the three antisymmetrised squares along the first axis -/
theorem axis1 : 0 ≤ 3 * dot X 0 1 0 0 0 1 - 3 * dot X 1 0 0 0 1 0 - 3 * dot X 1 0 0 0 0 1
    - 3 * dot X 1 0 0 1 0 0 + 3 * dot X 0 0 0 1 0 0 + 6 * dot X 1 0 0 0 1 2
    - dot X 0 1 0 0 1 2 - dot X 0 0 1 0 1 2 - dot X 0 1 2 0 1 2 := by
  have a := gram_pos X ![![-2, 0, 1], ![0, 2, -1], ![1, -1, 0]]
  have b := gram_pos X ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  have c := gram_pos X ![![0, 0, 1], ![0, 0, -1], ![-1, 1, 0]]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val, zero_mul, mul_zero, add_zero, zero_add, g0000, g0001, g0002, g0010, g0011, g0012, g0020, g0021, g0100, g0101, g0102, g0111, g0112, g0120, g0121, g0200, g0201, g0202, g0210, g0211, g0212, g0220, g0221, g1000, g1001, g1002, g1010, g1011, g1012, g1020, g1021, g1100, g1101, g1102, g1110, g1111, g1112, g1120, g1121, g1200, g1201, g1202, g1210, g1211, g1212, g1220, g1221, g2000, g2001, g2002, g2010, g2011, g2012, g2020, g2021, g2100, g2101, g2102, g2110, g2111, g2112, g2120, g2121] at a b c
  linarith
end

/-! ### part D -/
/-- squared Euclidean norm -/
def nsq (X : ι → κ → μ → ℝ) : ℝ := ∑ x, ∑ y, ∑ z, X x y z ^ 2
/-- squared norm of the Gram matrix of the first unfolding -/
def P1 (X : ι → κ → μ → ℝ) : ℝ := ∑ x, ∑ u, (∑ y, ∑ z, X x y z * X u y z) ^ 2
def P2 (X : ι → κ → μ → ℝ) : ℝ := ∑ y, ∑ v, (∑ x, ∑ z, X x y z * X x v z) ^ 2
def P3 (X : ι → κ → μ → ℝ) : ℝ := ∑ z, ∑ w, (∑ x, ∑ y, X x y z * X x y w) ^ 2
def T (X : ι → κ → μ → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, ∑ w, X x y z * X x v w * X u y w * X u v z

def sw12 (X : ι → κ → μ → ℝ) : κ → ι → μ → ℝ := fun y x z => X x y z
def sw13 (X : ι → κ → μ → ℝ) : μ → κ → ι → ℝ := fun z y x => X x y z

section
variable (X : ι → κ → μ → ℝ)

lemma cub_perm (σ : Equiv.Perm (Fin 3)) (p q r : Fin 3) (x : ι) (y : κ) (z : μ) :
    cub X (σ p) (σ q) (σ r) x y z = cub X p q r x y z := by
  unfold cub
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [← Equiv.prod_comp σ]
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma cub12 (p q r : Fin 3) (x : ι) (y : κ) (z : μ) :
    cub (sw12 X) q p r y x z = cub X p q r x y z := by
  unfold cub; rw [sum_comm]; rfl
lemma cub13 (p q r : Fin 3) (x : ι) (y : κ) (z : μ) :
    cub (sw13 X) r q p z y x = cub X p q r x y z := by
  unfold cub sw13
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset μ)) (t := (univ : Finset ι))]
  rw [sum_comm]
lemma dot12 (p q r p' q' r' : Fin 3) :
    dot (sw12 X) q p r q' p' r' = dot X p q r p' q' r' := by
  unfold dot; simp only [cub12]; rw [sum_comm]
lemma dot13 (p q r p' q' r' : Fin 3) :
    dot (sw13 X) r q p r' q' p' = dot X p q r p' q' r' := by
  unfold dot; simp only [cub13]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset μ)) (t := (univ : Finset ι))]
  rw [sum_comm]
lemma hperm12 (p q r : Fin 3) : dot X p q r 1 0 2 = dot X p q r 0 1 2 := by
  unfold dot
  have h := cub_perm X (Equiv.swap 0 1) 0 1 2
  rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
    show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide] at h
  simp only [h]
lemma hperm13 (p q r : Fin 3) : dot X p q r 2 1 0 = dot X p q r 0 1 2 := by
  unfold dot
  have h := cub_perm X (Equiv.swap 0 2) 0 1 2
  rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide] at h
  simp only [h]

theorem axis2 : 0 ≤ 3 * dot X 1 0 0 0 0 1 - 3 * dot X 0 1 0 1 0 0 - 3 * dot X 0 1 0 0 0 1
    - 3 * dot X 0 1 0 0 1 0 + 3 * dot X 0 0 0 0 1 0 + 6 * dot X 0 1 0 0 1 2
    - dot X 1 0 0 0 1 2 - dot X 0 0 1 0 1 2 - dot X 0 1 2 0 1 2 := by
  have h := axis1 (sw12 X)
  simp only [dot12, hperm12] at h
  rwa [dot_comm X 1 0 2 0 1 2, hperm12] at h
theorem axis3 : 0 ≤ 3 * dot X 0 1 0 1 0 0 - 3 * dot X 0 0 1 0 1 0 - 3 * dot X 0 0 1 1 0 0
    - 3 * dot X 0 0 1 0 0 1 + 3 * dot X 0 0 0 0 0 1 + 6 * dot X 0 0 1 0 1 2
    - dot X 0 1 0 0 1 2 - dot X 1 0 0 0 1 2 - dot X 0 1 2 0 1 2 := by
  have h := axis1 (sw13 X)
  simp only [dot13, hperm13] at h
  rwa [dot_comm X 2 1 0 0 1 2, hperm13] at h

/-- squares of linear combinations of the five covariants -/
lemma cov_pos (a b c d e : ℝ) : 0 ≤ a^2 * dot X 0 0 0 0 0 0 + b^2 * dot X 1 0 0 1 0 0
    + c^2 * dot X 0 1 0 0 1 0 + d^2 * dot X 0 0 1 0 0 1 + e^2 * dot X 0 1 2 0 1 2
    + 2*a*b * dot X 0 0 0 1 0 0 + 2*a*c * dot X 0 0 0 0 1 0 + 2*a*d * dot X 0 0 0 0 0 1
    + 2*a*e * dot X 0 0 0 0 1 2 + 2*b*c * dot X 1 0 0 0 1 0 + 2*b*d * dot X 1 0 0 0 0 1
    + 2*b*e * dot X 1 0 0 0 1 2 + 2*c*d * dot X 0 1 0 0 0 1 + 2*c*e * dot X 0 1 0 0 1 2
    + 2*d*e * dot X 0 0 1 0 1 2 := by
  have h : 0 ≤ ∑ x, ∑ y, ∑ z, (a * cub X 0 0 0 x y z + b * cub X 1 0 0 x y z + c * cub X 0 1 0 x y z
      + d * cub X 0 0 1 x y z + e * cub X 0 1 2 x y z) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine h.trans_eq ?_
  simp only [dot, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

lemma cubN (x : ι) (y : κ) (z : μ) : cub X 0 0 0 x y z = nsq X * X x y z := by
  unfold cub nsq
  simp only [sum_mul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  simp [Fin.prod_univ_three]; ring
lemma dotN (p q r : Fin 3) :
    dot X 0 0 0 p q r = nsq X * ∑ x, ∑ y, ∑ z, X x y z * cub X p q r x y z := by
  simp only [dot, cubN, mul_sum, mul_assoc]
lemma inN : ∑ x, ∑ y, ∑ z, X x y z * cub X 0 0 0 x y z = nsq X ^ 2 := by
  have h : ∀ x y z, X x y z * cub X 0 0 0 x y z = nsq X * X x y z ^ 2 := by
    intro x y z; rw [cubN]; ring
  simp only [h, ← mul_sum]
  rw [sq]; rfl
lemma in1 : ∑ x, ∑ y, ∑ z, X x y z * cub X 1 0 0 x y z = P1 X := by
  unfold cub P1
  refine sum_congr rfl fun x _ => ?_
  simp only [sq, sum_mul, mul_sum]
  calc _ = ∑ y, ∑ u, ∑ z, ∑ v, ∑ w, X x y z * X u y z * (X x v w * X u v w) := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        simp [Fin.prod_univ_three]; ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
          sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        ring
lemma in2 : ∑ x, ∑ y, ∑ z, X x y z * cub X 0 1 0 x y z = P2 X := by
  have h := in1 (sw12 X)
  simp only [cub12] at h
  rw [sum_comm]; exact h
lemma in3 : ∑ x, ∑ y, ∑ z, X x y z * cub X 0 0 1 x y z = P3 X := by
  have h := in1 (sw13 X)
  simp only [cub13] at h
  have h2 : P1 (sw13 X) = P3 X := by
    unfold P1 P3 sw13
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    rw [sum_comm]
  rw [← h2, ← h, sum_comm]
  simp_rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset μ))]
  rw [sum_comm]; rfl
lemma inH : ∑ x, ∑ y, ∑ z, X x y z * cub X 0 1 2 x y z = T X := by
  unfold cub T
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  simp [Fin.prod_univ_three]; ring

/-- The dimension-free sum-of-squares identity in inequality form. -/
theorem sextic : 0 ≤ nsq X * (3 * nsq X ^ 2 - 2 * (P1 X + P2 X + P3 X - 2 * T X)) := by
  have a1 := axis1 X
  have a2 := axis2 X
  have a3 := axis3 X
  have s := cov_pos X (-3) 2 2 2 (-2)
  have h := cov_pos X 0 0 0 0 1
  have d1 := cov_pos X 0 1 (-1) 0 0
  have dd2 := cov_pos X 0 1 0 (-1) 0
  have d3 := cov_pos X 0 0 1 (-1) 0
  have n0 := dotN X 0 0 0; have n1 := dotN X 1 0 0; have n2 := dotN X 0 1 0
  have n3 := dotN X 0 0 1; have n4 := dotN X 0 1 2
  rw [inN] at n0; rw [in1] at n1; rw [in2] at n2; rw [in3] at n3; rw [inH] at n4
  have c1 := dot_comm X 1 0 0 0 1 0
  have c2 := dot_comm X 1 0 0 0 0 1
  have c3 := dot_comm X 0 1 0 0 0 1
  nlinarith [a1, a2, a3, s, h, d1, dd2, d3, n0, n1, n2, n3, n4, c1, c2, c3]

lemma zero_of_nsq (h : nsq X = 0) : ∀ x y z, X x y z = 0 := by
  intro x y z
  have h1 := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
    sq_nonneg (X x y z))).1 h x (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg (fun y _ => sum_nonneg fun z _ => sq_nonneg (X x y z))).1 h1 y (mem_univ _)
  have h3 := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (X x y z))).1 h2 z (mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 h3

/-- `2 (P₁ + P₂ + P₃ - 2T) ≤ 3 |X|⁴` for real tensors of every finite size; no singular values. -/
theorem key : 2 * (P1 X + P2 X + P3 X - 2 * T X) ≤ 3 * nsq X ^ 2 := by
  have h0 : 0 ≤ nsq X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.eq_or_lt with h | h
  · have z := zero_of_nsq X h.symm
    simp [P1, P2, P3, T, nsq, z]
  · have s := sextic X
    have := nonneg_of_mul_nonneg_right s h
    linarith
end

/-! ### part E -/
/-! ## The quartics as networks with four vertices -/
abbrev e1 : Fin 4 → Fin 2 := ![0, 0, 1, 1]
abbrev eK : Fin 4 → Fin 2 := ![0, 1, 0, 1]
abbrev eS : Fin 4 → Fin 2 := ![0, 1, 1, 0]
def q4 (X : ι → κ → μ → ℝ) (a b c : Fin 4 → Fin 2) : ℝ := net (fun _ => X) a b c
/-- mixed network: vertices 0,1 carry `U`, vertices 2,3 carry `V` -/
def mix (U V : ι → κ → μ → ℝ) (a b c : Fin 4 → Fin 2) : ℝ := net ![U, U, V, V] a b c

section
variable (X : ι → κ → μ → ℝ)
lemma nsq_net : nsq X ^ 2 = q4 X e1 e1 e1 := by
  unfold q4 net nsq
  simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring
lemma P1_net : P1 X = q4 X eK e1 e1 := by
  unfold q4 net P1
  simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring
lemma P2_net : P2 X = q4 X e1 eK e1 := by
  unfold q4 net P2
  simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  let f (p : κ × κ) (r : ι × ι) : ℝ := ∑ z, ∑ w, X r.1 p.1 z * X r.1 p.2 z * (X r.2 p.1 w * X r.2 p.2 w)
  calc _ = ∑ p, ∑ r, f p r := by
        simp only [Fintype.sum_prod_type, f]
        refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_mul_sum _ _ _ _
    _ = ∑ r, ∑ p, f p r := sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, f, mul_assoc]
lemma P3_net : P3 X = q4 X e1 e1 eK := by
  unfold q4 net P3
  simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  let f (p : μ × μ) (r : ι × ι × κ × κ) : ℝ :=
    X r.1 r.2.2.1 p.1 * X r.1 r.2.2.1 p.2 * (X r.2.1 r.2.2.2 p.1 * X r.2.1 r.2.2.2 p.2)
  calc _ = ∑ p, ∑ r, f p r := by
        simp only [Fintype.sum_prod_type, f]
        refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_mul_sum _ _ _ _
    _ = ∑ r, ∑ p, f p r := sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, f, mul_assoc]
lemma T_net : T X = q4 X e1 eK eS := by
  unfold q4 net T
  simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  refine sum_congr rfl fun x _ => ?_
  let f (p : κ × μ) (u : ι) : ℝ := ∑ v, ∑ w, X x p.1 p.2 * X x v w * X u p.1 w * X u v p.2
  calc _ = ∑ p, ∑ u, f p u := by simp only [Fintype.sum_prod_type, f]
    _ = ∑ u, ∑ p, f p u := sum_comm
    _ = _ := by
        simp only [Fintype.sum_prod_type, f]
        refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
        rw [sum_comm]
end

section
variable (U V : ι → κ → μ → ℝ)
lemma second_diff (a b c : Fin 4 → Fin 2) :
    q4 (U + V) a b c + q4 (U - V) a b c - 2 * q4 U a b c - 2 * q4 V a b c =
    2 * (net ![V, V, U, U] a b c + net ![V, U, V, U] a b c + net ![V, U, U, V] a b c
      + net ![U, V, V, U] a b c + net ![U, V, U, V] a b c + net ![U, U, V, V] a b c) := by
  unfold q4 net
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Pi.add_apply, Pi.sub_apply]
  ring
lemma dnsq0 : net ![V, V, U, U] e1 e1 e1 = mix U V e1 e1 e1 :=
  net_eq (W := ![U, U, V, V]) (Equiv.swap 0 1) (Equiv.swap 0 1) (Equiv.swap 0 1) ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dnsq1 : net ![V, U, V, U] e1 e1 e1 = mix U V eK eK eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dnsq2 : net ![V, U, U, V] e1 e1 e1 = mix U V eK eK eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dnsq3 : net ![U, V, V, U] e1 e1 e1 = mix U V eK eK eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dnsq4 : net ![U, V, U, V] e1 e1 e1 = mix U V eK eK eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dnsq5 : net ![U, U, V, V] e1 e1 e1 = mix U V e1 e1 e1 :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
/-- second difference -/
theorem Dnsq : q4 (U + V) e1 e1 e1 + q4 (U - V) e1 e1 e1 - 2 * q4 U e1 e1 e1 - 2 * q4 V e1 e1 e1 =
    4 * mix U V e1 e1 e1 + 8 * mix U V eK eK eK := by
  rw [second_diff, dnsq0, dnsq1, dnsq2, dnsq3, dnsq4, dnsq5]
  ring
lemma dP10 : net ![V, V, U, U] eK e1 e1 = mix U V eK e1 e1 :=
  net_eq (W := ![U, U, V, V]) 1 (Equiv.swap 0 1) (Equiv.swap 0 1) ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP11 : net ![V, U, V, U] eK e1 e1 = mix U V e1 eK eK :=
  net_eq (W := ![U, U, V, V]) (Equiv.swap 0 1) 1 1 ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP12 : net ![V, U, U, V] eK e1 e1 = mix U V eK eS eS :=
  net_eq (W := ![U, U, V, V]) (Equiv.swap 0 1) 1 1 ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP13 : net ![U, V, V, U] eK e1 e1 = mix U V eK eS eS :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP14 : net ![U, V, U, V] eK e1 e1 = mix U V e1 eK eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP15 : net ![U, U, V, V] eK e1 e1 = mix U V eK e1 e1 :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
/-- second difference -/
theorem DP1 : q4 (U + V) eK e1 e1 + q4 (U - V) eK e1 e1 - 2 * q4 U eK e1 e1 - 2 * q4 V eK e1 e1 =
    4 * mix U V eK e1 e1 + 4 * mix U V e1 eK eK + 4 * mix U V eK eS eS := by
  rw [second_diff, dP10, dP11, dP12, dP13, dP14, dP15]
  ring
lemma dP20 : net ![V, V, U, U] e1 eK e1 = mix U V e1 eK e1 :=
  net_eq (W := ![U, U, V, V]) (Equiv.swap 0 1) 1 (Equiv.swap 0 1) ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP21 : net ![V, U, V, U] e1 eK e1 = mix U V eK e1 eK :=
  net_eq (W := ![U, U, V, V]) 1 (Equiv.swap 0 1) 1 ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP22 : net ![V, U, U, V] e1 eK e1 = mix U V eS eK eS :=
  net_eq (W := ![U, U, V, V]) 1 (Equiv.swap 0 1) 1 ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP23 : net ![U, V, V, U] e1 eK e1 = mix U V eS eK eS :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP24 : net ![U, V, U, V] e1 eK e1 = mix U V eK e1 eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP25 : net ![U, U, V, V] e1 eK e1 = mix U V e1 eK e1 :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
/-- second difference -/
theorem DP2 : q4 (U + V) e1 eK e1 + q4 (U - V) e1 eK e1 - 2 * q4 U e1 eK e1 - 2 * q4 V e1 eK e1 =
    4 * mix U V e1 eK e1 + 4 * mix U V eK e1 eK + 4 * mix U V eS eK eS := by
  rw [second_diff, dP20, dP21, dP22, dP23, dP24, dP25]
  ring
lemma dP30 : net ![V, V, U, U] e1 e1 eK = mix U V e1 e1 eK :=
  net_eq (W := ![U, U, V, V]) (Equiv.swap 0 1) (Equiv.swap 0 1) 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP31 : net ![V, U, V, U] e1 e1 eK = mix U V eK eK e1 :=
  net_eq (W := ![U, U, V, V]) 1 1 (Equiv.swap 0 1) ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP32 : net ![V, U, U, V] e1 e1 eK = mix U V eS eS eK :=
  net_eq (W := ![U, U, V, V]) 1 1 (Equiv.swap 0 1) ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP33 : net ![U, V, V, U] e1 e1 eK = mix U V eS eS eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP34 : net ![U, V, U, V] e1 e1 eK = mix U V eK eK e1 :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dP35 : net ![U, U, V, V] e1 e1 eK = mix U V e1 e1 eK :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
/-- second difference -/
theorem DP3 : q4 (U + V) e1 e1 eK + q4 (U - V) e1 e1 eK - 2 * q4 U e1 e1 eK - 2 * q4 V e1 e1 eK =
    4 * mix U V e1 e1 eK + 4 * mix U V eK eK e1 + 4 * mix U V eS eS eK := by
  rw [second_diff, dP30, dP31, dP32, dP33, dP34, dP35]
  ring
lemma dT0 : net ![V, V, U, U] e1 eK eS = mix U V e1 eK eS :=
  net_eq (W := ![U, U, V, V]) (Equiv.swap 0 1) 1 (Equiv.swap 0 1) ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dT1 : net ![V, U, V, U] e1 eK eS = mix U V eK e1 eS :=
  net_eq (W := ![U, U, V, V]) 1 (Equiv.swap 0 1) (Equiv.swap 0 1) ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dT2 : net ![V, U, U, V] e1 eK eS = mix U V eK eS e1 :=
  net_eq (W := ![U, U, V, V]) 1 (Equiv.swap 0 1) (Equiv.swap 0 1) ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dT3 : net ![U, V, V, U] e1 eK eS = mix U V eK eS e1 :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dT4 : net ![U, V, U, V] e1 eK eS = mix U V eK e1 eS :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
lemma dT5 : net ![U, U, V, V] e1 eK eS = mix U V e1 eK eS :=
  net_eq (W := ![U, U, V, V]) 1 1 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) (by decide) (by decide) (by decide)
/-- second difference -/
theorem DT : q4 (U + V) e1 eK eS + q4 (U - V) e1 eK eS - 2 * q4 U e1 eK eS - 2 * q4 V e1 eK eS =
    4 * mix U V e1 eK eS + 4 * mix U V eK e1 eS + 4 * mix U V eK eS e1 := by
  rw [second_diff, dT0, dT1, dT2, dT3, dT4, dT5]
  ring
end

/-! ### part F -/
section
variable (U V : ι → κ → μ → ℝ)
lemma mix12 (a b c : Fin 4 → Fin 2) : mix (sw12 U) (sw12 V) b a c = mix U V a b c := by
  unfold mix net; rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp [Fin.prod_univ_four, sw12]
lemma mix13 (a b c : Fin 4 → Fin 2) : mix (sw13 U) (sw13 V) c b a = mix U V a b c := by
  unfold mix net; rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin 2 → μ))) (t := (univ : Finset (Fin 2 → ι)))]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp [Fin.prod_univ_four, sw13]

lemma posE : 0 ≤ mix U V e1 eK eK := by
  have h : mix U V e1 eK eK = ∑ x, ∑ u, (∑ y, ∑ z, U x y z * V u y z) ^ 2 := by
    unfold mix net
    simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    ring
  rw [h]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- contraction over the first axis -/
def ctr (y : κ) (z : μ) (v : κ) (w : μ) : ℝ := ∑ x, U x y z * V x v w
def S4 (f : κ → κ → μ → μ → ℝ) : ℝ := ∑ y, ∑ v, ∑ z, ∑ w, f y v z w
lemma S4y (f : κ → κ → μ → μ → ℝ) : S4 (fun y v z w => f v y z w) = S4 f := by
  unfold S4; rw [sum_comm]
lemma S4z (f : κ → κ → μ → μ → ℝ) : S4 (fun y v z w => f y v w z) = S4 f := by
  unfold S4; exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => sum_comm
lemma mixS (b c : Fin 4 → Fin 2) : mix U V eK b c =
    S4 fun y v z w => ctr U V (![y, v] (b 0)) (![z, w] (c 0)) (![y, v] (b 2)) (![z, w] (c 2))
      * ctr U V (![y, v] (b 1)) (![z, w] (c 1)) (![y, v] (b 3)) (![z, w] (c 3)) := by
  unfold mix net S4 ctr
  simp only [sum2, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  let f (p : ι × ι) (r : κ × κ × μ × μ) : ℝ :=
    U p.1 (![r.1, r.2.1] (b 0)) (![r.2.2.1, r.2.2.2] (c 0)) * V p.1 (![r.1, r.2.1] (b 2)) (![r.2.2.1, r.2.2.2] (c 2))
      * (U p.2 (![r.1, r.2.1] (b 1)) (![r.2.2.1, r.2.2.2] (c 1)) * V p.2 (![r.1, r.2.1] (b 3)) (![r.2.2.1, r.2.2.2] (c 3)))
  calc _ = ∑ p, ∑ r, f p r := by
        simp only [Fintype.sum_prod_type, f]
        refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
          sum_congr rfl fun v _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ r, ∑ p, f p r := sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, f, sum_mul_sum]

lemma posD : 0 ≤ mix U V eK e1 e1 - mix U V eK eS e1 - mix U V eK e1 eS + mix U V eK eS eS := by
  let C := ctr U V
  have p : 0 ≤ S4 fun y v z w => (C y z v w - C v z y w - C y w v z + C v w y z) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : mix U V eK e1 e1 = S4 fun y v z w => C y z v w * C y z v w := mixS U V e1 e1
  have h2 : mix U V eK eS e1 = S4 fun y v z w => C y z v w * C v z y w := mixS U V eS e1
  have h3 : mix U V eK e1 eS = S4 fun y v z w => C y z v w * C y w v z := mixS U V e1 eS
  have h4 : mix U V eK eS eS = S4 fun y v z w => C y z v w * C v w y z := mixS U V eS eS
  have a1 := S4y fun y v z w => C y z v w * C y z v w
  have a2 := S4z fun y v z w => C y z v w * C y z v w
  have a3 := S4y fun y v z w => C y w v z * C y w v z
  have b1 := S4z fun y v z w => C y z v w * C v z y w
  have c1 := S4y fun y v z w => C y z v w * C y w v z
  have d1 := S4y fun y v z w => C y z v w * C v w y z
  have e : (S4 fun y v z w => (C y z v w - C v z y w - C y w v z + C v w y z) ^ 2) =
      (S4 fun y v z w => C y z v w * C y z v w) + (S4 fun y v z w => C v z y w * C v z y w)
      + (S4 fun y v z w => C y w v z * C y w v z) + (S4 fun y v z w => C v w y z * C v w y z)
      - 2 * (S4 fun y v z w => C y z v w * C v z y w) - 2 * (S4 fun y v z w => C y w v z * C v w y z)
      - 2 * (S4 fun y v z w => C y z v w * C y w v z) - 2 * (S4 fun y v z w => C v z y w * C v w y z)
      + 2 * (S4 fun y v z w => C y z v w * C v w y z) + 2 * (S4 fun y v z w => C v z y w * C y w v z) := by
    unfold S4
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    ring
  linarith
end

def R (X : ι → κ → μ → ℝ) : ℝ := P1 X + P2 X + P3 X - 2 * T X
/-- the quartic `9|X|⁴ - 4(P₁+P₂+P₃) + 8T` -/
def F (X : ι → κ → μ → ℝ) : ℝ := 9 * nsq X ^ 2 - 4 * (P1 X + P2 X + P3 X) + 8 * T X

section
variable (U V X Y : ι → κ → μ → ℝ)
lemma mixKS (a b c a' b' c' : Fin 4 → Fin 2)
    (ha : ∀ v, a' v = a (![0, 1, 3, 2] v)) (hb : ∀ v, b' v = b (![0, 1, 3, 2] v)) (hc : ∀ v, c' v = c (![0, 1, 3, 2] v)) :
    mix U V a' b' c' = mix U V a b c :=
  net_eq 1 1 1 ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) ha hb hc

lemma mixf (a b c : Fin 4 → Fin 2) (a' b' c' : Fin 4 → Fin 2)
    (σ τ ρ : Equiv.Perm (Fin 2))
    (ha : ∀ v, a' v = σ (a (![0, 1, 3, 2] v))) (hb : ∀ v, b' v = τ (b (![0, 1, 3, 2] v)))
    (hc : ∀ v, c' v = ρ (c (![0, 1, 3, 2] v))) : mix U V a' b' c' = mix U V a b c :=
  net_eq σ τ ρ ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (by funext v; fin_cases v <;> rfl) ha hb hc

/-- `R` is convex: its second difference is a sum of six squares. -/
theorem R_second : 0 ≤ R (U + V) + R (U - V) - 2 * R U - 2 * R V := by
  have a := DP1 U V; have b := DP2 U V; have c := DP3 U V; have d := DT U V
  have x1 := posE U V
  have x2 := posE (sw12 U) (sw12 V)
  have x3 := posE (sw13 U) (sw13 V)
  have y1 := posD U V
  have y2 := posD (sw12 U) (sw12 V)
  have y3 := posD (sw13 U) (sw13 V)
  simp only [mix12] at x2 y2
  simp only [mix13] at x3 y3
  have hk1 : mix U V eS eK e1 = mix U V eK eS e1 := mixf U V _ _ _ _ _ _ 1 1 1 (by decide) (by decide) (by decide)
  have k2 : mix U V e1 eS eK = mix U V e1 eK eS := mixf U V _ _ _ _ _ _ 1 1 1 (by decide) (by decide) (by decide)
  have k3 : mix U V eS e1 eK = mix U V eK e1 eS := mixf U V _ _ _ _ _ _ 1 1 1 (by decide) (by decide) (by decide)
  simp only [R, P1_net, P2_net, P3_net, T_net]
  linarith

lemma q4_smul (t : ℝ) (a b c : Fin 4 → Fin 2) : q4 (t • X) a b c = t ^ 4 * q4 X a b c := by
  unfold q4 net
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_four, Pi.smul_apply, smul_eq_mul]; ring
lemma mix_smul (t : ℝ) (a b c : Fin 4 → Fin 2) : mix U (t • V) a b c = t ^ 2 * mix U V a b c := by
  unfold mix net
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring
lemma R_smul (t : ℝ) : R (t • X) = t ^ 4 * R X := by
  simp only [R, P1_net, P2_net, P3_net, T_net, q4_smul]; ring

def ip : ℝ := ∑ x, ∑ y, ∑ z, X x y z * Y x y z
lemma nsq_add : nsq (X + Y) = nsq X + 2 * ip X Y + nsq Y := by
  unfold nsq ip
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]; ring
lemma nsq_sub : nsq (X - Y) = nsq X - 2 * ip X Y + nsq Y := by
  unfold nsq ip
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]; ring
lemma nsq_smul (t : ℝ) : nsq (t • X) = t ^ 2 * nsq X := by
  unfold nsq
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma F_eq : F X = 9 * nsq X ^ 2 - 4 * R X := by unfold F R; ring

/-- second difference of `F` for two tensors of equal norm -/
lemma balanced (h : nsq X = nsq Y) : 0 ≤ F (X + Y) + F (X - Y) - 2 * F X - 2 * F Y := by
  have r := R_second (X + Y) (X - Y)
  have e2 : X + Y + (X - Y) = (2 : ℝ) • X := by
    funext i j k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e3 : X + Y - (X - Y) = (2 : ℝ) • Y := by
    funext i j k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e2, e3, R_smul, R_smul] at r
  have hk1 := key (X + Y); have k2 := key (X - Y)
  change 2 * R (X + Y) ≤ _ at hk1
  change 2 * R (X - Y) ≤ _ at k2
  simp only [F_eq]
  rw [nsq_add] at hk1 ⊢; rw [nsq_sub] at k2 ⊢
  rw [← h] at hk1 k2 ⊢
  nlinarith [sq_nonneg (ip X Y)]

/-- the second difference as a form of bidegree (2,2) -/
def diff2 : ℝ := F (X + Y) + F (X - Y) - 2 * F X - 2 * F Y
lemma diff2_smul (t : ℝ) : diff2 X (t • Y) = t ^ 2 * diff2 X Y := by
  have h (Z : ι → κ → μ → ℝ) : diff2 X Z = 9 * (q4 (X + Z) e1 e1 e1 + q4 (X - Z) e1 e1 e1 - 2 * q4 X e1 e1 e1 - 2 * q4 Z e1 e1 e1)
      - 4 * (q4 (X + Z) eK e1 e1 + q4 (X - Z) eK e1 e1 - 2 * q4 X eK e1 e1 - 2 * q4 Z eK e1 e1)
      - 4 * (q4 (X + Z) e1 eK e1 + q4 (X - Z) e1 eK e1 - 2 * q4 X e1 eK e1 - 2 * q4 Z e1 eK e1)
      - 4 * (q4 (X + Z) e1 e1 eK + q4 (X - Z) e1 e1 eK - 2 * q4 X e1 e1 eK - 2 * q4 Z e1 e1 eK)
      + 8 * (q4 (X + Z) e1 eK eS + q4 (X - Z) e1 eK eS - 2 * q4 X e1 eK eS - 2 * q4 Z e1 eK eS) := by
    simp only [diff2, F, nsq_net, P1_net, P2_net, P3_net, T_net]; ring
  rw [h, h, Dnsq, DP1, DP2, DP3, DT, Dnsq, DP1, DP2, DP3, DT]
  simp only [mix_smul]; ring

lemma F_zero : F (0 : ι → κ → μ → ℝ) = 0 := by simp [F, nsq, P1, P2, P3, T]
lemma F_neg : F (-X) = F X := by
  have h : -X = (-1 : ℝ) • X := by simp
  rw [h, F_eq, F_eq, nsq_smul, R_smul]; ring

theorem diff2_nonneg : 0 ≤ diff2 X Y := by
  have pos (Z : ι → κ → μ → ℝ) : 0 ≤ nsq Z :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases (pos X).eq_or_lt with hx | hx
  · have : X = 0 := by funext i j k; exact zero_of_nsq X hx.symm i j k
    subst this; simp [diff2, F_zero, F_neg]; linarith
  rcases (pos Y).eq_or_lt with hy | hy
  · have : Y = 0 := by funext i j k; exact zero_of_nsq Y hy.symm i j k
    subst this; simp [diff2, F_zero]; linarith
  let t := Real.sqrt (nsq X / nsq Y)
  have ht : t ^ 2 = nsq X / nsq Y := Real.sq_sqrt (div_pos hx hy).le
  have hb := balanced X (t • Y) (by rw [nsq_smul, ht]; field_simp)
  change 0 ≤ diff2 X (t • Y) at hb
  rw [diff2_smul, ht] at hb
  exact nonneg_of_mul_nonneg_right hb (div_pos hx hy)

lemma line4 (a b c : Fin 4 → Fin 2) : ∃ A0 A1 A2 A3 : ℝ, ∀ t : ℝ,
    q4 (X + t • Y) a b c = A0 + A1 * t + A2 * t ^ 2 + A3 * t ^ 3 + q4 Y a b c * t ^ 4 := by
  let x (v : Fin 4) (i : Fin 2 → ι) (j : Fin 2 → κ) (k : Fin 2 → μ) := X (i (a v)) (j (b v)) (k (c v))
  let y (v : Fin 4) (i : Fin 2 → ι) (j : Fin 2 → κ) (k : Fin 2 → μ) := Y (i (a v)) (j (b v)) (k (c v))
  refine ⟨∑ i, ∑ j, ∑ k, x 0 i j k * x 1 i j k * x 2 i j k * x 3 i j k,
    ∑ i, ∑ j, ∑ k, (y 0 i j k * x 1 i j k * x 2 i j k * x 3 i j k + x 0 i j k * y 1 i j k * x 2 i j k * x 3 i j k
      + x 0 i j k * x 1 i j k * y 2 i j k * x 3 i j k + x 0 i j k * x 1 i j k * x 2 i j k * y 3 i j k),
    ∑ i, ∑ j, ∑ k, (y 0 i j k * y 1 i j k * x 2 i j k * x 3 i j k + y 0 i j k * x 1 i j k * y 2 i j k * x 3 i j k
      + y 0 i j k * x 1 i j k * x 2 i j k * y 3 i j k + x 0 i j k * y 1 i j k * y 2 i j k * x 3 i j k
      + x 0 i j k * y 1 i j k * x 2 i j k * y 3 i j k + x 0 i j k * x 1 i j k * y 2 i j k * y 3 i j k),
    ∑ i, ∑ j, ∑ k, (x 0 i j k * y 1 i j k * y 2 i j k * y 3 i j k + y 0 i j k * x 1 i j k * y 2 i j k * y 3 i j k
      + y 0 i j k * y 1 i j k * x 2 i j k * y 3 i j k + y 0 i j k * y 1 i j k * y 2 i j k * x 3 i j k), fun t => ?_⟩
  unfold q4 net
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y]; ring

lemma lineF : ∃ A0 A1 A2 A3 : ℝ, ∀ t : ℝ,
    F (X + t • Y) = A0 + A1 * t + A2 * t ^ 2 + A3 * t ^ 3 + F Y * t ^ 4 := by
  obtain ⟨a0, a1, a2, a3, ha⟩ := line4 X Y e1 e1 e1
  obtain ⟨b0, b1, b2, b3, hb⟩ := line4 X Y eK e1 e1
  obtain ⟨c0, c1, c2, c3, hc⟩ := line4 X Y e1 eK e1
  obtain ⟨d0, d1, dd2, d3, hd⟩ := line4 X Y e1 e1 eK
  obtain ⟨f0, f1, f2, f3, hf⟩ := line4 X Y e1 eK eS
  refine ⟨9 * a0 - 4 * (b0 + c0 + d0) + 8 * f0, 9 * a1 - 4 * (b1 + c1 + d1) + 8 * f1,
    9 * a2 - 4 * (b2 + c2 + dd2) + 8 * f2, 9 * a3 - 4 * (b3 + c3 + d3) + 8 * f3, fun t => ?_⟩
  simp only [F, nsq_net, P1_net, P2_net, P3_net, T_net, ha, hb, hc, hd, hf]; ring
end

lemma quartic_jensen {c0 c1 c2 c3 c4 : ℝ} (h : ∀ t : ℝ, 0 ≤ c2 + 3 * c3 * t + 6 * c4 * t ^ 2) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    c0 + c1 * b + c2 * b ^ 2 + c3 * b ^ 3 + c4 * b ^ 4 ≤ (1 - b) * c0 + b * (c0 + c1 + c2 + c3 + c4) := by
  let s := Real.sqrt ((1 - b + b ^ 2) / 18)
  have hs : s ^ 2 = (1 - b + b ^ 2) / 18 := Real.sq_sqrt (by nlinarith [sq_nonneg (b - 1 / 2)])
  have p := h ((1 + b) / 3 + s)
  have q := h ((1 + b) / 3 - s)
  have r : 0 ≤ c2 + c3 * (1 + b) + c4 * (1 + b + b ^ 2) := by
    have e : (c2 + 3 * c3 * ((1 + b) / 3 + s) + 6 * c4 * ((1 + b) / 3 + s) ^ 2)
        + (c2 + 3 * c3 * ((1 + b) / 3 - s) + 6 * c4 * ((1 + b) / 3 - s) ^ 2)
        = 2 * (c2 + c3 * (1 + b) + c4 * (1 + b + b ^ 2)) := by linear_combination 12 * c4 * hs
    linarith
  have := mul_nonneg (mul_nonneg hb0 (sub_nonneg.2 hb1)) r
  nlinarith [this]

/-- For all finite sizes `a × b × c`, the quartic `9|X|⁴ - 4(P₁+P₂+P₃) + 8T` is convex. -/
theorem convex_F : ConvexOn ℝ Set.univ (F : (ι → κ → μ → ℝ) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ a b ha hb hab
  obtain ⟨c0, c1, c2, c3, h⟩ := lineF X (Y - X)
  have g : ∀ t : ℝ, 0 ≤ c2 + 3 * c3 * t + 6 * F (Y - X) * t ^ 2 := by
    intro t
    have p := diff2_nonneg (X + t • (Y - X)) (Y - X)
    have e1' : X + t • (Y - X) + (Y - X) = X + (t + 1) • (Y - X) := by module
    have e2' : X + t • (Y - X) - (Y - X) = X + (t - 1) • (Y - X) := by module
    rw [diff2, e1', e2', h, h, h] at p
    nlinarith [p]
  have j := quartic_jensen (c0 := c0) (c1 := c1) g hb (by linarith)
  have x0 := h 0; have x1 := h 1; have xb := h b
  have z0 : X + (0 : ℝ) • (Y - X) = X := by module
  have z1 : X + (1 : ℝ) • (Y - X) = Y := by module
  have zb : X + b • (Y - X) = a • X + b • Y := by
    rw [show a = 1 - b by linarith]; module
  rw [z0] at x0; rw [z1] at x1; rw [zb] at xb
  rw [xb, x0, x1, smul_eq_mul, smul_eq_mul, show a = 1 - b by linarith]
  linarith

/-- the instance on 125 real variables -/
theorem convex_125 : ConvexOn ℝ Set.univ (F : (Fin 5 → Fin 5 → Fin 5 → ℝ) → ℝ) := convex_F

/-- convexity passes to every linear image (in particular the 112-variable coordinate subspace) -/
theorem convex_restrict {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E →ₗ[ℝ] (ι → κ → μ → ℝ)) :
    ConvexOn ℝ Set.univ (fun e => F (φ e)) := by
  have h := (convex_F (ι := ι) (κ := κ) (μ := μ)).comp_linearMap φ
  rw [Set.preimage_univ] at h
  exact h

/-- `F` in plain sums -/
theorem F_formula (X : ι → κ → μ → ℝ) : F X =
    9 * (∑ x, ∑ y, ∑ z, X x y z ^ 2) ^ 2
    - 4 * ((∑ x, ∑ u, (∑ y, ∑ z, X x y z * X u y z) ^ 2) + (∑ y, ∑ v, (∑ x, ∑ z, X x y z * X x v z) ^ 2)
      + (∑ z, ∑ w, (∑ x, ∑ y, X x y z * X x y w) ^ 2))
    + 8 * ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, ∑ w, X x y z * X x v w * X u y w * X u v z := rfl
end CubeConvex

#print axioms CubeConvex.sextic
#print axioms CubeConvex.key
#print axioms CubeConvex.R_second
#print axioms CubeConvex.convex_F
#print axioms CubeConvex.convex_125
#print axioms CubeConvex.convex_restrict
#print axioms CubeConvex.F_formula
