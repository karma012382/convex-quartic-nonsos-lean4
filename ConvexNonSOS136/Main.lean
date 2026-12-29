import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic

/-!
# A convex quartic outside the sum-of-squares cone on sp(8)

Real trace is cyclic for quaternionic matrices. Project the 256 elementary
real coordinates onto the skew-adjoint and self-adjoint parts. This gives
two redundant frames with exact contraction identities. They suffice for
both the dimension and the separating functional. No diagonalization is
needed. All coefficients of the separator are defined by finite differences.

The statements `witness` and `convex_nonSOS_136` hold for every real linear
choice of coordinates. The explicit existence statement `example_136` uses
`chart`, obtained from the dimension calculation. The argument for arbitrary
polynomial summands uses just three coefficients on each line.
-/

noncomputable section
open Finset Matrix
namespace ConvexNonSOS136
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-! ## Quaternionic frames, real trace and dimension -/

abbrev N := Fin 8
abbrev Q := Quaternion ℝ
abbrev M := Matrix N N Q
def tr : M →ₗ[ℝ] ℝ where
  toFun A := (trace A).re
  map_add' A B := by simp
  map_smul' r A := by simp [trace_smul, Quaternion.re_smul]

theorem tr_one : tr 1 = 8 := by
  change (trace (1 : M)).re = _
  rw [trace_one, Quaternion.re_natCast]; simp [N]
theorem tr_comm (A B : M) : tr (A*B) = tr (B*A) := by
  have hr : ∀ a b : Q, (a*b).re = (b*a).re := by
    intros; simp only [Quaternion.re_mul]; ring
  let r : Q →ₗ[ℝ] ℝ := ⟨⟨(fun x : Q => x.re), by intros; rfl⟩, by intros; rfl⟩
  change r (trace (A*B)) = r (trace (B*A))
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hr _ _
theorem tr_star (A : M) : tr (star A) = tr A := by
  change (trace (star A)).re = (trace A).re
  simp [star_eq_conjTranspose]

theorem mst (r : ℝ) (x : M) : star (r • x) = r • star x := by
  apply Matrix.ext; intro i j
  simp [star_eq_conjTranspose, Quaternion.star_smul]

def S : Submodule ℝ M where
  carrier := {X | star X = -X}
  add_mem' := by
    intro x y hx hy
    change star x = -x at hx
    change star y = -y at hy
    change star (x+y) = -(x+y)
    rw [star_add,hx,hy,neg_add]
  zero_mem' := by change star (0:M) = -0; simp
  smul_mem' := by
    intro r x hx
    change star x = -x at hx
    change star (r • x) = -(r • x)
    rw [mst, hx, smul_neg]

lemma sk {x : M} (h : x ∈ S) : star x = -x := h
lemma tr_zero {x : M} (h : x ∈ S) : tr x = 0 := by
  have a := tr_star x
  rw [sk h, map_neg] at a
  linarith

def b : Fin 4 → Q := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
abbrev I := N × N × Fin 4
def u (i : I) : M := single i.1 i.2.1 (b i.2.2)
def E (i : I) : M := (2:ℝ)⁻¹ • (u i - star (u i))
def H (i : I) : M := (2:ℝ)⁻¹ • (u i + star (u i))
lemma eS (i : I) : E i ∈ S := by
  change star (E i) = -E i
  simp [E, mst, ← smul_neg]
lemma hH (i : I) : star (H i) = H i := by simp [H,mst,add_comm]
lemma qb (x : Q) : ∑ k, (b k * x).re • b k = star x := by
  ext <;> simp [Fin.sum_univ_four,b,Quaternion.re_mul]
lemma q1 (x : Q) : ∑ k, b k * x * b k = (-2:ℝ) • star x := by
  ext <;> simp [Fin.sum_univ_four,b,Quaternion.re_mul] <;> ring
lemma q2 (x : Q) : ∑ k, b k * x * star (b k) = (4*x.re) • (1:Q) := by
  ext <;> simp [Fin.sum_univ_four,b,Quaternion.re_mul]
  ring

lemma raw (X : M) : ∑ i, tr (u i * X) • u i = star X := by
  apply Matrix.ext; intro a c
  have et (i j : N) (q : Q) : tr (single i j q * X) = (q * X j i).re := by
    change (trace (single i j q * X)).re = _
    rw [trace_single_mul]; rfl
  simp only [Fintype.sum_prod_type,u,et,Matrix.sum_apply,Matrix.smul_apply,single_apply,
    smul_ite, smul_zero, ite_and, Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq',mem_univ,ite_true]
  exact qb _
lemma raw1 (X : M) : ∑ i, u i * X * u i = (-2:ℝ) • star X := by
  apply Matrix.ext; intro a c
  simp only [Fintype.sum_prod_type,u,single_mul_mul_single,Matrix.sum_apply,single_apply,
    ite_and, Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq',mem_univ,ite_true]
  exact q1 _
lemma raw2 (X : M) : ∑ i, u i * X * star (u i) = (4*tr X) • (1:M) := by
  apply Matrix.ext; intro a c
  let r : Q →ₗ[ℝ] ℝ := ⟨⟨fun x : Q => x.re, by intros; rfl⟩, by intros; rfl⟩
  have eq : tr X = ∑ i, (X i i).re := map_sum r (fun i => X i i) univ
  simp only [Fintype.sum_prod_type,u,star_eq_conjTranspose,conjTranspose_single,
    single_mul_mul_single, Matrix.sum_apply,single_apply,ite_and,Finset.sum_ite_irrel,
    sum_const_zero,Finset.sum_ite_eq',mem_univ,ite_true, q2,Matrix.smul_apply,one_apply]
  split_ifs <;> simp_all [eq,mul_sum,sum_smul]
lemma raw3 (X : M) : ∑ i, star (u i) * X * u i = (4*tr X) • (1:M) := by
  rw [← raw2]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [u,star_eq_conjTranspose,conjTranspose_single,single_mul_mul_single]
  have hh : star (b k) = b k ∨ star (b k) = -b k := by
    fin_cases k <;> simp [b]
  rcases hh with h|h <;> simp [h]

lemma raw4 (X : M) : ∑ i, star (u i) * X * star (u i) = (-2:ℝ) • star X := by
  have h := congrArg star (raw1 (star X))
  simpa only [star_sum,star_mul,star_star,mst,mul_assoc] using h

lemma cas (X : M) : ∑ i, E i * X * E i = -star X - (2*tr X) • (1:M) := by
  simp only [E,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub, sum_sub_distrib, ← smul_sum,
    raw1,raw2,raw3,raw4]
  module

lemma casH (X : M) : ∑ i, H i * X * H i = -star X + (2*tr X) • (1:M) := by
  simp only [H,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sum_add_distrib,← smul_sum,
    raw1,raw2,raw3,raw4]
  module

lemma cs : ∑ i, E i * E i = (-17:ℝ) • (1:M) := by
  have h := cas 1
  rw [tr_one,star_one] at h
  simp only [mul_one] at h
  rw [h]; module

lemma ch : ∑ i, H i * H i = (15:ℝ) • (1:M) := by
  have h := casH 1
  rw [tr_one,star_one] at h
  simp only [mul_one] at h
  rw [h]; module

lemma tr_adj (X Y : M) : tr (star X * Y) = tr (X * star Y) := by
  rw [← tr_star (star X * Y),star_mul,star_star,tr_comm]

lemma frame {X : M} (hx : X ∈ S) : ∑ i, tr (E i * X) • E i = -X := by
  have he (i : I) : tr (E i * X) = tr (u i * X) := by
    rw [E,smul_mul_assoc,sub_mul,map_smul,map_sub,tr_adj,sk hx,mul_neg,map_neg,smul_eq_mul];ring
  have hs := congrArg star (raw X)
  simp only [star_sum,mst,star_star] at hs
  trans (2:ℝ)⁻¹ • ((∑ i, tr (u i * X) • u i) - (∑ i, tr (u i * X) • star (u i)))
  · rw [←sum_sub_distrib,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [he,E]
    module
  rw [hs,raw,sk hx]
  module
lemma frameH {X : M} (hx : star X = X) : ∑ i, tr (H i * X) • H i = X := by
  have he (i : I) : tr (H i * X) = tr (u i * X) := by
    rw [H,smul_mul_assoc,add_mul,map_smul,map_add,tr_adj,hx,smul_eq_mul];ring
  have hs := congrArg star (raw X)
  simp only [star_sum,mst,star_star] at hs
  trans (2:ℝ)⁻¹ • ((∑ i, tr (u i * X) • u i) + (∑ i, tr (u i * X) • star (u i)))
  · rw [←sum_add_distrib,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [he,H]
    module
  rw [hs,raw,hx]
  module

lemma pair {X : M} (hx : X ∈ S) (Y : M) :
    ∑ i, tr (E i * X) * tr (E i * Y) = -tr (X * Y) := by
  simpa only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,neg_mul,map_neg] using
    congrArg (fun A => tr (A * Y)) (frame hx)

lemma pairH {X : M} (hx : star X = X) (Y : M) :
    ∑ i, tr (H i * X) * tr (H i * Y) = tr (X * Y) := by
  simpa only [sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul] using
    congrArg (fun A => tr (A * Y)) (frameH hx)

def e (i : I) : S := ⟨E i,eS i⟩
def coord (i : I) : S →ₗ[ℝ] ℝ where
  toFun x := -tr (E i * x.val)
  map_add' x y := by simp [mul_add,add_comm]
  map_smul' r x := by simp [mul_smul_comm]
lemma expand (x : S) : ∑ i, coord i x • e i = x := by
  apply Subtype.ext
  change S.subtype (∑ i, coord i x • e i) = x.val
  rw [map_sum]
  simp only [map_smul,coord,LinearMap.coe_mk,AddHom.coe_mk,neg_smul,sum_neg_distrib]
  exact (congrArg Neg.neg (frame x.property)).trans (neg_neg _)
lemma dim : Module.finrank ℝ S = 136 := by
  have h : (∑ i, (coord i).smulRight (e i)) = LinearMap.id := by
    ext x : 1
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,expand,LinearMap.id_apply]
  have a := congrArg (LinearMap.trace ℝ S) h
  rw [map_sum,LinearMap.trace_id] at a
  simp only [LinearMap.trace_smulRight] at a
  change ∑ i, -tr (E i * E i) = _ at a
  rw [sum_neg_distrib,←map_sum,cs,map_smul,smul_eq_mul,tr_one] at a
  norm_num at a
  exact_mod_cast a.symm

/-! ## Quartic polarization -/

def r (X : M) := tr (X*X)
def g (X : M) := tr (X*X*X*X)
def f (X : M) : ℝ := 3*r X^2 - 2*g X
def dual (X : M) : ℝ := r X^2 + 2*g X
def k (X Y : M) := tr (X*Y)^2 + tr (X*Y*X*Y)
def m (X Y : M) := 3*r X*r Y + 6*tr (X*Y)^2 - 4*tr (X*X*Y*Y) - 2*tr (X*Y*X*Y)
def l (X Y : M) := 3*r X*tr (X*Y) - 2*tr (X*X*X*Y)
lemma cyc (A B C D : M) : tr (A*B*C*D) = tr (D*A*B*C) := by
  rw [tr_comm (A*B*C) D]; simp only [mul_assoc]
lemma rev4 {A B C D : M} (ha : A ∈ S) (hb : B ∈ S) (hc : C ∈ S) (hd : D ∈ S) :
    tr (A*B*C*D) = tr (D*C*B*A) := by
  rw [← tr_star]
  simp only [star_mul,sk ha, sk hb, sk hc, sk hd,neg_mul,mul_neg,neg_neg,mul_assoc]

lemma rr (X Y : M) (t : ℝ) : r (X+t • Y) = r X+2*t*tr (X*Y)+t^2*r Y := by
  simp only [r,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,tr_comm Y X]; ring

lemma gg (X Y : M) (t : ℝ) : g (X+t • Y) = g X + 4*t*tr (X*X*X*Y)
    + 4*t^2*tr (X*X*Y*Y) + 2*t^2*tr (X*Y*X*Y) + 4*t^3*tr (Y*Y*Y*X)+t^4*g Y := by
  simp only [g,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    cyc Y X X X,cyc X Y X X,cyc X X Y X,cyc X Y Y Y,cyc Y X Y Y,cyc Y Y X Y,
    cyc Y X X Y,cyc Y Y X X,cyc X Y Y X,cyc Y X Y X]
  ring

lemma ff (X Y : M) (t : ℝ) : f (X+t • Y) =
    f X+4*t*l X Y+2*t^2*m X Y+4*t^3*l Y X+t^4*f Y := by
  simp only [f,rr,gg,l,m,tr_comm Y X]
  ring

def mid (p : M → ℝ) (X Y : M) := (p (X+Y)+p (X-Y)-2*p X-2*p Y)/12
lemma mf (X Y : M) : mid f X Y = m X Y / 3 := by
  have a := ff X Y 1
  have b' := ff X Y (-1)
  rw [one_smul] at a
  rw [neg_one_smul,←sub_eq_add_neg] at b'
  rw [mid,a,b'];ring
lemma md (X Y : M) : mid dual X Y =
    (r X*r Y+2*k X Y+4*tr (X*X*Y*Y))/3 := by
  have a (t : ℝ) : dual (X+t • Y) = 4*r (X+t • Y)^2-f (X+t • Y) := by
    unfold dual f; ring
  have a1 := a 1; have a2 := a (-1)
  rw [rr,ff,one_smul] at a1
  rw [rr,ff,neg_one_smul,←sub_eq_add_neg] at a2
  rw [mid,a1,a2]; unfold dual f m k;ring
lemma squareH {X : M} (hx : X ∈ S) : star (X*X) = X*X := by simp [sk hx]

/-! ## A Gram representation of the polarized dual quartic -/

def proj (X : M) (i : I) : M := tr (E i * X) • X + X * E i * X
lemma projS {X : M} (hx : X ∈ S) (i : I) : proj X i ∈ S := by
  refine S.add_mem (S.smul_mem _ hx) ?_
  change star (X*E i*X) = _
  simp [star_mul,sk hx,sk (eS i),mul_assoc]

lemma cross1 {X : M} (hx : X ∈ S) (Y : M) :
    ∑ i, tr (E i * X) * tr (X * (Y * E i * Y)) = -tr (X*Y*X*Y) := by
  simpa only [mul_sum,sum_mul,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
    mul_neg,neg_mul,map_neg,mul_assoc] using congrArg (fun A => tr (X * (Y * A * Y))) (frame hx)
lemma cross2 {X Y : M} (hx : X ∈ S) (hy : Y ∈ S) :
    ∑ i, tr (X*E i*X*(Y*E i*Y)) = -tr (X*Y*X*Y)-2*tr (X*Y)^2 := by
  have h := congrArg (fun A => tr (A*(Y*X))) (cas (X*Y))
  simp only [sum_mul,map_sum,star_mul,sk hx,sk hy,neg_mul,mul_neg,neg_neg,sub_mul,
    smul_mul_assoc,one_mul,map_sub,map_neg,map_smul,smul_eq_mul,←mul_assoc] at h
  simp only [← mul_assoc]
  trans ∑ i, tr (E i*X*Y*E i*Y*X)
  · exact sum_congr rfl fun i _ => by
      rw [tr_comm (E i*X*Y*E i*Y) X]; simp only [mul_assoc]
  rw [h,cyc Y X Y X,tr_comm Y X];ring

lemma kk {X Y : M} (hx : X ∈ S) (hy : Y ∈ S) :
    ∑ i, tr (proj X i * proj Y i) = -3 * k X Y := by
  have aux (i : I) : tr (X * E i * X * Y) = tr (Y * (X * E i * X)) := tr_comm _ _
  simp only [proj,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    aux,← mul_assoc (tr (E _ * Y)) (tr (E _ * X)),sum_add_distrib]
  rw [←sum_mul,pair hy,cross1 hx,cross1 hy,cross2 hx hy,cyc Y X Y X,tr_comm Y X,k]
  ring

lemma sqSk {X : M} (hx : X ∈ S) : tr (X*X) ≤ 0 := by
  have p := pair hx X
  have h : 0 ≤ ∑ i, tr (E i * X) * tr (E i * X) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  linarith
lemma sqHe {X : M} (hx : star X = X) : 0 ≤ tr (X*X) := by
  rw [← pairH hx]; exact sum_nonneg fun _ _ => mul_self_nonneg _
lemma kernelPSD {J : Type} [Fintype J] (U : J → M) (hu : ∀ i, U i ∈ S) (a : J → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * mid dual (U i) (U j) := by
  let A := ∑ i, a i • (U i * U i)
  let B (z : I) := ∑ i, a i • proj (U i) z
  have ha : star A = A := by simp only [A,star_sum,mst,squareH (hu _)]
  have hb (z : I) : B z ∈ S :=
    S.sum_mem (fun i _ => S.smul_mem _ (projS (hu i) z))
  have ht : 0 ≤ (∑ i, a i*r (U i))^2/3 + 4/3 * tr (A*A) -
      2/9 * ∑ z, tr (B z * B z) := by
    have h : ∑ z, tr (B z * B z) ≤ 0 := sum_nonpos fun z _ => sqSk (hb z)
    linarith [sq_nonneg (∑ i, a i*r (U i)),sqHe ha]

  have br (V : J → M) : tr ((∑ i, a i • V i)*(∑ i, a i • V i)) =
      ∑ i, ∑ j, a i * a j * tr (V i * V j) := by
    rw [sum_mul,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul]; simp [mul_assoc]
  have bb : ∑ z, tr (B z*B z) = ∑ i, ∑ j, a i*a j*(-3*k (U i) (U j)) := by
    simp only [B,br]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_sum,kk (hu i) (hu j)]
  convert ht using 1
  rw [bb,show tr (A*A) = _ from br (fun i => U i * U i),pow_two,sum_mul]
  simp only [mul_sum,Finset.sum_div,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [md,←mul_assoc (U i * U i)];ring

/-! ## Finite differences and evaluation of the separator -/

def F (Z : M) (i : I) : M := Z * E i + E i * Z
lemma fs {Z : M} (hz : star Z = Z) (i : I) : F Z i ∈ S := by
  change star (F Z i) = -F Z i
  simp [F,star_mul,hz,sk (eS i),add_comm]
def d (Z : M) (q : M → ℝ) := ∑ i, (q (E i-F Z i)-q (E i+F Z i))/8

lemma dadd (Z : M) (p q : M → ℝ) :
    d Z (fun Y => p Y + q Y) = d Z p + d Z q := by
  unfold d; rw [←sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
lemma dsub (Z : M) (p q : M → ℝ) :
    d Z (fun Y => p Y - q Y) = d Z p - d Z q := by
  unfold d; rw [←sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
lemma dmul (Z : M) (a : ℝ) (p : M → ℝ) :
    d Z (fun Y => a * p Y) = a * d Z p := by
  unfold d; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma ddiv (Z : M) (p : M → ℝ) (a : ℝ) :
    d Z (fun Y => p Y / a) = d Z p / a := by
  unfold d; rw [Finset.sum_div]; exact sum_congr rfl fun _ _ => by ring
lemma dtr {Z : M} (hz : star Z = Z) (A : M) :
    d Z (fun Y => tr (A*Y*Y)) = 9*tr (A*Z)+tr A*tr Z := by
  have h : ∑ i, (E i * F Z i + F Z i * E i) = (-36:ℝ) • Z - (4*tr Z) • (1:M) := by
    have a : ∑ i, E i*(E i*Z) = (-17:ℝ) • Z := by
      simp only [←mul_assoc,←sum_mul,cs,smul_mul_assoc,one_mul]
    have b' : ∑ i, Z*E i*E i = (-17:ℝ) • Z := by
      simp only [mul_assoc,←mul_sum,cs,mul_smul_comm,mul_one]
    simp only [F,mul_add,add_mul,sum_add_distrib,←mul_assoc (E _) Z,a,b',cas,hz]
    module
  trans -tr (A * ∑ i, (E i * F Z i + F Z i * E i))/4
  · simp only [d,mul_sum,map_sum,←sum_neg_distrib,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_add,add_mul,mul_sub,sub_mul,←mul_assoc,map_add,map_sub];ring
  rw [h,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,map_sub,map_smul,map_smul]
  simp only [smul_eq_mul];ring
lemma dr {Z : M} (hz : star Z = Z) : d Z r = 17*tr Z := by
  unfold r
  simpa only [one_mul,tr_one,show (9:ℝ)+8=17 by norm_num,←add_mul,r] using dtr hz 1

lemma dp {X : M} (hx : X ∈ S) (Z : M) :
    d Z (fun Y => tr (Y*X)^2) = tr (X*X*Z) := by
  trans -(∑ i, tr (E i * X) * tr (E i * (X*Z+Z*X)))/2
  · simp only [d,←sum_neg_distrib,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [F,sub_mul,add_mul,mul_add,map_sub,map_add]
    rw [mul_assoc Z, tr_comm Z (E i*X)];simp only [mul_assoc]
    ring
  rw [pair hx,mul_add,map_add,←mul_assoc,tr_comm X (Z*X), mul_assoc Z,tr_comm Z]
  ring

lemma db {Z X : M} (hx : X ∈ S) :
    d Z (fun Y => tr (X*Y*X*Y)) = -tr (X*X*Z) := by
  have h : ∑ i, E i*X*E i = X := by rw [cas,sk hx,tr_zero hx];simp
  trans -(∑ i, (tr (E i*X*E i*(Z*X)) + tr (E i*X*E i*(X*Z))))/2
  · simp only [d,←sum_neg_distrib,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    have a : tr (X*E i*X*(Z*E i)) = tr (E i*X*E i*(X*Z)) := by
      rw [←mul_assoc, tr_comm _ (E i)];simp only [mul_assoc]
    have c : tr (X*E i*X*(E i*Z)) = tr (E i*X*E i*(Z*X)) := by
      simp only [mul_assoc]; rw [tr_comm X];simp only [mul_assoc]
    simp only [mul_add,mul_sub,add_mul,sub_mul,map_add,map_sub,cyc X (F Z i) X (E i)]
    have aux : tr (E i * X * F Z i * X) = tr (X * E i * X * F Z i) := cyc _ _ _ _
    rw [aux]
    simp only [F,mul_add,map_add,a,c];ring
  rw [sum_add_distrib,←map_sum,←map_sum,←sum_mul,←sum_mul,h,
    ←mul_assoc X X Z, tr_comm X (Z*X),mul_assoc Z,tr_comm Z]
  ring

def valZ (Z : M) (p : M → ℝ) := d Z (fun X => d Z (mid p X))
def L (p : M → ℝ) : ℝ := valZ 1 p + 2 * ∑ i, valZ (H i) p
lemma dcongr {Z : M} (hz : star Z = Z) {p q : M → ℝ} (h : ∀ X ∈ S, p X = q X) :
    d Z p = d Z q := by
  exact sum_congr rfl fun i _ => by
    rw [h _ (S.sub_mem (eS i) (fs hz i)),h _ (S.add_mem (eS i) (fs hz i))]
lemma valf {Z : M} (hz : star Z = Z) : valZ Z f = 257*tr Z^2 - 84*r Z := by
  have h (X : M) (hx : X ∈ S) :
      d Z (mid f X) = (47*tr Z*r X - 28*tr (Z*X*X))/3 := by
    have hm : mid f X = fun Y =>
        (3*r X*r Y + 6*tr (Y*X)^2 - 4*tr (X*X*Y*Y) - 2*tr (X*Y*X*Y))/3 := by
      funext Y;rw [mf,m,tr_comm X Y]
    rw [hm,ddiv,dsub,dsub,dadd,dmul,dmul,dmul,dmul,dr hz,dp hx,dtr hz,db hx,
      mul_assoc Z X X,tr_comm Z (X*X),r]
    ring
  rw [valZ,dcongr hz h,ddiv,dsub,dmul,dmul,dr hz,dtr hz,r];ring
lemma valp {X : M} (hx : X ∈ S) (Z : M) :
    valZ Z (fun Y => tr (Y*X)^4) = tr (Z*(X*X))^2 := by
  have h (A : M) : mid (fun Y => tr (Y*X)^4) A =
      fun B => tr (A*X)^2 * tr (B*X)^2 := by
    funext B
    simp only [mid,add_mul,sub_mul,map_add,map_sub];ring
  simp only [valZ,h,dmul,dp hx]
  have h' (p : M → ℝ) (a : ℝ) : d Z (fun Y => p Y * a) = d Z p * a := by
    simpa only [mul_comm a] using dmul Z a p
  rw [h',dp hx,tr_comm Z];ring
theorem Lneg : L f = -272 := by
  have h1 := pairH (star_one (R:=M)) (1:M)
  simp only [mul_one,tr_one,←sq,one_pow] at h1
  have h2 : ∑ i, r (H i) = 120 := by
    unfold r;rw [←map_sum,ch,map_smul,tr_one]; norm_num
  rw [L,valf (star_one _)]
  simp only [valf (hH _),sum_sub_distrib,←mul_sum,h1,h2];norm_num [r,tr_one]
lemma Lpow {X : M} (hx : X ∈ S) :
    L (fun Y => tr (Y*X)^4) = dual X := by
  simp only [L,valp hx,one_mul,sq,pairH (squareH hx),dual,r,g,mul_assoc]

def functional : (M → ℝ) →ₗ[ℝ] ℝ where
  toFun := L
  map_add' p q := by
    have h (Z : M) : valZ Z (p+q) = valZ Z p + valZ Z q := by
      have a (X : M) : mid (p+q) X = fun Y => mid p X Y + mid q X Y := by
        funext Y; simp only [mid,Pi.add_apply];ring
      simp only [valZ,a,dadd]
    simp only [L,h,sum_add_distrib];ring
  map_smul' a p := by
    have h (Z : M) : valZ Z (a • p) = a * valZ Z p := by
      have e' (X : M) : mid (a • p) X = fun Y => a * mid p X Y := by
        funext Y; simp only [mid,Pi.smul_apply,smul_eq_mul];ring
      simp only [valZ,e',dmul]
    simp only [L,h,←mul_sum,RingHom.id_apply,smul_eq_mul];ring

lemma Lcongr {p q : M → ℝ} (h : ∀ X ∈ S, p X = q X) : functional p = functional q := by
  have hh {Z : M} (hz : star Z = Z) : valZ Z p = valZ Z q := by
    apply dcongr hz;intro X hx
    apply dcongr hz;intro Y hy
    rw [mid,mid,h _ (S.add_mem hx hy),h _ (S.sub_mem hx hy),h _ hx,h _ hy]
  change L p = L q
  rw [L,L,hh (star_one _)]
  simp only [hh (hH _)]

def linSq (X Y : M) := tr (Y*X)^2
lemma Lmixed {X Y : M} (hx : X ∈ S) (hy : Y ∈ S) :
    functional (linSq X * linSq Y) = mid dual X Y := by
  let p (A B : M) := tr (B*A)^4
  have hh (A : M) (ha : A ∈ S) : functional (p A) = dual A := Lpow ha
  have h : linSq X * linSq Y =
      (12:ℝ)⁻¹ • (p (X+Y) + p (X-Y) - (2:ℝ) • p X - (2:ℝ) • p Y) := by
    funext T
    simp only [Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,
      p,linSq,mul_add,mul_sub,map_add,map_sub]
    ring
  rw [h,map_smul,map_sub,map_sub,map_add,map_smul,map_smul,hh _ (S.add_mem hx hy),
    hh _ (S.sub_mem hx hy),hh X hx,hh Y hy,mid]
  simp only [smul_eq_mul];ring

/-! ## Exclusion of arbitrary finite sums of quadratic squares -/

abbrev J := I × I × Bool
def U (j : J) := if j.2.2 then E j.1 + E j.2.1 else E j.1 - E j.2.1
lemma us (j : J) : U j ∈ S := by
  unfold U;split
  · exact S.add_mem (eS _) (eS _)
  · exact S.sub_mem (eS _) (eS _)
def coeff (q : QuadraticForm ℝ S) (j : J) :=
  (if j.2.2 then (1:ℝ) else -1) * q.polarBilin (e j.1) (e j.2.1) / 8
def liftQ (q : QuadraticForm ℝ S) : M → ℝ := ∑ j, coeff q j • linSq (U j)
lemma liftEq (q : QuadraticForm ℝ S) (x : S) : liftQ q x.val = q x := by
  have hh : q.polarBilin x x = 2 * q x := by
    rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,two_smul,two_mul]
  have h : q x = q.polarBilin (∑ i, coord i x • e i) (∑ i, coord i x • e i) / 2 := by
    rw [expand,hh];ring
  rw [h,map_sum q.polarBilin,LinearMap.sum_apply,Finset.sum_div,liftQ,Finset.sum_apply,Fintype.sum_prod_type]
  simp only [liftQ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    LinearMap.sum_apply,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.sum_div,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool,coeff,U,Bool.false_eq_true,ite_true,ite_false,linSq,
    mul_add,mul_sub,map_add,map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul,
    coord,LinearMap.coe_mk,AddHom.coe_mk,tr_comm x.val (E i),tr_comm x.val (E j)]
  ring
lemma positive (q : QuadraticForm ℝ S) : 0 ≤ functional (liftQ q ^ 2) := by
  rw [sq,liftQ,sum_mul,map_sum]
  convert kernelPSD U us (coeff q) using 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,Lmixed (us i) (us j)]
  simp only [smul_eq_mul,mul_assoc]
theorem noSOS : ¬ ∃ (n : ℕ) (qs : Fin n → QuadraticForm ℝ S),
    ∀ x : S, f x.val = ∑ i, qs i x ^ 2 := by
  rintro ⟨n,qs,h⟩
  have hh : functional f = functional (∑ i, (liftQ (qs i))^2) := by
    apply Lcongr
    intro X hx
    rw [h ⟨X,hx⟩,Finset.sum_apply]
    exact sum_congr rfl fun i _ => by rw [Pi.pow_apply,liftEq _ ⟨X,hx⟩]
  rw [map_sum] at hh
  have h' : 0 ≤ L f := by
    change 0 ≤ functional f
    rw [hh]
    exact sum_nonneg fun i _ => positive (qs i)
  rw [Lneg] at h'
  norm_num at h'

/-! ## The Frobenius estimate and the Jensen inequality -/

def R (X : M) := tr (star X * X)
lemma rn (X : M) : R X = ∑ i, ∑ j, ‖X i j‖^2 := by
  let ρ : Q →ₗ[ℝ] ℝ := ⟨⟨fun x : Q => x.re, by intros; rfl⟩, by intros; rfl⟩
  change ρ (trace (star X * X)) = _
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (star (X i j)* X i j).re = _
  rw [Quaternion.star_mul_self,Quaternion.re_coe,Quaternion.normSq_eq_norm_mul_self,sq]

lemma Rpos {X : M} (h : X ≠ 0) : 0 < R X := by
  rw [rn]
  have h' : ∃ i j, X i j ≠ 0 := by
    by_contra! a; exact h (Matrix.ext a)
  obtain ⟨i,j,hij⟩ := h'
  apply sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨i,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,by positivity⟩⟩

lemma Rmul (X Y : M) : R (X * Y) ≤ R X * R Y := by
  have h (i j : N) : ‖(X*Y) i j‖^2 ≤ (∑ a, ‖X i a‖^2) * ∑ a, ‖Y a j‖^2 := by
    rw [Matrix.mul_apply]
    refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun a => ‖X i a‖) (fun a => ‖Y a j‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [norm_mul] using norm_sum_le univ (fun a => X i a * Y a j)
  rw [rn,rn X,rn Y,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (f := fun a j => ‖Y a j‖^2),mul_sum]
  exact sum_le_sum fun j _ => h i j
lemma Req {X : M} (hx : X ∈ S) : R X = -r X := by rw [R,sk hx,neg_mul,map_neg,r]
lemma gR {X : M} (hx : X ∈ S) : g X ≤ r X^2 := by
  have h := Rmul X X
  rw [Req hx,R,squareH hx,←mul_assoc,neg_mul_neg,←sq (r X)] at h
  exact h
lemma fpos {X : M} (hx : X ∈ S) : 0 ≤ f X := by
  rw [f]; linarith [sq_nonneg (r X),gR hx]

lemma balanced {X Y : M} (hx : X ∈ S) (hy : Y ∈ S) (h : r X = r Y) : 0 ≤ m X Y := by
  have ha := sqHe (X:=X*X-Y*Y) (by rw [star_sub,squareH hx,squareH hy])
  simp only [sub_mul,mul_sub,map_sub,←mul_assoc,cyc Y Y X X,cyc X Y Y X] at ha
  have hb := sqSk (X:=X*Y-Y*X) (by
    change star (X*Y-Y*X) = _
    simp only [star_sub,star_mul,sk hx,sk hy,neg_mul_neg,neg_sub])
  simp only [sub_mul,mul_sub,map_sub,←mul_assoc,cyc Y X X Y,cyc Y Y X X,cyc X Y Y X,cyc Y X Y X] at hb
  have up (t : ℝ) := gR (S.add_mem hx (S.smul_mem t hy))
  have a := up 1;have c := up (-1)
  rw [gg,rr] at a c
  unfold g at a c
  unfold m
  rw [h] at a c ⊢
  linarith only [ha,hb,a,c,sq_nonneg (tr (X*Y))]

lemma mpos {X Y : M} (hx : X ∈ S) (hy : Y ∈ S) : 0 ≤ m X Y := by
  by_cases a : X = 0
  · simp [a,m,r]
  by_cases b' : Y = 0
  · simp [b',m,r]
  let t := Real.sqrt (R X / R Y)
  have p := div_pos (Rpos a) (Rpos b')
  have ht : 0 < t := Real.sqrt_pos.mpr p
  have h : r X = r (t • Y) := by
    have hh : t^2 * R Y = R X := by
      rw [show t^2 = _ from Real.sq_sqrt p.le,div_mul_cancel₀ _ (Rpos b').ne']
    rw [Req hx,Req hy] at hh
    simp only [r,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul] at hh ⊢
    linarith
  have d' := balanced hx (S.smul_mem t hy) h
  rw [show m X (t • Y) = t^2*m X Y by
    simp only [m,r,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul];ring] at d'
  exact nonneg_of_mul_nonneg_right d' (by positivity)

lemma mm (Y D : M) (t : ℝ) : m (Y+t • D) D = m Y D+6*t*l D Y+3*t^2*f D := by
  simp only [m,rr,l,f,r,g,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,cyc Y D D D,cyc D Y D D,cyc D D Y D,tr_comm Y D]
  ring
lemma jensen {X Y : M} (hx : X ∈ S) (hy : Y ∈ S) {a b' : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b') (hab : a+b'=1) :
    f (a • X + b' • Y) ≤ a * f X + b' * f Y := by
  let D := X-Y
  have hd : D ∈ S := S.sub_mem hx hy
  have h : X = Y+(1:ℝ) • D := by unfold D; module
  have ht : a • X + b' • Y = Y+a • D := by
    rw [show b'=1-a by linarith];unfold D;module
  have eq : a*f X+b'*f Y-f (a • X + b' • Y) =
      a*b'*(2*m (Y+((1+a)/3) • D) D + (1-a+a^2)/3*f D) := by
    rw [ht,h,ff,ff,mm,show b'=1-a by linarith]
    ring
  apply sub_nonneg.mp
  rw [eq]
  have h1 : 0 ≤ 1-a+a^2 := by nlinarith [sq_nonneg (a-1/2)]
  have h2 := mpos (S.add_mem hy (S.smul_mem ((1+a)/3) hd)) hd
  have h3 := fpos hd
  positivity

/-! ## Polynomial coordinates and unrestricted sums of squares -/

abbrev V := Fin 136 → ℝ
abbrev Poly := MvPolynomial (Fin 136) ℝ
def chart : V ≃ₗ[ℝ] S := LinearEquiv.ofFinrankEq V S (by simp [V,dim])
def mat (T : V ≃ₗ[ℝ] S) := S.subtype.comp T.toLinearMap
def form (T : V ≃ₗ[ℝ] S) (x : V) := f (mat T x)
theorem formula (T : V ≃ₗ[ℝ] S) (x : V) :
    form T x = 3 * R (mat T x)^2 - 2*tr ((star (mat T x) * mat T x)^2) := by
  have h : mat T x ∈ S := (T x).property
  rw [Req h,sk h,neg_mul,sq (-(mat T x*mat T x)),neg_mul_neg,←mul_assoc]
  unfold form f g;ring

theorem convex (T : V ≃ₗ[ℝ] S) : ConvexOn ℝ Set.univ (form T) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b' ha hb hab
  unfold form
  rw [map_add,map_smul,map_smul]
  exact jensen (T x).property (T y).property ha hb hab

theorem not_sos (T : V ≃ₗ[ℝ] S) :
    ¬ ∃ (n : ℕ) (qs : Fin n → QuadraticForm ℝ V), ∀ x, form T x = ∑ i, qs i x ^ 2 := by
  rintro ⟨n,q,h⟩
  apply noSOS
  refine ⟨n,fun i => (q i).comp T.symm.toLinearMap,fun x => ?_⟩
  simpa only [form,mat,LinearMap.comp_apply,LinearEquiv.coe_coe,T.apply_symm_apply,
    Submodule.subtype_apply,QuadraticMap.comp_apply] using h (T.symm x)

def basisM (T : V ≃ₗ[ℝ] S) (i : Fin 136) := mat T (Pi.single i 1)
lemma basis_eq (T : V ≃ₗ[ℝ] S) (x : V) : ∑ i, x i • basisM T i = mat T x := by
  unfold basisM
  simp only [← map_smul,←map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply,Pi.single_apply]
open MvPolynomial
def qp (T : V ≃ₗ[ℝ] S) (Z : M) : Poly :=
  ∑ i, ∑ j, C (tr (Z*basisM T i*basisM T j)) * X i * X j
theorem qhom (T : V ≃ₗ[ℝ] S) (Z : M) : (qp T Z).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact ((isHomogeneous_C (Fin 136) _).mul (isHomogeneous_X ℝ i)).mul (isHomogeneous_X ℝ j)
lemma qeval (T : V ≃ₗ[ℝ] S) (Z : M) (x : V) :
    eval x (qp T Z) = tr (Z*mat T x*mat T x) := by
  simp only [qp,map_sum,map_mul,eval_C,eval_X]
  rw [←basis_eq T x,mul_sum _ _ Z,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_smul_comm,smul_mul_assoc,map_smul]
  simp only [smul_eq_mul];ring
def quartic (T : V ≃ₗ[ℝ] S) : Poly :=
  C 3 * (qp T 1)^2 - C 2 * ∑ i, (qp T (H i))^2
theorem hom (T : V ≃ₗ[ℝ] S) : (quartic T).IsHomogeneous 4 :=
  ((isHomogeneous_C (Fin 136) _).mul ((qhom T 1).pow 2)).sub
    ((isHomogeneous_C (Fin 136) _).mul (IsHomogeneous.sum _ _ 4 fun i _ => (qhom T (H i)).pow 2))
theorem eval_eq (T : V ≃ₗ[ℝ] S) (x : V) : eval x (quartic T) = form T x := by
  have h : mat T x ∈ S := (T x).property
  simp only [quartic,map_sub,map_sum,map_mul,map_pow,eval_C,qeval,one_mul,form,f,r,g]
  have p := pairH (squareH h) (mat T x * mat T x)
  simp only [←mul_assoc,←sq (tr _)] at p
  rw [p]

def line (x : V) : Poly →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)
lemma lineC (x : V) (a : ℝ) : line x (C a) = Polynomial.C a := by simp [line]
lemma lineX (x : V) (i : Fin 136) :
    line x (X i) = Polynomial.C (x i)*Polynomial.X := by simp [line]
lemma jet (p : Poly) : ∃ (c : ℝ) (u : V →ₗ[ℝ] ℝ) (q : QuadraticForm ℝ V),
    ∀ x, (line x p).coeff 0 = c ∧ (line x p).coeff 1 = u x ∧ (line x p).coeff 2 = q x := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a,0,0,fun x => by simp [lineC,Polynomial.coeff_C]⟩
  | add p s hp hs =>
    obtain ⟨a,u,q,h⟩ := hp; obtain ⟨b',v,r',h'⟩ := hs
    exact ⟨a+b',u+v,q+r',fun x => by simp [h x,h' x]⟩
  | mul_X p i hp =>
    obtain ⟨a,u,q,h⟩ := hp
    let z : V →ₗ[ℝ] ℝ := LinearMap.proj i
    refine ⟨0,a • z,QuadraticMap.linMulLin u z,fun x => ?_⟩
    rw [map_mul,lineX,← mul_assoc]
    simp only [Polynomial.coeff_mul_X_zero,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,
      h x,z,LinearMap.proj_apply,LinearMap.smul_apply,smul_eq_mul,QuadraticMap.linMulLin_apply]
    simp
lemma lineQuartic (T : V ≃ₗ[ℝ] S) (x : V) :
    line x (quartic T) = Polynomial.C (form T x) * Polynomial.X^4 := by
  apply Polynomial.funext
  intro t
  have h : (Polynomial.evalRingHom t).comp (line x) = eval (t • x) := by
    apply MvPolynomial.ringHom_ext
    · intro r'; simp [lineC]
    · intro i; simp [lineX];ring
  have a := DFunLike.congr_fun h (quartic T)
  change Polynomial.eval t (line x (quartic T)) = _ at a
  rw [a,eval_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  simp only [form,map_smul,f,r,g,smul_mul_assoc,mul_smul_comm,smul_eq_mul];ring

lemma asList {p : Poly} (hp : IsSumSq p) :
    ∃ n : ℕ, ∃ q : Fin n → Poly, p = ∑ i, (q i)^2 := by
  induction hp with
  | zero => exact ⟨0,0,by simp⟩
  | sq_add a h ih =>
    obtain ⟨n,q,rfl⟩ := ih
    exact ⟨n+1,Fin.cons a q,by simp [Fin.sum_univ_succ,sq]⟩

lemma recover {n : ℕ} (p : Fin n → Polynomial ℝ) (c : ℝ)
    (h : Polynomial.C c * Polynomial.X ^ 4 = ∑ i, (p i)^2) :
    c = ∑ i, ((p i).coeff 2)^2 := by
  have hh (j : ℕ) : (if j = 4 then c else 0) = ∑ i, ((p i)^2).coeff j := by
    rw [←Polynomial.finsetSum_coeff,←h,Polynomial.coeff_C_mul_X_pow]
  have vanish (j : ℕ) (a : ∑ i, ((p i).coeff j)^2 = 0) (i : Fin n) : (p i).coeff j = 0 := by
    have b' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ((p k).coeff j))).mp a i (mem_univ i)
    exact sq_eq_zero_iff.mp b'
  have z : ∀ i, (p i).coeff 0 = 0 := by
    apply vanish
    simpa [sq] using (hh 0).symm
  have w : ∀ i, (p i).coeff 1 = 0 := by
    apply vanish
    have a : antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by decide
    simpa [sq,Polynomial.coeff_mul,a,z] using (hh 2).symm
  have a : antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} := by decide
  simpa [sq,Polynomial.coeff_mul,a,z,w] using hh 4
theorem not_sum_sq (T : V ≃ₗ[ℝ] S) : ¬ IsSumSq (quartic T) := by
  intro hp
  obtain ⟨n,p,e'⟩ := asList hp
  choose c u q h using fun i => jet (p i)
  apply not_sos T
  refine ⟨n,q,fun x => ?_⟩
  have hx := lineQuartic T x
  rw [e',map_sum] at hx
  have s : Polynomial.C (form T x)*Polynomial.X^4 = ∑ i, (line x (p i))^2 := by
    simpa only [map_pow] using hx.symm
  rw [recover (fun i => line x (p i)) _ s]
  exact sum_congr rfl fun i _ => by rw [(h i x).2.2]

theorem poly_obstruction (T : V ≃ₗ[ℝ] S) :
    ¬ ∃ (n : ℕ) (q : Fin n → Poly), ∀ x, form T x = ∑ i, (eval x (q i))^2 := by
  rintro ⟨n,q,h⟩
  have e' : quartic T = ∑ i, q i ^ 2 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_eq,h,map_sum]
    simp only [map_pow]
  apply not_sum_sq T
  rw [e']
  exact IsSumSq.sum_sq univ q

theorem degree (T : V ≃ₗ[ℝ] S) : (quartic T).totalDegree = 4 := by
  apply (hom T).totalDegree
  intro h
  exact not_sum_sq T (h.symm ▸ IsSumSq.zero)

theorem convex_nonSOS_136 (T : V ≃ₗ[ℝ] S) :
    (quartic T).IsHomogeneous 4 ∧ (∀ x, eval x (quartic T) = form T x) ∧
    ConvexOn ℝ Set.univ (form T) ∧ ¬ IsSumSq (quartic T) ∧
    ¬ (∃ (n : ℕ) (qs : Fin n → QuadraticForm ℝ V), ∀ x, form T x = ∑ i, qs i x ^ 2) :=
  ⟨hom T,eval_eq T,convex T,not_sum_sq T,not_sos T⟩

theorem example_136 : ∃ p : MvPolynomial (Fin 136) ℝ, p.IsHomogeneous 4 ∧
    ConvexOn ℝ Set.univ (fun x => eval x p) ∧ ¬ IsSumSq p := by
  refine ⟨quartic chart,hom chart,?_,not_sum_sq chart⟩
  simp only [eval_eq]
  exact convex chart
/-- The quartic in real coordinates, in any real linear chart. -/
theorem witness (T : V ≃ₗ[ℝ] S) :
    (quartic T).IsHomogeneous 4 ∧ (quartic T).totalDegree = 4 ∧
    (∀ x, eval x (quartic T) = 3 * (∑ i, ∑ j, ‖mat T x i j‖^2)^2 -
      2*tr ((star (mat T x) * mat T x)^2)) ∧
    ConvexOn ℝ Set.univ (fun x => eval x (quartic T)) ∧
    ¬ IsSumSq (quartic T) ∧
    ¬ (∃ (n : ℕ) (q : Fin n → Poly), ∀ x, eval x (quartic T) = ∑ i, (eval x (q i))^2) := by
  refine ⟨hom T,degree T,fun x => ?_,?_,not_sum_sq T,?_⟩
  · rw [eval_eq,formula,rn]
  · simp only [eval_eq];exact convex T
  · simp only [eval_eq];exact poly_obstruction T

#print axioms ConvexNonSOS136.witness
#print axioms ConvexNonSOS136.formula
#print axioms ConvexNonSOS136.convex_nonSOS_136
#print axioms ConvexNonSOS136.example_136

end ConvexNonSOS136
