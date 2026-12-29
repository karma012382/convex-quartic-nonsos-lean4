import ConvexNonSOS112.Core

/-!
# Value: the dual functional takes the value `24 * (-80072)` on the quartic; the 112 cells
-/

set_option linter.style.longLine false
open Finset
namespace ConvexNonSOS112

/-! ## Part E. The value on the quartic -/
/-- `1` on the 112 kept cells, `0` on the 13 deleted ones -/
def kap (c : Cell) : ℤ := bif Nat.beq c.1.1 0 && !inY c.2 then 0 else 1

/-- the functional on a product of four coordinates: the `24` orders fall into `6` groups of `4` -/
def full (d1 dd2 d3 d4 : Cell) : ℤ :=
  4 * (m0 d1 dd2 d3 d4 + m0 d3 d4 d1 dd2 + m0 d1 d3 dd2 d4 + m0 dd2 d4 d1 d3 + m0 d1 d4 dd2 d3 + m0 dd2 d3 d1 d4)

lemma pick (e1 e2 e3 e4 : Cell) (kk1 k2 k3 k4 : ℝ) :
    ∑ c1, ∑ c2, ∑ c3, ∑ c4, (m0 c1 c2 c3 c4 : ℝ) * ((if c1 = e1 then kk1 else 0) * (if c2 = e2 then k2 else 0) *
      (if c3 = e3 then k3 else 0) * (if c4 = e4 then k4 else 0)) = m0 e1 e2 e3 e4 * (kk1 * k2 * k3 * k4) := by
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true]

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Cell → V) (l : Cell → V →ₗ[ℝ] ℝ)
  (hw : ∀ c d, l d (w c) = if c = d then (kap d : ℝ) else 0)
include hw
lemma Lf_prod (d1 dd2 d3 d4 : Cell) : Lf w (fun x => l d1 x * l dd2 x * l d3 x * l d4 x) =
    ((full d1 dd2 d3 d4 * (kap d1 * kap dd2 * kap d3 * kap d4) : ℤ) : ℝ) := by
  simp only [Lf, D4_prod, hw, mul_add, sum_add_distrib]
  simp only [pick]
  have a (c1 c2 c3 c4 : Cell) := (m0_sw c1 c2 c3 c4).1
  have b (c1 c2 c3 c4 : Cell) := (m0_sw c1 c2 c3 c4).2
  rw [b d1 dd2 d3 d4, b d1 d3 dd2 d4, b d1 d4 dd2 d3, a d1 dd2 d3 d4, a d1 dd2 d4 d3, b d1 dd2 d3 d4,
    b dd2 d3 d1 d4, b dd2 d4 d1 d3, a d1 d3 dd2 d4, a d1 d3 d4 dd2, b d1 d3 dd2 d4,
    a dd2 d3 d1 d4, a dd2 d3 d4 d1, b dd2 d3 d1 d4, b d3 d4 d1 dd2,
    a d1 d4 dd2 d3, a d1 d4 d3 dd2, b d1 d4 dd2 d3, a dd2 d4 d1 d3, a dd2 d4 d3 d1, b dd2 d4 d1 d3,
    a d3 d4 d1 dd2, a d3 d4 dd2 d1, b d3 d4 d1 dd2]
  unfold full; push_cast; ring
end

/-- the coordinates of a tensor given by linear forms -/
def ten {V : Type*} [AddCommGroup V] [Module ℝ V] (l : Cell → V →ₗ[ℝ] ℝ) (x : V) : Fin 5 → Fin 5 → Fin 5 → ℝ :=
  fun a j k => l (a, (j, k)) x
def fk (d1 dd2 d3 d4 : Cell) : ℤ := full d1 dd2 d3 d4 * (kap d1 * kap dd2 * kap d3 * kap d4)

/-- the five contractions at fixed summation indices -/
def wd (x x' y y' z z' : Fin 5) : ℤ :=
  9 * fk (x, (y, z)) (x, (y, z)) (x', (y', z')) (x', (y', z'))
  - 4 * (fk (x, (y, z)) (x', (y, z)) (x, (y', z')) (x', (y', z'))
    + fk (x, (y, z)) (x, (y', z)) (x', (y, z')) (x', (y', z'))
    + fk (x, (y, z)) (x, (y, z')) (x', (y', z)) (x', (y', z')))
  + 8 * fk (x, (y, z)) (x, (y', z')) (x', (y, z')) (x', (y', z))

lemma F_words (X : Fin 5 → Fin 5 → Fin 5 → ℝ) : CubeConvex.F X = ∑ x, ∑ x', ∑ y, ∑ y', ∑ z, ∑ z',
    (9 * (X x y z * X x y z * X x' y' z' * X x' y' z')
     - 4 * (X x y z * X x' y z * X x y' z' * X x' y' z' + X x y z * X x y' z * X x' y z' * X x' y' z'
       + X x y z * X x y z' * X x' y' z * X x' y' z')
     + 8 * (X x y z * X x y' z' * X x' y z' * X x' y' z)) := by
  rw [CubeConvex.F, CubeConvex.nsq_net, CubeConvex.P1_net, CubeConvex.P2_net, CubeConvex.P3_net, CubeConvex.T_net]
  simp only [CubeConvex.q4, CubeConvex.net, CubeConvex.sum2, Fin.prod_univ_four, CubeConvex.e1, CubeConvex.eK, CubeConvex.eS]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]

theorem Lf_F {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Cell → V) (l : Cell → V →ₗ[ℝ] ℝ)
    (hw : ∀ c d, l d (w c) = if c = d then (kap d : ℝ) else 0) :
    Lf w (fun x => CubeConvex.F (ten l x)) = ((∑ x, ∑ x', ∑ y, ∑ y', ∑ z, ∑ z', wd x x' y y' z z' : ℤ) : ℝ) := by
  simp only [F_words, ten, Lf_sum, Int.cast_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => sum_congr rfl fun y _ => sum_congr rfl fun y' _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
  have p := Lf_prod w l hw
  have e (A B C D E : V → ℝ) : Lf w (fun v => 9 * A v - 4 * (B v + C v + D v) + 8 * E v) =
      9 * Lf w A - 4 * (Lf w B + Lf w C + Lf w D) + 8 * Lf w E := by
    have : (fun v => 9 * A v - 4 * (B v + C v + D v) + 8 * E v) =
        fun v => (9 * A v + (-4) * (B v + C v + D v)) + 8 * E v := by funext v; ring
    rw [this, Lf_add, Lf_add, Lf_smul, Lf_smul, Lf_smul, Lf_add w (fun v => B v + C v), Lf_add]; ring
  rw [e (fun v => _ * _ * _ * _) (fun v => _ * _ * _ * _) (fun v => _ * _ * _ * _) (fun v => _ * _ * _ * _) (fun v => _ * _ * _ * _)]
  rw [p, p, p, p, p]
  unfold wd fk; push_cast; ring

def s5 (f : Fin 5 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4
/-- the sum over the last two axes for fixed values on the first axis -/
def gv (x x' : Fin 5) : ℤ := s5 fun y => s5 fun y' => s5 fun z => s5 fun z' => wd x x' y y' z z'
lemma nbeq : ∀ c : Fin 5, Nat.beq c.1 0 = decide (c = 0) := by decide
lemma gv_pat (a a' b b' : Fin 5) (h : a = a' ↔ b = b') (h0 : a = 0 ↔ b = 0) (h1 : a' = 0 ↔ b' = 0) : gv a a' = gv b b' := by
  let f : Bool → Fin 5 := fun i => bif i then a' else a
  let g : Bool → Fin 5 := fun i => bif i then b' else b
  have p := m0_pat f g (by intro i j; cases i <;> cases j <;> simp [f, g, h, eq_comm])
    (by intro i; cases i <;> simp [f, g, h0, h1])
  have k (i : Bool) (s : S) : kap (f i, s) = kap (g i, s) := by
    unfold kap; simp only [nbeq]; cases i <;> simp [f, g, h0, h1]
  have q (i1 i2 i3 i4 : Bool) (s1 s2 s3 s4 : S) : fk (f i1, s1) (f i2, s2) (f i3, s3) (f i4, s4) =
      fk (g i1, s1) (g i2, s2) (g i3, s3) (g i4, s4) := by unfold fk full; simp only [p, k]
  have r (y y' z z' : Fin 5) : wd a a' y y' z z' = wd b b' y y' z z' := by
    have h1 := q false false true true (y, z) (y, z) (y', z') (y', z')
    have h2 := q false true false true (y, z) (y, z) (y', z') (y', z')
    have h3 := q false false true true (y, z) (y', z) (y, z') (y', z')
    have h4 := q false false true true (y, z) (y, z') (y', z) (y', z')
    have h5 := q false false true true (y, z) (y', z') (y, z') (y', z)
    simp only [f, g, Bool.cond_true, Bool.cond_false] at h1 h2 h3 h4 h5
    unfold wd; rw [h1, h2, h3, h4, h5]
  unfold gv; simp only [r]
lemma gv_sum : ∑ x, ∑ x', ∑ y, ∑ y', ∑ z, ∑ z', wd x x' y y' z z' =
    gv 0 0 + 4 * gv 0 1 + 4 * gv 1 0 + 4 * gv 1 1 + 12 * gv 1 2 := by
  have e (x x' : Fin 5) : ∑ y, ∑ y', ∑ z, ∑ z', wd x x' y y' z z' = gv x x' := by simp only [Fin.sum_univ_five, gv, s5]
  simp only [e]
  have h : ∀ x x' : Fin 5, gv x x' = if x = 0 then (if x' = 0 then gv 0 0 else gv 0 1) else if x' = 0 then gv 1 0 else
      if x = x' then gv 1 1 else gv 1 2 := by
    intro x x'
    split_ifs with a b b c
    · rw [a, b]
    · rw [a]; exact gv_pat _ _ _ _ (by simp [Ne.symm b]) (by simp) (by simp [b])
    · rw [b]; exact gv_pat _ _ _ _ (by simp [a]) (by simp [a]) (by simp)
    · rw [← c]; exact gv_pat _ _ _ _ (by simp) (by simp [a]) (by simp [a])
    · exact gv_pat _ _ _ _ (by simp [c]) (by simp [a]) (by simp [b])
  rw [sum_congr rfl fun x _ => sum_congr rfl fun x' _ => h x x']
  simp only [Fin.sum_univ_five, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  ring

lemma value : gv 0 0 + 4 * gv 0 1 + 4 * gv 1 0 + 4 * gv 1 1 + 12 * gv 1 2 = 24 * (-80072) := by decide +kernel

/-! ## Part F. The 112 coordinates -/
/-- the cell of a coordinate: `0..11` is the block `j < 3, k < 4` of the slice `a = 0`, `12..111` the slices `a = 1..4` -/
def cell (i : Fin 112) : Cell :=
  if i.1 < 12 then (0, (Fin.ofNat 5 (i.1 / 4), Fin.ofNat 5 (i.1 % 4)))
  else (Fin.ofNat 5 ((i.1 + 13) / 25), (Fin.ofNat 5 ((i.1 + 13) / 5), Fin.ofNat 5 (i.1 + 13)))
/-- number of a cell in the certificate file -/
def num (c : Cell) : ℕ := 25 * c.1.1 + 5 * c.2.1.1 + c.2.2.1
/-- the thirteen deleted cells -/
def deleted : Finset Cell := {(0, (0, 4)), (0, (1, 4)), (0, (2, 4)), (0, (3, 0)), (0, (3, 1)), (0, (3, 2)), (0, (3, 3)), (0, (3, 4)),
  (0, (4, 0)), (0, (4, 1)), (0, (4, 2)), (0, (4, 3)), (0, (4, 4))}
/-- coordinate number of a kept cell -/
def idx (c : Cell) : Fin 112 := if c.1 = 0 then Fin.ofNat 112 (4 * c.2.1.1 + c.2.2.1) else Fin.ofNat 112 (num c - 13)

lemma idx_cell : ∀ i, idx (cell i) = i ∧ cell i ∉ deleted := by decide +kernel
lemma cell_idx : ∀ c, c ∉ deleted → cell (idx c) = c := by decide +kernel
lemma kap_eq : ∀ c, kap c = if c ∈ deleted then 0 else 1 := by decide +kernel
/-- the coordinates are listed in increasing order of the cell number -/
lemma num_mono : ∀ i j : Fin 112, i < j → num (cell i) < num (cell j) := by decide +kernel
theorem cells_partition : Function.Injective cell ∧ (Set.range cell) = {c | c ∉ deleted} ∧ deleted.card = 13 ∧
    Fintype.card Cell = 125 := by
  refine ⟨fun i j h => ?_, ?_, by decide +kernel, by simp [Cell, S]⟩
  · rw [← (idx_cell i).1, h, (idx_cell j).1]
  · ext c; constructor
    · rintro ⟨i, rfl⟩; exact (idx_cell i).2
    · intro h; exact ⟨idx c, cell_idx c h⟩

#print axioms Lf_F
#print axioms gv_sum
#print axioms value
#print axioms cells_partition

end ConvexNonSOS112
