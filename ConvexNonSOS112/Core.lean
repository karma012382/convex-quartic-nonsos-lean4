import CubeConvex

/-!
# Core: exact elimination test, the three integer tables, the dual functional

`psd_sound` turns a kernel evaluation of fraction-free elimination into nonnegativity of a real quadratic form.
`Lf` is the dual functional of `data/convex112_dual.json`, written on real functions by fourth differences.
-/

set_option linter.style.longLine false
open Finset
namespace ConvexNonSOS112

/-! ## Part A. Upper triangular integer forms and an exact elimination test -/

/-- `dot r v = ∑ rᵢ vᵢ` -/
def dot : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, y :: ys => a * y + dot as ys

/-- `tri T v = ∑_{i ≤ j} T_{i,j-i} vᵢ vⱼ` -/
def tri : List (List ℤ) → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, y :: ys => y * dot r (y :: ys) + tri rs ys

def lin (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (b * ·)
  | x :: xs, [] => (x :: xs).map (a * ·)
  | x :: xs, y :: ys => (a * x + b * y) :: lin a b xs ys

def linT (a b : ℤ) : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], B => B.map fun r => r.map (b * ·)
  | r :: A, [] => (r :: A).map fun r => r.map (a * ·)
  | r :: A, s :: B => lin a b r s :: linT a b A B

/-- the triangular form of `(∑ rᵢ vᵢ)²` -/
def sqT : List ℤ → List (List ℤ)
  | [] => []
  | r :: rs => (r * r :: rs.map (2 * r * ·)) :: sqT rs

lemma dot_map (c : ℤ) (r : List ℤ) (v : List ℝ) : dot (r.map (c * ·)) v = c * dot r v := by
  induction r generalizing v with
  | nil => simp [dot]
  | cons a r ih => cases v with
    | nil => simp [dot]
    | cons y v => simp only [List.map_cons, dot, ih]; push_cast; ring

lemma tri_map (c : ℤ) (T : List (List ℤ)) (v : List ℝ) :
    tri (T.map fun r => r.map (c * ·)) v = c * tri T v := by
  induction T generalizing v with
  | nil => simp [tri]
  | cons a r ih => cases v with
    | nil => simp [tri]
    | cons y v => simp only [List.map_cons, tri, ih, dot_map]; ring

lemma dot_lin (a b : ℤ) (r s : List ℤ) (v : List ℝ) :
    dot (lin a b r s) v = a * dot r v + b * dot s v := by
  induction r generalizing s v with
  | nil => simp [lin, dot, dot_map]
  | cons x r ih => cases s with
    | nil => simp only [lin, dot_map]; simp [dot]
    | cons z s => cases v with
      | nil => simp [lin, dot]
      | cons y v => simp only [lin, dot, ih]; push_cast; ring

lemma tri_lin (a b : ℤ) (A B : List (List ℤ)) (v : List ℝ) :
    tri (linT a b A B) v = a * tri A v + b * tri B v := by
  induction A generalizing B v with
  | nil => simp [linT, tri, tri_map]
  | cons x r ih => cases B with
    | nil => simp only [linT, tri_map]; simp [tri]
    | cons z s => cases v with
      | nil => simp [linT, tri]
      | cons y v => simp only [linT, tri, ih, dot_lin]; ring

lemma tri_sq (r : List ℤ) (v : List ℝ) : tri (sqT r) v = dot r v ^ 2 := by
  induction r generalizing v with
  | nil => simp [sqT, tri, dot]
  | cons x r ih => cases v with
    | nil => simp [sqT, tri, dot]
    | cons y v => simp only [sqT, tri, dot, ih, dot_map]; push_cast; ring

def gcdT (T : List (List ℤ)) : ℕ := T.foldr (fun r g => r.foldr (fun x g => Nat.gcd x.natAbs g) g) 0

/-- divide by a common factor; the division is tested, so soundness needs no gcd theory -/
def red (T : List (List ℤ)) : List (List ℤ) :=
  let g : ℤ := gcdT T
  let T' := T.map fun r => r.map (· / g)
  if 0 < g ∧ (T'.map fun r => r.map (g * ·)) = T then T' else T

lemma red_pos (T : List (List ℤ)) (v : List ℝ) (h : 0 ≤ tri (red T) v) : 0 ≤ tri T v := by
  unfold red at h
  simp only at h
  split_ifs at h with hg
  · rw [← hg.2, tri_map]
    exact mul_nonneg (by exact_mod_cast hg.1.le) h
  · exact h

/-- fraction-free symmetric elimination; zero pivots need a zero row -/
def psd : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] :: _ => false
  | n + 1, (d :: r) :: rs =>
    if 0 < d then psd n (red (linT (4 * d) (-1) rs (sqT r)))
    else d == 0 && r.all (· == 0) && psd n rs

lemma dot_zero (r : List ℤ) (h : r.all (· == 0) = true) (v : List ℝ) : dot r v = 0 := by
  induction r generalizing v with
  | nil => simp [dot]
  | cons x r ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases v with
    | nil => simp [dot]
    | cons y v => simp [dot, h.1, ih h.2]

theorem psd_sound (n : ℕ) (T : List (List ℤ)) (h : psd n T = true) (v : List ℝ) : 0 ≤ tri T v := by
  induction n generalizing T v with
  | zero => cases T with
    | nil => simp [tri]
    | cons r T => simp [psd] at h
  | succ n ih => match T with
    | [] => simp [tri]
    | [] :: _ => simp [psd] at h
    | (d :: r) :: rs => cases v with
      | nil => simp [tri]
      | cons y v =>
        rw [psd] at h
        split_ifs at h with hd
        · have a := red_pos _ v (ih _ h v)
          rw [tri_lin, tri_sq] at a
          have hd' : (0 : ℝ) < d := by exact_mod_cast hd
          simp only [tri, dot]
          push_cast at a
          have e : 4 * (d : ℝ) * (y * (d * y + dot r v) + tri rs v) =
              (2 * d * y + dot r v) ^ 2 + (4 * d * tri rs v + -1 * dot r v ^ 2) := by ring
          have : 0 ≤ 4 * (d : ℝ) * (y * (d * y + dot r v) + tri rs v) := by
            rw [e]; positivity
          exact nonneg_of_mul_nonneg_right this (by positivity)
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          simp only [tri, dot, h.1.1, dot_zero r h.1.2]
          simpa using ih rs h.2 v

section blocks
variable {α : Type*} (M : α → α → ℤ)

/-- the triangular form of `∑ M p q y p y q` on a list of indices -/
def rows : List α → List (List ℤ)
  | [] => []
  | p :: l => (M p p :: l.map fun q => M p q + M q p) :: rows l

lemma dot_sum (f : α → ℤ) (y : α → ℝ) (l : List α) :
    dot (l.map f) (l.map y) = (l.map fun q => (f q : ℝ) * y q).sum := by
  induction l with
  | nil => simp [dot]
  | cons p l ih => simp [dot, ih]

lemma tri_rows (y : α → ℝ) (l : List α) :
    tri (rows M l) (l.map y) = (l.map fun p => (l.map fun q => (M p q : ℝ) * (y p * y q)).sum).sum := by
  induction l with
  | nil => simp [rows, tri]
  | cons p l ih =>
    simp only [rows, List.map_cons, tri, dot, dot_sum, ih, List.sum_cons, List.sum_map_add]
    have a : (l.map fun q => ((M p q + M q p : ℤ) : ℝ) * y q).sum * y p =
        (l.map fun q => (M p q : ℝ) * (y p * y q)).sum + (l.map fun q => (M q p : ℝ) * (y q * y p)).sum := by
      rw [← List.sum_map_mul_right, ← List.sum_map_add]
      congr 1; refine List.map_congr_left fun q _ => ?_
      push_cast; ring
    linear_combination a

/-- A form whose matrix vanishes off the classes of `cl` is nonnegative when every class passes the test. -/
theorem psd_blocks [Fintype α] [DecidableEq α] (cl : α → ℕ) (N n : ℕ) (blk : ℕ → List α)
    (hb : ∀ c < N, (blk c).Nodup ∧ ∀ p, p ∈ blk c ↔ cl p = c) (hcl : ∀ p, cl p < N)
    (h0 : ∀ p q, cl p ≠ cl q → M p q = 0) (hpsd : ∀ c < N, psd n (rows M (blk c)) = true)
    (y : α → ℝ) : 0 ≤ ∑ p, ∑ q, (M p q : ℝ) * (y p * y q) := by
  have key (p : α) : ∑ q, (M p q : ℝ) * (y p * y q) =
      ∑ q ∈ univ.filter (fun q => cl q = cl p), (M p q : ℝ) * (y p * y q) := by
    symm; apply sum_subset (filter_subset _ _)
    intro q _ hq
    rw [h0 p q (fun e => hq (by simp [e]))]; simp
  simp only [key]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range N) (g := cl) (fun p _ => mem_range.mpr (hcl p))]
  refine sum_nonneg fun c hc' => ?_
  have hc := mem_range.mp hc'
  have e : (univ.filter fun p => cl p = c) = (blk c).toFinset := by
    ext p; simp [(hb c hc).2 p]
  have a := psd_sound _ _ (hpsd _ hc) ((blk c).map y)
  rw [tri_rows] at a
  convert a using 1
  rw [← List.sum_toFinset _ (hb c hc).1, ← e]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2, e, List.sum_toFinset _ (hb c hc).1]
end blocks

/-! ## Part B. The integer dual: three tables and three forms -/

/-- a position `(j, k)` in a slice -/
abbrev S := Fin 5 × Fin 5

/-- pairing pattern of four indices on one axis with threshold `h`: `0,1` all equal, `2..5` for `12|34`,
`6..9` for `13|24`, `10..13` for `14|23`, `14` for no pairing. The offsets record which values are `≥ h`. -/
def code (h : ℕ) (a b c d : Fin 5) : ℕ :=
  let t (x : Fin 5) : ℕ := bif Nat.ble h x.1 then 1 else 0
  bif Nat.beq a.1 b.1 && Nat.beq c.1 d.1 then (bif Nat.beq a.1 c.1 then t a else 2 + 2 * t a + t c)
  else bif Nat.beq a.1 c.1 && Nat.beq b.1 d.1 then 6 + 2 * t a + t b
  else bif Nat.beq a.1 d.1 && Nat.beq b.1 c.1 then 10 + 2 * t a + t b
  else 14

/-- moments with no index in the slice `a = 0`. A table is one number: the entry in row `r` (code on the second
axis) and column `c` (code on the third) is digit `14 r + c` in base `2^16`, shifted by `2^15`. -/
def TK : ℕ := 0x8000a022a022a0f280004429442944a38000a022a022a0f288c1878d8000a23ba1f6a1418000453e453e439c8000a218a218a14183ad861e8000a1f6a23ba1418000453e453e439c8000a218a218a14183ad861e8000a103a103a1da80004344434442d88000a103a103a1da8830879280004429442944a38000a022a022a0f28000a022a022a0f288c1878d8000453e453e439c8000a23ba1f6a1418000a218a218a14183ad861e8000453e453e439c8000a1f6a23ba1418000a218a218a14183ad861e80004344434442d88000a103a103a1da8000a103a103a1da883087928000a022a022a0f28000a022a022a0f28000a025a025a0f5e467e3df8000a218a218a1418000a218a218a1418000a23ea1f9a144dfc1e3c78000a218a218a1418000a218a218a1418000a1f9a23ea144dfc1e3c78000a103a103a1da8000a103a103a1da8000a106a106a1dde4b2e6968000853e853e87138000853e853e87138000e13ae13ae364f2b2f084800085438543876780008543854387678000e304e304e66cf533f330
/-- moments with two indices in the slice `a = 0` and two outside -/
def TM : ℕ := 0x80008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800089c88000800080006d7780008000800089c880007efa8000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080006d7780008000800089c880008000800089c880007efa80008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800380038000800380008000800089c880008000800089c880008000800389cb80009b4e800080008000800080008000800080008000800080008000800080008000800080007f518000800080007f518000800080039ba580009e61
/-- moments with all four indices in the slice `a = 0` -/
def TN : ℕ := 0x8000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008a1680008000800081a380008000800081a38000901880008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800081a38000800080008a1680008000800081a38000901880008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800081a380008000800081a38000800080008a1680009018800080008000800080008000800080008000800080008000800080008000800080008fa08000800080008fa08000800080008fa08000a968

/-- entry in row `r`, column `c`; the code `14` gives `0` -/
def ent (T r c : ℕ) : ℤ :=
  bif Nat.beq r 14 then 0 else bif Nat.beq c 14 then 0 else
  Int.subNatNat (Nat.mod (Nat.shiftRight T (16 * (14 * r + c))) 65536) 32768
/-- table value at four positions, `0` when an axis has no pairing -/
def Wt (T : ℕ) (s1 s2 s3 s4 : S) : ℤ := ent T (code 3 s1.1 s2.1 s3.1 s4.1) (code 4 s1.2 s2.2 s3.2 s4.2)

/-- effect on codes of exchanging the first two, or the last two, positions -/
def sw (b : Bool) (r : ℕ) : ℕ := (bif b then [0, 1, 2, 3, 4, 5, 10, 12, 11, 13, 6, 8, 7, 9, 14]
  else [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14]).getD r 0
lemma code_sw : ∀ h ∈ [3, 4], ∀ a b c d : Fin 5,
    code h b a c d = sw true (code h a b c d) ∧ code h a b d c = sw false (code h a b c d) ∧ code h a b c d < 15 := by
  decide +kernel
lemma ent_sw : ∀ T ∈ [TK, TM, TN], ∀ b : Bool, ∀ r < 15, ∀ c < 15, ent T (sw b r) (sw b c) = ent T r c := by
  decide +kernel
lemma Wt_sw {T : ℕ} (hT : T ∈ [TK, TM, TN]) (x y z w : S) :
    Wt T y x z w = Wt T x y z w ∧ Wt T x y w z = Wt T x y z w := by
  obtain ⟨a1, a2, a3⟩ := code_sw 3 (by simp) x.1 y.1 z.1 w.1
  obtain ⟨b1, b2, b3⟩ := code_sw 4 (by simp) x.2 y.2 z.2 w.2
  unfold Wt; rw [a1, a2, b1, b2]
  exact ⟨ent_sw T hT _ _ a3 _ b3, ent_sw T hT _ _ a3 _ b3⟩

/-- class of an unordered pair of indices: `0` for equal ones, `1..10` for the ten pairs -/
def cls (a b : Fin 5) : ℕ :=
  bif Nat.beq a.1 b.1 then 0 else bif Nat.ble a.1 b.1 then 1 + b.1 * (b.1 - 1) / 2 + a.1
  else 1 + a.1 * (a.1 - 1) / 2 + b.1
def cl2 (x y : S) : ℕ := 11 * cls x.1 y.1 + cls x.2 y.2

lemma cls_lt : ∀ a b : Fin 5, cls a b < 11 := by decide +kernel
lemma cl2_lt (x y : S) : cl2 x y < 121 := by
  have := cls_lt x.1 y.1; have := cls_lt x.2 y.2; unfold cl2; omega
lemma code_none : ∀ h ∈ [3, 4], ∀ x y z w : Fin 5, cls x y ≠ cls z w →
    code h x y z w = 14 ∧ code h x z y w = 14 ∧ code h x z w y = 14 := by decide +kernel

lemma Wt_off (T : ℕ) (x y z w : S) (h : cl2 x y ≠ cl2 z w) :
    Wt T x y z w = 0 ∧ Wt T x z y w = 0 ∧ Wt T x z w y = 0 := by
  have : cls x.1 y.1 ≠ cls z.1 w.1 ∨ cls x.2 y.2 ≠ cls z.2 w.2 := by
    by_contra hh; push Not at hh; exact h (by unfold cl2; rw [hh.1, hh.2])
  unfold Wt
  rcases this with a | a
  · obtain ⟨a1, a2, a3⟩ := code_none 3 (by simp) _ _ _ _ a
    rw [a1, a2, a3]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a1, a2, a3⟩ := code_none 4 (by simp) _ _ _ _ a
    rw [a1, a2, a3]; simp [ent]

abbrev SS := S × S
/-- the ordered pairs of indices in one class -/
def onAxis (c : ℕ) : List (Fin 5 × Fin 5) :=
  ((List.finRange 5).product (List.finRange 5)).filter fun p => cls p.1 p.2 == c
/-- the ordered pairs of positions in one class, listed as a product over the two axes -/
def blk (c : ℕ) : List SS :=
  ((onAxis (c / 11)).product (onAxis (c % 11))).map fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
/-- the position belongs to the 12 kept cells of the slice `a = 0` -/
def inY (x : S) : Bool := Nat.blt x.1.1 3 && Nat.blt x.2.1 4
/-- the same for the two parts together; deleted positions come first since their rows vanish -/
def blkB (c : ℕ) : List (Bool × SS) :=
  ((blk c).filter fun p => !(inY p.1 && inY p.2)).map (fun p => (true, p)) ++
  (((blk c).filter fun p => inY p.1 && inY p.2).map (fun p => (true, p)) ++ (blk c).map fun p => (false, p))

lemma onAxis_spec (c : ℕ) : (onAxis c).Nodup ∧ ∀ p, p ∈ onAxis c ↔ cls p.1 p.2 = c := by
  refine ⟨((List.nodup_finRange 5).product (List.nodup_finRange 5)).filter _, fun p => ?_⟩
  simp only [onAxis, List.mem_filter, beq_iff_eq, and_iff_right_iff_imp]
  exact fun _ => List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
lemma blk_spec (c : ℕ) : (blk c).Nodup ∧ ∀ p, p ∈ blk c ↔ cl2 p.1 p.2 = c := by
  constructor
  · refine ((onAxis_spec _).1.product (onAxis_spec _).1).map fun a b h => ?_
    simp only [Prod.mk.injEq] at h
    ext <;> simp [h]
  · intro p
    have h : p ∈ blk c ↔ (p.1.1, p.2.1) ∈ onAxis (c / 11) ∧ (p.1.2, p.2.2) ∈ onAxis (c % 11) := by
      rw [← List.mem_product (a := (p.1.1, p.2.1)) (b := (p.1.2, p.2.2)), blk, List.mem_map]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hr; exact ⟨_, hr, rfl⟩
    rw [h, (onAxis_spec _).2, (onAxis_spec _).2]
    have a := cls_lt p.1.1 p.2.1; have b := cls_lt p.1.2 p.2.2
    unfold cl2; simp only; omega
lemma blkB_spec (c : ℕ) : (blkB c).Nodup ∧ ∀ p, p ∈ blkB c ↔ cl2 p.2.1 p.2.2 = c := by
  have n := (blk_spec c).1
  have inj (b : Bool) : Function.Injective fun p : SS => (b, p) := fun x y h => (Prod.mk.inj h).2
  constructor
  · refine List.nodup_append'.mpr ⟨(n.filter _).map (inj _), List.nodup_append'.mpr
      ⟨(n.filter _).map (inj _), n.map (inj _), ?_⟩, ?_⟩
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; simp at h
    · intro x hx hy
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      rcases hy with ⟨b, hb, h⟩ | ⟨b, _, h⟩
      · have : b = a := (Prod.mk.inj h).2
        subst this; simp_all
      · simp at h
  · rintro ⟨b, p⟩
    rw [← (blk_spec c).2 p]
    simp only [blkB, List.mem_append, List.mem_map, List.mem_filter]
    cases b <;> cases h2 : inY p.1 <;> cases h3 : inY p.2 <;> simp [h2, h3]

/-- representative class: on each axis only the types of the two values matter -/
def rp (c : ℕ) : ℕ :=
  11 * [0, 1, 1, 1, 4, 4, 4, 4, 4, 4, 10].getD (c / 11) 0 + [0, 1, 1, 1, 1, 1, 1, 7, 7, 7, 7].getD (c % 11) 0
/-- the twelve types of blocks -/
def reps : List ℕ := [0, 1, 7, 11, 12, 18, 44, 45, 51, 110, 111, 117]
lemma rp_mem : ∀ c < 121, rp c ∈ reps := by decide +kernel

/-- symmetrised form in one matrix `C`, with rows from positions 1,2 and columns from positions 3,4 -/
def Mpair (T : ℕ) (p q : SS) : ℤ := Wt T p.1 q.1 p.2 q.2 + Wt T p.1 q.1 q.2 p.2
/-- form in the trace part `t` (tag `false`) and the slice part `u` (tag `true`) -/
def Mtr (p q : Bool × SS) : ℤ :=
  match p.1, q.1 with
  | false, false => 12 * Wt TK p.2.1 p.2.2 q.2.1 q.2.2 +
      3 * (Wt TK p.2.1 q.2.1 p.2.2 q.2.2 + Wt TK p.2.1 q.2.1 q.2.2 p.2.2)
  | true, false => 24 * Wt TM p.2.1 p.2.2 q.2.1 q.2.2
  | true, true => 4 * (Wt TN p.2.1 p.2.2 q.2.1 q.2.2 + Wt TN p.2.1 q.2.1 p.2.2 q.2.2 +
      Wt TN p.2.1 q.2.1 q.2.2 p.2.2)
  | false, true => 0

/-! ## Part C. The functional on real functions and its positivity on squares -/

/-- a cell `(a, (j, k))` of the `5 × 5 × 5` array -/
abbrev Cell := Fin 5 × S

/-- weight of the ordered quadruple `(c1, c2 | c3, c4)`: the first axis pairs `12|34` -/
def m0 (c1 c2 c3 c4 : Cell) : ℤ :=
  bif Nat.beq c1.1.1 c2.1.1 && Nat.beq c3.1.1 c4.1.1 then
    bif Nat.beq c1.1.1 0 then
      bif Nat.beq c3.1.1 0 then Wt TN c1.2 c2.2 c3.2 c4.2 else 6 * Wt TM c1.2 c2.2 c3.2 c4.2
    else bif Nat.beq c3.1.1 0 then 0 else 3 * Wt TK c1.2 c2.2 c3.2 c4.2
  else 0

/-- weight on the first axis as a function of the two values -/
def mw (a a' : Fin 5) (s1 s2 s3 s4 : S) : ℤ :=
  if a = 0 then (if a' = 0 then Wt TN s1 s2 s3 s4 else 6 * Wt TM s1 s2 s3 s4)
  else if a' = 0 then 0 else 3 * Wt TK s1 s2 s3 s4

lemma m0_eq (c1 c2 c3 c4 : Cell) : m0 c1 c2 c3 c4 =
    if c1.1 = c2.1 then (if c3.1 = c4.1 then mw c1.1 c3.1 c1.2 c2.2 c3.2 c4.2 else 0) else 0 := by
  have h (a b : Fin 5) : Nat.beq a.1 b.1 = decide (a = b) := by
    rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
  have h0 (a : Fin 5) : Nat.beq a.1 0 = decide (a = 0) := h a 0
  unfold m0 mw
  rw [h, h, h0, h0]
  simp only [cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
  by_cases e1 : c1.1 = c2.1 <;> by_cases e2 : c3.1 = c4.1 <;> simp [e1, e2]

lemma m0_sw (c1 c2 c3 c4 : Cell) : m0 c2 c1 c3 c4 = m0 c1 c2 c3 c4 ∧ m0 c1 c2 c4 c3 = m0 c1 c2 c3 c4 := by
  have k := Wt_sw (T := TK) (by simp) c1.2 c2.2 c3.2 c4.2
  have m := Wt_sw (T := TM) (by simp) c1.2 c2.2 c3.2 c4.2
  have n := Wt_sw (T := TN) (by simp) c1.2 c2.2 c3.2 c4.2
  constructor
  · by_cases e1 : c1.1 = c2.1
    · simp [m0_eq, mw, e1, k.1, m.1, n.1]
    · simp [m0_eq, e1, Ne.symm e1]
  · by_cases e1 : c3.1 = c4.1
    · simp [m0_eq, mw, e1, k.2, m.2, n.2]
    · simp [m0_eq, e1, Ne.symm e1]

/-- only the zero pattern and the coincidences on the first axis matter -/
lemma m0_pat (f g : Bool → Fin 5) (h : ∀ i j, f i = f j ↔ g i = g j) (h0 : ∀ i, f i = 0 ↔ g i = 0)
    (i1 i2 i3 i4 : Bool) (s1 s2 s3 s4 : S) :
    m0 (f i1, s1) (f i2, s2) (f i3, s3) (f i4, s4) = m0 (g i1, s1) (g i2, s2) (g i3, s3) (g i4, s4) := by
  simp only [m0_eq, mw, h, h0]

lemma coll (h : Fin 5 → S → S → ℝ) :
    ∑ c1 : Cell, ∑ c2 : Cell, (if c1.1 = c2.1 then h c1.1 c1.2 c2.2 else 0) = ∑ s1, ∑ s2, ∑ a, h a s1 s2 := by
  have e (c1 : Cell) : ∑ c2 : Cell, (if c1.1 = c2.1 then h c1.1 c1.2 c2.2 else 0) = ∑ s2, h c1.1 c1.2 s2 := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single c1.1 (fun a ha => by simp [Ne.symm ha])]
    simp
  simp only [e]
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun s1 _ => sum_comm

/-- sums against `m0` reduce to sums over positions -/
lemma collapse (G : Cell → Cell → Cell → Cell → ℝ) :
    ∑ c1, ∑ c2, ∑ c3, ∑ c4, (m0 c1 c2 c3 c4 : ℝ) * G c1 c2 c3 c4 =
    ∑ s1, ∑ s2, ∑ s3, ∑ s4, ∑ a, ∑ a', (mw a a' s1 s2 s3 s4 : ℝ) * G (a, s1) (a, s2) (a', s3) (a', s4) := by
  have e (c1 c2 : Cell) : ∑ c3, ∑ c4, (m0 c1 c2 c3 c4 : ℝ) * G c1 c2 c3 c4 =
      if c1.1 = c2.1 then ∑ s3, ∑ s4, ∑ a', (mw c1.1 a' c1.2 c2.2 s3 s4 : ℝ) *
        G (c1.1, c1.2) (c1.1, c2.2) (a', s3) (a', s4) else 0 := by
    by_cases h : c1.1 = c2.1
    · rw [ite_eq_left h, ← coll (fun a' s3 s4 => (mw c1.1 a' c1.2 c2.2 s3 s4 : ℝ) * G (c1.1, c1.2) (c1.1, c2.2) (a', s3) (a', s4))]
      refine sum_congr rfl fun c3 _ => sum_congr rfl fun c4 _ => ?_
      rw [m0_eq, ite_eq_left h]
      split_ifs with h'
      · obtain ⟨a, s⟩ := c1; obtain ⟨b, t⟩ := c2; obtain ⟨c, u⟩ := c3; obtain ⟨d, v⟩ := c4
        simp only at h h'; subst h h'; rfl
      · simp
    · rw [ite_eq_right h]
      refine sum_eq_zero fun c3 _ => sum_eq_zero fun c4 _ => ?_
      rw [m0_eq, ite_eq_right h]; simp
  simp only [e]
  rw [coll (fun a s1 s2 => ∑ s3, ∑ s4, ∑ a', (mw a a' s1 s2 s3 s4 : ℝ) * G (a, s1) (a, s2) (a', s3) (a', s4))]
  refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s3 _ => ?_
  rw [sum_comm]

section functional
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Cell → V)

/-- fourth polarisation of a function; for a quartic form it is `24` times the symmetric tensor -/
def D4 (f : V → ℝ) (a b c d : V) : ℝ :=
  f (a + b + c + d) - f (a + b + c) - f (a + b + d) - f (a + c + d) - f (b + c + d)
  + f (a + b) + f (a + c) + f (a + d) + f (b + c) + f (b + d) + f (c + d) - f a - f b - f c - f d

/-- the functional -/
def Lf (f : V → ℝ) : ℝ :=
  ∑ c1, ∑ c2, ∑ c3, ∑ c4, (m0 c1 c2 c3 c4 : ℝ) * D4 f (w c1) (w c2) (w c3) (w c4)

omit [Module ℝ V] in
lemma Lf_add (f g : V → ℝ) : Lf w (fun x => f x + g x) = Lf w f + Lf w g := by
  simp only [Lf, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold D4; ring
omit [Module ℝ V] in
lemma Lf_smul (r : ℝ) (f : V → ℝ) : Lf w (fun x => r * f x) = r * Lf w f := by
  simp only [Lf, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold D4; ring
omit [Module ℝ V] in
lemma Lf_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) : Lf w (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Lf w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lf, D4]
  | insert i s hi ih => simp only [sum_insert hi]; rw [Lf_add, ih]

lemma D4_sq (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (a b c d : V) :
    D4 (fun x => B x x ^ 2) a b c d = 8 * (B a b * B c d + B a c * B b d + B a d * B b c) := by
  simp only [D4, map_add, LinearMap.add_apply]
  rw [hB b a, hB c a, hB d a, hB c b, hB d b, hB d c]; ring

lemma D4_prod (l1 l2 l3 l4 : V →ₗ[ℝ] ℝ) (a b c d : V) :
    D4 (fun x => l1 x * l2 x * l3 x * l4 x) a b c d =
      l1 a * l2 b * l3 c * l4 d + l1 a * l2 b * l4 c * l3 d + l1 a * l3 b * l2 c * l4 d + l1 a * l3 b * l4 c * l2 d
    + l1 a * l4 b * l2 c * l3 d + l1 a * l4 b * l3 c * l2 d + l2 a * l1 b * l3 c * l4 d + l2 a * l1 b * l4 c * l3 d
    + l2 a * l3 b * l1 c * l4 d + l2 a * l3 b * l4 c * l1 d + l2 a * l4 b * l1 c * l3 d + l2 a * l4 b * l3 c * l1 d
    + l3 a * l1 b * l2 c * l4 d + l3 a * l1 b * l4 c * l2 d + l3 a * l2 b * l1 c * l4 d + l3 a * l2 b * l4 c * l1 d
    + l3 a * l4 b * l1 c * l2 d + l3 a * l4 b * l2 c * l1 d + l4 a * l1 b * l2 c * l3 d + l4 a * l1 b * l3 c * l2 d
    + l4 a * l2 b * l1 c * l3 d + l4 a * l2 b * l3 c * l1 d + l4 a * l3 b * l1 c * l2 d + l4 a * l3 b * l2 c * l1 d := by
  simp only [D4, map_add]; ring
end functional

#print axioms psd_sound
#print axioms psd_blocks
#print axioms Wt_sw
#print axioms collapse
#print axioms D4_sq
#print axioms D4_prod

end ConvexNonSOS112
