# Data files

All numbers are integers. The files are complete: with the conventions below they can be checked without the programs of this archive.

| File | Content |
| --- | --- |
| `convex112_dual.json` | values of a linear functional on quartic forms in 112 variables, for the third-order form F. `ConvexNonSOS112/Rows.lean` contains a packed copy of its rows, and `verify.py` compares the two |
| `convex81_dual.json` | values of a linear functional on quartic forms in 81 variables, for f₈₁ |
| `convex79_dual.json` | values of a linear functional on quartic forms in 79 variables, for f₇₉ |
| `dual79.json` | the same values for f₇₉ in short form |
| `cert81.json` | convexity certificate for f₈₁ |
| `cert79.json` | convexity certificate for 4f₇₉ |

## Forms in 81 and 79 variables

A tensor x in (ℝ³)^{⊗4} has the entries x[i₁,i₂,i₃,i₄] with indices 0, 1, 2. The coordinate with indices (a,b,c,d) has the number 27a + 9b + 3c + d.

Four positions 0, 1, 2, 3 have three pairings: colour 0 is 01|23, colour 1 is 02|13 and colour 2 is 03|12. For colours c = (c₁,c₂,c₃,c₄), one for each axis, N_c(x) is the sum of x[i⁰] x[i¹] x[i²] x[i³] over all index quadruples i⁰, …, i³ whose entries on axis a are equal for positions that are paired by the colour c_a. N_c depends only on which axes have equal colours. This gives 14 contractions:

* q: all four axes have the same colour. q = |x|⁴.
* P_i: axis i has one colour and the other three axes have another colour (4 contractions).
* P_ij = P_kl: the axes i, j have one colour and the axes k, l another colour (3 contractions).
* T_ij: the axes i, j have the same colour and the other two axes have the two other colours (6 contractions).

The forms are

* f₈₁ = 45q + 28 ΣP_i − 52 ΣP_ij + 4 ΣT_ij in 81 variables,
* f₇₉ = 1519q + 988 ΣP_i − 1821 ΣP_ij + 138 ΣT_ij, restricted to the 79 variables other than x[0,0,0,0] and x[0,0,1,1], whose numbers are 0 and 4.

## The form in 112 variables

For a real 5 × 5 × 5 tensor X with entries X_abc the third-order form is F = 9q − 4(P₁ + P₂ + P₃ − 2T) with q = (Σ X_abc²)², P₁ = Σ_{a,d} (Σ_{b,c} X_abc X_dbc)², P₂ = Σ_{b,e} (Σ_{a,c} X_abc X_aec)², P₃ = Σ_{c,f} (Σ_{a,b} X_abc X_abf)² and T = Σ_{a,…,f} X_abc X_aef X_dbf X_dec.
In 112 variables F is restricted to the tensors with X_abc = 0 unless a > 0, or a = 0, b < 3 and c < 4. The entry X_abc has the number 25a + 5b + c.

## Functionals

A row `[i,j,k,l,v]` of `terms` with i ≤ j ≤ k ≤ l means that the functional L has the value v on the product of the coordinates i, j, k, l. L is zero on all products that are not listed. In `dual79.json` the list `L` has the same rows, `S` lists the 79 coordinates and `bits` = 50 means that the values were rounded at the scale 2^50.

What has to be checked: the matrix with the entries L(uv), where u and v run through the products of two coordinates, is positive semidefinite, and L is negative on the form. It splits into blocks, because L(uv) = 0 unless every index occurs an even number of times on every axis.

| File | Order | Blocks | Rank | Value on the form |
| --- | --- | --- | --- | --- |
| `convex112_dual.json` | 6328 | 1287 | 6328 | L(F) = −80072 |
| `convex81_dual.json` | 3321 | 256 | 931 | L(f₈₁) = −35640 |
| `convex79_dual.json` | 3160 | 256 | 3160 | L(f₇₉) = −1250171510993116 |

On the contractions in F the functional of `convex112_dual.json` has the values L(q) = 190605272, L(P₁) = 129608744, L(P₂) = 121960000, L(P₃) = 121263376 and L(T) = −28024880.

## Convexity certificates

### Points, matchings and contractions

The eight points 0, …, 7 carry copies of two tensors x and v: the points 0, 1, 4, 5 carry x and the points 2, 3, 6, 7 carry v. The first four points 0, 1, 2, 3 are called left, the points 4, 5, 6, 7 right.

There are 105 perfect matchings of the eight points. Write a matching as a list of pairs, each pair with the smaller point first and the pairs ordered by their first points. The matchings are numbered 0, …, 104 in the lexicographic order of these lists. For example, 0 is 01|23|45|67, 1 is 01|23|46|57, 52 is 04|15|26|37 and 104 is 07|16|25|34.

For t = (t₁,t₂,t₃,t₄), one matching for each axis, J_t(x,v) is the sum of the products of the eight entries over all choices of indices such that on axis a the points paired by t_a have equal indices. Since no point is paired with itself, |J_t(x,v)| ≤ |x|⁴|v|⁴.

### Arrays

Both files are JSON objects of plain integers. A matrix is a list of its rows, and an array with three indices is a list of matrices. The entries of N exceed 2^53 and the numbers in rz have up to 100 bits, so they have to be read as integers of arbitrary size and not as floating-point numbers. Both files have the same arrays, and only f, s, N and rz differ between them.

| Array | Shape | Meaning |
| --- | --- | --- |
| `f` | (4) | the coefficients of q, P_i, P_ij, T_ij: (45, 28, −52, 4), and 4·(1519, 988, −1821, 138) = (6076, 3952, −7284, 552) |
| `delta` | scalar | the constant δ = 1 in the identity below |
| `s` | scalar | binary scale of the matrices N: 36 in `cert81.json`, 32 in `cert79.json` |
| `piv` | (91) | the numbers of the 91 matchings π₀, …, π₉₀ that are used in the operators |
| `c` | 5 arrays of shape (91, m, m) with m = 1, 3, 6, 6, 3 | `c[ν][k]` is an integer matrix c_ν[k], the coefficient of D_{π_k} in the operator G_ν |
| `d` | (5) | the denominators d₀, …, d₄ = 1260, 210, 30, 6, 1 of the operators |
| `lam` | (70, 4) | the 70 types λ = (λ₁,λ₂,λ₃,λ₄), one operator number ν for each axis |
| `li` | (283) | `li[j]` is the row of `lam` that belongs to block j |
| `W` | 283 matrices of shape (M, n_j) with M = m_{λ₁} m_{λ₂} m_{λ₃} m_{λ₄} | `W[j]` is the integer matrix W_j. The row number of (a₁,a₂,a₃,a₄) is ((a₁ m_{λ₂} + a₂) m_{λ₃} + a₃) m_{λ₄} + a₄ |
| `N` | 283 matrices of shape (n_j, n_j) | `N[j]` is the symmetric positive definite integer matrix N_j. The orders n_j add up to 3788 |
| `rs` | (2595) | the split number 0, 1 or 2 of a determinant relation |
| `rt` | (2595, 3) | the matchings (t₂,t₃,t₄) of a relation on the axes 2, 3, 4 |
| `rz` | (2595) | the integer multiplier z of a relation |

### Operators

For a matching π let D_π be the 81 × 81 matrix whose rows are indexed by the indices (i₀,i₁,i₂,i₃) of the left points and whose columns are indexed by the indices (i₄,i₅,i₆,i₇) of the right points, all in {0,1,2}. Its entry is 1 if i_p = i_r for every pair {p,r} of π, and 0 otherwise. Put

G_ν = Σ_k c_ν[k] ⊗ D_{π_k},

a matrix of order 81·m_ν with the block Σ_k c_ν[k]_{ab} D_{π_k} in position (a,b).

For a type λ let M_λ(x,v) be the matrix of order M with the entries

M_λ(x,v)_{(a₁a₂a₃a₄),(b₁b₂b₃b₄)} = Σ_{u₁,…,u₄} Π_i c_{λ_i}[u_i]_{a_i b_i} · J_{(π_{u₁},π_{u₂},π_{u₃},π_{u₄})}(x,v), where u₁, …, u₄ run from 0 to 90.

If G_0, …, G_4 are positive semidefinite, then so is M_λ(x,v), because it is the value of the tensor product of the four operators on x⊗x⊗v⊗v.

### Determinant relations

The three splits of the points, in this order of the points, are

| `rs` | A = (A₀,A₁,A₂,A₃) | B = (B₀,B₁,B₂,B₃) |
| --- | --- | --- |
| 0 | (0, 1, 4, 5) | (2, 3, 6, 7) |
| 1 | (0, 1, 4, 2) | (3, 5, 6, 7) |
| 2 | (0, 1, 2, 3) | (4, 5, 6, 7) |

For a permutation g of {0,1,2,3} let A→B_g be the matching with the pairs {A_i, B_{g(i)}}. The relation with the entries (rs, rt) = (split, (t₂,t₃,t₄)) is

R(x,v) = Σ_g sgn(g) J_{(A→B_g, t₂, t₃, t₄)}(x,v) = 0.

It vanishes because the sum on axis 1 is the determinant of a 4 × 4 matrix of scalar products of vectors in ℝ³.

### The identity

Let D = 1260 be the least common multiple of the numbers d_ν, let K = 2^s D⁴, and let

S(x,v) = Σ_j (Π_i D/d_{λ_i}) · tr(M_λ(x,v) W_j N_j W_jᵀ), where λ = `lam[li[j]]`.

Here f is the form with the coefficients given in the array `f`. Both sides of the identity are averaged over the group that is generated by the 24 permutations of the axes and the exchange of x and v. The average of J_t depends only on the class of t under the permutations of the axes, the permutations of the points 0, 1, 4, 5, the permutations of the points 2, 3, 6, 7, and the exchange (0↔2, 1↔3, 4↔6, 5↔7) of the points. There are 6011 classes. After collecting the classes,

K·(|x|²|v|² D²f(x)[v,v] − δ|x|⁴|v|⁴) = S(x,v) + Σ_r z_r R_r(x,v) + Σ_o e_o J_o(x,v),

where o runs through the classes, the integers e_o are defined by this equation, and D²f(x)[v,v] is the second derivative of s ↦ f(x+sv) at s = 0. The left side is a combination of the contractions J_t as follows. For colours c and a colour k put on axis a the pairs 15|37 together with

* 04|26 if c_a = k,
* 02|46 if c_a is the smaller of the two other colours,
* 06|24 if c_a is the larger of the two other colours.

If w_c is the coefficient of N_c in f, then |x|²|v|² D²f(x)[v,v] is 4 times the sum of w_c J over the 14 contractions N_c and the three colours k. Moreover |x|⁴|v|⁴ is J_t for t_a = 04|15|26|37 on every axis.

What has to be checked:

1. G_0, …, G_4 are positive semidefinite. Their ranks are 9, 7, 5, 3, 1.
2. The 283 matrices N_j are symmetric and positive definite.
3. The residual ε = Σ_o |e_o| / K is less than δ = 1.

Then D²f(x)[v,v] ≥ 1 − ε > 0 for all unit tensors x and v. The exact residuals are

* ε = 140791290112988063/1353169046203269120000 < 1/9611 for f₈₁ (`cert81.json`),
* ε = 90137558147571883/2706338092406538240000 < 1/30024 for 4f₇₉ (`cert79.json`).
