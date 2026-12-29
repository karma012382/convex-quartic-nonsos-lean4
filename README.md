# Explicit convex quartic forms in 136, 125, 112, 81, and 79 variables that are not sums of squares, with Lean 4 proofs for 136 and 112 variables

We give explicit real quartic forms in 136, 125, 112, 81, and 79 variables that are convex and are not sums of squares (SOS) of polynomials. The smallest has 71.0% fewer variables than Saunderson's published example in 272 variables, which Mao and Wang (arXiv:2612.18636, Remark 6.2) cite as the smallest known explicit example. Let n₄ be the smallest number of variables in which such a form exists. Since every convex quartic form in at most five variables is a sum of squares, this gives 6 ≤ n₄ ≤ 79. The range 6 ≤ n ≤ 78 remains open.

Lean 4 with Mathlib verifies in full the theorems in 136 and 112 variables and, for tensors of every size, the convexity of the third-order form F that gives the examples in 125 and 112 variables. The archive contains no Lean proof of the other statements. A written proof shows that F is not a sum of squares in 125 variables. In 81 and 79 variables, convexity and the failure to be a sum of squares rest on written arguments and exact integer certificates, which a program with integer arithmetic checks.

Kangsu Kim · KΛRMA Research · ORCID 0009-0003-3133-8151 · KARMA082@proton.me  
Version 1.0.0 · MIT

## The five forms and how they are verified

| Variables | Convex | Not a sum of squares |
| --- | --- | --- |
| 136 | Lean 4 with Mathlib | Lean 4 with Mathlib, for arbitrary real polynomials |
| 125 | Lean 4 with Mathlib, for every size | written proof |
| 112 | Lean 4 with Mathlib | Lean 4 with Mathlib, for arbitrary real polynomials, and a separate integer certificate of order 6,328 |
| 81 | written argument and integer certificate with 283 blocks | written argument and integer certificate of order 3,321 |
| 79 | written argument and integer certificate with 283 blocks | written argument and integer certificate of order 3,160 |
| 6 to 78 | open | open |

| Variables | Space | Form |
| --- | --- | --- |
| 136 | skew-Hermitian 8 × 8 matrices over the quaternions | f = 3R² − 2g |
| 125 | real 5 × 5 × 5 tensors | F = 9q − 4(P₁ + P₂ + P₃ − 2T) |
| 112 | tensors supported on a 4 × 5 × 5 block and a 1 × 3 × 4 block | the restriction of F |
| 81 | real 3 × 3 × 3 × 3 tensors | f₈₁ = 45q + 28 ΣPᵢ − 52 ΣPᵢⱼ + 4 ΣTᵢⱼ |
| 79 | the same tensors with X₀₀₀₀ = X₀₀₁₁ = 0 | f₇₉ = 1519q + 988 ΣPᵢ − 1821 ΣPᵢⱼ + 138 ΣTᵢⱼ |

Here R(X) = Σ |X_ij|² and g(X) = Re tr((X\*X)²). For a third-order tensor X with unfoldings X₍ᵢ₎ we write q = ‖X‖⁴, Pᵢ = ‖X₍ᵢ₎X₍ᵢ₎ᵀ‖² and T = Σ X_abc X_aef X_dbf X_dec. For a fourth-order tensor Pᵢ and Pᵢⱼ are the squared norms of the Gram matrices of the unfoldings along one and along two axes, and Tᵢⱼ is the contraction in which the axes i, j share one pairing of the four factors and the other two axes use the two other pairings.

* **136 variables.** The inequality g ≤ R² and the Cauchy–Schwarz inequality give convexity. An explicit linear functional L is nonnegative on squares of quadratic forms, and L(f) = −272. The Lean theorem excludes sums of squares of arbitrary real polynomials.
* **125 variables.** The second variation of Q = P₁ + P₂ + P₃ − 2T is a sum of squares, and 2Q ≤ 3q. Together these give convexity for tensors of every size, which Lean verifies. A functional Λ with an expansion in projections whose coefficients are all positive satisfies Λ(F) = −86625.
* **112 variables.** Restriction to a coordinate subspace preserves convexity. The file [data/convex112_dual.json](data/convex112_dual.json) defines a functional L by 12,842 integers. Its matrix on the 6,328 products of two coordinates is positive definite, and L(F) = −80072. Lean proves the whole statement, and also that such forms exist in every number of variables n ≥ 112.
* **81 variables.** The form ‖x‖²‖v‖² D²f₈₁(x)[v,v] − ‖x‖⁴‖v‖⁴ is an average of sums of 283 nonnegative terms, up to an error of at most ε‖x‖⁴‖v‖⁴ with ε = 140791290112988063/1353169046203269120000 < 1/9611. The proof uses that 4 × 4 determinants of vectors in ℝ³ vanish. The integers are in [data/cert81.json](data/cert81.json). A functional given by a rule over the field with four elements is nonnegative on squares and takes the value −35640 on f₈₁.
* **79 variables.** The same method applied to 4f₇₉ gives ε = 90137558147571883/2706338092406538240000 < 1/30024, with the integers in [data/cert79.json](data/cert79.json). So f₇₉ is convex in all 81 variables. After two coordinates are set to zero, the functional in [data/convex79_dual.json](data/convex79_dual.json) has a positive definite matrix of order 3,160 and takes the value −1250171510993116 on f₇₉. The file [data/dual79.json](data/dual79.json) contains the same 9,747 values together with the list of the 79 coordinates.

The restriction to axes of length three is needed. On 4 × 2 × 3 × 2 tensors the formula for f₈₁ has a negative second derivative at an explicit pair of integer tensors.

Read the [paper](MANUSCRIPT.pdf). The file [data/README.md](data/README.md) defines every array of the certificates and every sign and numbering convention, so that they can be checked with other programs.

## Lean modules

[ConvexNonSOS136/Main.lean](ConvexNonSOS136/Main.lean) concerns the form in 136 variables. Its declarations are in the namespace `ConvexNonSOS136`.

| Declaration | Conclusion |
| --- | --- |
| `witness` | In every real linear coordinate system f is a quartic form of degree 4 in 136 variables, is convex, and is not a sum of squares of real polynomials |
| `example_136` | Existence of a homogeneous convex quartic polynomial in 136 variables that is not a sum of squares |
| `convex_nonSOS_136` | The same conclusion with squares of quadratic forms stated separately |
| `dim` | The space has real dimension 136 |
| `Lneg` | L(f) = −272 |

[CubeConvex.lean](CubeConvex.lean) concerns the convexity of F. Its declarations are in the namespace `CubeConvex`.

| Declaration | Conclusion |
| --- | --- |
| `convex_F` | F is convex on real a × b × c tensors for all finite a, b, c |
| `convex_125` | The case 5 × 5 × 5 |
| `convex_restrict` | F composed with any real linear map is convex, which contains the convexity in 112 variables |
| `key`, `sextic` | 2Q ≤ 3q, from a sum of squares of cubic tensors |
| `F_formula` | F as an explicit sum over the entries |

The six files in [ConvexNonSOS112](ConvexNonSOS112/Main.lean) concern the restriction of F to 112 variables. Their declarations are in the namespaces `ConvexNonSOS112` and `CubeSquares`.

| Declaration | Conclusion |
| --- | --- |
| `convex_nonSOS_112` | The form `poly112` is a quartic form in 112 variables, is convex, and is not a finite sum of squares of real polynomials of any degrees |
| `not_isSumSq112` | The same failure for `IsSumSq` of Mathlib |
| `convex_nonSOS_ge` | A convex quartic form that is not a sum of squares exists in every number of variables n ≥ 112 |
| `formula112` | The form as an explicit sum over the entries |
| `cells_partition`, `emb_cell`, `emb_deleted` | The 112 variables are the entries of the two blocks, and the other 13 entries are zero |
| `lower112` | F(X) ≥ 3‖X‖⁴ |
| `rows_match`, `rows_cells` | The functional used in Lean takes 24 times the listed value on each of the 12,842 packed rows in `Rows.lean`, and these rows use exactly the 112 variables |
| `multiplier112` | (Σ xᵢ²)·F is a sum of squares, although F is not |

That the packed rows in `ConvexNonSOS112/Rows.lean` agree with `data/convex112_dual.json`, row by row and in the same order, is an integer check outside Lean. `verify.py` makes it. The theorems do not depend on it.

## All sizes of the quaternionic family

The paper also determines when f = 3R² − 2g is a sum of squares. These statements have written proofs, and `verify.py` checks their identities with integers for the sizes listed below.

| Space | f is a sum of squares exactly when | Dual quartic h | Pairing of h with f |
| --- | --- | --- | --- |
| skew-Hermitian m × m | m ≤ 7 | R² + 2g | −8m(2m + 1)(2m² − 15m − 2) |
| rectangular r × k | (r − 3)(k − 3) ≤ 7 | R² + g | −128rk((r − 3)(k − 3) − 7) |

The dual quartic depends on the space. On 2 × 2 matrices R² + 2g is negative on the sum of squares 9R² − 8g, and on skew-Hermitian 8 × 8 matrices R² + g is positive on f.

## Reproduce

Use Lean 4.35.0 with Mathlib v4.35.0. The Lake manifest pins the dependency revisions. Run these commands in a POSIX shell from the directory containing this file. The first command downloads the compiled Mathlib libraries.

```sh
lake exe cache get
lake build ConvexNonSOS136.Main CubeConvex ConvexNonSOS112
for f in ConvexNonSOS136/Main.lean CubeConvex.lean ConvexNonSOS112/*.lean; do
  lake env lean -j1 -DwarningAsError=true $f || exit 1
done
lake env leanchecker -v ConvexNonSOS136.Main CubeConvex ConvexNonSOS112.Core \
  ConvexNonSOS112.Blocks ConvexNonSOS112.Value ConvexNonSOS112.Main \
  ConvexNonSOS112.Rows ConvexNonSOS112.Multiplier
```

`lake build` prints warnings that suggest adding `module` to files that import Mathlib. They concern the Lean module system and do not affect the proofs. The commands with `-DwarningAsError=true` report no warnings.

The sources have zero `sorry` placeholders. Every axiom report they print contains only `propext`, `Classical.choice` and `Quot.sound`. For a check with an independent kernel, the Lean 4.35.0 toolchain includes `leanexport` and `nanoda_bin` in its `bin` directory. Export the listed declarations.

```sh
lake env leanexport ConvexNonSOS136.Main -- ConvexNonSOS136.example_136 \
  ConvexNonSOS136.convex_nonSOS_136 ConvexNonSOS136.witness \
  ConvexNonSOS136.formula ConvexNonSOS136.Lneg ConvexNonSOS136.dim > proof.ndjson
lake env leanexport CubeConvex -- CubeConvex.convex_F CubeConvex.convex_125 \
  CubeConvex.convex_restrict CubeConvex.F_formula CubeConvex.sextic \
  CubeConvex.key CubeConvex.R_second > cube.ndjson
lake env leanexport ConvexNonSOS112.Main ConvexNonSOS112.Rows ConvexNonSOS112.Multiplier -- \
  ConvexNonSOS112.convex_nonSOS_112 ConvexNonSOS112.convex_nonSOS_ge \
  ConvexNonSOS112.not_isSumSq112 ConvexNonSOS112.lower112 ConvexNonSOS112.formula112 \
  ConvexNonSOS112.dual_value ConvexNonSOS112.cells_partition ConvexNonSOS112.emb_cell \
  ConvexNonSOS112.emb_deleted ConvexNonSOS112.rows_match ConvexNonSOS112.rows_cells \
  ConvexNonSOS112.multiplier112 > c112.ndjson
```

Save the following configuration as `nanoda.json`.

```json
{
  "export_file_path": "proof.ndjson",
  "num_threads": 2,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_axioms": true,
  "print_success_message": true
}
```

Then run the checker, and run it again with `cube.ndjson` and with `c112.ndjson` as the `export_file_path`. It reports 25,226, 14,984 and 19,524 checked declarations.

```sh
RUST_MIN_STACK=134217728 lake env nanoda_bin nanoda.json
```

For the original distribution, run the following checks with Python 3.10 or later and NumPy. Preserve the original bytes when extracting files. They were tested with Python 3.13 and NumPy 2.5, and a run takes one to three minutes and up to 3 GB of memory.

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

The first command compares all twenty-nine payload hashes and then checks the five forms with integer arithmetic. It exits with code 0. Only `verify_fourth_order.py` uses NumPy, for arrays of 64-bit integers.

| Program | Checks |
| --- | --- |
| `verify.py` | The payload hashes and the polynomial identities for quaternionic matrices. For skew-Hermitian matrices it checks the dimension and the pairing for m ≤ 8 and the sum-of-squares identity for m ≤ 7. For rectangular matrices it checks the pairing for seven sizes up to 5 × 7 and the identity for six sizes up to 5 × 6. It compares the packed rows in `ConvexNonSOS112/Rows.lean` with the data file. It then runs the other three programs |
| `verify_tensor.py` | Λ on q, P₁, P₂, P₃ and T, the coefficients of its projection expansion, and the convexity identities on fixed integer tensors. For 112 variables the five values of L, L(F) = −80072, L(3000F + q) = −49610728 and the elimination of the 32 different matrices among 1,287 blocks |
| `verify_identity.py` | The sum-of-squares identity behind 2Q ≤ 3q, by comparing the coefficients of all contraction diagrams, and its values on integer tensors |
| `verify_fourth_order.py` | For 81 variables the weight rule, the projection expansion, and the matrix of order 3,321 with rank 931. For 79 variables the matrix of order 3,160. For both convexity certificates the five operators, the 283 positive definite matrices, the 2,595 determinant relations, all 6,011 coefficients and the exact residual. The counterexample in 48 variables |

The second command changes the data of each of ten layers in memory: 136 variables, 125 variables, 112 variables, the packed rows in Lean, the third-order identity, the two functionals in 81 and 79 variables, the counterexample in 48 variables, and the two convexity certificates. It must detect every one of them and exits with code 1.

## Literature

Blekherman (arXiv:0910.0656) proved that convex forms which are not sums of squares exist in every even degree at least four, in sufficiently many variables. Saunderson (arXiv:2105.08432) gave an explicit convex quartic form in 272 variables that is not a sum of squares, based on the Cauchy–Schwarz inequality over the octonions, and asked for the smallest number of variables. El Khadir (arXiv:1909.07546) proved that every convex quartic form in at most four variables is a sum of squares, and doi:10.5281/zenodo.25673474 proves this for five variables.

[arXiv:0910.0656](https://arxiv.org/abs/0910.0656) · [arXiv:1909.07546](https://arxiv.org/abs/1909.07546) · [arXiv:2105.08432](https://arxiv.org/abs/2105.08432) · [arXiv:2612.18636](https://arxiv.org/abs/2612.18636) · [doi:10.1287/moor.2022.1273](https://doi.org/10.1287/moor.2022.1273) · [doi:10.5281/zenodo.25673474](https://doi.org/10.5281/zenodo.25673474)

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
