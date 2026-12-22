# Critical intervals from field moments of the Ising model

K. Hübner · Lean companion

**What is proved?** The sharp polynomial comparison and its nonlinear minimax counterpart are theorems about all admissible measures. They require no Ising model hypotheses. The physical application is a deduction from explicit properties of the Ising model. The two main implication theorems are in [TheoremOne](Field/TheoremOne.lean). Neither relies on numerical input for $K_c$ or on a critical exponent.

## Rebuild and audit

Use Elan with the pinned Lean and mathlib 4.29.0. In this directory run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
~~~

The main import is **Field**. Both proof projects contain an identical **Alternation** library. Audit checks axiom dependencies, including private and generated declarations. Replay checks the safe declarations again against the external imports using Lean's kernel. These tests cannot verify that a physical hypothesis is satisfied.

## Review map

| Claim | Lean entry point | Scope |
|---|---|---|
| Theorem 1 in three dimensions | [theorem_one_cubic](Field/TheoremOne.lean) | For $L=N+1$, $N\ge1$, the rational output contains the critical coupling and has width strictly below $0.9L^{-2/5}$ under the hypotheses below. |
| Theorem 1 for $d\ge4$ | [theorem_one_higher](Field/TheoremOne.lean) | The interval uses exact real endpoints. Its proved width bound is $(4+6C_d)(w_d(L)/L)^{2/3}$, with explicit $C_d$ and $w_4=1+\log L$, $w_d=1$ above four. The cubic upper estimate is used through the comparison of critical temperatures. |
| Theorem 2 | [minimax, unique_iff, minimax_rational](Field/Minimax.lean) | The minimum is $w/\sin^2(\min(L\arcsin w,\pi/2))$. There is a unique polynomial up to and including threshold. Above it there is a family of distinct minimizers. The proof covers $w=1$. |
| Theorem 3 | [nonlinear_minimax](Field/Moments.lean) | The same value is necessary and sufficient for arbitrary real functions of the $L$ moments. The lower bound uses [matched laws](Field/Matched.lean) and [scaled contacts](Field/Lower.lean) strictly below the endpoint. No continuity of the statistic is assumed. The class uses probability measures supported almost everywhere on $[0,1)$ with finite inverse endpoint integral. Explicit exclusion of the pole matters in Lean, where the inverse of zero is zero. |
| Section 3.2 example | [BoundedExample](Field/BoundedExample.lean) | For $L=2$ and $w=1/3$, using $\int R_w\le1$ gives the integrated lower comparison and a pointwise upper cost of $3/4<27/32$. The general equivalence of Proposition 4 is a written proof. |
| Corollary 5 | [Optimum](Field/Optimum.lean), [Sine](Field/Sine.lean), [Executable](Field/Executable.lean) | Stationary equations, uniqueness of the crossing, minimum and scaled limit, the rational field $7/(6L)$, and the bound $1.3801/L$. |
| Lemma 6 | [Susceptibility.distance](Field/Susceptibility.lean), [BallCertificate](Field/BallCertificate.lean) | The differential bound is integrated using a decreasing potential. The proof includes the $23/30$ and $8\sqrt{5}/(3\pi^2)$ constants. [Dispersion](Field/Dispersion.lean) uses a polynomial estimate. [Ball](Field/Ball.lean) integrates the radial envelope. |
| Starting bracket | [Start](Field/Start.lean), [Green](Field/Green.lean), [Walk](Field/Walk.lean) | Exact summation through index 1000 by kernel arithmetic, a Gaussian tail and a Green integral strictly below 0.2528. [WalkMoments](Field/WalkMoments.lean) and its companion modules compute the return moments. [Reflection](Field/Reflection.lean) proves symmetry. [CubeSupport](Field/CubeSupport.lean) treats the exceptional points. |
| Higher-dimensional estimates | [HigherIntegral](Field/HigherIntegral.lean), [HigherCube](Field/HigherCube.lean), [Dimensions](Field/Dimensions.lean) | The normalized cube, radial distribution, both infrared integrals, the path threshold, AF integration and the width calculation. |
| Rational interval | [Algorithm](Field/Algorithm.lean), [RationalInterval](Field/RationalInterval.lean), [Rounding](Field/Rounding.lean) | Executable rational arithmetic, the sign test and bisection, the small-order branch, logarithm enclosures and dyadic radical enclosures. The enclosure scheme can return slightly different endpoints from the Python implementation. The containment and strict width conclusions refer to the Lean output itself. |

## Physical input boundary

[Model](Field/Model.lean) defines the actual periodic Hamiltonian on side $2n+4$. It sums the forward bond in each coordinate once, uses one isotropic coupling and a scalar field, and proves the finite high-field reweighting identity. [Factorization](Field/Factorization.lean) differentiates the spin sum and a paired factorization. [Thermodynamic](Field/Thermodynamic.lean) defines the critical value as the infimum of nonnegative couplings at which the positive-field right limit is positive.

1. [Observation](Field/FiniteRows.lean) requires the finite Lee–Yang factorization, convergence of the magnetization at positive field, the zero-field right limit, monotonicity in the field and the subcritical GHS consequence. Its data field says exactly which Taylor coefficients the caller has supplied. [Coefficient](Field/Coefficient.lean) identifies those coefficients using successive limits. The final theorem uses only the $L$ coefficients and makes no assumption of eventual exact stabilization. An alternative proof from stabilization is also included.
2. **Ordered** is the ordered-side magnetization lower estimate. **PathComparison** and its higher-dimensional analogue are the high-temperature path estimates. The higher-dimensional statement uses monotonicity of the critical value under the addition of couplings.
3. [SpectrumInput](Field/BallCertificate.lean) supplies a positive subcritical susceptibility, differentiability, normalized nonnegative Fourier data bounded by susceptibility and the infrared envelope, and the Aizenman–Fernández differential inequality with the Fourier square integral. [Higher.SubcriticalInput](Field/HigherIntegral.lean) spells out the higher-dimensional version. The Fourier domain, volume computations and numerical constants are handled in the project.

In particular the development does not derive all the statistical-mechanics results from a construction of infinite-volume Gibbs states. It does not generate arbitrary-order input polynomials from the lattice, establish that every extremizing law comes from an Ising model, or give a new numerical value of $K_c$. The connection to older reciprocal formulas, the general auxiliary-field criterion of Proposition 4 and the alternative rate argument of Section 5.2 are outside the formal claims. The optional [bridge](../Bridge/README.md) connects the threshold kernel to the multigrid optimizer.

## Executable data

**FieldInterval.cubic** takes a table indexed by **Fin L**. Row zero is the constant polynomial 1. Each row lists rational coefficients in ascending powers of $y=e^{-4K}$. The algorithm checks no physical provenance. A list of fitted values at one coupling cannot serve as the input polynomials. For $L\le1182$ the width argument permits the starting bracket. The sign branch first activates at $L=1183$.

The optional cross-check uses the [34 rows of Li, Li, Qi and Sun](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/data/b_nk_n1_to_34.csv). Their data remain external. Save that CSV locally and run the following command after building.

~~~sh
python3 compare_rows.py /path/to/b_nk_n1_to_34.csv
~~~

The script verifies the file digest, converts the rows to the normalization of the paper, and runs an exact Lean comparison at four rational activities and a separate bisection test. The regression checks and the theorem proofs have different roles. Neither establishes that the external file contains the physical coefficients of the model.

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.
