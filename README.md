# Mathoverflow377654

Lean 4 resolution of [MathOverflow question 377654](https://mathoverflow.net/questions/377654) (posed by Mare, November 28, 2020, with comment 958116 by Zach Teitler) on monomial lattice bases, realizable divisibility lattices, and isomorphism classes of finite-dimensional commutative local Frobenius algebras, accompanied by an AMS LaTeX paper in [`paper/mathoverflow_377654.pdf`](paper/mathoverflow_377654.pdf).

## Main Results

Let $K$ be a field, $n \ge 1$, $P_n = K[x_0, \ldots, x_{n-1}]$, $J = (x_0, \ldots, x_{n-1})$, and $I \subseteq J^2$ an ideal such that $A = P_n/I$ is finite-dimensional over $K$ with $\dim_K \mathrm{soc}(A) = 1$. Order elements of $A$ by principal-ideal divisibility $a \le b \iff a \in Ab$ (with $\overline{1}$ at top). All definitions and theorems live in `Mathoverflow377654.lean` (`namespace Mathoverflow377654`):

- `isFrobeniusQuotient_iff_local_frobenius`, `exists_unitCoeff_counterexample_of_six_le`, `sharp_dimension_threshold`, `not_mathoverflow_377654`: equivalence with local $K$-algebras admitting a nondegenerate Frobenius linear form, sharp existence threshold $\dim_K A \le 5$ for monomial lattice bases containing $\overline{1}, \overline{x_0}, \ldots, \overline{x_{n-1}}$ via the $d$-dimensional unit-coefficient binomial ideals $I_d = (x_0^{d-4} - x_1^2, x_0^2 x_1)$ for all $d \ge 6$, and disproof of Question 1 over $\mathbb{F}_2$, $\mathbb{F}_3$, and every field $K$.
- `no_lattice_basis_all_orders`, `sharp_socle_degree_and_generators`: simultaneous failure of unrestricted monomial lattice bases across principal-ideal, monomial-multiple, scalar-monomial, and coordinatewise raw exponent divisibility on $J_n = (x_0 x_1^2, x_0^3 - x_1^3, x_2^2, \ldots, x_{n-1}^2)$ ($\dim_K = 9 \cdot 2^{n-2}$) for all $n \ge 2$, and sharp generator-count / socle-degree dichotomy ($n = 1$ or $s = 2$, realizing $M_n$ at $s = 2$ for every $n \ge 2$, versus counterexamples $G_{n, s}$ of dimension $n + s + 1$ for all $n \ge 2$, $s \ge 3$).
- `exclusiveCoatom_isChain_of_realizable`, `realizable_prod`, `realizable_lattice_iff_of_card_le_six`, `exists_realizable_orderDual_not_realizable`: coatomicity, the exclusive-coatom chain law, product closure, and complete classification of all $24$ finite lattices with $2 \le |L| \le 6$ ($18$ unit-coefficient realizable over every field $K$, $6$ non-realizable over any field), including failure of order-duality closure on $\mathbf{1} \oplus N_5$.
- `not_realizable_stacked_diamond`, `exists_realizable_more_atoms_than_coatoms`: non-realizability of the $7$-element stacked diamond $B_2 \circ B_2$ over every field $K$, and an $8$-element non-homogeneous unit-coefficient realizable lattice with $4$ atoms and $3$ coatoms.
- `exists_nonisomorphic_same_lattice_family`, `sharp_determination_threshold_small_fields`: for every field $K$ and $m \ge 1$, $m + 1$ pairwise ring-non-isomorphic $6^m$-dimensional unit-coefficient Frobenius quotients sharing the lattice $(C_3 \times C_2)^m$, together with $K$-algebra uniqueness for $\dim_K A \le 3$ and pairs of ring-non-isomorphic $4$-dimensional Frobenius quotients sharing $B_2$ over $\mathbb{F}_2$ and $\mathbb{F}_3$.

## Repository Layout

- `Mathoverflow377654.lean` — complete formalization (`leanprover/lean4:v4.35.0-rc2` with Mathlib).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — statement-only challenge module, solution entry point, and `comparator` configuration for all fourteen exported theorems.
- `formalization.yaml` — project metadata and alignment between `paper/mathoverflow_377654.tex` and `Mathoverflow377654.lean`.
- `paper/mathoverflow_377654.tex`, `paper/mathoverflow_377654.pdf` — companion mathematical paper.

## Verification

```sh
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `decide`, `native_decide`, or `maxHeartbeats` overrides.

## License

Apache-2.0 (see `LICENSE`).
