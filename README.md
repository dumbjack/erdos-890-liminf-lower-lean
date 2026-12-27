# Erdős Problem 890 — Erdős–Selfridge Lower Bound (Lean 4)

A complete, self-contained Lean 4 formalization **by Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`) of `Erdos890.erdos_890.variants.liminf_lower_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/890.lean) (upstream commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Target Theorem

```lean
theorem Erdos890.erdos_890.variants.liminf_lower_bound (k : ℕ) :
    liminf (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal))) atTop ≥ k + π k - 1
```

## Proof Overview

The proof in `Solution.lean` is completely self-contained (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and proceeds in four stages:

1. **Explicit Padé approximants to $(1 - z)^{1/3}$**: Constructs the degree-$n$ polynomials $A_n(z), B_n(z)$ with explicit binomial coefficients, proves $3^{2n} A_n(z), 3^{2n} B_n(z)$ have integer coefficients, establishes the Padé remainder identity $A_n(z) - (1-z)^{1/3} B_n(z) = O(z^{2n+1})$, and verifies the three-term recurrence and non-vanishing Wronskian determinant $A_n B_{n+1} - A_{n+1} B_n \neq 0$.
2. **Effective Thue's theorem for cubic equations $b y^3 - a x^3 = d$**: Uses the Padé approximants to obtain an effective irrationality measure for $(a/b)^{1/3}$ with exponent $< 3$, proving that for any positive integers $a, b, d$ the equation $b y^3 - a x^3 = d$ has only finitely many solutions $(x, y) \in \mathbb{N}^2$.
3. **Pólya's theorem on $B$-smooth gaps**: Decomposes any $B$-smooth integer $m$ as $c \cdot x^3$ with $c$ drawn from a finite set of cube-free $B$-smooth integers, reducing pairs of $B$-smooth integers at fixed distance $d$ to finitely many cubic Thue equations and hence proving that for every $B$ and $d \ge 1$, there are only finitely many $n$ such that both $n$ and $n + d$ are $B$-smooth.
4. **Erdős–Selfridge prime-factor counting**: For $k \ge 1$ and sufficiently large $n$, at most one integer among $n, n+1, \dots, n+k-1$ can be $k$-smooth, so at least $k - 1$ of them have a prime factor $> k$. Meanwhile, every prime $p \le k$ divides at least one of these $k$ consecutive integers, contributing at least $\pi(k)$ to $\sum_{i=0}^{k-1} \omega(n+i)$. Combining both counts yields $\sum_{i=0}^{k-1} \omega(n+i) \ge k + \pi(k) - 1$ eventually, hence for the $\liminf$ as well.

## References

- Paul Erdős and John L. Selfridge, *Some problems on the prime factors of consecutive integers*, Illinois J. Math. 11 (1967), 428–430 (`[ErSe67]`).
- George Pólya, *Zur arithmetischen Untersuchung der Polynome*, Math. Z. 1 (1918), 143–148.
- Axel Thue, *Über Annäherungswerte algebraischer Zahlen*, J. Reine Angew. Math. 135 (1909), 284–305.
- [Erdős Problem #890](https://www.erdosproblems.com/890).
- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/890.lean).

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Statement Parity**: Verified 0 diff under `set_option pp.all true` between `Challenge.lean` and `Solution.lean`.

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **License**: Apache-2.0
