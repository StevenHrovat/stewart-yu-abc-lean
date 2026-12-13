# stewart-yu-abc-lean

A Lean 4 / Mathlib proof of the **Stewart–Yu bound** (C. L. Stewart and K. Yu, *On the abc conjecture, II*,
Duke Math. J. 108 (2001), 169–181, Theorem 1): there is an absolute constant `K > 0` such that

$$\log c < K \cdot \operatorname{rad}(abc)^{1/3} (\log \operatorname{rad}(abc))^3$$

for all coprime positive integers `a`, `b` with `a + b = c`. Here `rad(n)` is the product of the
distinct primes dividing `n`. The abc conjecture itself remains open; it predicts
`log c < (1 + ε) log rad(abc) + O_ε(1)`.

```lean
theorem ABC.abc.variants.stewart_yu : ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    Real.log c < K * (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) *
      (Real.log (radical (a * b * c))) ^ 3
```

The statement, and the definition `ABC.radical n := n.primeFactors.prod id`, are copied verbatim from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/ABC.lean`).

## How it is proved

**Stewart and Yu's own proof (Baker's method) is not formalised here.** The statement is derived from a
stronger result: R. Zhang, *An upper bound for log c in the abc conjecture with exponent 2/9*
([doi:10.5281/zenodo.24405683](https://doi.org/10.5281/zenodo.24405683)), Theorem 1.1: for every `ε > 0`
there is `C > 0` with `log c ≤ C · rad(abc)^(2/9 + ε)`. Its Lean proof is registered in Palomar as
[PALOMAR-2026-11-20-000025](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000025&version=1)
and is imported here unchanged, as a Lake dependency pinned to the registered commit
[`e10c67b`](https://github.com/ryzfsu/abc-log-bound-two-ninths/tree/e10c67b33dda8d5c97d6f275d9644a3be7438ee2).
Zhang's result is kernel-checked, but it is recent, AI-assisted and, as far as we know, not peer-reviewed.

The bridge: take `ε = 1/9`, so `log c ≤ C · r^(1/3)` with `r = rad(abc)`. Since `c = a + b ≥ 2`,
`abc ≥ 2` has a prime factor, so `r ≥ 2` and `(log r)^3 ≥ (log 2)^3 > 0`. With `K = 2C / (log 2)^3`,
`K · r^(1/3) · (log r)^3 ≥ 2C · r^(1/3) > C · r^(1/3) ≥ log c`.

## Files

* `StewartYuChallenge.lean`: the statement (Mathlib-only imports).
* `StewartYuSolution.lean`: the bridge proof, importing Zhang's `AbcTwoNinths.twoNinths`.
* `StewartYuAxioms.lean`: `#print axioms` report (not a default target).
* `comparator.json`: Comparator configuration.
* `formalization.yaml`: Palomar metadata.

The module names are prefixed `StewartYu` because the dependency already has top-level `Challenge` and
`Solution` modules.

Build: `lake exe cache get && lake build` (Lean v4.35.0-rc4, Mathlib `25e572b`, matching the dependency).
`lake build StewartYuAxioms` prints `'ABC.abc.variants.stewart_yu' depends on axioms: [propext, Classical.choice, Quot.sound]`.
