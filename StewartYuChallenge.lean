/-
Copyright 2026 Steven Hrovat.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# The Stewart–Yu bound for the $abc$ conjecture (Challenge)

Statement only. `ABC.abc.variants.stewart_yu` is the unconditional exponential form of the $abc$
conjecture due to Stewart and Yu [StYu01, Theorem 1], stated exactly as in the Formal Conjectures
repository (google-deepmind/formal-conjectures, `FormalConjectures/Wikipedia/ABC.lean`).

*References:*
- [StYu01] C. L. Stewart and K. Yu, *On the $abc$ conjecture, II*, Duke Math. J. **108** (2001),
  no. 1, 169–181, Theorem 1.
- [Zh26] R. Zhang, *An upper bound for log c in the abc conjecture with exponent 2/9*, Zenodo (2026),
  https://doi.org/10.5281/zenodo.24405683, Theorem 1.1; Lean proof registered in Palomar as
  PALOMAR-2026-11-20-000025 (version 1, https://github.com/ryzfsu/abc-log-bound-two-ninths at
  commit e10c67b33dda8d5c97d6f275d9644a3be7438ee2).
-/

@[expose] public section

namespace ABC

/-- The radical of $n$: the product of the distinct prime factors of $n$ (so $\operatorname{rad}(1) = 1$
and $\operatorname{rad}(0) = 1$). Same body as `ABC.radical` in Formal Conjectures. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
**Stewart–Yu bound** [StYu01, Theorem 1]: there is an absolute constant $K > 0$ such that for all
coprime positive integers $a$, $b$ with $a + b = c$,
$$\log c < K \cdot \operatorname{rad}(abc)^{1/3} (\log \operatorname{rad}(abc))^3.$$
This is the statement `ABC.abc.variants.stewart_yu` of Formal Conjectures, copied verbatim.
The strict inequality is equivalent to the non-strict one for an unspecified $K$.
-/
theorem abc.variants.stewart_yu : ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    Real.log c < K * (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) *
      (Real.log (radical (a * b * c))) ^ 3 := by
  sorry

end ABC
