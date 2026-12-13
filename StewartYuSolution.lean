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
public import Solution

/-!
# The Stewart–Yu bound for the $abc$ conjecture (Solution)

Proof of the Challenge statement `ABC.abc.variants.stewart_yu`.

The proof is **not** Stewart and Yu's (which uses Baker's method, linear forms in $p$-adic
logarithms, and is not formalised here). Instead it derives the statement from the stronger
bound of Zhang [Zh26, Theorem 1.1], `AbcTwoNinths.twoNinths`: for every $\varepsilon > 0$ there
is $C > 0$ with $\log c \le C \operatorname{rad}(abc)^{2/9 + \varepsilon}$. That theorem is imported
from Zhang's repository, a pinned Lake dependency, and is used unchanged. The bridge here takes
$\varepsilon = 1/9$ and uses $\operatorname{rad}(abc) \ge 2$ (as $c \ge 2$), so that
$(\log \operatorname{rad}(abc))^3 \ge (\log 2)^3 > 0$, and puts $K = 2C / (\log 2)^3$.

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

/-- `ABC.radical` agrees with Zhang's `AbcTwoNinths.radNat`. -/
theorem radical_eq_radNat (n : ℕ) : radical n = AbcTwoNinths.radNat n := rfl

/-- For $n \ge 2$ the radical is at least $2$: it is divisible by some prime factor of $n$. -/
theorem two_le_radical {n : ℕ} (hn : 2 ≤ n) : 2 ≤ radical n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  have hle : p ≤ radical n := by
    unfold radical
    exact Finset.single_le_prod (f := id) (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le)
      hmem
  exact le_trans hp.two_le hle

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
  obtain ⟨C, hC, hbound⟩ := AbcTwoNinths.twoNinths (1 / 9) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 2 ^ 3 := by positivity
  refine ⟨2 * C / Real.log 2 ^ 3, by positivity, ?_⟩
  intro a b c ha hb hab habc
  have h := hbound a b c ⟨ha, hb, habc, hab⟩
  rw [show (2 : ℝ) / 9 + 1 / 9 = 1 / 3 by norm_num, ← radical_eq_radNat] at h
  have hc2 : 2 ≤ a * b * c := by
    calc 2 ≤ c := by omega
      _ ≤ a * b * c := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
  have hr2 : (2 : ℝ) ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast two_le_radical hc2
  have hlogr : Real.log 2 ≤ Real.log (radical (a * b * c)) :=
    Real.log_le_log (by norm_num) hr2
  have hpow : Real.log 2 ^ 3 ≤ Real.log (radical (a * b * c)) ^ 3 :=
    pow_le_pow_left₀ hl2.le hlogr 3
  have hrp : 0 < (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hX : 0 < C * (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) := mul_pos hC hrp
  have key : C * (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) <
      2 * C / Real.log 2 ^ 3 * (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) *
        Real.log (radical (a * b * c)) ^ 3 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ h3]
    nlinarith [mul_le_mul_of_nonneg_left hpow hX.le, mul_pos hX h3]
  linarith

end ABC
