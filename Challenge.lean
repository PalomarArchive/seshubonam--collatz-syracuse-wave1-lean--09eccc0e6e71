module

@[expose] public section

/-!
# Unshifted Syracuse--Wave-1 Rotating Cuts and Row 7 Collatz Cycle Bounds

This file is the minimal, zero-Mathlib (`Init`-only) trusted statement surface
audited by Palomar Comparator. All proofs live in `SyracuseWave1/Proof.lean`
and are exposed through `Solution.lean`.

Let `T` be the shortcut Collatz map (`n / 2` for even `n`, `(3 * n + 1) / 2`
for odd `n`), `iter T s x` its `s`-fold iterate, and `count s x` the number of
odd terms among `x, T x, ..., iter T (s - 1) x`.

An unshifted (`alpha = 0`) variable-step rotating-cut grid `VarGrid` packages
a convergence floor `D`, Farey row `(q, h)`, scale `U`, descent horizon `L`,
maximum step length `Smax`, and `q` cuts `b 0, ..., b (q - 1)`. The main
theorems establish:

* `universal_qx_absorber`: exact affine absorber identity for general odd-odd
  shortcut maps `Tqr qm rm`.
* `wave1_cutoff_ratio_54`: exact integer proof that every Syracuse--Wave-1
  branch satisfies the sharp cutoff constant `C_eff = 27 / 5 = 5.4`.
* `var_cycle_bounds`: from `VarGrid`, Farey determinant `q * H = h * P + 1`,
  and upper bracket `count n x * P < n * H`, any cycle staying at or above `D`
  satisfies `n * h ≤ q * count n x`, `q ≤ n`, and `h ≤ count n x`.
* `tests_imply_VarGrid`: end-to-end soundness glue showing that the explicit
  finite piece tests (`Test 1`: band, multiplicative/local/unit margins, and
  `5 * U ≤ 27 * 3 ^ K * m_unit`; `Test 2`: descent below `D` within `L` steps
  for every flagged odd crossing with `k < K`) imply `VarGrid q h D U L 6 b`.
* `certified_sweep_no_short_cycle`: master end-to-end theorem combining
  `tests_imply_VarGrid` and `var_cycle_bounds`.
* `row7_cycle_bounds`: instantiation at the 26th continued-fraction convergent
  of `ln 2 / ln 3` (`q = 8,573,543,875,303`, `h = 5,409,303,924,479`,
  `q + h = 13,982,847,799,782` ordinary steps).

Not formalized in Lean and supplied explicitly as hypotheses:
* The finite piece sweep (Tests 1 and 2) at Row 7, certified externally in
  overflow-proof CUDA arithmetic and independently cross-checked on 9 chunks in
  pure C/GMP (`https://doi.org/10.5281/zenodo.25542528`);
* Barina's (2025) convergence verification below `D = 2^71`;
* The Diophantine inequality `count n x * 1193652440098 < n * 753110839881`
  implied by `3^(count n x) < 2^n` and `ln 2 / ln 3 < H / P`.
-/

namespace Collatz.SyracuseWave1

/-- Shortcut Collatz map `T(n)`. -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated application `f^[s] x` (zero Mathlib dependency). -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | s + 1, x => iter f s (f x)

/-- Number of odd steps along the first `s` shortcut steps starting from `x`. -/
def count : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x => x % 2 + count s (T x)

/-- Shortcut `(q_m * x + r_m)` map (for odd `q_m`, odd `r_m`). -/
def Tqr (qm rm x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (qm * x + rm) / 2

/-- Universal `(q_m * x + r_m)` affine absorber identity. -/
theorem universal_qx_absorber (qm rm x : Nat) (hq : qm % 2 = 1) (hr : rm % 2 = 1) :
    2 * (qm - 1) * Tqr qm rm x + rm = qm ^ (x % 2) * ((qm - 1) * x + rm) := by
  sorry

/-- Single-step borrow bit in rotating-cut index rotation. -/
def borrow (h j : Nat) : Nat := if j < h then 1 else 0

/-- Single-step rotated cut index `(j - h) mod q`. -/
def other (q h j : Nat) : Nat := if j < h then q + j - h else j - h

/-- Iterated rotated cut index after `s` steps. -/
def otherIter (q h : Nat) : Nat → Nat → Nat
  | 0, j => j
  | s + 1, j => otherIter q h s (other q h j)

/-- Cumulative borrow count across `s` rotated steps. -/
def borrowIter (q h : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, j => borrow h j + borrowIter q h s (other q h j)

/-- General unshifted (`alpha = 0`) variable-step rotating-cut grid. -/
structure VarGrid (q h D W L Smax : Nat) (b : Nat → Nat) : Prop where
  positive : 0 < D
  scale : 0 < W
  slope : h < q
  band_lo : ∀ j < q, D * W ≤ b j
  step_advance :
    ∀ x j k, j < q → (∀ t ≤ L + Smax, D ≤ iter T t x) → W * x ≤ 3 ^ k * b j →
      ∃ s, 1 ≤ s ∧ s ≤ Smax ∧
        ∃ k', k' + borrowIter q h s j = k + count s x ∧
              W * iter T s x ≤ 3 ^ k' * b (otherIter q h s j)

/-- Exact Syracuse--Wave-1 branch classification on odd integers `x`. -/
def sw1Branch (x : Nat) : Nat × Nat × Nat × Nat :=
  let y := 3 * x + 1
  if y % 32 = 0 then (5, 1, 1, 3)
  else if y % 16 = 0 then (4, 1, 1, 3)
  else if y % 8 = 0 then (3, 1, 1, 3)
  else if y % 4 = 0 then (2, 1, 1, 3)
  else if (x + 1) % 8 = 4 then (3, 2, 5, 9)
  else if (x + 1) % 16 = 8 then (4, 3, 19, 27)
  else if (x + 1) % 32 = 16 then (5, 4, 65, 81)
  else if (x + 1) % 64 = 32 then (6, 5, 211, 243)
  else (6, 6, 665, 729)

/-- Exact integer certificate for the sharp Wave-1 cutoff ratio `C_eff = 27 / 5`. -/
theorem wave1_cutoff_ratio_54 :
    5 * 2 * 3 ^ 1 ≥ 27 * (3 ^ 1 - 2 ^ 1) ∧
    5 * 3 * 3 ^ 2 ≥ 27 * (3 ^ 2 - 2 ^ 2) ∧
    5 * 4 * 3 ^ 3 ≥ 27 * (3 ^ 3 - 2 ^ 3) ∧
    5 * 5 * 3 ^ 4 ≥ 27 * (3 ^ 4 - 2 ^ 4) ∧
    5 * 6 * 3 ^ 5 ≥ 27 * (3 ^ 5 - 2 ^ 5) ∧
    5 * 6 * 3 ^ 6 ≥ 27 * (3 ^ 6 - 2 ^ 6) := by
  sorry

/-- Variable-step rotating-cut cycle bounds theorem. -/
theorem var_cycle_bounds {q h D W L Smax P H n x : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) (det : q * H = h * P + 1) (hn : 0 < n)
    (ha : ∀ t, D ≤ iter T t x) (hloop : iter T n x = x)
    (high : count n x * P < n * H) :
    n * h ≤ q * count n x ∧ q ≤ n ∧ h ≤ count n x := by
  sorry

/-- End-to-end soundness glue: finite piece Tests 1 and 2 imply `VarGrid`. -/
theorem tests_imply_VarGrid
    {q h D U L K Mden dmar m_unit : Nat} {b m_local : Nat → Nat}
    (hq : 0 < q) (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L)
    (h32 : 3 * h ≤ 2 * q) (hMden : 0 < Mden)
    (hband_lo : ∀ j < q, D * U ≤ b j)
    (hband_hi : ∀ j < q, b j < 3 * D * U)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hlocal : ∀ j < q, 3 ^ borrow h j * (b j + m_local j) ≤ 2 * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit ≤ dmar * b j)
    (hcut : 5 * U ≤ 27 * 3 ^ K * m_unit)
    (htest2 : ∀ j < q, ∀ k < K,
      (3 ^ k * b j / U) % 2 = 1 →
      3 * (3 ^ k * b j % U + 3 ^ k * m_local j) < U →
      (sw1Branch (3 ^ k * b j / U)).2.2.2 *
          (3 ^ k * b j % U + 3 ^ k * ((sw1Branch (3 ^ k * b j / U)).1 * m_unit)) <
        (sw1Branch (3 ^ k * b j / U)).2.2.1 * U →
      ∃ t ≤ L, iter T t (3 ^ k * b j / U) < D) :
    VarGrid q h D U L 6 b := by
  sorry

/-- Master end-to-end theorem from finite piece tests + Farey determinant to cycle bounds. -/
theorem certified_sweep_no_short_cycle
    {q h D U L K Mden dmar m_unit P H n x : Nat} {b m_local : Nat → Nat}
    (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L)
    (h32 : 3 * h ≤ 2 * q) (hMden : 0 < Mden)
    (hband_lo : ∀ j < q, D * U ≤ b j)
    (hband_hi : ∀ j < q, b j < 3 * D * U)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hlocal : ∀ j < q, 3 ^ borrow h j * (b j + m_local j) ≤ 2 * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit ≤ dmar * b j)
    (hcut : 5 * U ≤ 27 * 3 ^ K * m_unit)
    (htest2 : ∀ j < q, ∀ k < K,
      (3 ^ k * b j / U) % 2 = 1 →
      3 * (3 ^ k * b j % U + 3 ^ k * m_local j) < U →
      (sw1Branch (3 ^ k * b j / U)).2.2.2 *
          (3 ^ k * b j % U + 3 ^ k * ((sw1Branch (3 ^ k * b j / U)).1 * m_unit)) <
        (sw1Branch (3 ^ k * b j / U)).2.2.1 * U →
      ∃ t ≤ L, iter T t (3 ^ k * b j / U) < D)
    (det : q * H = h * P + 1) (hn : 0 < n)
    (ha : ∀ t, D ≤ iter T t x) (hloop : iter T n x = x)
    (high : count n x * P < n * H) :
    n * h ≤ q * count n x ∧ q ≤ n ∧ h ≤ count n x := by
  sorry

/-- Record Row 7 instantiation (26th continued-fraction convergent of `ln 2 / ln 3`):
    `q = 8,573,543,875,303` shortcut steps, `h = 5,409,303,924,479` odd terms,
    and `q + h = 13,982,847,799,782` ordinary steps. -/
theorem row7_cycle_bounds
    {D U L K Mden dmar m_unit n x : Nat} {b m_local : Nat → Nat}
    (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L) (hMden : 0 < Mden)
    (hband_lo : ∀ j < 8573543875303, D * U ≤ b j)
    (hband_hi : ∀ j < 8573543875303, b j < 3 * D * U)
    (hstep : ∀ j < 8573543875303,
      3 ^ borrow 5409303924479 j * (Mden + dmar) * b j ≤
        2 * Mden * b (other 8573543875303 5409303924479 j))
    (hlocal : ∀ j < 8573543875303,
      3 ^ borrow 5409303924479 j * (b j + m_local j) ≤
        2 * b (other 8573543875303 5409303924479 j))
    (hunit : ∀ j < 8573543875303, Mden * m_unit ≤ dmar * b j)
    (hcut : 5 * U ≤ 27 * 3 ^ K * m_unit)
    (htest2 : ∀ j < 8573543875303, ∀ k < K,
      (3 ^ k * b j / U) % 2 = 1 →
      3 * (3 ^ k * b j % U + 3 ^ k * m_local j) < U →
      (sw1Branch (3 ^ k * b j / U)).2.2.2 *
          (3 ^ k * b j % U + 3 ^ k * ((sw1Branch (3 ^ k * b j / U)).1 * m_unit)) <
        (sw1Branch (3 ^ k * b j / U)).2.2.1 * U →
      ∃ t ≤ L, iter T t (3 ^ k * b j / U) < D)
    (hn : 0 < n) (ha : ∀ t, D ≤ iter T t x) (hloop : iter T n x = x)
    (high : count n x * 1193652440098 < n * 753110839881) :
    8573543875303 ≤ n ∧ 5409303924479 ≤ count n x ∧ 13982847799782 ≤ n + count n x := by
  sorry

end Collatz.SyracuseWave1

end
