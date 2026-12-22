# Unshifted Syracuse--Wave-1 Rotating Cuts for Collatz Cycle Bounds (Lean 4 / Palomar)

Zero-Mathlib (`Init`-only), zero-`sorry` Lean 4 formalization of the unshifted
($\alpha = 0$) Syracuse--Wave-1 variable-step rotating-cut deduction and Row 7
($13{,}982{,}847{,}799{,}782$ ordinary steps) cycle-length lower-bound
architecture from:

- **Preprint & Full Verification Bundle (Zenodo v1.0.0):**
  Seshagiri Rao Bonam, *Improved Cycle Length, $m$-Cycle, and Predecessor
  Density Bounds for the $3x+1$ Problem*, December 22, 2026,
  [https://doi.org/10.5281/zenodo.25542528](https://doi.org/10.5281/zenodo.25542528)
- **Companion Code, Transcripts & Clean-Room Auditors:**
  [https://github.com/seshubonam/collatz-cycle-and-density-records](https://github.com/seshubonam/collatz-cycle-and-density-records)

## Scope Boundary

- **Proved in Lean (`Init`-only, zero `sorry`, standard axioms only):**
  - `Collatz.SyracuseWave1.universal_qx_absorber`: exact affine absorber for
    odd-odd shortcut maps `Tqr qm rm`.
  - `Collatz.SyracuseWave1.wave1_cutoff_ratio_54`: sharp cutoff constant
    `C_eff = 27 / 5 = 5.4` across all Syracuse--Wave-1 branches.
  - `Collatz.SyracuseWave1.var_cycle_bounds`: variable-step `VarGrid` + Farey
    determinant + upper $\log_2 3$ bracket implies `n * h ≤ q * count n x`,
    `q ≤ n`, and `h ≤ count n x`.
  - `Collatz.SyracuseWave1.tests_imply_VarGrid`: end-to-end soundness glue
    from finite piece Tests 1 and 2 to `VarGrid`.
  - `Collatz.SyracuseWave1.certified_sweep_no_short_cycle`: master end-to-end
    theorem.
  - `Collatz.SyracuseWave1.row7_cycle_bounds`: Row 7 instantiation at the 26th
    convergent of $\ln 2 / \ln 3$ (`q = 8,573,543,875,303` shortcut,
    `h = 5,409,303,924,479` odd, `13,982,847,799,782` ordinary steps).
- **Supplied as explicit hypotheses (checked outside Lean):**
  - The finite piece sweep (Tests 1 and 2) at Row 7 ($10.708\times 10^{12}$
    crossings across $15{,}970$ chunks, independently cross-checked on $9$
    chunks in pure C/GMP in the companion repository and Zenodo archive).
  - Barina's (2025) convergence verification below $D = 2^{71}$.
  - The Diophantine inequality `count n x * 1193652440098 < n * 753110839881`
    implied by $3^c < 2^n$ and $\ln 2 / \ln 3 < H/P$.

## Building & Verifying Locally

```bash
lake build
lake comparator --config comparator.json
```
