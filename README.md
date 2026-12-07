# Unconditional Subcritical Convergence, Exact Two-Sided $\Theta_k(1/\ln n)$ Asymptotic Law, and Fixed-Dimension Real-vs.-Complex Separation for Quantum $k$-Antidistinguishability

Standalone manuscript, zero-import Lean 4.36.0 formalization (30 constructive theorems, `0 sorry`, `0 Classical.choice`), AST-pure zero-float exact-$\mathbb{Q}$ verification suite (`C01–C16`), adversarial `pytest` battery, and deterministic 300-DPI figures.

## Main Results
1. **Theorem 1 (Universal Right-Inverse Contraction Duality, Cramer–QR $(k-1)$-Pivot Confinement, and Unconditional Convergence $\lim_{n\to\infty} c_{\mathrm{opt}}^{\mathbb{F}}(n, k) = 1$):**
   Resolves Open Problem 2 of `ARR-2026-1K20N0WC7W89YSCZ` completely and unconditionally across all Hilbert dimensions $d \ge 1$ and every fixed $k \ge 1$, proving $\limsup_{n\to\infty}(\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, k)) \le \kappa_* B(k)^2 < (8\ln 2) B(k)^2$ with explicit dimension-free radius $B(k) \le 2^k k^{3/2}$ ($B(1) = 1$, $B(2) = 2\sqrt{2}$).
2. **Theorem 2 (Cauchy–Schwarz Woodbury Complex Lifting & Complex Lattice Cones at $k \ge 2$):**
   Establishes the matching lower bound $\liminf_{n\to\infty}(\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, k)) \ge C_{\mathrm{CSW}}(k) = \max_{\rho\in(0,1)} \frac{k(1-\rho)\ln(1/(1-\rho^2))}{1+(k-1)\rho}$ (strictly increasing from $0.206833$ at $k=1$ to $0.297553$ as $k\to\infty$, $+43.9\%$), closing the exact two-sided asymptotic law $1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, k) = \Theta_k(1/\ln n)$, alongside concrete complex root/coding lattice lifts ($D_4^{\mathbb{C}}, E_8^{\mathbb{C}}, K_{12}^{\mathbb{C}}, \mathrm{BW}_{16}^{\mathbb{C}}, \Lambda_{24}^{\mathbb{C}}$) for $k \ge 2$.
3. **Theorem 3 (Complete Fixed-Dimension $(d, k)$ Phase Diagram & Universal Quadratic Real-vs.-Complex Separation):**
   Proves exact equality $c_{\mathrm{opt}}^{\mathbb{F}}(n, k; d) = \mu_{\mathrm{Grass}}^{\mathbb{F}}(n, d)$ for all $1 \le d \le k < n$, and exact two-sided fixed-dimension scaling $1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, k; d) = \Theta_{d,k}(n^{-1/(d-1)})$ vs.\ $1 - c_{\mathrm{opt}}^{\mathbb{R}}(n, k; d) = \Theta_{d,k}(n^{-2/(d-1)})$ for every fixed $d \ge k + 1$.
4. **Theorem 4 (Exact $2 \times 2$ Ball-Rigidity Identity & Exact Diagonal Purity Barrier for $k \ge 2$):**
   Proves exact ball-rigidity for $\lambda_k \to 0^+$ singularities and proves that the balanced rank-$k$ diagonal trace constraint alone drops to $\frac{2\sqrt{3}-3}{k} < \frac{1}{k+1}$ for all $k \ge 2$ ($\frac{1}{4} < \frac{1}{3}$ at $k=2$), isolating why off-diagonal $k \times k$ minor couplings are strictly necessary for Open Problem 1.

## Reproduction
```bash
lean -DwarningAsError=true lean/QuantumKSubcriticalConvergence.lean
python3 -W error verify_k_subcritical_convergence.py
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
```
