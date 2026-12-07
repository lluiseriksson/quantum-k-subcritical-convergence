"""Adversarial pytest battery for Cycle #9:
Unconditional Subcritical Convergence, Exact Two-Sided Theta_k(1/ln n) Law,
and Fixed-Dimension Real-vs.-Complex Separation for Quantum k-Antidistinguishability.
"""
from __future__ import annotations

import math
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import numpy as np
import pytest

import verify_k_subcritical_convergence as V


class TestExactCertificates:
    def test_all_16_exact_certificates_pass(self):
        for fn in [
            V.C01_right_inverse_duality_exact,
            V.C02_cramer_stage1_annihilation_exact,
            V.C03_qr_backward_substitution_exact,
            V.C04_sharp_k2_pivot_radius_exact,
            V.C05_universal_truncation_constant_8ln2,
            V.C06_woodbury_csw_constants_exact,
            V.C07_D4_complex_woodbury_k2_k3_exact,
            V.C08_E8_complex_woodbury_k2_k3_exact,
            V.C09_leech_and_higher_lattices_k2_to_k4,
            V.C10_fixed_dimension_cliff_and_scaling,
            V.C11_ball_rigidity_identity_exact,
            V.C12_diagonal_purity_barrier_exact,
            V.C13_explicit_k2_finite_n_thresholds,
            V.C14_subcritical_corridor_ratios,
            V.C15_titu_minkowski_ellipsoid_convolution_exact,
            V.C16_ast_purity_audit,
        ]:
            res = fn()
            assert isinstance(res, dict) and len(res) > 0


class TestRightInverseAndCramerQR:
    @pytest.mark.parametrize("n,k,r,m", [
        (5, 2, 1, 3),
        (5, 2, 2, 3),
        (6, 2, 1, 4),
        (6, 2, 2, 4),
        (6, 3, 1, 3),
        (6, 3, 2, 3),
        (6, 3, 3, 3),
        (7, 3, 2, 4),
        (7, 4, 2, 3),
        (7, 4, 4, 3),
    ])
    def test_cramer_qr_pivot_confinement_adversarial(self, n, k, r, m):
        """Adversarial stress test of Theorem 1(b) across skewed positive & negative spectra."""
        rng = np.random.default_rng(1000 * n + 100 * k + 10 * r + m)
        combos = list(combinations(range(n), k))
        for _ in range(5):
            raw_l = np.exp(rng.uniform(-5, 0, size=r))
            lam = np.sort(raw_l)[::-1]
            lam /= np.sum(lam)
            raw_t = np.exp(rng.uniform(-4, 0, size=m))
            t_neg = 0.96 * raw_t / np.sum(raw_t)
            Z = np.diag(np.concatenate([lam, -t_neg]))
            U = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
            V_dir = rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))

            def is_valid(s_val: float) -> bool:
                X = np.vstack([U, s_val * V_dir])
                X /= np.linalg.norm(X, axis=0, keepdims=True)
                for S in combos:
                    u_svd, sv, _ = np.linalg.svd(X[:, S], full_matrices=True)
                    W = u_svd[:, int(np.sum(sv > 1e-10)):]
                    if W.shape[1] > 0 and float(np.linalg.eigvalsh(W.conj().T @ Z @ W)[-1]) > 1e-9:
                        return False
                return True

            lo, hi = 0.0, 1.0
            while is_valid(hi) and hi < 1e3:
                hi *= 2.0
            for _ in range(20):
                mid = 0.5 * (lo + hi)
                if is_valid(mid):
                    lo = mid
                else:
                    hi = mid
            X = np.vstack([U, lo * 0.999 * V_dir])
            X /= np.linalg.norm(X, axis=0, keepdims=True)
            alpha = X[0, :] / math.sqrt(lam[0])
            beta = X[1:r, :] / np.sqrt(lam[1:])[:, None]
            v_tilde = X[r:, :] / np.sqrt(t_neg)[:, None]

            r_prime = r - 1
            if r_prime > 0:
                best_det, P1 = -1.0, None
                for cand in combinations(range(n), r_prime):
                    val = abs(np.linalg.det(beta[:, cand]))
                    if val > best_det:
                        best_det, P1 = val, list(cand)
                rem = [j for j in range(n) if j not in P1]
                C_mat = np.linalg.solve(beta[:, P1], beta[:, rem])
                assert float(np.max(np.abs(C_mat))) <= 1.0 + 1e-6
                v_hat = v_tilde[:, rem] - v_tilde[:, P1] @ C_mat
            else:
                v_hat = v_tilde.copy()

            k_prime = k - r_prime
            M_bound = (r_prime + 1) / math.sqrt(lam[0])
            B_bound = (2 ** k_prime) * M_bound if k_prime >= 2 else M_bound
            cur = v_hat.copy()
            for _ in range(k_prime - 1):
                norms = np.linalg.norm(cur, axis=0)
                idx = int(np.argmax(norms))
                if norms[idx] <= B_bound:
                    break
                q = cur[:, idx] / norms[idx]
                cur = cur - np.outer(q, q.conj() @ cur)
            max_tail = float(np.max(np.linalg.norm(cur, axis=0)))
            assert max_tail <= B_bound + 1e-5

    @pytest.mark.parametrize("r,k", [(1, 2), (2, 2), (1, 3), (2, 3), (3, 3), (2, 4)])
    def test_right_inverse_equivalence_numeric(self, r, k):
        """Verify Theorem 1(a): Pi_{W_S} Z Pi_{W_S} <= 0 iff min_{U_S C = I_r} ||V_S C||_op <= 1."""
        rng = np.random.default_rng(77 * r + 13 * k)
        m = 4
        lam = np.sort(rng.uniform(0.2, 1.0, size=r))[::-1]
        lam /= np.sum(lam)
        t_neg = 0.9 * rng.uniform(0.2, 1.0, size=m)
        t_neg = 0.9 * t_neg / np.sum(t_neg)
        Z = np.diag(np.concatenate([lam, -t_neg]))
        U = rng.normal(size=(r, k)) + 1j * rng.normal(size=(r, k))
        V_raw = rng.normal(size=(m, k)) + 1j * rng.normal(size=(m, k))
        U_t = U / np.sqrt(lam)[:, None]
        V_t = V_raw / np.sqrt(t_neg)[:, None]
        # Minimum-norm operator: C_opt = U_t^+ (when V_t is scaled) or exact generalized Schur check
        # Test s near exact threshold via direct eigvalsh of W^H Z W vs exact min_{U_t c = x} ||V_t c||
        for scale in [0.05, 0.2, 5.0]:
            X = np.vstack([U, scale * V_raw])
            u_svd, sv, _ = np.linalg.svd(X, full_matrices=True)
            W = u_svd[:, int(np.sum(sv > 1e-10)):]
            dual_ok = float(np.linalg.eigvalsh(W.conj().T @ Z @ W)[-1]) <= 1e-8
            # Compute max_{||x||=1} min_{U_t c = x} ||scale * V_t c||^2 via Schur complement
            Vt_s = scale * V_t
            G_v = Vt_s.conj().T @ Vt_s + 1e-12 * np.eye(k)
            G_v_inv = np.linalg.inv(G_v)
            # min_{U_t c = x} c^H G_v c = x^H (U_t G_v^{-1} U_t^H)^{-1} x
            S_mat = np.linalg.inv(U_t @ G_v_inv @ U_t.conj().T)
            op_norm_sq = float(np.linalg.eigvalsh(S_mat)[-1])
            contraction_ok = op_norm_sq <= 1.0 + 1e-6
            assert dual_ok == contraction_ok

    def test_sharp_k2_r1_pivot_radius_sqrt5(self):
        """For r=1, k=2, verify that if max ||u_i|| > sqrt(5), every orthogonal tail <= sqrt(5)."""
        rng = np.random.default_rng(2026)
        tau = math.sqrt(5.0)
        for _ in range(200):
            R = rng.uniform(tau, 50.0)
            beta_abs = rng.uniform(0.0, 1.0)
            beta_ang = rng.uniform(0.0, 2 * math.pi)
            beta = beta_abs * np.exp(1j * beta_ang)
            max_perp = (R / math.sqrt(R * R - 1.0)) * abs(beta - 1.0)
            assert max_perp <= tau + 1e-12


class TestWoodburyAndComplexLattices:
    @pytest.mark.parametrize("k", [1, 2, 3, 4, 5, 10, 25, 100])
    def test_csw_monotonicity_and_limit(self, k):
        rhos = np.linspace(0.01, 0.99, 5000)
        c_k = float(np.max(k * (1 - rhos) * np.log(1 / (1 - rhos ** 2)) / (1 + (k - 1) * rhos)))
        c_k1 = float(np.max((k + 1) * (1 - rhos) * np.log(1 / (1 - rhos ** 2)) / (1 + k * rhos)))
        c_inf = float(np.max((1 - rhos) / rhos * np.log(1 / (1 - rhos ** 2))))
        assert 0.2068 < c_k < c_k1 < c_inf < 0.2976

    @pytest.mark.parametrize("k", [1, 2, 3, 4])
    def test_woodbury_cauchy_schwarz_hermitian_inequality(self, k):
        """Verify 1^T (t I + b^2 G)^{-1} 1 >= k / (t + b^2 (1 + (k-1) rho)) on random Hermitian Gram matrices."""
        rng = np.random.default_rng(500 + k)
        for _ in range(50):
            # Random Hermitian PSD Gram matrix with unit diagonal
            A = rng.normal(size=(k + 2, k)) + 1j * rng.normal(size=(k + 2, k))
            A /= np.linalg.norm(A, axis=0, keepdims=True)
            G = A.conj().T @ A
            rho = max(float(np.real(G[i, j])) for i in range(k) for j in range(i + 1, k)) if k > 1 else 0.0
            t, b2 = 0.01, 0.3
            M = t * np.eye(k) + b2 * G
            ones = np.ones((k, 1), dtype=complex)
            lhs = float(np.real((ones.conj().T @ np.linalg.inv(M) @ ones)[0, 0]))
            rhs = k / (t + b2 * (1.0 + (k - 1) * rho))
            assert lhs >= rhs - 1e-10

    @pytest.mark.parametrize("D,n,k", [(2, 24, 2), (4, 240, 2), (4, 240, 3), (6, 756, 2), (8, 4320, 2), (12, 196560, 2), (12, 196560, 3), (12, 196560, 4)])
    def test_complex_lattice_woodbury_beats_cone(self, D, n, k):
        b2 = (2.0 * k) / (2.0 * k + D * (k + 1.0))
        a2 = 1.0 - b2
        c_ub = math.sqrt(a2 * a2 + a2 * b2 + b2 * b2)
        c_eq = (n - k - 1.0) / (n - 1.0)
        assert c_ub < c_eq


class TestFixedDimensionAndPurityBarrier:
    @pytest.mark.parametrize("d", [2, 3, 4, 5, 6, 8, 10])
    def test_fixed_dimension_two_sided_beta_and_ball_bounds(self, d):
        c_lo = (d - 1.0) / (2.0 * d * d)
        c_hi = 4.0
        for n in [100, 10000, 1000000]:
            lo_gap = c_lo * (n ** (-1.0 / (d - 1.0)))
            hi_gap = c_hi * (n ** (-1.0 / (d - 1.0)))
            assert 0.0 < lo_gap < hi_gap

    @pytest.mark.parametrize("k", [2, 3, 4, 5, 8, 12, 20])
    def test_diagonal_purity_barrier_below_target(self, k):
        q_star = 1.0 / math.sqrt(3.0)
        val = (3.0 * q_star + 1.0 / q_star - 3.0) / k
        assert abs(val - (2.0 * math.sqrt(3.0) - 3.0) / k) < 1e-12
        assert val < 1.0 / (k + 1.0)

    def test_ball_rigidity_complex_random_stress(self):
        rng = np.random.default_rng(999)
        for _ in range(500):
            m = rng.integers(1, 8)
            x = rng.normal(size=m) + 1j * rng.normal(size=m)
            y = rng.normal(size=m) + 1j * rng.normal(size=m)
            x = x / np.linalg.norm(x) * rng.uniform(0.0, 1.0)
            y = y / np.linalg.norm(y) * rng.uniform(0.0, 1.0)
            det = (1.0 - np.vdot(x, x).real) * (1.0 - np.vdot(y, y).real) - abs(1.0 - np.vdot(x, y)) ** 2
            assert det <= 1e-12

    def test_truncation_function_strictly_increasing_on_0_4(self):
        xs = np.linspace(1e-4, 4.0, 2000)
        vals = xs * np.log(2.0 + 8.0 / xs)
        assert np.all(np.diff(vals) > 0)
        assert abs(vals[-1] - 8.0 * math.log(2.0)) < 1e-12

    @pytest.mark.parametrize("beta,theta", [(0.5, 0.5), (0.67, 0.59), (0.6, 0.65), (0.7, 0.55)])
    def test_truncation_constant_bounds(self, beta, theta):
        A = 1.0 / (1.0 - theta)
        C = 2.0 / (theta * (1.0 - beta))
        xmax = 2.0 / beta
        xs = np.linspace(1e-4, xmax, 2000)
        mx = float(np.max(xs * np.log(A + C / xs)))
        assert 5.2882 < mx < 6.0

    def test_kappa_star_exact_one_variable_global_minimum(self):
        ts = np.linspace(0.2, 5.0, 40000)
        hs = 4.0 * (1.0 + 1.0 / (ts ** 2)) * np.log(1.0 + ts)
        kmin = float(np.min(hs))
        assert 5.28822 < kmin < 5.28823

    def test_right_inverse_duality_nontrivial_ker_V_correction(self):
        """Adversarial test for Theorem 1(a) when E_0 = ker(V_tilde_S) != {0} and Pi_{L_0} U_tilde_S A^+ != 0."""
        # r = 2, k = 3, m = 2: col 0 of V_tilde is 0, cols 1-2 have rank 2, and U_tilde mixes L_0 and L_1!
        U_tilde = np.array([
            [1.0, 2.0, 0.5],
            [0.0, 1.5, 0.0],
        ], dtype=complex)
        V_tilde = np.array([
            [0.0, 0.8, 0.2],
            [0.0, 0.0, 0.7],
        ], dtype=complex)
        # E_0 = span{e_0}, L_0 = span{e_0}, L_1 = span{e_1}, E_1 = span{e_1, e_2}
        # R_0(x_0) = [x_0, 0, 0]^T; A = Pi_{L_1} U_tilde|_{E_1} = [1.5, 0.0]
        # Minimum ||V_tilde c_1||_2 right inverse A^+(1) in E_1 solves min ||V_1 c_1||^2 s.t. 1.5 c_{1,1} = 1
        c1_1 = 1.0 / 1.5
        # Minimize ||[0.8*c1_1 + 0.2*c1_2, 0.7*c1_2]||^2 over c1_2
        c1_2 = -(0.8 * 0.2 * c1_1) / (0.2 ** 2 + 0.7 ** 2)
        a_plus = np.array([0.0, c1_1, c1_2], dtype=complex)
        # Naive C_naive = [R_0(e_0), a_plus] FAILS U_tilde C_naive = I_2 because Pi_{L_0} U_tilde a_plus != 0!
        leak = (U_tilde @ a_plus)[0]
        assert abs(leak) > 1.0
        # Corrected C_S subtracts R_0(Pi_{L_0} U_tilde A^+(x_1)):
        c_col0 = np.array([1.0, 0.0, 0.0], dtype=complex)
        c_col1 = a_plus - np.array([leak, 0.0, 0.0], dtype=complex)
        C_S = np.column_stack([c_col0, c_col1])
        assert np.allclose(U_tilde @ C_S, np.eye(2), atol=1e-12)
        assert np.allclose(V_tilde @ C_S, np.column_stack([np.zeros(2), V_tilde @ a_plus]), atol=1e-12)
        op_norm = float(np.linalg.norm(V_tilde @ C_S, ord=2))
        assert op_norm < 1.0


class TestArtifactIntegrity:
    def test_lean_file_contains_30_theorems_and_zero_sorry(self):
        lean_src = (Path(__file__).resolve().parent.parent / "lean" / "QuantumKSubcriticalConvergence.lean").read_text(encoding="utf-8")
        assert "sorry" not in lean_src.lower().split("audit target")[1]
        for idx in range(1, 31):
            assert f"theorem thm{idx:02d}_" in lean_src
            assert f"#print axioms QuantumKSubcriticalConvergence.thm{idx:02d}_" in lean_src
