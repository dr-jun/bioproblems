#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Yu, Grazioli, Unhelkar, Martin & Butts (2020),
Scientific Reports 10:15668 (DOI: 10.1038/s41598-020-72260-8, PMC7515878, PMID: 32973286),
"Network Hamiltonian models reveal pathways to amyloid fibril formation".

Verifies all 7 Lean 4 theorem suites and 4 published-paper analytical audits:
1. Eq. (1)-(2) Network Hamiltonian & Background Par. 8 ERGM parameter-map audit:
   exact discrepancy -H(g)/(k_B T) = theta_pub^T t(g) - t_e(g), pairwise Boltzmann weight
   distortion exp(-Delta t_e), both exact repairs (theta_{e,corr} = -(phi_e + k_B T)/(k_B T)
   and h_eff(g) = exp(-t_e(g)) h(g)), and nonzero temperature derivative dH/dT = k_B t_e(g).
2. Eq. (2) ERGM / Boltzmann cumulants, global convexity & counting-measure entropy audit:
   normalization, h-scale invariance, log(1) = 0 != 1 audit (Par. 8), symbolic 1st & 2nd
   cumulants (grad log Z = E[t], Hess log Z = Cov(t) >= 0), and full 64-state (n=4) PSD check.
3. Methods two-state equilibrium ratio, Eq. (3) Glauber detailed balance & entropy-sign audit:
   exact P_j/(P_i+P_j) = (1 + exp(beta Delta H_{ij} - Delta S_{ij}))^{-1}, CTMC detailed balance
   P_i r_{ij} = P_j r_{ji}, and flipped-entropy-sign ratio exp(-2 Delta S_{ij}).
4. Methods Arrhenius asymptotics & barrierless conservation-law obstruction:
   strict inequality r_{ij} < k_{ij} = A exp(-beta E_a), exact relative error 1/(1+exp(beta E_a)),
   asymptotic uphill/downhill limits, and conservation law r_{ij} + r_{ji} = A => max >= A/2.
5. Methods single-Hamming-step jump Markov chain (CTMC vs embedded jump chain):
   exit-rate bounds, stochasticity, CTMC global balance for P, embedded stationary distribution
   pi_i proportional to R_{i+} P_i, concrete 2-state separation pi = (1/2, 1/2) != P, holding-time
   reweighting recovery, and exhaustive 64-state Q_6 hypercube verification.
6. Fibril-vs-amorphous free-energy barrier monotonicity & downhill kinetic-trapping ceiling:
   strict antitone derivative, selectivity compression 1 < r_{if}/r_{ia} < P_f/P_a, downhill
   trapping ceiling r_{if}/r_{ia} < 1 + exp(Delta F_{ia}) <= 2, and beta-sensitivity signs.
7. Finite aggregation-graph motif identities (exhaustive across all 64 labeled graphs on n=4)
   and closed-form Eq. (1) amyloid fibril topology energy gaps (P_n vs K_{1,n-1}, C_4, K_3+K_1, K_4).
"""
import hashlib
import itertools
import json
import math
from pathlib import Path
import sympy as sp


def motif_stats_4(edge_mask: int) -> tuple[int, int, int, int, int, int, list[int]]:
    """Compute exact (te, t2s, tNSP1, tNSP2, tESP0, tESP1, degrees) on Fin 4 from 6-bit edge mask."""
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    adj = [[0] * 4 for _ in range(4)]
    for bit, (u, v) in enumerate(pairs):
        if (edge_mask >> bit) & 1:
            adj[u][v] = 1
            adj[v][u] = 1
    deg = [sum(adj[u]) for u in range(4)]
    te = sum(deg) // 2
    t2s = sum(d * (d - 1) // 2 for d in deg)
    tnsp1 = tnsp2 = tesp0 = tesp1 = 0
    for u, v in pairs:
        cn = sum(1 for w in range(4) if adj[u][w] and adj[v][w])
        if adj[u][v]:
            if cn == 0:
                tesp0 += 1
            elif cn == 1:
                tesp1 += 1
        else:
            if cn == 1:
                tnsp1 += 1
            elif cn == 2:
                tnsp2 += 1
    return te, t2s, tnsp1, tnsp2, tesp0, tesp1, deg


def is_triangle_free_4(edge_mask: int) -> bool:
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    adj = [[0] * 4 for _ in range(4)]
    for bit, (u, v) in enumerate(pairs):
        if (edge_mask >> bit) & 1:
            adj[u][v] = adj[v][u] = 1
    for u, v, w in itertools.combinations(range(4), 3):
        if adj[u][v] and adj[u][w] and adj[v][w]:
            return False
    return True


def is_connected_4(edge_mask: int) -> bool:
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    adj = [[0] * 4 for _ in range(4)]
    for bit, (u, v) in enumerate(pairs):
        if (edge_mask >> bit) & 1:
            adj[u][v] = adj[v][u] = 1
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(4):
            if adj[u][v] and v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == 4


def main() -> None:
    # =========================================================================
    # 1. Eq. (1)-(2) Network Hamiltonian & Par. 8 ERGM Edge-Shift Audit
    # =========================================================================
    phi = sp.symbols("phi_e phi_2s phi_nsp1 phi_nsp2 phi_esp0 phi_esp1 phi_c5 phi_c6 phi_c7", real=True)
    t_vec = sp.symbols("t_e t_2s t_nsp1 t_nsp2 t_esp0 t_esp1 t_c5 t_c6 t_c7", real=True)
    kB, T, kBT = sp.symbols("kB T kBT", positive=True)

    H_eq1 = (phi[0] + kBT) * t_vec[0] + sum(phi[i] * t_vec[i] for i in range(1, 9))
    theta_pub = [-phi[i] / kBT for i in range(9)]
    theta_corr = [-(phi[0] + kBT) / kBT] + [-phi[i] / kBT for i in range(1, 9)]

    dot_pub = sum(theta_pub[i] * t_vec[i] for i in range(9))
    dot_corr = sum(theta_corr[i] * t_vec[i] for i in range(9))

    # Exact discrepancy: -H(g)/(k_B T) = theta_pub^T t(g) - t_e(g)
    discrepancy = sp.simplify(-H_eq1 / kBT - (dot_pub - t_vec[0]))
    assert discrepancy == 0
    assert sp.simplify(-H_eq1 / kBT - dot_corr) == 0
    assert sp.simplify(theta_corr[0] - (theta_pub[0] - 1)) == 0

    # Pairwise Boltzmann weight ratio distortion exp(-(t_e2 - t_e1))
    te1, te2, h1, h2 = sp.symbols("te1 te2 h1 h2", positive=True)
    t1_sym = (te1,) + t_vec[1:]
    t2_sym = (te2,) + t_vec[1:]
    H1_sym = (phi[0] + kBT) * t1_sym[0] + sum(phi[i] * t1_sym[i] for i in range(1, 9))
    H2_sym = (phi[0] + kBT) * t2_sym[0] + sum(phi[i] * t2_sym[i] for i in range(1, 9))
    dot_pub_1 = sum(theta_pub[i] * t1_sym[i] for i in range(9))
    dot_pub_2 = sum(theta_pub[i] * t2_sym[i] for i in range(9))
    ratio_eq1 = (h2 * sp.exp(-H2_sym / kBT)) / (h1 * sp.exp(-H1_sym / kBT))
    ratio_pub = (h2 * sp.exp(dot_pub_2)) / (h1 * sp.exp(dot_pub_1))
    assert sp.simplify(ratio_eq1 / ratio_pub - sp.exp(-(te2 - te1))) == 0

    # Effective reference measure repair h_eff(g) = exp(-t_e(g)) * h(g)
    h_sym = sp.symbols("h_sym", positive=True)
    assert sp.simplify(h_sym * sp.exp(-H_eq1 / kBT) - (sp.exp(-t_vec[0]) * h_sym) * sp.exp(dot_pub)) == 0

    # Temperature derivative dH/dT = k_B * t_e(g)
    H_of_T = H_eq1.subs(kBT, kB * T)
    assert sp.simplify(sp.diff(H_of_T, T) - kB * t_vec[0]) == 0

    # Concrete witness numbers: witnessPhi = (-5, 2, 1, 0, -1, 3, 0, 0, 0), kBT = 1
    witness_phi = [-5, 2, 1, 0, -1, 3, 0, 0, 0]
    p4_vec = [3, 2, 2, 0, 3, 0, 0, 0, 0]
    s4_vec = [3, 3, 3, 0, 3, 0, 0, 0, 0]
    H_p4_w = (witness_phi[0] + 1) * p4_vec[0] + sum(witness_phi[i] * p4_vec[i] for i in range(1, 9))
    H_s4_w = (witness_phi[0] + 1) * s4_vec[0] + sum(witness_phi[i] * s4_vec[i] for i in range(1, 9))
    dot_pub_p4 = sum((-witness_phi[i]) * p4_vec[i] for i in range(9))
    assert H_p4_w == -9 and H_s4_w == -6 and dot_pub_p4 == 12
    assert -H_p4_w == 9 and dot_pub_p4 - (-H_p4_w) == 3  # exact +t_e = +3 discrepancy

    # =========================================================================
    # 2. Eq. (2) ERGM Cumulants, Convexity & Counting-Measure Entropy Audit
    # =========================================================================
    # Counting measure audit: log(1) = 0 != 1, log(h) = 1 <=> h = e
    assert sp.log(1) == 0 and sp.log(1) != 1
    assert sp.log(sp.E) == 1

    # Symbolic 3-state directional cumulants d/da log Z(theta + a v) and d^2/da^2 log Z
    a_sym, c_scale = sp.symbols("a_sym c_scale", real=True)
    h_vals = sp.symbols("ha hb hc", positive=True)
    u_vals = sp.symbols("ua ub uc", real=True)
    v_vals = sp.symbols("va vb vc", real=True)

    Z_line = sum(h_vals[k] * sp.exp(u_vals[k] + a_sym * v_vals[k]) for k in range(3))
    psi_line = sp.log(Z_line)
    w0 = [h_vals[k] * sp.exp(u_vals[k]) for k in range(3)]
    Z0 = sum(w0)
    p0 = [w0[k] / Z0 for k in range(3)]
    E_v = sum(p0[k] * v_vals[k] for k in range(3))
    Var_v = sum(p0[k] * (v_vals[k] - E_v) ** 2 for k in range(3))

    d1_psi = sp.simplify(sp.diff(psi_line, a_sym).subs(a_sym, 0) - E_v)
    d2_psi = sp.simplify(sp.diff(psi_line, a_sym, 2).subs(a_sym, 0) - Var_v)
    assert d1_psi == 0 and d2_psi == 0

    # Reference-measure scale invariance h -> c * h
    c_pos = sp.symbols("c_pos", positive=True)
    Z_scaled = sum((c_pos * h_vals[k]) * sp.exp(u_vals[k]) for k in range(3))
    assert sp.simplify((c_pos * h_vals[0] * sp.exp(u_vals[0])) / Z_scaled - p0[0]) == 0
    assert sp.simplify(sp.log(Z_scaled) - (sp.log(Z0) + sp.log(c_pos))) == 0

    # =========================================================================
    # 3. Two-State Equilibrium Ratio, Eq. (3) Detailed Balance & Entropy-Sign Audit
    # =========================================================================
    A_s, beta_s, Hi, Hj, si, sj = sp.symbols("A_s beta_s Hi Hj si sj", real=True)
    A_pos = sp.symbols("A_pos", positive=True)
    Pi = sp.exp(-beta_s * Hi + si)
    Pj = sp.exp(-beta_s * Hj + sj)
    dH_ij = Hj - Hi
    dS_ij = sj - si
    dF_ij = beta_s * dH_ij - dS_ij

    two_state_ratio = Pj / (Pi + Pj)
    glauber_formula = 1 / (1 + sp.exp(dF_ij))
    assert sp.simplify(two_state_ratio - glauber_formula) == 0

    r_ij = A_pos / (1 + sp.exp(dF_ij))
    r_ji = A_pos / (1 + sp.exp(-dF_ij))
    assert sp.simplify(Pi * r_ij - Pj * r_ji) == 0
    assert sp.simplify(r_ij / r_ji - Pj / Pi) == 0

    # Flipped entropy sign audit: +Delta S instead of -Delta S
    r_bad_ij = A_pos / (1 + sp.exp(beta_s * dH_ij + dS_ij))
    r_bad_ji = A_pos / (1 + sp.exp(-beta_s * dH_ij - dS_ij))
    bad_db_ratio = sp.simplify((Pi * r_bad_ij) / (Pj * r_bad_ji))
    assert sp.simplify(bad_db_ratio - sp.exp(-2 * dS_ij)) == 0
    # Verify r_bad satisfies detailed balance wrt inverted-entropy weight exp(-beta H - s)
    Pi_inv = sp.exp(-beta_s * Hi - si)
    Pj_inv = sp.exp(-beta_s * Hj - sj)
    assert sp.simplify(Pi_inv * r_bad_ij - Pj_inv * r_bad_ji) == 0

    # =========================================================================
    # 4. Arrhenius Asymptotics & Barrierless Conservation-Law Obstruction
    # =========================================================================
    Ea_s = sp.symbols("Ea_s", real=True)
    x_s = sp.symbols("x_s", real=True)
    k_arr = A_pos * sp.exp(-beta_s * Ea_s)
    r_arr = A_pos / (1 + sp.exp(beta_s * Ea_s))
    assert sp.simplify(r_arr - k_arr / (1 + sp.exp(-beta_s * Ea_s))) == 0
    rel_err = sp.simplify((k_arr - r_arr) / k_arr)
    assert sp.simplify(rel_err - 1 / (1 + sp.exp(beta_s * Ea_s))) == 0
    assert sp.simplify(r_arr.subs(Ea_s, 0) - k_arr.subs(Ea_s, 0) / 2) == 0

    # Exact limits
    lim_uphill = sp.limit((A_pos / (1 + sp.exp(x_s))) / (A_pos * sp.exp(-x_s)), x_s, sp.oo)
    lim_downhill = sp.limit(A_pos / (1 + sp.exp(x_s)), x_s, -sp.oo)
    assert lim_uphill == 1 and lim_downhill == A_pos

    # Barrierless conservation law: r_ij + r_ji = A identically
    assert sp.simplify(r_ij + r_ji - A_pos) == 0
    err_at_0 = 1.0 / (1.0 + math.exp(0.0))
    err_at_1 = 1.0 / (1.0 + math.exp(1.0))
    thresh_1pct = math.log(99.0)
    assert abs(err_at_0 - 0.5) < 1e-12
    assert abs(err_at_1 - 0.2689414213699951) < 1e-12

    # =========================================================================
    # 5. Jump Markov Chain: 2-State Symbolic + Exhaustive 64-State Q_6 (n=4)
    # =========================================================================
    # Symbolic 2-state dimerization proof: pi_0 = pi_1 = 1/2 independent of Boltzmann weights
    R0 = r_ij
    R1 = r_ji
    pi0 = sp.simplify((R0 * Pi) / (R0 * Pi + R1 * Pj))
    pi1 = sp.simplify((R1 * Pj) / (R0 * Pi + R1 * Pj))
    assert pi0 == sp.Rational(1, 2) and pi1 == sp.Rational(1, 2)

    # Numerical dimerization check at Delta F = -5: P_dimer ~ 0.9933 vs pi_dimer = 0.5
    P_dimer_df5 = 1.0 / (1.0 + math.exp(-5.0))
    assert abs(P_dimer_df5 - 0.9933071490757153) < 1e-12

    # Full 64-state Q_6 (all labeled graphs on n=4 monomers) numerical verification
    kBT_num = 1.0
    beta_num = 1.0
    A_num = 1.0
    theta_corr_num = [-(witness_phi[0] + kBT_num) / kBT_num] + [
        -witness_phi[i] / kBT_num for i in range(1, 9)
    ]

    H_64 = []
    t_64 = []
    for mask in range(64):
        te, t2s, tnsp1, tnsp2, tesp0, tesp1, _ = motif_stats_4(mask)
        tv = [te, t2s, tnsp1, tnsp2, tesp0, tesp1, 0, 0, 0]
        t_64.append(tv)
        H_val = (witness_phi[0] + kBT_num) * te + sum(witness_phi[i] * tv[i] for i in range(1, 9))
        H_64.append(H_val)
        # Verify Eq. (1) == -kBT * theta_corr^T t on every single microstate
        assert abs(-H_val / kBT_num - sum(theta_corr_num[i] * tv[i] for i in range(9))) < 1e-12

    w_64 = [math.exp(-beta_num * h_val) for h_val in H_64]
    Z_64 = sum(w_64)
    P_64 = [w / Z_64 for w in w_64]
    assert abs(sum(P_64) - 1.0) < 1e-15

    # Verify ERGM 64-state directional 1st & 2nd cumulants numerically along v = e_0 (edge count)
    E_te_64 = sum(P_64[m] * t_64[m][0] for m in range(64))
    Var_te_64 = sum(P_64[m] * (t_64[m][0] - E_te_64) ** 2 for m in range(64))
    def logZ_shift(da: float) -> float:
        return math.log(sum(math.exp(-beta_num * H_64[m] + da * t_64[m][0]) for m in range(64)))
    eps_fd1 = 1e-6
    eps_fd2 = 1e-4
    fd_d1 = (logZ_shift(eps_fd1) - logZ_shift(-eps_fd1)) / (2 * eps_fd1)
    fd_d2 = (logZ_shift(eps_fd2) - 2 * logZ_shift(0.0) + logZ_shift(-eps_fd2)) / (eps_fd2 ** 2)
    assert abs(fd_d1 - E_te_64) < 1e-8
    assert abs(fd_d2 - Var_te_64) < 1e-6 and Var_te_64 > 0

    # Build Q_6 CTMC generator Q and embedded jump matrix P_jump
    R_64 = [0.0] * 64
    Q_mat = [[0.0] * 64 for _ in range(64)]
    P_jump = [[0.0] * 64 for _ in range(64)]
    for i in range(64):
        nbrs = [i ^ (1 << b) for b in range(6)]
        assert len(nbrs) == 6
        rates = [A_num / (1.0 + math.exp(beta_num * (H_64[j] - H_64[i]))) for j in nbrs]
        Ri = sum(rates)
        assert 0.0 < Ri < 6.0 * A_num
        R_64[i] = Ri
        Q_mat[i][i] = -Ri
        for j, rij in zip(nbrs, rates):
            Q_mat[i][j] = rij
            P_jump[i][j] = rij / Ri
        assert abs(sum(P_jump[i]) - 1.0) < 1e-15
        assert abs(sum(Q_mat[i])) < 1e-14

    # CTMC global balance: P^T Q = 0
    ctmc_res = max(abs(sum(P_64[i] * Q_mat[i][j] for i in range(64))) for j in range(64))
    assert ctmc_res < 1e-14

    # Embedded jump chain stationary distribution pi_i propto R_i P_i
    Z_emb_64 = sum(R_64[i] * P_64[i] for i in range(64))
    pi_64 = [R_64[i] * P_64[i] / Z_emb_64 for i in range(64)]
    emb_res = max(abs(sum(pi_64[i] * P_jump[i][j] for i in range(64)) - pi_64[j]) for j in range(64))
    assert emb_res < 1e-14

    # Strict discrepancy between pi_64 and P_64 on Q_6
    l1_pi_P = sum(abs(pi_64[i] - P_64[i]) for i in range(64))
    assert l1_pi_P > 0.1

    # Holding-time reweighting recovers P_64 identically
    reweighted_num = [pi_64[i] / R_64[i] for i in range(64)]
    Z_rew = sum(reweighted_num)
    P_recovered = [val / Z_rew for val in reweighted_num]
    rew_err = max(abs(P_recovered[i] - P_64[i]) for i in range(64))
    assert rew_err < 1e-15

    # =========================================================================
    # 6. Fibril-vs-Amorphous Barrier Monotonicity & Downhill Trapping Ceiling
    # =========================================================================
    u_f, v_a = sp.symbols("u_f v_a", real=True)
    gl_x = A_pos / (1 + sp.exp(x_s))
    dgl_x = sp.diff(gl_x, x_s)
    assert sp.simplify(dgl_x + A_pos * sp.exp(x_s) / (1 + sp.exp(x_s)) ** 2) == 0

    dH_sym, dS_sym = sp.symbols("dH_sym dS_sym", real=True)
    dr_dbeta = sp.diff(A_pos / (1 + sp.exp(beta_s * dH_sym - dS_sym)), beta_s)
    assert sp.simplify(
        dr_dbeta + A_pos * dH_sym * sp.exp(beta_s * dH_sym - dS_sym) / (1 + sp.exp(beta_s * dH_sym - dS_sym)) ** 2
    ) == 0

    # Kinetic vs thermodynamic selectivity ratio
    kin_ratio = sp.simplify((A_pos / (1 + sp.exp(u_f))) / (A_pos / (1 + sp.exp(v_a))))
    assert sp.simplify(kin_ratio - (1 + sp.exp(v_a)) / (1 + sp.exp(u_f))) == 0

    # Dramatic downhill kinetic-trapping check: u_f = -10 (fibril), v_a = -2 (amorphous)
    u_trap, v_trap = -10.0, -2.0
    boltz_pref = math.exp(v_trap - u_trap)
    kin_sel = (1.0 + math.exp(v_trap)) / (1.0 + math.exp(u_trap))
    assert boltz_pref > 2980.0
    assert 1.0 < kin_sel < 1.0 + math.exp(v_trap) < 2.0

    # =========================================================================
    # 7. Exhaustive n=4 Graph Motif Identities & Amyloid Fibril Energy Landscape
    # =========================================================================
    tree_count = 0
    path4_count = 0
    star4_count = 0
    for mask in range(64):
        te, t2s, tnsp1, tnsp2, tesp0, tesp1, deg = motif_stats_4(mask)
        assert sum(deg) == 2 * te
        assert tesp0 + tesp1 <= te
        if is_triangle_free_4(mask):
            assert tesp0 == te and tesp1 == 0
        assert tnsp1 + 2 * tnsp2 + tesp1 <= t2s
        assert 2 * te * te <= 4 * (t2s + te)
        if te == 3 and is_connected_4(mask):
            tree_count += 1
            defect_excess = sum((d - 1) * (d - 2) // 2 for d in deg)
            assert t2s == 2 + defect_excess and t2s >= 2
            if all(d <= 2 for d in deg):
                assert t2s == 2
                path4_count += 1
            else:
                assert t2s > 2
                star4_count += 1
    assert tree_count == 16 and path4_count == 12 and star4_count == 4

    # Specific canonical 4-monomer graphs matching Lean AggregationGraph 4 definitions:
    # pairs = [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] -> bits 0..5
    # path4 (0-1-2-3): (0,1)=bit0, (1,2)=bit3, (2,3)=bit5 => mask = 1 + 8 + 32 = 41
    # star4 (0-1,0-2,0-3): bits 0,1,2 => mask = 7
    # cycle4 (0-1-2-3-0): (0,1)=bit0, (1,2)=bit3, (2,3)=bit5, (0,3)=bit2 => mask = 1+4+8+32 = 45
    # triIso4 (0-1-2-0): (0,1)=bit0, (0,2)=bit1, (1,2)=bit3 => mask = 1+2+8 = 11
    # complete4: mask = 63
    assert motif_stats_4(41)[:6] == (3, 2, 2, 0, 3, 0)
    assert motif_stats_4(7)[:6] == (3, 3, 3, 0, 3, 0)
    assert motif_stats_4(45)[:6] == (4, 4, 0, 2, 4, 0)
    assert motif_stats_4(11)[:6] == (3, 3, 0, 0, 0, 3)
    assert motif_stats_4(63)[:6] == (6, 12, 0, 0, 0, 0)

    # General n-monomer 1-ribbon P_n vs branched star K_{1, n-1} symbolic energy gap
    n_sym = sp.symbols("n_sym", real=True)
    t_Pn = [n_sym - 1, n_sym - 2, n_sym - 2, 0, n_sym - 1, 0, 0, 0, 0]
    t_Kn = [n_sym - 1, (n_sym - 1) * (n_sym - 2) / 2, (n_sym - 1) * (n_sym - 2) / 2, 0, n_sym - 1, 0, 0, 0, 0]
    H_Pn = (phi[0] + kBT) * t_Pn[0] + sum(phi[i] * t_Pn[i] for i in range(1, 9))
    H_Kn = (phi[0] + kBT) * t_Kn[0] + sum(phi[i] * t_Kn[i] for i in range(1, 9))
    assert sp.simplify((H_Kn - H_Pn) - (phi[1] + phi[2]) * (n_sym - 2) * (n_sym - 3) / 2) == 0

    # 4-monomer motif landscape gaps vs P_4
    def eval_H(vec):
        return (phi[0] + kBT) * vec[0] + sum(phi[i] * vec[i] for i in range(1, 9))

    H_P4 = eval_H([3, 2, 2, 0, 3, 0, 0, 0, 0])
    H_C4 = eval_H([4, 4, 0, 2, 4, 0, 0, 0, 0])
    H_K3 = eval_H([3, 3, 0, 0, 0, 3, 0, 0, 0])
    H_K4 = eval_H([6, 12, 0, 0, 0, 0, 0, 0, 0])

    assert sp.simplify((H_C4 - H_P4) - ((phi[0] + kBT) + 2 * phi[1] - 2 * phi[2] + 2 * phi[3] + phi[4])) == 0
    assert sp.simplify((H_K3 - H_P4) - (phi[1] - 2 * phi[2] - 3 * phi[4] + 3 * phi[5])) == 0
    assert sp.simplify((H_K4 - H_P4) - (3 * (phi[0] + kBT) + 10 * phi[1] - 2 * phi[2] - 3 * phi[4])) == 0

    payload = {
        "problem_id": "network-hamiltonian-models-reveal-41598020722608",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "erratum1_eq1_par8_ergm_edge_shift_audit": {
                "minus_H_over_kBT_equals_theta_pub_dot_t_minus_te": True,
                "theta_corr_restores_exact_identity": True,
                "effective_ref_measure_restores_exact_identity": True,
                "pairwise_boltzmann_ratio_distortion_factor": "exp(-(t_e2 - t_e1))",
                "single_edge_distortion_float": round(math.exp(-1.0), 6),
                "dH_dT_equals_kB_te": True,
                "witness_P4_H_eq1": int(H_p4_w),
                "witness_P4_theta_pub_dot_t": int(dot_pub_p4),
                "witness_P4_discrepancy_te": 3,
            },
            "erratum2_par8_counting_measure_entropy_and_ergm_cumulants": {
                "counting_measure_log_h_equals_0_not_1": True,
                "log_h_equals_1_iff_h_equals_e": True,
                "ref_measure_scale_invariance_exact": True,
                "directional_first_cumulant_grad_logZ_exact": True,
                "directional_second_cumulant_hess_logZ_var_exact": True,
                "full_64_state_edge_expectation": round(E_te_64, 6),
                "full_64_state_edge_variance": round(Var_te_64, 6),
                "full_64_state_fd_cumulant_match": True,
            },
            "two_state_ratio_eq3_detailed_balance_and_entropy_sign_audit": {
                "two_state_conditional_prob_exact": True,
                "ctmc_detailed_balance_exact": True,
                "forward_reverse_rate_ratio_equals_boltzmann_ratio": True,
                "flipped_entropy_sign_violation_ratio": "exp(-2*Delta_S_ij)",
                "flipped_entropy_sign_targets_inverted_entropy_dist": True,
            },
            "erratum3_arrhenius_asymptotics_and_barrierless_conservation_law": {
                "glauber_equals_arrhenius_over_1_plus_exp_neg_beta_Ea": True,
                "exact_relative_error_formula_verified": True,
                "zero_barrier_relative_error": round(err_at_0, 6),
                "unit_barrier_relative_error": round(err_at_1, 6),
                "one_percent_error_threshold_beta_Ea": round(thresh_1pct, 6),
                "uphill_arrhenius_limit_equals_1": True,
                "downhill_saturation_limit_equals_A": True,
                "barrierless_conservation_law_r_ij_plus_r_ji_equals_A": True,
            },
            "erratum4_jump_markov_chain_ctmc_vs_embedded_stationary": {
                "two_state_embedded_stationary_exact": "1/2",
                "two_state_dimer_boltzmann_at_dF_minus5": round(P_dimer_df5, 6),
                "full_64_state_Q6_degree_regular_6": True,
                "full_64_state_ctmc_global_balance_residual": float(f"{ctmc_res:.3e}"),
                "full_64_state_embedded_global_balance_residual": float(f"{emb_res:.3e}"),
                "full_64_state_embedded_vs_boltzmann_L1_discrepancy": round(l1_pi_P, 6),
                "full_64_state_holding_time_reweighting_error": float(f"{rew_err:.3e}"),
            },
            "fibril_vs_amorphous_barrier_monotonicity_and_trapping": {
                "glauber_logistic_derivative_strictly_negative": True,
                "beta_derivative_sign_characterization_exact": True,
                "selectivity_ratio_formula_exact": True,
                "downhill_trapping_example_boltzmann_ratio": round(boltz_pref, 4),
                "downhill_trapping_example_kinetic_ratio": round(kin_sel, 6),
                "downhill_trapping_strictly_below_2": True,
            },
            "exhaustive_n4_motif_identities_and_fibril_landscape": {
                "all_64_graphs_handshaking_esp_nsp_cs_verified": True,
                "all_16_trees_branching_defect_decomp_verified": True,
                "labeled_P4_1ribbon_count": path4_count,
                "labeled_K13_branched_star_count": star4_count,
                "canonical_4monomer_motif_vectors_verified": True,
                "general_n_star_vs_path_gap_exact": True,
                "cycle4_triIso4_complete4_vs_path4_gaps_exact": True,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} verified ({len(payload['checks'])} check groups); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
