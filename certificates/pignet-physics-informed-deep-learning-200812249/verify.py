#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: PIGNet Physics-Informed Protein-Ligand Binding Energy
Problem ID: pignet-physics-informed-deep-learning-200812249
Source: Moon S, Zhung W, Yang S, Lim J, Kim WY (2020/2022),
        Chemical Science 13:3661-3673 (arXiv:2008.12249).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    c, dp, d = sp.symbols("c dp d", positive=True)

    # 1. Exact Lennard-Jones 12-6 derivatives, equilibrium well, clash zero & inflection point (Eqs. 3, 9)
    Evdw = c * ((dp / d)**12 - 2 * (dp / d)**6)
    d1 = sp.simplify(sp.diff(Evdw, d))
    d2 = sp.simplify(sp.diff(Evdw, d, 2))

    assert sp.simplify(Evdw.subs(d, dp) + c) == 0
    assert sp.simplify(d1.subs(d, dp)) == 0
    assert sp.simplify(d2.subs(d, dp) - 72 * c / dp**2) == 0

    # Clash zero d_0 = 2^(-1/6) * dp and inflection point d_inf = (13/7)^(1/6) * dp
    d_clash = dp * sp.Rational(1, 2)**sp.Rational(1, 6)
    d_inf = dp * sp.Rational(13, 7)**sp.Rational(1, 6)
    assert sp.simplify(Evdw.subs(d, d_clash)) == 0
    assert sp.simplify(d2.subs(d, d_inf)) == 0

    # 2. Rotor-entropy sensitivity (Eqs. 1, 6)
    Esum, cRot, nRot = sp.symbols("Esum cRot nRot", real=True)
    Etot = Esum / (1 + cRot * nRot)
    dEtot_dn = sp.simplify(sp.diff(Etot, nRot))
    assert sp.simplify(dEtot_dn - (-cRot * Esum / (1 + cRot * nRot)**2)) == 0

    # 3. Exact 3D SE(3) rigid-motion invariance via general Euler rotation matrix R_z(psi) R_y(theta) R_x(phi) + t
    phi, theta, psi = sp.symbols("phi theta psi", real=True)
    Rx = sp.Matrix([[1, 0, 0], [0, sp.cos(phi), -sp.sin(phi)], [0, sp.sin(phi), sp.cos(phi)]])
    Ry = sp.Matrix([[sp.cos(theta), 0, sp.sin(theta)], [0, 1, 0], [-sp.sin(theta), 0, sp.cos(theta)]])
    Rz = sp.Matrix([[sp.cos(psi), -sp.sin(psi), 0], [sp.sin(psi), sp.cos(psi), 0], [0, 0, 1]])
    R = Rz * Ry * Rx
    assert sp.simplify(R.T * R - sp.eye(3)) == sp.zeros(3)
    assert sp.simplify(R.det() - 1) == 0

    x1, x2, x3, y1, y2, y3, t1, t2, t3 = sp.symbols("x1 x2 x3 y1 y2 y3 t1 t2 t3", real=True)
    x = sp.Matrix([x1, x2, x3])
    y = sp.Matrix([y1, y2, y3])
    tv = sp.Matrix([t1, t2, t3])
    diff_orig = x - y
    diff_rot = (R * x + tv) - (R * y + tv)
    dist2_diff = sp.simplify((diff_rot.T * diff_rot)[0] - (diff_orig.T * diff_orig)[0])
    assert dist2_diff == 0

    payload = {
        "problem_id": "pignet-physics-informed-deep-learning-200812249",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "lj12_6_zero_force_and_harmonic_stiffness", "E_min": "-c", "stiffness_at_dp": "72*c/dp^2", "ok": True},
            {"name": "lj12_6_clash_wall_and_inflection", "d_clash_ratio": round(float(sp.N(2**(-1/6))), 5), "d_inf_ratio": round(float(sp.N((13/7)**(1/6))), 5), "ok": True},
            {"name": "rotor_entropy_attenuation_derivative", "dEtot_dnRot": "-cRot*Esum/(1+cRot*nRot)^2", "ok": True},
            {"name": "so3_se3_pairwise_distance_invariance", "det_R": 1, "dist2_residual": 0, "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
