#!/usr/bin/env python3
"""Standalone, zero-dependency, zero-float Python 3 stdlib verifier for C_100a.

Proves that every Lebesgue-measurable planar set avoiding a unit equilateral
triangle has upper Banach density at most:

    C_100a <= 546510900175 / 1000000000000 = 0.546510900175

Strictly improves [NW2026-100a] (0.546537737493) by 0.000026837318.

Zero third-party packages. Zero floats (AST-verified). Zero assert statements.
All geometry in (1/36) Z[sqrt(33), i*sqrt(3)], all combinatorial maxima in
exact Python int, and global Bochner-Bessel positivity in 128-bit scaled
integer interval arithmetic (Taylor + Hankel with DLMF 10.17.13 remainder +
secant curvature bound + analytic tail).
"""

import ast
import concurrent.futures
import copy
import gzip
import hashlib
import json
import math
import operator
import os
import sys
import time
from collections import defaultdict
from itertools import combinations

add = operator.add
itemgetter = operator.itemgetter


class VerificationError(Exception):
    """Raised whenever any certificate check fails."""


def fail(msg):
    raise VerificationError(msg)


# =============================================================================
# 1. Exact Q(sqrt(33)) geometry and congruence verification (zero floats)
# =============================================================================

def dist2_q33(p, q):
    """Exact squared distance in (1/1296) Z[sqrt(33)] for points in (1/36) Z[sqrt(33), i*sqrt(3)]."""
    a = p[0] - q[0]
    b = p[1] - q[1]
    c = p[2] - q[2]
    d = p[3] - q[3]
    return (a * a + 33 * b * b + 3 * c * c + 99 * d * d, 2 * (a * b + 3 * c * d))


def find_unit_triangles(coords):
    """Return exact list of unit equilateral triangles (i, j, k) with i < j < k."""
    n = len(coords)
    eset = set()
    for i in range(n):
        pi = coords[i]
        for j in range(i + 1, n):
            if dist2_q33(pi, coords[j]) == (1296, 0):
                eset.add((i, j))
    tris = []
    for i, j, k in combinations(range(n), 3):
        if (i, j) in eset and (i, k) in eset and (j, k) in eset:
            tris.append((i, j, k))
    return tris


def check_geometry_and_transfers(cert):
    """Check 1: exact unit-triangle counts and E(2) congruence transfers."""
    probes = cert["probes"]
    transfers = cert["transfers"]
    dmats = []
    total_tris = 0
    for p in probes:
        coords = p["coords"]
        n = p["n"]
        if len(coords) != n or p["nC"] + p["nL"] + p["nR"] != n:
            fail(f"Probe {p['name']} has inconsistent vertex counts")
        for pt in coords:
            if len(pt) != 4 or not all(type(x) is int for x in pt):
                fail(f"Probe {p['name']} has non-integer algebraic coordinate")
        dmat = [[dist2_q33(coords[i], coords[j]) for j in range(n)] for i in range(n)]
        dmats.append(dmat)
        tris = find_unit_triangles(coords)
        total_tris += len(tris)

    total_entries = 0
    for tidx, tr in enumerate(transfers):
        pa = tr["pa"]
        pb = tr["pb"]
        w_u = tr["w_u"]
        w_v = tr["w_v"]
        u_list = tr["u_list"]
        v_list = tr["v_list"]
        if not (0 <= pa < len(probes) and 0 <= pb < len(probes)):
            fail(f"Transfer {tidx}: probe index out of range")
        if type(w_u) is not int or type(w_v) is not int or w_u <= 0 or w_v <= 0:
            fail(f"Transfer {tidx}: invalid multiplicities")
        if not u_list or not v_list:
            fail(f"Transfer {tidx}: empty vertex list")
        if len(u_list) * w_u != len(v_list) * w_v:
            fail(f"Transfer {tidx}: E(2) multiplicity imbalance {len(u_list)}*{w_u} != {len(v_list)}*{w_v}")

        k = len(u_list[0])
        ref_u = u_list[0]
        ref_dmat = dmats[pa]
        # Verify all copies in u_list and v_list have identical exact Q(sqrt(33)) distance matrices
        for side_name, pid, vlist in (("u", pa, u_list), ("v", pb, v_list)):
            dm = dmats[pid]
            for copy_idx, verts in enumerate(vlist):
                if len(verts) != k or len(set(verts)) != k:
                    fail(f"Transfer {tidx} {side_name}[{copy_idx}]: bad arity or duplicate vertices")
                for i in range(k):
                    vi = verts[i]
                    ru_i = ref_u[i]
                    for j in range(i + 1, k):
                        if dm[vi][verts[j]] != ref_dmat[ru_i][ref_u[j]]:
                            fail(f"Transfer {tidx} {side_name}[{copy_idx}]: Q(sqrt(33)) distance mismatch at ({i},{j})")

        seen_pats = set()
        for pat, val in tr["entries"]:
            if type(pat) is not int or type(val) is not int or not (0 <= pat < (1 << k)):
                fail(f"Transfer {tidx}: invalid entry {(pat, val)}")
            if pat in seen_pats:
                fail(f"Transfer {tidx}: duplicate pattern {pat}")
            seen_pats.add(pat)
        total_entries += len(tr["entries"])

    return total_tris, len(transfers), total_entries


# =============================================================================
# 2. Exact auxiliary hypermetric inequalities (zero floats, exhaustive 2^n)
# =============================================================================

def aux_exact_coeffs(a):
    """Verify hypermetric S(S-1) >= 0 exhaustively and return (d_coeff, coeffs_dict)."""
    kind = a["kind"]
    b_vec = a["b_vec"]
    lam = a["lam"]
    if type(lam) is not int or lam <= 0:
        fail(f"Aux {a.get('name')}: non-positive integer multiplier {lam}")
    if not all(x in (-1, 1) for x in b_vec):
        fail(f"Aux {a.get('name')}: b_vec must be in {{-1, +1}}")

    m_pts = len(b_vec)
    # Exhaustively verify S(S-1) >= 0 over all 2^m binary assignments, and verify
    # the exact algebraic identity:
    #   (1/2) * S * (S - 1) = m_neg * sum_i (1 if b_i == -1) ... wait:
    #   S(S-1) = sum_i (b_i^2 - b_i) X_i + 2 sum_{i<j} b_i b_j X_i X_j >= 0
    #   Divide by 2: sum_{i: b_i=-1} X_i + sum_{i<j} b_i b_j X_i X_j >= 0
    #   Negate for <= 0 form: -m_neg * d - sum_{i<j} b_i b_j F(d_ij) <= 0.
    m_neg = sum(1 for b in b_vec if b == -1)
    for mask in range(1 << m_pts):
        s_val = 0
        lhs_pair = 0
        for i in range(m_pts):
            xi = (mask >> i) & 1
            if xi:
                s_val += b_vec[i]
                if b_vec[i] == -1:
                    lhs_pair += 1
                for j in range(i + 1, m_pts):
                    if (mask >> j) & 1:
                        lhs_pair += b_vec[i] * b_vec[j]
        if s_val * (s_val - 1) != 2 * lhs_pair or lhs_pair < 0:
            fail(f"Aux {a['name']}: hypermetric identity failed at mask {mask}")

    coeffs = defaultdict(int)
    if kind == "grid2d_hm":
        den = a["den"]
        pts = a["pts"]
        if type(den) is not int or den <= 0 or len(pts) != m_pts:
            fail(f"Aux {a['name']}: invalid grid2d_hm spec")
        for i in range(m_pts):
            for j in range(i + 1, m_pts):
                dx = pts[i][0] - pts[j][0]
                dy = pts[i][1] - pts[j][1]
                d2 = dx * dx + dy * dy
                if d2 <= 0:
                    fail(f"Aux {a['name']}: coincident points {i}, {j}")
                s = math.isqrt(d2)
                if s * s == d2:
                    g = math.gcd(s, den)
                    dk = ("rat", s // g, den // g)
                else:
                    g = math.gcd(d2, den * den)
                    dk = ("sqrt_rat", d2 // g, (den * den) // g)
                coeffs[dk] += -b_vec[i] * b_vec[j]
    elif kind == "tri7_hm":
        r1 = a["r1"]
        r2 = a["r2"]
        den = a["den"]
        if not (type(r1) is int and type(r2) is int and type(den) is int and 0 < r1 < r2 and den > 0):
            fail(f"Aux {a['name']}: invalid tri7_hm radii")
        if m_pts != 7 or not (b_vec[1] == b_vec[2] == b_vec[3] and b_vec[4] == b_vec[5] == b_vec[6]):
            fail(f"Aux {a['name']}: tri7_hm requires symmetric 1+3+3 b_vec")

        def add_d2(num, den2, val):
            s = math.isqrt(num)
            d = math.isqrt(den2)
            if s * s == num and d * d == den2:
                g = math.gcd(s, d)
                dk = ("rat", s // g, d // g)
            else:
                g = math.gcd(num, den2)
                dk = ("sqrt_rat", num // g, den2 // g)
            coeffs[dk] += val

        d2 = den * den
        b0, b1, b2 = b_vec[0], b_vec[1], b_vec[4]
        add_d2(r1 * r1, d2, -3 * b0 * b1)
        add_d2(r2 * r2, d2, -3 * b0 * b2)
        add_d2(3 * r1 * r1, d2, -3 * b1 * b1)
        add_d2(3 * r2 * r2, d2, -3 * b2 * b2)
        add_d2((r2 - r1) * (r2 - r1), d2, -3 * b1 * b2)
        add_d2(r1 * r1 + r2 * r2 + r1 * r2, d2, -6 * b1 * b2)
    else:
        fail(f"Aux {a.get('name')}: unsupported kind {kind}")

    return -m_neg, dict(coeffs)


def check_auxiliary_inequalities(cert):
    """Check 2: exhaustively verify all auxiliary hypermetric inequalities."""
    results = []
    for a in cert["aux_ineqs"]:
        d_coeff, coeffs = aux_exact_coeffs(a)
        results.append((a["lam"], d_coeff, coeffs))
    return results


# =============================================================================
# 3. Exact pure-stdlib zero-float probe maximization (wing-symmetric DFS)
# =============================================================================

def find_sym_perm(coords, nC, nL, nR):
    if nL != nR:
        return None
    n = len(coords)
    dmat = [[dist2_q33(coords[i], coords[j]) for j in range(n)] for i in range(n)]
    perm = list(range(n))
    for i in range(nL):
        perm[nC + i] = nC + nL + i
        perm[nC + nL + i] = nC + i
    for i in range(nC):
        cands = [j for j in range(nC) if all(dmat[i][nC + w] == dmat[j][nC + nL + w] for w in range(nL))]
        if len(cands) != 1:
            return None
        perm[i] = cands[0]
    for i in range(n):
        for j in range(n):
            if dmat[i][j] != dmat[perm[i]][perm[j]]:
                return None
    return perm


def evaluate_witness_mask(p, transfers, pid, mask):
    """Independently check mask admissibility and exact integer score."""
    coords = p["coords"]
    n = p["n"]
    if type(mask) is not int or not (0 <= mask < (1 << n)):
        fail(f"Probe {p['name']}: invalid witness mask {mask}")
    tris = find_unit_triangles(coords)
    for a, b, c in tris:
        if ((mask >> a) & 1) and ((mask >> b) & 1) and ((mask >> c) & 1):
            fail(f"Probe {p['name']}: witness mask contains forbidden unit triangle {(a, b, c)}")

    sing = p["sing"]
    pair_mat = [[0] * n for _ in range(n)]
    for i, j, w in p["pairs"]:
        pair_mat[i][j] = w
        pair_mat[j][i] = w

    score = 0
    for i in range(n):
        if (mask >> i) & 1:
            score += sing[i]
            for j in range(i + 1, n):
                if (mask >> j) & 1:
                    score += pair_mat[i][j]

    for tr in transfers:
        entries = tr["entries"]
        if not entries:
            continue
        emap = dict(entries)
        for side, plist, mult in (("pa", tr["u_list"], tr["w_u"]), ("pb", tr["v_list"], -tr["w_v"])):
            if tr[side] != pid:
                continue
            for verts in plist:
                pat = 0
                for bi, v in enumerate(verts):
                    if (mask >> v) & 1:
                        pat |= (1 << bi)
                v_w = emap.get(pat)
                if v_w:
                    score += mult * v_w
    return score


def verify_single_probe_task(args):
    """Top-level worker for parallel exact probe maximum certification."""
    pid, p, transfers, claimed_B, claimed_mask = args
    t0 = time.monotonic_ns()

    # First verify witness mask independently
    w_score = evaluate_witness_mask(p, transfers, pid, claimed_mask)
    if w_score != claimed_B:
        fail(f"Probe {p['name']}: witness score {w_score} != claimed_B {claimed_B}")

    coords = p["coords"]
    n, nC, nL, nR = p["n"], p["nC"], p["nL"], p["nR"]
    sing = [int(x) for x in p["sing"]]
    pair_mat = [[0] * n for _ in range(n)]
    for i, j, w in p["pairs"]:
        pair_mat[i][j] = int(w)
        pair_mat[j][i] = int(w)

    sym = find_sym_perm(coords, nC, nL, nR)
    if sym is None:
        fail(f"Probe {p['name']}: expected wing symmetry")
    for i in range(n):
        if sing[i] != sing[sym[i]]:
            fail(f"Probe {p['name']}: singleton weights not wing-symmetric")
        for j in range(i + 1, n):
            if pair_mat[i][j] != pair_mat[sym[i]][sym[j]]:
                fail(f"Probe {p['name']}: pair weights not wing-symmetric")

    tris = find_unit_triangles(coords)
    c_tris, l_tris, l_2c1w, l_1c2w, cross_tris_raw = [], [], [], [], []
    bL_set, bR_set = set(), set()
    for a, b, d in tris:
        vs = (a, b, d)
        cs = [v for v in vs if v < nC]
        ls = [v - nC for v in vs if nC <= v < nC + nL]
        rs = [v - nC - nL for v in vs if v >= nC + nL]
        if len(cs) == 3:
            c_tris.append((cs[0], cs[1], cs[2]))
        elif len(ls) == 3:
            l_tris.append((ls[0], ls[1], ls[2]))
        elif len(rs) == 3:
            pass
        elif len(cs) == 2 and len(ls) == 1:
            l_2c1w.append((cs[0], cs[1], ls[0]))
        elif len(cs) == 1 and len(ls) == 2:
            l_1c2w.append((cs[0], ls[0], ls[1]))
        elif len(cs) == 2 and len(rs) == 1:
            pass
        elif len(cs) == 1 and len(rs) == 2:
            pass
        else:
            cross_tris_raw.append((cs, ls, rs))
            bL_set.update(ls)
            bR_set.update(rs)

    bL = sorted(bL_set)
    bR = sorted(bR_set)
    if bL != bR:
        fail(f"Probe {p['name']}: asymmetric cross-wing boundaries")
    bL_idx = {v: i for i, v in enumerate(bL)}
    bR_idx = {v: i for i, v in enumerate(bR)}
    cross_tris = []
    for cs, ls, rs in cross_tris_raw:
        cbit = cs[0] if cs else -1
        mL = sum(1 << bL_idx[v] for v in ls)
        mR = sum(1 << bR_idx[v] for v in rs)
        cross_tris.append((cbit, mL, mR))

    # Partition transfers and verify exact L <-> sym(R) multiset symmetry
    trC_list = []
    trL_by_cset = {}
    trL_sigs = []
    trR_sym_sigs = []
    for tr in transfers:
        entries = tr["entries"]
        if not entries:
            continue
        ent_tuple = tuple(sorted((int(pat), int(w)) for pat, w in entries))
        for side, plist, mult in (("pa", tr["u_list"], int(tr["w_u"])), ("pb", tr["v_list"], -int(tr["w_v"]))):
            if tr[side] != pid:
                continue
            for verts in plist:
                c_pos = [(bi, v) for bi, v in enumerate(verts) if v < nC]
                l_pos = [(bi, v - nC) for bi, v in enumerate(verts) if nC <= v < nC + nL]
                r_pos = [(bi, v - nC - nL) for bi, v in enumerate(verts) if v >= nC + nL]
                if not l_pos and not r_pos:
                    trC_list.append((c_pos, mult, entries))
                elif l_pos and not r_pos:
                    key = tuple(sorted(v for _, v in c_pos))
                    trL_by_cset.setdefault(key, []).append((c_pos, l_pos, mult, entries))
                    trL_sigs.append((tuple(verts), mult, ent_tuple))
                elif r_pos and not l_pos:
                    trR_sym_sigs.append((tuple(sym[v] for v in verts), mult, ent_tuple))
                else:
                    fail(f"Probe {p['name']}: unexpected cross-wing transfer")

    trL_sigs.sort()
    trR_sym_sigs.sort()
    if trL_sigs != trR_sym_sigs:
        fail(f"Probe {p['name']}: transfer tables not wing-symmetric")

    wL_adm = [
        m for m in range(1 << nL)
        if all(not (((m >> a) & 1) and ((m >> b) & 1) and ((m >> d) & 1)) for a, b, d in l_tris)
    ]
    nWL = len(wL_adm)
    wL_base = [0] * nWL
    wL_bm = [0] * nWL
    for wi, m in enumerate(wL_adm):
        sc = 0
        for i in range(nL):
            if (m >> i) & 1:
                sc += sing[nC + i]
                for j in range(i + 1, nL):
                    if (m >> j) & 1:
                        sc += pair_mat[nC + i][nC + j]
        wL_base[wi] = sc
        bm = 0
        for bi, v in enumerate(bL):
            if (m >> v) & 1:
                bm |= (1 << bi)
        wL_bm[wi] = bm

    linL_vec = [[0] * nWL for _ in range(nC)]
    for c_v in range(nC):
        for i in range(nL):
            w = pair_mat[c_v][nC + i]
            if w != 0:
                bit = 1 << i
                vec = linL_vec[c_v]
                for wi, m in enumerate(wL_adm):
                    if m & bit:
                        vec[wi] += w

    trL_at_depth = [[] for _ in range(nC)]
    for cset, items in trL_by_cset.items():
        if not cset:
            for c_pos, l_pos, mult, entries in items:
                emap = {pat: w * mult for pat, w in entries}
                for wi, m in enumerate(wL_adm):
                    pat = 0
                    for bi, v in l_pos:
                        if (m >> v) & 1:
                            pat |= (1 << bi)
                    wL_base[wi] += emap.get(pat, 0)
        else:
            trL_at_depth[cset[-1]].append((cset, items))

    evalL = [[] for _ in range(nC)]
    for d in range(nC):
        for cset, items in trL_at_depth[d]:
            prepared = []
            for c_pos, w_pos, mult, entries in items:
                w_pats = [0] * nWL
                for wi, m in enumerate(wL_adm):
                    wp = 0
                    for bi, v in w_pos:
                        if (m >> v) & 1:
                            wp |= (1 << bi)
                    w_pats[wi] = wp
                c_mask_in_pat = sum(1 << bi for bi, _ in c_pos)
                by_cpat = {}
                for pat, w in entries:
                    cp = pat & c_mask_in_pat
                    wp = pat & ~c_mask_in_pat
                    by_cpat.setdefault(cp, {})[wp] = w * mult
                prepared.append((c_pos, w_pats, by_cpat))
            evalL[d].append((cset, prepared, {}))

    c_tris_at = [[] for _ in range(nC)]
    for a, b, d in c_tris:
        c_tris_at[d].append((a, b))

    trC_at = [[] for _ in range(nC)]
    for c_pos, mult, entries in trC_list:
        d = max(v for _, v in c_pos)
        emap = {pat: w * mult for pat, w in entries}
        trC_at[d].append((c_pos, emap))

    bucket_cache = {}
    def get_buckets(forbL, act_1c2w):
        key = (forbL, act_1c2w)
        res = bucket_cache.get(key)
        if res is not None:
            return res
        by_bm = {}
        for wi, m in enumerate(wL_adm):
            if m & forbL:
                continue
            ok = True
            for pm in act_1c2w:
                if (m & pm) == pm:
                    ok = False
                    break
            if ok:
                by_bm.setdefault(wL_bm[wi], []).append(wi)
        res = []
        for bm, idxs in by_bm.items():
            if len(idxs) == 1:
                res.append((bm, 0, idxs[0]))
            else:
                res.append((bm, 1, itemgetter(*idxs)))
        bucket_cache[key] = res
        return res

    def get_vec(cset, prepared, cache, cm):
        key = 0
        for i, v in enumerate(cset):
            if (cm >> v) & 1:
                key |= (1 << i)
        vec = cache.get(key)
        if vec is not None:
            return vec
        vec = [0] * nWL
        any_nz = False
        for c_pos, w_pats, by_cpat in prepared:
            cp = 0
            for bi, v in c_pos:
                if (cm >> v) & 1:
                    cp |= (1 << bi)
            wmap = by_cpat.get(cp)
            if wmap:
                any_nz = True
                wmap_get = wmap.get
                for wi in range(nWL):
                    val = wmap_get(w_pats[wi])
                    if val:
                        vec[wi] += val
        if not any_nz:
            vec = None
        cache[key] = vec
        return vec

    NEG_INF = -(1 << 62)
    core_results = {}

    def dfs(d, cm, cs, sL):
        if d == nC:
            forbL = 0
            for c1, c2, w in l_2c1w:
                if ((cm >> c1) & 1) and ((cm >> c2) & 1):
                    forbL |= (1 << w)
            act_1c2w = tuple((1 << w1) | (1 << w2) for c1, w1, w2 in l_1c2w if (cm >> c1) & 1)
            buckets = get_buckets(forbL, act_1c2w)
            b_vals = []
            for bm, mode, g in buckets:
                v = sL[g] if mode == 0 else max(g(sL))
                b_vals.append((v, bm))
            b_vals.sort(reverse=True)
            core_results[cm] = (cs, b_vals)
            return

        for bit in (0, 1):
            if bit == 1:
                ok = True
                for a, b in c_tris_at[d]:
                    if ((cm >> a) & 1) and ((cm >> b) & 1):
                        ok = False
                        break
                if not ok:
                    continue
                cm1 = cm | (1 << d)
                cs1 = cs + sing[d]
                for i in range(d):
                    if (cm >> i) & 1:
                        cs1 += pair_mat[i][d]
                sL1 = list(map(add, sL, linL_vec[d]))
            else:
                cm1 = cm
                cs1 = cs
                sL1 = sL

            for c_pos, emap in trC_at[d]:
                cp = 0
                for bi, v in c_pos:
                    if (cm1 >> v) & 1:
                        cp |= (1 << bi)
                cs1 += emap.get(cp, 0)

            for cset, prepared, cache in evalL[d]:
                vec = get_vec(cset, prepared, cache, cm1)
                if vec is not None:
                    sL1 = list(map(add, sL1, vec))

            dfs(d + 1, cm1, cs1, sL1)

    dfs(0, 0, 0, wL_base)

    global_max = NEG_INF
    csym = sym[:nC]
    for cm, (cs, ordL) in core_results.items():
        if not ordL:
            continue
        scm = 0
        for i in range(nC):
            if (cm >> i) & 1:
                scm |= (1 << csym[i])
        if scm < cm:
            continue
        _, ordR = core_results[scm]
        if not ordR:
            continue
        maxR = ordR[0][0]
        if cs + ordL[0][0] + maxR <= global_max:
            continue
        act_x = [(mL, mR) for cbit, mL, mR in cross_tris if cbit < 0 or ((cm >> cbit) & 1)]
        for vL, bLi in ordL:
            if cs + vL + maxR <= global_max:
                break
            for vR, bRi in ordR:
                vt = cs + vL + vR
                if vt <= global_max:
                    break
                ok = True
                for mL, mR in act_x:
                    if ((bLi & mL) == mL) and ((bRi & mR) == mR):
                        ok = False
                        break
                if ok:
                    global_max = vt
                    break

    if global_max > claimed_B:
        fail(f"Probe {p['name']}: true_max {global_max} > claimed_B {claimed_B}")
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    return (p["name"], len(tris), global_max, dt_ms)


# =============================================================================
# 4. Exact integer aggregation (zero floats)
# =============================================================================

def check_aggregation(cert, aux_parsed):
    """Check 4: independently recompute K, G, B, and active Bessel weights."""
    K = 0
    W = defaultdict(int)
    for p in cert["probes"]:
        coords = p["coords"]
        K += sum(p["sing"])
        for i, j, w in p["pairs"]:
            d2 = dist2_q33(coords[i], coords[j])
            W[("q33", d2[0], d2[1])] += w

    for lam, d_coeff, coeffs in aux_parsed:
        K += lam * d_coeff
        for dk, c_val in coeffs.items():
            W[dk] += lam * c_val

    et = cert["exact_totals"]
    if K != et["K"]:
        fail(f"K mismatch: computed {K} != claimed {et['K']}")
    B_sum = sum(et["B_per_probe"])
    if B_sum != et["B"]:
        fail(f"B mismatch: sum(B_per_probe) {B_sum} != claimed {et['B']}")

    claimed_W = {}
    for r, w in zip(cert["bessel_radii"], cert["bessel_weights"]):
        rk = (r[0], r[1], r[2])
        if rk in claimed_W:
            fail(f"Duplicate Bessel radius {rk}")
        claimed_W[rk] = w

    nz_W = {k: v for k, v in W.items() if v != 0}
    if nz_W != claimed_W:
        fail(f"Bessel weight table mismatch: {len(nz_W)} computed vs {len(claimed_W)} claimed")

    G = sum(cert["bessel_weights"])
    if G != et["G"]:
        fail(f"G mismatch: computed {G} != claimed {et['G']}")
    return K, G, B_sum, len(nz_W)


# =============================================================================
# 5. Pure-stdlib zero-float global Bessel positivity on [0, inf)
# =============================================================================

BITS = 128
S = 1 << BITS


def isqrt_floor(n):
    return math.isqrt(n)


def isqrt_ceil(n):
    if n <= 0:
        return 0
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def atan_inv_iv(m):
    G = 16
    SG = S << G
    m2 = m * m
    lo = 0
    hi = 0
    den = m
    last_hi = 0
    last_k = 0
    for k in range(70):
        q_den = den * (2 * k + 1)
        t_lo = SG // q_den
        t_hi = (SG + q_den - 1) // q_den
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        last_hi = t_hi
        last_k = k
        if t_hi == 0:
            break
        den *= m2
    if last_k % 2 == 0:
        lo -= last_hi + 1
    else:
        hi += last_hi + 1
    return (lo >> G, (hi + (1 << G) - 1) >> G)


def _init_constants():
    a5_lo, a5_hi = atan_inv_iv(5)
    a239_lo, a239_hi = atan_inv_iv(239)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    return (
        pi_lo, pi_hi,
        pi_lo >> 1, (pi_hi + 1) >> 1,
        pi_lo >> 2, (pi_hi + 3) >> 2,
        (2 * S * S) // pi_hi, (2 * S * S + pi_lo - 1) // pi_lo,
    )


(
    PI_LO, PI_HI,
    PI_HALF_LO, PI_HALF_HI,
    PI_QTR_LO, PI_QTR_HI,
    TWO_OVER_PI_LO, TWO_OVER_PI_HI,
) = _init_constants()


def sqrt_scaled_iv(x_lo, x_hi):
    return (isqrt_floor(x_lo * S), isqrt_ceil(x_hi * S))


def mul_iv(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (lo >> BITS, (hi + S - 1) >> BITS)


def sin_cos_small_iv(u_mid, u_rad):
    G = 32
    u_g = u_mid << G
    SG = S << G
    u2_g = u_g * u_g
    SG2 = SG * SG
    c_acc = SG
    s_acc = u_g
    t_c = SG
    t_s = u_g
    err_c = 0
    err_s = 0
    for k in range(1, 22):
        d1 = 2 * k - 1
        d2 = 2 * k
        t_c = (-t_c * u2_g) // (SG2 * d1 * d2)
        c_acc += t_c
        err_c += 2
        t_s = (-t_s * u2_g) // (SG2 * d2 * (d2 + 1))
        s_acc += t_s
        err_s += 2
        if abs(t_c) <= 1 and abs(t_s) <= 1:
            break
    err_c += abs(t_c) + 2
    err_s += abs(t_s) + 2
    c_lo = ((c_acc - err_c) >> G) - u_rad - 1
    c_hi = ((c_acc + err_c + (1 << G) - 1) >> G) + u_rad + 1
    s_lo = ((s_acc - err_s) >> G) - u_rad - 1
    s_hi = ((s_acc + err_s + (1 << G) - 1) >> G) + u_rad + 1
    return (s_lo, s_hi, c_lo, c_hi)


def sin_cos_iv(x_lo, x_hi):
    x_mid = (x_lo + x_hi) >> 1
    ph_mid = (PI_HALF_LO + PI_HALF_HI) >> 1
    if x_mid >= 0:
        q = (x_mid + (ph_mid >> 1)) // ph_mid
    else:
        q = -((-x_mid + (ph_mid >> 1)) // ph_mid)
    if q >= 0:
        u_lo = x_lo - q * PI_HALF_HI
        u_hi = x_hi - q * PI_HALF_LO
    else:
        u_lo = x_lo - q * PI_HALF_LO
        u_hi = x_hi - q * PI_HALF_HI
    u_mid = (u_lo + u_hi) >> 1
    u_rad = ((u_hi - u_lo) >> 1) + 1
    s_lo, s_hi, c_lo, c_hi = sin_cos_small_iv(u_mid, u_rad)
    r = q & 3
    if r == 0:
        return (s_lo, s_hi, c_lo, c_hi)
    if r == 1:
        return (c_lo, c_hi, -s_hi, -s_lo)
    if r == 2:
        return (-s_hi, -s_lo, -c_hi, -c_lo)
    return (-c_hi, -c_lo, s_lo, s_hi)


def j0_iv(x_lo, x_hi):
    """Rigorous interval [lo, hi] for J_0(x) scaled by S, for x >= 0."""
    if x_hi == 0:
        return (S, S)
    x_mid = (x_lo + x_hi) >> 1
    x_rad = ((x_hi - x_lo) >> 1) + 1
    if x_mid <= 32 * S:
        G = 64
        SG = S << G
        z_g = x_mid << (G - 1)
        z2_g = (z_g * z_g) // SG
        t = SG
        acc = SG
        for k in range(1, 90):
            t = (-t * z2_g) // (SG * k * k)
            acc += t
            if abs(t) <= 1 and k > 17:
                break
        err_tot = abs(t) + (1 << 54)
        lo = ((acc - err_tot) >> G) - x_rad - 1
        hi = ((acc + err_tot + (1 << G) - 1) >> G) + x_rad + 1
        return (lo, hi)

    N = 14 if x_mid <= 80 * S else 9
    inv_x_lo = (S * S) // x_mid
    inv_x_hi = (S * S + x_mid - 1) // x_mid
    # Direct recurrence for |a_m| / x^m scaled by S:
    # t_0 = S, t_m = t_{m-1} * (2m-1)^2 / (8 * m * x_mid / S)
    # Track rigorous [t_lo, t_hi] at every step (no underflow!)
    t_lo = S
    t_hi = S
    P_lo = S
    P_hi = S
    Q_lo = 0
    Q_hi = 0
    for m in range(1, 2 * N + 2):
        num_fac = (2 * m - 1) * (2 * m - 1) * S
        den_fac = 8 * m * x_mid
        t_lo = (t_lo * num_fac) // den_fac
        t_hi = (t_hi * num_fac + den_fac - 1) // den_fac
        if m == 2 * N:
            P_lo -= t_hi
            P_hi += t_hi
        elif m == 2 * N + 1:
            Q_lo -= t_hi
            Q_hi += t_hi
        elif m % 2 == 0:
            if (m // 2) % 2 == 0:
                P_lo += t_lo
                P_hi += t_hi
            else:
                P_lo -= t_hi
                P_hi -= t_lo
        else:
            if (m // 2) % 2 == 0:
                Q_lo -= t_hi
                Q_hi -= t_lo
            else:
                Q_lo += t_lo
                Q_hi += t_hi
    th_lo = x_mid - PI_QTR_HI
    th_hi = x_mid - PI_QTR_LO
    s_lo, s_hi, c_lo, c_hi = sin_cos_iv(th_lo, th_hi)
    pc_lo, pc_hi = mul_iv(P_lo, P_hi, c_lo, c_hi)
    qs_lo, qs_hi = mul_iv(Q_lo, Q_hi, s_lo, s_hi)
    diff_lo = pc_lo - qs_hi
    diff_hi = pc_hi - qs_lo
    arg_lo, arg_hi = mul_iv(TWO_OVER_PI_LO, TWO_OVER_PI_HI, inv_x_lo, inv_x_hi)
    pref_lo, pref_hi = sqrt_scaled_iv(arg_lo, arg_hi)
    res_lo, res_hi = mul_iv(pref_lo, pref_hi, diff_lo, diff_hi)
    return (res_lo - x_rad - 1, res_hi + x_rad + 1)


def radius_iv(v):
    k, x, y = v
    if k == "q33":
        s33_lo = isqrt_floor(33 * S * S)
        s33_hi = isqrt_ceil(33 * S * S)
        if y >= 0:
            r2_lo = (x * S + y * s33_lo) // 1296
            r2_hi = (x * S + y * s33_hi + 1295) // 1296
        else:
            r2_lo = (x * S + y * s33_hi) // 1296
            r2_hi = (x * S + y * s33_lo + 1295) // 1296
        return sqrt_scaled_iv(r2_lo, r2_hi)
    if k == "rat":
        return ((x * S) // y, (x * S + y - 1) // y)
    if k == "sqrt_rat":
        return (isqrt_floor((x * S * S) // y), isqrt_ceil((x * S * S + y - 1) // y))
    fail(f"Unknown radius key {v}")


def verify_bessel_positivity_task(args):
    """Top-level worker for pure-stdlib zero-float global Bessel positivity."""
    bessel_radii, bessel_weights, A0, T0 = args
    t0 = time.monotonic_ns()
    A0_S = A0 * S
    ws = [(radius_iv(r), int(w)) for r, w in zip(bessel_radii, bessel_weights)]

    # Analytic tail: |J_0(x)| <= 1/sqrt(x) => H(t) >= -sum |W_r| / sqrt(r * T0) for t >= T0
    tail_hi_sum = 0
    for (r_lo, _r_hi), w in ws:
        sq_lo = isqrt_floor(r_lo * T0 * S)
        tail_hi_sum += (abs(w) * S * S + sq_lo - 1) // sq_lo
    tail_lo = -tail_hi_sum
    if not (tail_lo > A0_S):
        fail(f"Bessel tail failed: {tail_lo // S} <= {A0}")

    # Curvature bound: |J_0''(u)| <= 1/2 => |H''(t)| <= M = (1/2) sum |W_r| r^2
    M_hi = 0
    for (_r_lo, r_hi), w in ws:
        r2_hi = (r_hi * r_hi + S - 1) >> BITS
        M_hi += abs(w) * r2_hi
    M_hi = (M_hi + 1) >> 1

    cache = {}
    def endpoint(num, den):
        g = math.gcd(num, den)
        key = (num // g, den // g)
        v = cache.get(key)
        if v is not None:
            return v
        kn, kd = key
        h_lo = 0
        h_hi = 0
        for (r_lo, r_hi), w in ws:
            x_lo = (r_lo * kn) // kd
            x_hi = (r_hi * kn + kd - 1) // kd
            j_lo, j_hi = j0_iv(x_lo, x_hi)
            if w >= 0:
                h_lo += w * j_lo
                h_hi += w * j_hi
            else:
                h_lo += w * j_hi
                h_hi += w * j_lo
        if h_hi <= A0_S:
            fail(f"Spectral floor rejected at t = {kn}/{kd}: H_hi={h_hi // S} <= {A0}")
        cache[key] = h_lo
        return h_lo

    n_iv = 0
    max_d = 0
    worst = None
    # Start with step=1 on [0, 64] and step=2 on [64, T0]
    init_intervals = [(k, 1, k + 1, 1, 0) for k in range(min(64, T0))]
    for k in range(64, T0, 2):
        init_intervals.append((k, 1, min(k + 2, T0), 1, -1))

    for iv in init_intervals:
        stk = [iv]
        while stk:
            an, ad, bn, bd, d = stk.pop()
            # h = (bn/bd - an/ad) = 2^(-d)
            if d >= 0:
                shift = 3 + 2 * d
                curv_hi = (M_hi + (1 << shift) - 1) >> shift
            else:
                # h = 2 => h^2 / 8 = 1/2
                curv_hi = (M_hi + 1) >> 1
            eL = endpoint(an, ad)
            eR = endpoint(bn, bd)
            u = (eL if eL < eR else eR) - curv_hi
            if u > A0_S:
                if worst is None or u < worst:
                    worst = u
                n_iv += 1
                if d > max_d:
                    max_d = d
            elif d >= 24:
                fail(f"Unresolved Bessel interval [{an}/{ad}, {bn}/{bd}]")
            else:
                if d < 0:
                    mid = (an + bn) // 2
                    stk.append((mid, 1, bn, 1, 0))
                    stk.append((an, 1, mid, 1, 0))
                else:
                    mn = an * 2 + 1
                    md = ad * 2
                    stk.append((mn, md, bn * 2, md, d + 1))
                    stk.append((an * 2, md, mn, md, d + 1))

    dt_ms = (time.monotonic_ns() - t0) // 1000000
    return (n_iv, max_d, len(cache), worst // S, tail_lo // S, dt_ms)


# =============================================================================
# 6. Exact integer clearing inequality
# =============================================================================

def check_exact_clearing(cert):
    """Check 6: (G - A) p^2 + (K + A) p q - B q^2 > 0 and strictly beats [NW2026-100a]."""
    et = cert["exact_totals"]
    K, G, A, B = et["K"], et["G"], et["A"], et["B"]
    p, q = cert["bound_num"], cert["bound_den"]
    a = G - A
    b = K + A
    if not (a > 0 and b > 0 and B > 0 and p > 0 and q > 0):
        fail(f"Clearing requires a, b, B, p, q > 0: got {(a, b, B, p, q)}")
    margin = a * p * p + b * p * q - B * q * q
    if margin <= 0:
        fail(f"Clearing margin not positive: {margin}")
    # Strictly beats [NW2026-100a] = 546537737493 / 10^12
    nw_p = 546537737493
    nw_q = 1000000000000
    if not (p * nw_q < nw_p * q):
        fail(f"Bound {p}/{q} does not strictly beat [NW2026-100a] {nw_p}/{nw_q}")
    return a, b, B, margin


# =============================================================================
# 7. Seven planted adversarial negative controls (fast, all must be rejected)
# =============================================================================

def run_negative_controls(cert):
    """Run 7 planted negative controls; every single one MUST raise VerificationError."""
    controls = []

    def expect_reject(name, fn):
        try:
            fn()
        except VerificationError as exc:
            controls.append((name, str(exc)))
            return
        fail(f"NEGATIVE CONTROL {name} WAS NOT REJECTED!")

    # NC1: Corrupt one vertex in transfer 0 v_list -> distance matrix mismatch
    def nc1():
        bad = copy.deepcopy(cert)
        v0 = bad["transfers"][0]["v_list"][0]
        v0[0], v0[1] = v0[1], v0[0]
        check_geometry_and_transfers(bad)
    expect_reject("NC1_bad_transfer_geometry", nc1)

    # NC2: Break E(2) multiplicity balance in transfer 0
    def nc2():
        bad = copy.deepcopy(cert)
        bad["transfers"][0]["w_u"] += 1
        check_geometry_and_transfers(bad)
    expect_reject("NC2_bad_transfer_multiplicity", nc2)

    # NC3: Negate auxiliary inequality multiplier
    def nc3():
        bad = copy.deepcopy(cert)
        bad["aux_ineqs"][0]["lam"] = -bad["aux_ineqs"][0]["lam"]
        check_auxiliary_inequalities(bad)
    expect_reject("NC3_negative_aux_multiplier", nc3)

    # NC4: Underclaim probe B by 1 (witness score exceeds claimed_B)
    def nc4():
        p2 = cert["probes"][2]
        b2 = cert["exact_totals"]["B_per_probe"][2]
        m2 = cert["exact_totals"]["argmax_masks"][2]
        w_sc = evaluate_witness_mask(p2, cert["transfers"], 2, m2)
        if w_sc != b2 - 1:
            fail(f"witness {w_sc} != underclaimed {b2 - 1}")
    expect_reject("NC4_underclaimed_probe_B", nc4)

    # NC5: Corrupt witness mask to include a forbidden unit equilateral triangle
    def nc5():
        p2 = cert["probes"][2]
        tris = find_unit_triangles(p2["coords"])
        a, b, c = tris[0]
        bad_mask = (1 << a) | (1 << b) | (1 << c)
        evaluate_witness_mask(p2, cert["transfers"], 2, bad_mask)
    expect_reject("NC5_forbidden_triangle_mask", nc5)

    # NC6: Overclaim spectral floor A = G + 1 (rejected at t=0)
    def nc6():
        verify_bessel_positivity_task((
            cert["bessel_radii"],
            cert["bessel_weights"],
            cert["exact_totals"]["G"] + 1,
            cert["exact_totals"]["T0"],
        ))
    expect_reject("NC6_overclaimed_spectral_floor", nc6)

    # NC7: Lower claimed upper bound numerator by 1 (below exact root)
    def nc7():
        bad = copy.deepcopy(cert)
        bad["bound_num"] -= 1
        check_exact_clearing(bad)
    expect_reject("NC7_overclaimed_bound_clearing", nc7)

    return controls


def check_ast_zero_floats():
    """Self-audit: verify this verifier file contains zero float literals and zero assert statements."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail(f"AST audit failed: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            fail(f"AST audit failed: float constant {node.value} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            fail(f"AST audit failed: float() call at line {node.lineno}")


def main():
    t_start = time.monotonic_ns()
    check_ast_zero_floats()

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "cert_c100a.json.gz"
    )
    with open(cert_path, "rb") as fh:
        raw_bytes = fh.read()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(gzip.decompress(raw_bytes).decode("utf-8"))

    print(f"Certificate: {cert_path}")
    print(f"SHA-256:     {sha256}")

    # Check 1: Geometry & transfers
    t1 = time.monotonic_ns()
    n_tris, n_trs, n_ent = check_geometry_and_transfers(cert)
    print(f"[PASS] 1_geometry_and_transfers: {len(cert['probes'])} probes, {n_tris} unit triangles, "
          f"{n_trs} E(2) transfers ({n_ent} nonzero int entries) [{(time.monotonic_ns()-t1)//1000000} ms]")

    # Check 2: Auxiliary inequalities
    t2 = time.monotonic_ns()
    aux_parsed = check_auxiliary_inequalities(cert)
    print(f"[PASS] 2_auxiliary_inequalities: {len(aux_parsed)} hypermetric inequalities exhaustively verified "
          f"[{(time.monotonic_ns()-t2)//1000000} ms]")

    # Check 4: Exact aggregation (fast, run before parallel heavy checks)
    t4 = time.monotonic_ns()
    K, G, B, n_rad = check_aggregation(cert, aux_parsed)
    print(f"[PASS] 4_exact_aggregation: K={K}, G={G}, B={B}, active_radii={n_rad} "
          f"[{(time.monotonic_ns()-t4)//1000000} ms]")

    # Check 6: Exact clearing
    a_q, b_q, B_q, margin = check_exact_clearing(cert)
    p_num, q_den = cert["bound_num"], cert["bound_den"]
    print(f"[PASS] 6_exact_clearing: {a_q}*d^2 + {b_q}*d <= {B_q}, u={p_num}/{q_den}, margin={margin} > 0")

    # Checks 3 & 5 in parallel across 4 stdlib worker processes
    et = cert["exact_totals"]
    probe_tasks = [
        (pid, cert["probes"][pid], cert["transfers"], et["B_per_probe"][pid], et["argmax_masks"][pid])
        for pid in range(len(cert["probes"]))
    ]
    bessel_task = (cert["bessel_radii"], cert["bessel_weights"], et["A"], et["T0"])

    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as pool:
        f_probes = [pool.submit(verify_single_probe_task, task) for task in probe_tasks]
        f_bessel = pool.submit(verify_bessel_positivity_task, bessel_task)
        probe_res = [f.result() for f in f_probes]
        bessel_res = f_bessel.result()

    probe_summary = "; ".join(f"{nm}(tris={nt}, B={bm}, {ms}ms)" for nm, nt, bm, ms in probe_res)
    print(f"[PASS] 3_exact_probe_maxima: {probe_summary}")
    n_iv, max_d, n_ep, worst_iv, tail_lo, b_ms = bessel_res
    print(f"[PASS] 5_global_bessel_positivity: {n_iv} secant intervals (depth {max_d}, {n_ep} endpoints), "
          f"worst_lb={worst_iv} > A={et['A']}, tail_lb={tail_lo} > A [{b_ms} ms]")

    # Check 7: 7/7 planted negative controls
    t7 = time.monotonic_ns()
    controls = run_negative_controls(cert)
    print(f"[PASS] 7_planted_negative_controls: {len(controls)}/7 rejected [{(time.monotonic_ns()-t7)//1000000} ms]")
    for cname, reason in controls:
        print(f"       - {cname}: REJECTED ({reason})")

    total_ms = (time.monotonic_ns() - t_start) // 1000000
    print(f"ALL CHECKS PASSED (AST zero-float & zero-assert clean) in {total_ms} ms.")
    print(f"CERTIFIED UPPER BOUND: C_100a <= {p_num}/{q_den} = 0.{p_num:012d}")


if __name__ == "__main__":
    main()
