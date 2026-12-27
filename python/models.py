"""Exact diagonalisation of small magnets and small molecules.

Magnets    H = sum_{i<j} J_ij S_i.S_j                 spins s_i = twos[i] / 2
Molecules  H = sum_{xy,s} h_xy c+_{xs} c_{ys} + sum_x U_x n_{x,up} n_{x,dn}
               + 1/2 sum_{x != y} W_xy (n_x - 1)(n_y - 1)

`magnet_levels` and `molecule_levels` return the lowest energies sorted by total spin:

    S    the lowest singlets
    T    the lowest level with total spin >= 1
    Q    the lowest level with total spin >= 2   (None if there is none)

A level with total spin >= M has a partner with S_z = M, so T and Q are the lowest energies with
S_z = 1 and S_z = 2.  The singlets are found by adding a large multiple of S^2 to H.
"""
import itertools
from functools import lru_cache

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

DENSE = 500  # largest matrix that is diagonalised completely


def lowest(M, k=1):
    """The k lowest eigenvalues of a real symmetric sparse matrix."""
    n = M.shape[0]
    if n <= max(DENSE, 2 * k + 12):
        return np.linalg.eigvalsh(M.toarray())[:k]
    v0 = np.random.default_rng(0).normal(size=n)
    w = sla.eigsh(M, k=k, which="SA", return_eigenvectors=False, v0=v0, tol=1e-10,
                  ncv=min(n, max(2 * k + 14, 30)))
    return np.sort(w)


def width(M):
    """An upper bound for the spread of the spectrum (Gershgorin)."""
    d = M.diagonal()
    r = np.asarray(abs(M).sum(axis=1)).ravel() - abs(d)
    return float((d + r).max() - (d - r).min())


def singlets(H, S2, k):
    """The k lowest singlet energies: other levels are moved up by at least the width of H."""
    return lowest(H + (width(H) / 2 + 1) * S2, k)


# ---------------------------------------------------------------------------------------------
# Magnets
# ---------------------------------------------------------------------------------------------
@lru_cache(maxsize=None)
def spin_states(twos, k):
    """All (d_1, ..., d_N) with 0 <= d_i <= 2 s_i and sum k, where d_i = s_i - m_i."""
    rows = [np.zeros((1, 0), int)]
    for i, t in enumerate(twos):
        rest = sum(twos[i + 1:])
        r = np.concatenate([np.c_[rows[-1], np.full(len(rows[-1]), d)] for d in range(t + 1)])
        s = r.sum(1)
        rows.append(r[(s <= k) & (s + rest >= k)])
    d = rows[-1]
    radix = np.cumprod([1] + [t + 1 for t in twos[:-1]])
    code = d @ radix
    order = np.argsort(code)
    return d[order], code[order], radix


def magnet(J, twos, k):
    """Matrix of sum_{i<j} J_ij S_i.S_j between the states with S_z = sum s_i - k."""
    twos = tuple(int(t) for t in twos)
    d, code, radix = spin_states(twos, k)
    n, t = len(d), np.array(twos)
    m = t / 2 - d
    diag = np.zeros(n)
    rows, cols, vals = [], [], []
    for i, j in itertools.combinations(range(len(t)), 2):
        if J[i][j] == 0:
            continue
        diag += J[i][j] * m[:, i] * m[:, j]
        for a, b in ((i, j), (j, i)):  # S+_a S-_b / 2
            ok = np.flatnonzero((d[:, a] > 0) & (d[:, b] < t[b]))
            amp = np.sqrt(d[ok, a] * (t[a] - d[ok, a] + 1.0) * (d[ok, b] + 1.0) * (t[b] - d[ok, b]))
            rows.append(np.searchsorted(code, code[ok] - radix[a] + radix[b]))
            cols.append(ok)
            vals.append(J[i][j] / 2 * amp)
    M = sp.diags(diag).tocsr()
    if rows:
        M = M + sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                              shape=(n, n))
    return M


def magnet_spin2(twos, k):
    """Matrix of S^2 on the same states."""
    N, s = len(twos), np.array(twos) / 2
    M = magnet(2 * np.ones((N, N)), twos, k)
    return M + (s * (s + 1)).sum() * sp.identity(M.shape[0])


def magnet_levels(J, twos, k=2):
    total = sum(twos)
    assert total % 2 == 0
    H = magnet(J, twos, total // 2)
    out = {"S": singlets(H, magnet_spin2(twos, total // 2), k)}
    for name, q in (("T", 1), ("Q", 2)):
        out[name] = lowest(magnet(J, twos, total // 2 - q))[0] if total // 2 >= q else None
    return out


# ---------------------------------------------------------------------------------------------
# Molecules
# ---------------------------------------------------------------------------------------------
@lru_cache(maxsize=None)
def subsets(V, n):
    b = sorted(sum(1 << i for i in c) for c in itertools.combinations(range(V), n))
    return b, {s: k for k, s in enumerate(b)}


@lru_cache(maxsize=None)
def transfer(V, n, x, y):
    """Matrix of c+_x c_y on n electrons of one spin."""
    b, index = subsets(V, n)
    r, c, v = [], [], []
    for k, s in enumerate(b):
        if s >> y & 1:
            a = s ^ (1 << y)
            if not a >> x & 1:
                sign = bin(s & ((1 << y) - 1)).count("1") + bin(a & ((1 << x) - 1)).count("1")
                r.append(index[a | 1 << x]), c.append(k), v.append((-1.0) ** sign)
    return sp.csr_matrix((v, (r, c)), shape=(len(b), len(b)))


def molecule(h, U, up, dn, W=None):
    """Matrix of the Hamiltonian for `up` + `dn` electrons."""
    h = np.asarray(h, float)
    V = len(h)

    def one(n):
        M = sp.csr_matrix((len(subsets(V, n)[0]),) * 2)
        for x, y in zip(*np.nonzero(h)):
            M = M + h[x, y] * transfer(V, n, int(x), int(y))
        return M

    def occ(n):
        return np.array([[s >> x & 1 for x in range(V)] for s in subsets(V, n)[0]], float)

    a, b, nu, nd = one(up), one(dn), occ(up), occ(dn)
    diag = (nu * np.broadcast_to(U, (V,))) @ nd.T
    if W is not None:
        q = nu[:, None, :] + nd[None, :, :] - 1
        diag = diag + 0.5 * np.einsum("abx,xy,aby->ab", q, W, q)
    H = sp.kron(a, sp.identity(b.shape[0])) + sp.kron(sp.identity(a.shape[0]), b)
    return (H + sp.diags(diag.ravel())).tocsr()


def molecule_spin2(V, n):
    """Matrix of S^2 for n up and n down electrons, where S^2 = S- S+ = sum_xy S-_x S+_y."""
    size = len(subsets(V, n)[0])
    M = n * sp.identity(size * size)
    for x in range(V):
        for y in range(V):
            # S-_x S+_y = c+_{x dn} c_{x up} c+_{y up} c_{y dn}
            M = M - sp.kron(transfer(V, n, y, x), transfer(V, n, x, y))
    return M.tocsr()


def molecule_levels(h, U, electrons=None, W=None, k=2):
    V = len(h)
    electrons = V if electrons is None else electrons
    assert electrons % 2 == 0
    n = electrons // 2
    H = molecule(h, U, n, n, W)
    out = {"S": singlets(H, spin2_cached(V, n), k)}
    for name, q in (("T", 1), ("Q", 2)):
        fits = n + q <= V and n - q >= 0
        out[name] = lowest(molecule(h, U, n + q, n - q, W))[0] if fits else None
    return out


@lru_cache(maxsize=None)
def spin2_cached(V, n):
    return molecule_spin2(V, n)


def bonds(V, edges, t=1.0, site=None):
    """One-electron matrix: -t on every bond and optional site energies."""
    h = np.zeros((V, V))
    for x, y in edges:
        h[x, y] = h[y, x] = -t
    if site is not None:
        h[np.diag_indices(V)] = site
    return h


def ring(n):
    return [(i, (i + 1) % n) for i in range(n)]


def chain(n):
    return [(i, i + 1) for i in range(n - 1)]


# conjugated hydrocarbons: number of carbon atoms and bonds
MOLECULES = {
    "butadiene": (4, chain(4)),
    "cyclobutadiene": (4, ring(4)),
    "hexatriene": (6, chain(6)),
    "benzene": (6, ring(6)),
    "fulvene": (6, ring(5) + [(0, 5)]),
    "octatetraene": (8, chain(8)),
    "cyclooctatetraene": (8, ring(8)),
    "benzocyclobutadiene": (8, ring(8) + [(0, 3)]),
    "pentalene": (8, ring(8) + [(0, 4)]),
    "naphthalene": (10, ring(10) + [(0, 5)]),
    "azulene": (10, ring(10) + [(0, 4)]),
}


def fused(V, k):
    """Atoms 0..k and k..V-1, 0 on two regular polygons with sides 1 that share the bond (0, k)."""
    pos = np.zeros((V, 2))
    for sign, members in ((-1, list(range(k + 1))), (1, [0] + list(range(V - 1, k - 1, -1)))):
        n = len(members)
        R, x = 1 / (2 * np.sin(np.pi / n)), sign / (2 * np.tan(np.pi / n))
        start = np.arctan2(0.5, -x)
        for j, a in enumerate(members):
            t = start - sign * 2 * np.pi * j / n
            pos[a] = x + R * np.cos(t), R * np.sin(t)
    return pos


def shape(name):
    """Planar geometry with equal bonds of length 1."""
    V, edges = MOLECULES[name]
    if name in ("butadiene", "hexatriene", "octatetraene"):  # all-trans chain, angles of 120 degrees
        return np.c_[np.arange(V) * np.sqrt(3) / 2, (np.arange(V) % 2) / 2]
    if name == "fulvene":
        r = 1 / (2 * np.sin(np.pi / 5))
        t = 2 * np.pi * np.arange(5) / 5
        return np.r_[np.c_[r * np.cos(t), r * np.sin(t)], [[r + 1, 0]]]
    cross = [e for e in edges if abs(e[0] - e[1]) not in (1, V - 1)]
    if cross:
        return fused(V, cross[0][1])
    t = 2 * np.pi * np.arange(V) / V
    return np.c_[np.cos(t), np.sin(t)] / (2 * np.sin(np.pi / V))


def alternant(V, edges):
    """Can the atoms be divided into two classes such that every bond joins different classes?"""
    side = {0: 0}
    todo = [0]
    while todo:
        x = todo.pop()
        for a, b in edges:
            if x in (a, b):
                y = a + b - x
                if y not in side:
                    side[y] = 1 - side[x]
                    todo.append(y)
                elif side[y] == side[x]:
                    return False
    return len(side) == V
