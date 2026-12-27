"""Do the Lean definitions describe the usual operators?

The operators of the Lean files `Spin.lean`, `AnySpin.lean`, `Fock.lean`, `Hubbard.lean` and
`Standard.lean` are written here literally, as operations on functions of sets, and compared with
textbook matrices that are built independently from Pauli matrices and Kronecker products.

Run:  python check_definitions.py      (a few seconds, fixed seed)
"""
import itertools

import numpy as np

RNG = np.random.default_rng(20261227)
SX = np.array([[0, 1], [1, 0]], complex) / 2
SY = np.array([[0, -1j], [1j, 0]]) / 2
SZ = np.array([[1, 0], [0, -1]], complex) / 2
ID = np.eye(2)


def kron(ms):
    out = np.eye(1)
    for m in ms:
        out = np.kron(out, m)
    return out


def matrix(op, sets):
    """Matrix of an operator that is given as `op(psi)(S)` on functions of finite sets."""
    cols = []
    for T in sets:
        psi = {S: 0.0 for S in sets}
        psi[T] = 1.0
        out = op(psi)
        cols.append([out[S] for S in sets])
    return np.array(cols).T


def close(a, b):
    assert np.allclose(a, b, atol=1e-10), np.abs(a - b).max()


# ---------------------------------------------------------------------------------------------
# Spins 1/2: a state is a function of the set U of up spins (Spin.lean)
# ---------------------------------------------------------------------------------------------
def lean_Sz(i):
    return lambda p: {U: (0.5 if i in U else -0.5) * p[U] for U in p}


def lean_Sp(i):
    return lambda p: {U: p[U - {i}] if i in U else 0.0 for U in p}


def lean_Sm(i):
    return lambda p: {U: 0.0 if i in U else p[U | {i}] for U in p}


def spin_checks(n):
    # the k-th tensor factor has the basis (up, down); a basis vector is the set of its up spins
    sets = [frozenset(i for i in range(n) if b[i] == 0) for b in itertools.product((0, 1), repeat=n)]
    z = [matrix(lean_Sz(i), sets) for i in range(n)]
    p = [matrix(lean_Sp(i), sets) for i in range(n)]
    m = [matrix(lean_Sm(i), sets) for i in range(n)]
    text = [[kron([s if k == i else ID for k in range(n)]) for s in (SX, SY, SZ)] for i in range(n)]
    for i in range(n):
        close(z[i], text[i][2])
        close(p[i], text[i][0] + 1j * text[i][1])
        close(m[i], text[i][0] - 1j * text[i][1])

    def dot(i, j):  # spinDot
        return z[i] @ z[j] + 0.5 * (p[i] @ m[j] + m[i] @ p[j])

    for i in range(n):
        for j in range(n):
            close(dot(i, j), sum(text[i][a] @ text[j][a] for a in range(3)))
    J = RNG.normal(size=(n, n))
    H = sum(J[i, j] * dot(i, j) for i in range(n) for j in range(n) if i != j)
    close(H, sum(J[i, j] * text[i][a] @ text[j][a]
                 for i in range(n) for j in range(n) if i != j for a in range(3)))
    S = [sum(text[i][a] for i in range(n)) for a in range(3)]
    close(sum(dot(i, j) for i in range(n) for j in range(n)), sum(s @ s for s in S))
    return sets, dot


def spin_matrices(s):
    d = int(round(2 * s)) + 1
    m = s - np.arange(d)
    sp = np.diag(np.sqrt(s * (s + 1) - m[1:] * (m[1:] + 1)), 1)
    return (sp + sp.T) / 2, (sp - sp.T) / 2j, np.diag(m)


def any_spin_checks(ms):
    """AnySpin.lean: an atom of spin m/2 as m spins 1/2 with `S x . S x = s (s + 1)`."""
    W = len(ms)
    parts = [(x, i) for x in range(W) for i in range(ms[x])]
    n = len(parts)
    _, dot = spin_checks(n)
    index = {q: k for k, q in enumerate(parts)}

    def atom_dot(x, y):
        return sum(dot(index[x, i], index[y, j]) for i in range(ms[x]) for j in range(ms[y]))

    J = RNG.normal(size=(W, W))
    J = J + J.T
    H = sum(J[x, y] * atom_dot(x, y) for x in range(W) for y in range(W) if x != y)
    # the subspace FullSpin: common eigenspace of the commuting operators S x . S x
    defect = sum((ms[x] / 2 * (ms[x] / 2 + 1)) * np.eye(2**n) - atom_dot(x, x) for x in range(W))
    w, v = np.linalg.eigh(defect.real)
    Q = v[:, np.abs(w) < 1e-9]
    assert Q.shape[1] == np.prod([m + 1 for m in ms])
    close(H.real @ Q, Q @ (Q.T @ H.real @ Q))
    ops = [spin_matrices(m / 2) for m in ms]
    eye = [np.eye(m + 1) for m in ms]
    big = [[kron([ops[x][a] if k == x else eye[k] for k in range(W)]) for a in range(3)]
           for x in range(W)]
    Ht = sum(J[x, y] * big[x][a] @ big[y][a]
             for x in range(W) for y in range(W) if x != y for a in range(3))
    close(np.linalg.eigvalsh(Q.T @ H.real @ Q), np.linalg.eigvalsh(Ht))


# ---------------------------------------------------------------------------------------------
# Electrons: a state is a function of the set S of occupied modes (Fock.lean, Hubbard.lean)
# ---------------------------------------------------------------------------------------------
def jw(i, S):
    return (-1) ** sum(1 for k in S if k < i)


def lean_ann(i):
    return lambda p: {S: 0.0 if i in S else jw(i, S) * p[S | {i}] for S in p}


def lean_cre(i):
    return lambda p: {S: jw(i, S) * p[S - {i}] if i in S else 0.0 for S in p}


def electron_checks(V):
    M = 2 * V  # modes: spin up on the atoms 0..V-1, then spin down
    sets = [frozenset(i for i in range(M) if b[i]) for b in itertools.product((0, 1), repeat=M)]
    c = [matrix(lean_ann(i), sets) for i in range(M)]
    d = [matrix(lean_cre(i), sets) for i in range(M)]
    # Jordan-Wigner: c_i = Z x ... x Z x a x 1 x ... x 1 with the basis (empty, occupied)
    a, Z = np.array([[0, 1], [0, 0]]), np.diag([1, -1])
    text = [kron([Z] * i + [a] + [ID] * (M - i - 1)) for i in range(M)]
    one = np.eye(2**M)
    for i in range(M):
        close(c[i], text[i])
        close(d[i], text[i].T)
        for j in range(M):
            close(c[i] @ d[j] + d[j] @ c[i], one if i == j else 0 * one)
            close(c[i] @ c[j] + c[j] @ c[i], 0 * one)
    up, dn = (lambda x: x), (lambda x: V + x)
    num = [d[i] @ c[i] for i in range(M)]
    t = RNG.normal(size=(V, V))
    t = t + t.T
    U = RNG.normal(size=V)
    hop = sum(t[x, y] * (d[up(x)] @ c[up(y)] + d[dn(x)] @ c[dn(y)]) for x in range(V) for y in range(V))
    onsite = [(num[up(x)] - one / 2) @ (num[dn(x)] - one / 2) for x in range(V)]
    H = -hop + sum(U[x] * onsite[x] for x in range(V))
    # textbook form, with the operators built from Kronecker products
    n_ = [text[i].T @ text[i] for i in range(M)]
    Ht = sum(-t[x, y] * text[s + x].T @ text[s + y] for x in range(V) for y in range(V) for s in (0, V))
    Ht = Ht + sum(U[x] * (n_[x] @ n_[V + x] - (n_[x] + n_[V + x]) / 2 + one / 4) for x in range(V))
    close(H, Ht)
    # hubbardU: -hop + u sum n_up n_dn, equal to the symmetric form + u V / 4 for V electrons
    u = 1.7
    HU = -hop + u * sum(num[up(x)] @ num[dn(x)] for x in range(V))
    Hs = -hop + u * sum(onsite)
    half = np.array([len(S) == V for S in sets])
    close((HU - Hs)[np.ix_(half, half)], u * V / 4 * np.eye(half.sum()))
    # total spin from Pauli matrices
    S = [sum(s[p, q] * text[p * V + x].T @ text[q * V + x]
             for x in range(V) for p in (0, 1) for q in (0, 1)) for s in (SX, SY, SZ)]
    sp = sum(d[up(x)] @ c[dn(x)] for x in range(V))
    sm = sum(d[dn(x)] @ c[up(x)] for x in range(V))
    sz = 0.5 * sum(num[up(x)] - num[dn(x)] for x in range(V))
    close((sp @ sm + sm @ sp) / 2 + sz @ sz, sum(s @ s for s in S))
    close(H @ sp, sp @ H)


def must_fail(name, wrong, check):
    """Replace the function `name` by a wrong one: the check has to notice it."""
    right = globals()[name]
    globals()[name] = wrong
    try:
        check()
    except AssertionError:
        return
    finally:
        globals()[name] = right
    raise SystemExit(f"a wrong definition of {name} was not noticed")


if __name__ == "__main__":
    for n in (2, 3, 4):
        spin_checks(n)
    print("spins 1/2      : S_i, S_i.S_j, H, S^2 agree with Kronecker products (2-4 spins)")
    for ms in ([2, 1, 1], [3, 1, 2], [2, 2, 2], [1, 4, 1]):
        any_spin_checks(ms)
    print("larger spins   : `magnet` on `FullSpin` has the spectrum of the spin-s matrices")
    for V in (1, 2, 3):
        electron_checks(V)
    print("electrons      : c, c^+, Hubbard H (both forms), S^2 agree with Jordan-Wigner matrices")
    must_fail("lean_Sz", lambda i: (lambda p: {U: (1.0 if i in U else -1.0) * p[U] for U in p}), lambda: spin_checks(2))
    must_fail("lean_Sp", lambda i: lean_Sm(i), lambda: spin_checks(2))
    must_fail("jw", lambda i, S: 1, lambda: electron_checks(2))
    print("control        : three wrong definitions are noticed")
