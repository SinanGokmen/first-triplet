"""Numerical test of the theorems, and of the need for each hypothesis.

Part 1 draws random magnets and molecules that satisfy the hypotheses and checks that
    (a) the ground state is a singlet and lies below everything else,
    (b) no other singlet lies below the lowest triplet,
    (c) no level with total spin >= 2 lies below the lowest triplet,
    (d) magnets: if all couplings inside the sublattices are at most -kappa, the excited
        singlets lie at least kappa above the lowest triplet.

Some random examples are almost disconnected, and the triplet is then so close to the ground state
that rounding errors hide the difference.  They are counted as "unresolved": (b)-(d) are still
checked for them, but not the strict inequality in (a).

Part 2 drops one hypothesis at a time and checks that the statement then fails somewhere.
If Part 2 did not fail, the test in Part 1 would be worth little.

Run:  python check_theorem.py      (under a minute, fixed seeds)
"""
import numpy as np

import models as m

RNG = np.random.default_rng(20261228)
TOL = 1e-9


def resolved(e):
    """Is the triplet above the ground state by more than the rounding errors?"""
    return e["T"] - e["S"][0] > TOL * (1 + abs(e["S"][0]))


def ratio(e):
    """(first excited singlet - ground state) / (lowest triplet - ground state)."""
    ground = min(e["S"][0], e["T"])
    return (e["S"][1] - ground) / (e["T"] - ground)


def holds(e, kappa=0.0):
    scale = 1 + abs(e["S"][0])
    ok = e["S"][0] <= e["T"] + TOL * scale                      # (a)
    ok &= e["S"][1] >= e["T"] + kappa - TOL * scale             # (b), (d)
    ok &= e["Q"] is None or e["Q"] >= e["T"] - TOL * scale      # (c)
    return bool(ok)


def connected(M):
    seen, todo = {0}, [0]
    while todo:
        for y in np.flatnonzero(M[todo.pop()]):
            if int(y) not in seen:
                seen.add(int(y)), todo.append(int(y))
    return len(seen) == len(M)


def random_size(shape):
    """Random magnitudes over four orders of magnitude, or all of order one."""
    if RNG.random() < 0.5:
        return 10 ** RNG.uniform(-3, 1, size=shape)
    return RNG.uniform(0.2, 1.0, size=shape)


# ---------------------------------------------------------------------------------------------
# Part 1: random examples that satisfy the hypotheses
# ---------------------------------------------------------------------------------------------
def random_magnet(side):
    """Couplings >= 0 between the two sublattices and <= 0 inside them; connected."""
    n = len(side)
    while True:
        p, q = RNG.uniform(0.25, 1), RNG.choice([0, 0.3, 1])
        inter = np.not_equal.outer(side, side)
        J = np.where(inter, random_size((n, n)) * (RNG.random((n, n)) < p),
                     -random_size((n, n)) * (RNG.random((n, n)) < q))
        J = np.triu(J, 1)
        J = J + J.T
        if connected(J):
            intra = J[~inter & ~np.eye(n, dtype=bool)]
            return J, (max(0.0, -intra.max()) if len(intra) else 0.0)


def random_spins(size):
    """Atoms with spins 1/2 ... 2 and equal total spin on both sublattices."""
    while True:
        n = RNG.integers(2, 6)
        twos, side = RNG.integers(1, 5, size=n), RNG.integers(0, 2, size=n)
        if twos[side == 0].sum() == twos[side == 1].sum() and max(twos) > 1:
            if np.prod(twos + 1.0) <= size:
                return tuple(int(t) for t in twos), side


def random_molecule(V):
    """Hopping of any sign between two classes of V/2 atoms each, repulsion U_x > 0.

    The theorem is about sum_x U_x (n_up - 1/2)(n_dn - 1/2).  If the U_x differ, this is not the
    same as sum_x U_x n_up n_dn: the atoms have the site energies -U_x / 2.
    """
    side = np.arange(V) % 2
    while True:
        t = random_size((V, V)) * RNG.choice([-1, 1], size=(V, V)) * (RNG.random((V, V)) < RNG.uniform(0.3, 1))
        t = np.triu(np.where(np.not_equal.outer(side, side), t, 0), 1)
        t = t + t.T
        if connected(t):
            U = 10 ** RNG.uniform(-1, 1.5) * RNG.uniform(0.1, 1, size=V)
            return -t - np.diag(U) / 2, U


def part1():
    def record(name, cases):
        r, unresolved = [], 0
        for e, kappa in cases:
            assert holds(e, kappa), (name, e, kappa)
            if resolved(e):
                r.append(ratio(e))
            else:
                unresolved += 1
        print(f"  {name:32s} {len(r) + unresolved:4d} random cases, {unresolved:2d} unresolved, "
              f"smallest ratio {min(r):.4f}")

    def spins_half(n, count):
        for _ in range(count):
            J, kappa = random_magnet(np.arange(n) % 2)
            yield m.magnet_levels(J, (1,) * n), kappa

    def spins_any(count):
        for _ in range(count):
            twos, side = random_spins(2500)
            J, kappa = random_magnet(side)
            yield m.magnet_levels(J, twos), kappa

    def molecules(V, count):
        for _ in range(count):
            h, U = random_molecule(V)
            yield m.molecule_levels(h, U), 0.0

    for n, count in ((4, 300), (6, 300), (8, 200), (10, 60)):
        record(f"magnets, {n} spins 1/2", spins_half(n, count))
    record("magnets, spins 1/2 ... 2 mixed", spins_any(200))
    for V, count in ((4, 200), (6, 60)):
        record(f"molecules, {V} atoms", molecules(V, count))


# ---------------------------------------------------------------------------------------------
# Part 2: one hypothesis dropped
# ---------------------------------------------------------------------------------------------
def ring_couplings(n, J1, J2=0.0):
    J = np.zeros((n, n))
    for i in range(n):
        J[i, (i + 1) % n] = J[(i + 1) % n, i] = J1
        J[i, (i + 2) % n] = J[(i + 2) % n, i] = J2
    return J


def part2():
    def report(name, e):
        assert not (holds(e) and resolved(e)), name
        if e["T"] < e["S"][0]:
            text = "the ground state is a triplet"
        elif e["S"][1] - e["S"][0] < TOL:
            text = "two singlet ground states"
        else:
            text = f"excited singlet below the triplet, ratio {ratio(e):.4f}"
        print(f"  {name:56s} {text}")

    report("magnet: frustrated ring of 8, J2 = 0.5 J1", m.magnet_levels(ring_couplings(8, 1, 0.5), (1,) * 8))
    star = np.zeros((4, 4))
    star[0, 1:] = star[1:, 0] = 1
    report("magnet: unbalanced, one spin joined to three", m.magnet_levels(star, (1,) * 4))
    V, e = m.MOLECULES["pentalene"]
    report("molecule: not alternant, pentalene, U = 3 t", m.molecule_levels(m.bonds(V, e), 3.0))
    V, e = 4, [(0, 1), (0, 2), (0, 3)]
    report("molecule: unbalanced, one atom joined to three, U = 3 t", m.molecule_levels(m.bonds(V, e), 3.0))
    V, e = m.MOLECULES["benzene"]
    report("molecule: not half filled, benzene with 4 electrons", m.molecule_levels(m.bonds(V, e), 3.0, 4))
    V, e = m.MOLECULES["cyclooctatetraene"]
    report("molecule: unequal site energies, ring of 8, +-t/2",
           m.molecule_levels(m.bonds(V, e, site=[0.5, -0.5] * 4), 2.0))
    report("molecule: U = 3t, t, 3t, t ... with equal site energies",
           m.molecule_levels(m.bonds(V, e), [3.0, 1.0] * 4))
    V, e = m.MOLECULES["cyclobutadiene"]
    W = 0.6 * 4.0 * (m.bonds(V, e) != 0)
    report("molecule: neighbour repulsion 0.6 U, ring of 4, U = 4 t", m.molecule_levels(m.bonds(V, e), 4.0, W=W))
    V, e = m.MOLECULES["benzene"]
    report("molecule: attraction, benzene, U = -3 t", m.molecule_levels(m.bonds(V, e), -3.0))


if __name__ == "__main__":
    print("Part 1: the hypotheses hold, the statement must hold")
    part1()
    print("Part 2: one hypothesis dropped, the statement must fail")
    part2()
    print("all checks passed")
