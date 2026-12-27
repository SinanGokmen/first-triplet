"""Numbers behind the figures.  Every part is written to ../data/<part>.json.

Run:  python make_data.py                 all parts, about a minute
      python make_data.py isomers rings   selected parts
"""
import json
import os
import sys
import time

import numpy as np

import models as m
from check_theorem import ratio, ring_couplings

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")


def level_dict(e):
    q = None if e["Q"] is None else float(e["Q"])
    return {"S0": float(e["S"][0]), "S1": float(e["S"][1]), "T1": float(e["T"]), "Q1": q,
            "ratio": float(ratio(e))}


def isomers():
    """Pairs of isomers with and without a division of the atoms into two classes."""
    grid = [0.25, 0.5, 0.75, 1, 1.25, 1.5, 1.75, 2, 2.25, 2.5, 2.75, 3, 3.5, 4, 5, 6, 7, 8]
    out = {"U": grid}
    for name in ("naphthalene", "azulene", "benzocyclobutadiene", "pentalene"):
        V, e = m.MOLECULES[name]
        out[name] = {"alternant": m.alternant(V, e), "atoms": V,
                     "levels": [level_dict(m.molecule_levels(m.bonds(V, e), U)) for U in grid]}
    return out


def rings():
    """Heisenberg rings of N equal spins s, J = 1."""
    sizes = {1: (4, 6, 8, 10, 12, 14, 16), 2: (4, 6, 8, 10), 3: (4, 6, 8), 4: (4, 6, 8), 5: (4, 6)}
    return {str(t): [{"N": n, **level_dict(m.magnet_levels(ring_couplings(n, 1.0) / (2 if n == 2 else 1),
                                                          (t,) * n))} for n in sizes[t]]
            for t in sizes}


def hypotheses():
    """One hypothesis is given up gradually."""
    out = {}
    x = np.linspace(-0.4, 0.6, 21)
    out["frustration"] = {"x": x.tolist(), "ratio": [
        float(ratio(m.magnet_levels(ring_couplings(12, 1.0, j2), (1,) * 12))) for j2 in x]}
    V, e = m.MOLECULES["cyclooctatetraene"]
    x = np.linspace(0, 1, 21)
    y = []
    for b in x:
        h = m.bonds(V, e)
        h[0, 4] = h[4, 0] = -b
        y.append(float(ratio(m.molecule_levels(h, 3.0))))
    out["alternancy"] = {"x": x.tolist(), "ratio": y}
    out["site_energy"] = {"x": x.tolist(), "ratio": [
        float(ratio(m.molecule_levels(m.bonds(V, e, site=[d / 2, -d / 2] * 4), 2.0))) for d in x]}
    V, e = m.MOLECULES["cyclobutadiene"]
    x = np.linspace(0, 0.65, 27)
    B = (m.bonds(V, e) != 0).astype(float)
    out["neighbour_repulsion"] = {"x": x.tolist(), "ratio": [
        float(ratio(m.molecule_levels(m.bonds(V, e), 4.0, W=4.0 * v * B))) for v in x]}
    return out


def ppp():
    """Pariser-Parr-Pople model with Ohno's repulsion: not covered by the theorem.

    t = 2.4 eV, U = 11.26 eV, all bonds 1.40 A, e^2 = 14.397 eV A.
    """
    t, U, out = 2.4, 11.26, {}
    for name, (V, edges) in m.MOLECULES.items():
        pos = 1.40 * m.shape(name)
        r = np.linalg.norm(pos[:, None] - pos[None], axis=2)
        assert all(abs(r[a, b] - 1.40) < 1e-9 for a, b in edges)
        W = U / np.sqrt(1 + (U * r / 14.397) ** 2)
        np.fill_diagonal(W, 0)
        e = m.molecule_levels(m.bonds(V, edges, t), U, W=W)
        out[name] = {"alternant": m.alternant(V, edges), **level_dict(e)}
    return out


PARTS = {"isomers": isomers, "rings": rings, "hypotheses": hypotheses, "ppp": ppp}

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for name in sys.argv[1:] or PARTS:
        start = time.time()
        data = PARTS[name]()
        with open(os.path.join(OUT, name + ".json"), "w") as f:
            json.dump(data, f, indent=1)
        print(f"{name}: {time.time() - start:.1f} s", flush=True)
