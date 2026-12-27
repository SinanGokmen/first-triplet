"""All figures of the paper and of the front page.

Run:  python make_figures.py              all figures
      python make_figures.py isomers      selected figures

Each figure is written to ../figures as PDF (paper) and PNG (front page).  The numbers come from
../data (make_data.py); the zeros of `proof` are computed here, which takes a second.
"""
import json
import os
import sys

import numpy as np

import draw as d
import models as m
from check_theorem import ring_couplings
from draw import BLUE, FAINT, INK, MUTE, ORANGE, PALE_BLUE, PALE_ORANGE, plt, say

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "figures")


def data(name):
    with open(os.path.join(HERE, "..", "data", name + ".json")) as f:
        return json.load(f)


# ---------------------------------------------------------------------------------------------
def isomers():
    """Two pairs of isomers: moving one bond decides whether a singlet can come first."""
    D = data("isomers")
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.1))
    fig.subplots_adjust(left=0.1, right=0.985, top=0.91, bottom=0.145, wspace=0.15)
    pairs = [("naphthalene", 5, (6.0, 2.36), "azulene", 4, (6.0, 0.42), 2.7),
             ("benzocyclobutadiene", 3, (6.9, 3.08), "pentalene", 4, (6.9, 0.4), 3.5)]
    for ax, (good, kg, at_good, bad, kb, at_bad, top) in zip(axes, pairs):
        ax.axhspan(0, 1, color=PALE_ORANGE, lw=0, zorder=0)
        ax.axhline(1, color=ORANGE, lw=1.1, zorder=1)
        ax.set_xlim(0, 8.25), ax.set_ylim(0, top)
        for name, k, (x, y), colour, marker in ((good, kg, at_good, BLUE, "o"), (bad, kb, at_bad, ORANGE, "s")):
            ax.plot(D["U"], [e["ratio"] for e in D[name]["levels"]], color=colour, lw=2, marker=marker,
                    ms=4.4, mec="white", mew=0.6, zorder=3)
            V, e = m.MOLECULES[name]
            inset(fig, ax, x, y, V, e, m.fused(V, k))
            ax.plot([x - 1.3], [y], marker=marker, color=colour, ms=5.5, mec="white", mew=0.6)
            ax.text(x - 1.52, y, name, va="center", ha="right", fontsize=8.5)
        ax.set_xlabel("repulsion  U / t")
        ax.set_title(f"{D[good]['atoms']} carbon atoms")
    axes[0].text(0.15, 2.6, "triplet first", fontsize=8, color=BLUE, va="top", weight="bold")
    axes[0].text(0.15, 0.08, "singlet first", fontsize=8, color=ORANGE, va="bottom", weight="bold")
    axes[0].set_ylabel("first excited singlet / lowest triplet\n(energies above the ground state)")
    return fig


def inset(fig, ax, x, y, V, edges, pos, scale=0.17, r=0.035):
    """Draw a molecule with its true shape at the data point (x, y)."""
    w, h = fig.get_size_inches()
    px, py = fig.transFigure.inverted().transform(ax.transData.transform((x, y)))
    size = 1.0
    sub = fig.add_axes([px - size / 2 / w, py - size / 2 / h, size / w, size / h])
    sub.set_xlim(0, size), sub.set_ylim(0, size), sub.axis("off")
    d.molecule(sub, V, edges, pos, size / 2, size / 2, scale, r=r, lw=1.05)


# ---------------------------------------------------------------------------------------------
def hypotheses():
    """Give up one hypothesis gradually: the ratio falls below one."""
    D = data("hypotheses")
    panels = [
        ("frustration", "Frustration", "second-neighbor coupling  J′ / J", "ring of 12 spins 1/2"),
        ("alternancy", "A bond inside one class", "strength of the cross bond  t′ / t", "ring of 8 atoms → pentalene"),
        ("site_energy", "Unequal atoms", "difference of the site energies  d / t", "ring of 8 atoms, U = 2t"),
        ("neighbour_repulsion", "Repulsion between neighbors", "strength  V / U", "ring of 4 atoms, U = 4t")]
    fig, axes = plt.subplots(2, 2, figsize=(7.0, 4.1))
    fig.subplots_adjust(left=0.07, right=0.98, top=0.94, bottom=0.1, wspace=0.13, hspace=0.55)
    for ax, (key, title, xlabel, system) in zip(axes.ravel(), panels):
        x, y = np.array(D[key]["x"]), np.array(D[key]["ratio"])
        ax.axhspan(0, 1, color=PALE_ORANGE, lw=0, zorder=0)
        ax.axhline(1, color=ORANGE, lw=1.1, zorder=1)
        ax.plot(x, y, color=INK, lw=1.8, zorder=3)
        inside = x <= 1e-9
        ax.plot(x[inside], y[inside], color=BLUE, lw=3, zorder=4, solid_capstyle="round")
        ax.plot(x[inside][-1:], y[inside][-1:], "o", color=BLUE, ms=7, mec="white", mew=1, zorder=5, clip_on=False)
        cut = np.flatnonzero((y[:-1] >= 1) & (y[1:] < 1))[0]
        xc = x[cut] + (y[cut] - 1) / (y[cut] - y[cut + 1]) * (x[cut + 1] - x[cut])
        ax.plot([xc], [1], "o", color=ORANGE, ms=5.5, mec="white", mew=0.9, zorder=5)
        ax.annotate(f"{xc:.2f}", (xc, 1), xytext=(5, 5), textcoords="offset points", fontsize=8)
        ax.set_title(title), ax.set_xlabel(xlabel)
        ax.set_xlim(x[0] - (0 if x[0] < 0 else 0.02 * x[-1]), x[-1]), ax.set_ylim(0, 3.9 if y.max() > 3 else 3.05)
        ax.text(0.985, 0.95, system, transform=ax.transAxes, ha="right", va="top", fontsize=8, color=MUTE)
    axes[0, 0].text(-0.385, 1.62, "theorem\napplies", color=BLUE, fontsize=8, weight="bold", va="center")
    axes[0, 1].text(0.035, 2.52, "theorem applies", color=BLUE, fontsize=8, weight="bold", va="center")
    axes[0, 0].text(-0.385, 0.1, "singlet first", color=ORANGE, fontsize=8, weight="bold", va="bottom")
    for a in axes[:, 0]:
        a.set_ylabel("excited singlet / triplet")
    return fig


# ---------------------------------------------------------------------------------------------
def ppp():
    """Lowest triplet and first excited singlet with long-range repulsion (PPP model)."""
    D = data("ppp")
    good = sorted((k for k in D if D[k]["alternant"]), key=lambda k: D[k]["T1"] - D[k]["S0"])
    bad = sorted((k for k in D if not D[k]["alternant"]), key=lambda k: D[k]["T1"] - D[k]["S0"])
    fig, ax = plt.subplots(figsize=(3.4, 3.0))
    fig.subplots_adjust(left=0.352, right=0.97, top=0.985, bottom=0.135)
    y, ticks = 0, []
    for names in (bad, good):
        for k in names:
            t, s = D[k]["T1"] - D[k]["S0"], D[k]["S1"] - D[k]["S0"]
            colour = BLUE if t < s else ORANGE
            ax.plot([t, s], [y, y], color=colour, lw=2.4, alpha=0.35, zorder=2, solid_capstyle="butt")
            for dy in (-0.17, 0, 0.17):
                ax.plot([t - 0.1, t + 0.1], [y + dy, y + dy], color=colour, lw=1.7, zorder=3)
            ax.plot([s], [y], "D", color="white", mec=colour, mew=1.6, ms=4.6, zorder=3)
            ticks.append((y, k))
            y += 1
        y += 0.6
    ax.axhline(len(bad) - 0.2, color=FAINT, lw=0.8)
    ax.set_yticks([p for p, _ in ticks]), ax.set_yticklabels([k for _, k in ticks], fontsize=7.6, color=INK)
    ax.tick_params(axis="y", length=0)
    ax.set_xlim(0, 5), ax.set_ylim(-0.6, y - 1.0), ax.set_xlabel("energy above the ground state (eV)", fontsize=8)
    top = len(bad) + 0.6 + len(good) - 1
    x0 = 2.85
    for dy in (-0.17, 0, 0.17):
        ax.plot([x0 - 0.1, x0 + 0.1], [3.9 + dy] * 2, color=MUTE, lw=1.7)
    ax.text(x0 + 0.24, 3.9, "lowest triplet", va="center", fontsize=7.6)
    ax.plot([x0], [4.75], "D", color="white", mec=MUTE, mew=1.6, ms=4.6)
    ax.text(x0 + 0.24, 4.75, "excited singlet", va="center", fontsize=7.6)
    ax.text(4.95, 1.0, "not alternant", ha="right", va="center", fontsize=7.6, color=MUTE, style="italic")
    ax.text(4.95, 5.75, "alternant", ha="right", va="center", fontsize=7.6, color=MUTE, style="italic")
    return fig


# ---------------------------------------------------------------------------------------------
def rings():
    """Rings of N equal spins."""
    D = data("rings")
    fig, ax = plt.subplots(figsize=(3.4, 2.55))
    fig.subplots_adjust(left=0.13, right=0.83, top=0.98, bottom=0.16)
    ax.set_yscale("log")
    ax.axhspan(0.6, 1, color=PALE_ORANGE, lw=0, zorder=0)
    ax.axhline(1, color=ORANGE, lw=1.1)
    names = {"1": "1/2", "2": "1", "3": "3/2", "4": "2", "5": "5/2"}
    shades = {"1": "#0B3C5D", "2": "#0072B2", "3": "#3C93C6", "4": "#74B3D8", "5": "#A3CDE6"}
    for t, rows in D.items():
        n, r = [q["N"] for q in rows], [q["ratio"] for q in rows]
        ax.plot(n, r, color=shades[t], lw=1.7, marker="o", ms=4.6, mec="white", mew=0.7, zorder=3)
        ax.annotate(f"spin {names[t]}", (n[-1], r[-1]), xytext=(6, 0), textcoords="offset points", va="center",
                    fontsize=7.5, annotation_clip=False)
    ax.set_xlim(3.5, 16.5), ax.set_ylim(0.6, 16)
    ax.set_xticks(range(4, 17, 2)), ax.set_yticks([1, 2, 5, 10]), ax.set_yticklabels(["1", "2", "5", "10"])
    ax.minorticks_off()
    ax.set_xlabel("number of spins in the ring", fontsize=8)
    ax.set_ylabel("excited singlet / lowest triplet", fontsize=8)
    ax.text(16.3, 0.775, "excluded by Theorem 1", color=ORANGE, fontsize=7.5, weight="bold", va="center", ha="right")
    return fig


# ---------------------------------------------------------------------------------------------
def slices(psi, flips, count, seed):
    """Zeros of z -> sum_S psi(S) prod_{i in S} z u_i for `count` random choices of |u_i| = 1."""
    n, rng, out = flips.shape[1], np.random.default_rng(seed), []
    for _ in range(count):
        u = np.exp(2j * np.pi * rng.random(n))
        weight = psi * np.prod(np.where(flips == 1, u, 1), axis=1)
        out.append(np.roots([weight[flips.sum(1) == k].sum() for k in range(n, -1, -1)]))
    return np.concatenate(out)


def ring_states(n, j2):
    """Ground state, lowest triplet and first excited singlet of a ring of n spins 1/2 (S_z = 0)
    in the frame in which one sublattice is turned over."""
    twos = (1,) * n
    H = m.magnet(ring_couplings(n, 1.0, j2), twos, n // 2).toarray()
    S2 = m.magnet_spin2(twos, n // 2).toarray()
    _, v = np.linalg.eigh(H + 1e-3 * S2)
    spin2 = np.einsum("ia,ij,ja->a", v, S2, v)
    down, _, _ = m.spin_states(twos, n // 2)
    neel = np.arange(n) % 2
    flips = ((1 - down) != neel).astype(int)
    v = v * ((-1.0) ** ((1 - down)[:, neel == 1].sum(1)))[:, None]
    singlets, triplets = np.flatnonzero(abs(spin2) < 1e-6), np.flatnonzero(abs(spin2 - 2) < 1e-6)
    start = flips.sum(1) == 0
    G, T, X = v[:, singlets[0]], v[:, triplets[0]], v[:, singlets[1]]
    return G * np.sign(G[start][0]), T * np.sign(T[start][0]), X, flips


def proof():
    """The zeros of a state, and why a second singlet cannot come before the triplet."""
    n, count, eps = 10, 14, 0.3
    G, T, X, flips = ring_states(n, 0.0)
    panels = [("ground state", slices(G, flips, count, 1), "all zeros on the circle"),
              ("ground state + ε · triplet", slices(G + eps * T, flips, count, 1), "all zeros move out: allowed"),
              ("ground state + iε · singlet", slices(G + 1j * eps * X, flips, count, 1), "some move in: forbidden")]
    fig, axes = plt.subplots(1, 3, figsize=(7.0, 2.8))
    fig.subplots_adjust(left=0.01, right=0.99, top=0.9, bottom=0.1, wspace=0.04)
    t = np.linspace(0, 2 * np.pi, 400)
    for ax, (title, z, note) in zip(axes, panels):
        ax.fill(np.cos(t), np.sin(t), color=d.ROOM, lw=0), ax.plot(np.cos(t), np.sin(t), color=MUTE, lw=0.9)
        inside = abs(z) < 1 - 1e-6
        ax.plot(z[~inside].real, z[~inside].imag, "o", color=BLUE, ms=4, mec="white", mew=0.4)
        ax.plot(z[inside].real, z[inside].imag, "o", color=ORANGE, ms=4, mec="white", mew=0.4)
        ax.set_aspect("equal"), ax.set_xlim(-1.32, 1.32), ax.set_ylim(-1.32, 1.32), ax.axis("off")
        ax.text(0, 1.43, title, ha="center", va="center", fontsize=8.8, weight="bold", clip_on=False)
        ax.text(0, -1.43, note, ha="center", va="center", fontsize=8.5, clip_on=False,
                color=ORANGE if inside.any() else INK)
    axes[0].text(0, 0, "no zeros\nin the disc", ha="center", va="center", fontsize=8.5, color=MUTE)
    return fig


def frustrated():
    """The same picture for a frustrated ring: the zeros leave the circle."""
    G, _, _, flips = ring_states(10, 0.0)
    G2, _, _, _ = ring_states(10, 1.0)
    fig, axes = plt.subplots(1, 2, figsize=(3.4, 1.9))
    fig.subplots_adjust(left=0.01, right=0.99, top=0.88, bottom=0.02, wspace=0.05)
    t = np.linspace(0, 2 * np.pi, 400)
    for ax, title, psi in ((axes[0], "unfrustrated  (J′ = 0)", G), (axes[1], "frustrated  (J′ = J)", G2)):
        z = slices(psi, flips, 24, 7)
        ax.fill(np.cos(t), np.sin(t), color=d.ROOM, lw=0), ax.plot(np.cos(t), np.sin(t), color=MUTE, lw=0.9)
        off = abs(abs(z) - 1) > 1e-6
        ax.plot(z[~off].real, z[~off].imag, "o", color=BLUE, ms=2.9, mec="white", mew=0.3)
        ax.plot(z[off].real, z[off].imag, "o", color=ORANGE, ms=2.9, mec="white", mew=0.3)
        ax.set_aspect("equal"), ax.set_xlim(-2, 2), ax.set_ylim(-2, 2), ax.axis("off")
        ax.set_title(title, loc="center", fontsize=8)
    return fig


# ---------------------------------------------------------------------------------------------
def magnet_ring(ax, x, y, R, n=8, size=1.0):
    """Black and white atoms on a ring; black spins point up, white spins point down."""
    p = d.polygon_ring(n, x, y, R, 90 + 180 / n)
    for i in range(n):
        d.bond(ax, p[i], p[(i + 1) % n], INK, 1.5 * size)
    for i in range(n):
        dark = i % 2 == 0
        d.atom(ax, p[i], dark, 0.105 * size, lw=1.1 * size)
        q = np.array([x, y]) + (p[i] - [x, y]) * (1 + 0.27 * size / R)
        d.spin(ax, q, dark, 0.27 * size, BLUE, 1.7 * size, 8.5 * size)


def ladder(ax, x, y, w, size=1.0):
    """Ground state, the empty gap, the triplet and the levels above it."""
    f = 8.6 * size
    y0, y1 = y, y + 1.12 * size
    d.card(ax, x, y0 + 0.07 * size, w, y1 - y0 - 0.17 * size, PALE_BLUE, 0.04 * size)
    d.level(ax, x, y0, w, False, INK, 2.4 * size)
    d.level(ax, x, y1, w, True, BLUE, 2.4 * size, 0.045 * size)
    say(ax, x + w / 2, (y0 + y1) / 2, "proved:\nno level in here", f, ha="center", color=BLUE, weight="bold")
    for k, (h, tr) in enumerate(((0.42, False), (0.62, True), (0.72, False), (0.90, True), (0.98, False))):
        d.level(ax, x, y1 + h * size, w, tr, FAINT, 1.5 * size, 0.028 * size)
    tx = x + w + 0.12 * size
    say(ax, tx, y0, "ground state:\na singlet (one line)", f)
    say(ax, tx, y1, "first excited state:\na triplet (three lines)", f)
    say(ax, tx, y1 + 0.70 * size, "all other levels,\nincluding singlets", f, color=MUTE)


def overview():
    fig, ax = d.canvas(6.6, 2.75)
    for x, w in ((0.05, 1.85), (2.0, 1.85), (3.95, 2.6)):
        d.card(ax, x, 0.05, w, 2.65)
    for x, t in ((0.975, "a magnet"), (2.925, "a hydrocarbon"), (5.25, "their energy levels")):
        say(ax, x, 2.5, t, 9.8, ha="center", weight="bold")
    magnet_ring(ax, 0.975, 1.5, 0.5, size=0.82)
    V, e = m.MOLECULES["naphthalene"]
    d.molecule(ax, V, e, m.fused(V, 5), 2.925, 1.5, 0.41, r=0.075, lw=1.6)
    say(ax, 0.975, 0.42, "neighboring spins\nfavor opposite directions", 8.2, ha="center")
    say(ax, 2.925, 0.42, "every bond joins a black\nto a white carbon atom", 8.2, ha="center")
    ladder(ax, 4.08, 0.42, 1.07, 0.92)
    return fig


def cover():
    """Front page and link preview, 16:9."""
    fig, ax = d.canvas(12.8, 7.2)
    say(ax, 0.55, 6.62, "Why the first excited state is a triplet", 31, weight="bold")
    say(ax, 0.57, 5.98, "A theorem for magnets and molecules whose atoms split into two equal classes", 17.5, color=MUTE)
    for x, w in ((0.5, 3.55), (4.25, 3.55), (8.0, 4.3)):
        d.card(ax, x, 1.45, w, 4.1, r=0.14)
    for x, t in ((2.275, "a magnet"), (6.025, "a hydrocarbon"), (10.15, "their energy levels")):
        say(ax, x, 5.2, t, 18, ha="center", weight="bold")
    magnet_ring(ax, 2.275, 3.62, 0.82, size=1.33)
    V, e = m.MOLECULES["naphthalene"]
    d.molecule(ax, V, e, m.fused(V, 5), 6.025, 3.62, 0.74, r=0.135, lw=2.8)
    say(ax, 2.275, 1.95, "neighboring spins\nfavor opposite directions", 14, ha="center")
    say(ax, 6.025, 1.95, "every bond joins a black\nto a white carbon atom", 14, ha="center")
    ladder(ax, 8.25, 1.95, 1.72, 1.42)
    say(ax, 0.57, 0.82, "Every step of the proof is checked by a computer (Lean 4).", 16, weight="bold")
    say(ax, 0.57, 0.40, "A magnet or molecule in which a singlet comes first must break one of the assumptions.", 14.5, color=MUTE)
    return fig


def proof_map():
    """How the proof is put together."""
    fig, ax = d.canvas(6.6, 3.75)

    def box(x, y, w, h, title, text, colour=d.ROOM, bold=INK):
        d.card(ax, x, y, w, h, colour, 0.07)
        say(ax, x + 0.1, y + h - 0.17, title, 8.6, weight="bold", color=bold)
        say(ax, x + 0.1, y + (h - 0.27) / 2, text, 7.9)

    L, R, W = 0.05, 3.7, 2.85
    say(ax, L + W / 2, 3.62, "magnets", 9.6, ha="center", weight="bold")
    say(ax, R + W / 2, 3.62, "molecules", 9.6, ha="center", weight="bold")
    box(L, 2.72, W, 0.76, "states as polynomials", "one variable for each spin that is\nturned over; no zeros in the unit disc")
    box(R, 2.72, W, 0.76, "states as overlaps", "with Gaussian states of electron–hole\npairs; the overlap never vanishes")
    box(L, 1.72, W, 0.76, "every bond keeps this", "two inequalities for polynomials\nin two variables")
    box(R, 1.72, W, 0.76, "hopping and repulsion keep this", "Gaussian states stay Gaussian; the same\ninequality in two variables")
    box(1.45, 0.80, 3.7, 0.68, "second level theorem", "at most one level lies below the states that are\nodd when all spins are turned over", PALE_BLUE, BLUE)
    box(L, 0.05, W, 0.5, "odd states", "Lieb and Mattis: triplet lowest")
    box(R, 0.05, W, 0.5, "odd states", "Lieb: reflection positivity")
    for x in (L + W / 2, R + W / 2):
        d.arrow(ax, (x, 2.70), (x, 2.50))
    d.arrow(ax, (L + W / 2 + 0.35, 1.70), (2.35, 1.50)), d.arrow(ax, (R + W / 2 - 0.35, 1.70), (4.25, 1.50))
    d.arrow(ax, (2.35, 0.57), (2.35, 0.78)), d.arrow(ax, (4.25, 0.57), (4.25, 0.78))
    return fig


# ---------------------------------------------------------------------------------------------
FIGURES = {"overview": overview, "isomers": isomers, "hypotheses": hypotheses, "rings": rings, "ppp": ppp, "proof": proof,
           "frustrated": frustrated, "proof_map": proof_map, "cover": cover}

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for name in sys.argv[1:] or FIGURES:
        fig = FIGURES[name]()
        fig.savefig(os.path.join(OUT, name + ".pdf"))
        fig.savefig(os.path.join(OUT, name + ".png"), dpi=125 if name == "cover" else 260)
        plt.close(fig)
        print(name)
