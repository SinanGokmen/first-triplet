"""Pictures for the front page and for sharing, in ../figures.

Run:  python make_pictures.py                 all pictures
      python make_pictures.py magnets zeros   selected pictures

social       two molecules with the same eight carbon atoms; one bond is in a different place
social_card  the same picture with wider margins, for the link preview of the repository
magnets      the same rule for magnets
oled         why the order of the two states matters
zeros        the idea of the proof

Levels are computed, not drawn by hand: molecules from the Hubbard model with U = 3 t
(../data/isomers.json), magnets from the Heisenberg model.  Only `oled` is a sketch.
"""
import json
import os
import sys

import numpy as np

import draw as d
import models as m
from check_theorem import ratio, ring_couplings
from draw import plt
from make_figures import ring_states, slices

HERE = os.path.dirname(os.path.abspath(__file__))

NIGHT, CARD, EDGE = "#12182A", "#1C2440", "#303B60"
WHITE, SOFT, DIM = "#FFFFFF", "#C5CBE0", "#98A1C0"
BLUE, PEARL, BOND = "#2F7DF6", "#EEF1F8", "#8E98B8"  # two colors of atoms, normal bonds
TRIPLET, SINGLET, GREEN, LIGHT = "#56C7F2", "#FF8A3D", "#2CC58A", "#FFD84D"
W, TOP = 16, 9


# --------------------------------------------------------------------------------------- pieces
def rgb(c):
    return np.array([int(c[i:i + 2], 16) / 255 for i in (1, 3, 5)])


def page(bottom=0.0, margin=0.0):
    """A dark page that is W + 2 margin wide and reaches from y = bottom to y = TOP."""
    fig, ax = d.canvas(W + 2 * margin, TOP - bottom)
    y, x = np.mgrid[0:1:180j, 0:1:320j]
    light = 0.55 * np.exp(-((x - 0.5) ** 2 / 0.35 + (y - 0.62) ** 2 / 0.3))[..., None]
    ax.imshow(rgb(NIGHT) * (1 - light) + rgb("#1B2542") * light, extent=(-margin, W + margin, bottom, TOP),
              origin="lower", zorder=-5, interpolation="bicubic", aspect="auto")
    ax.set_xlim(-margin, W + margin), ax.set_ylim(bottom, TOP)
    return fig, ax


def heading(ax, title, text):
    d.say(ax, 0.75, 8.22, title, 41, weight="bold", color=WHITE)
    d.say(ax, 0.78, 7.38, text, 20.5, color=SOFT)


def card(ax, x, w=7.15, y=1.55, h=5.3):
    ax.add_patch(d.FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=0.22", fc=CARD, ec=EDGE,
                                  lw=1.6, zorder=0))


def ball(ax, p, r, color, z=6):
    """A shaded sphere."""
    n = 260
    y, x = np.mgrid[-1:1:n * 1j, -1:1:n * 1j]
    s = np.sqrt(x ** 2 + y ** 2)
    nz = np.sqrt(np.clip(1 - s ** 2, 0, 1))
    lamp = np.array([-0.45, 0.6, 0.66]) / np.linalg.norm([-0.45, 0.6, 0.66])
    diffuse = np.clip(x * lamp[0] + y * lamp[1] + nz * lamp[2], 0, 1)
    shine = np.clip(2 * diffuse * nz - lamp[2], 0, 1) ** 22
    c = rgb(color) * (0.42 + 0.68 * diffuse)[..., None] + 0.75 * shine[..., None]
    alpha = np.clip((1 - s) * n / 2 / 1.5, 0, 1)
    ax.imshow(np.dstack([np.clip(c, 0, 1), alpha]), extent=(p[0] - r, p[0] + r, p[1] - r, p[1] + r),
              origin="lower", zorder=z, interpolation="bilinear", aspect="auto")


def glow(ax, x, y, color, lw, strength=1.0, z=3):
    for k in np.linspace(1.2, 5.5, 24):
        ax.plot(x, y, color=color, lw=lw * k, alpha=0.021 * strength, zorder=z, solid_capstyle="round")
    ax.plot(x, y, color=color, lw=lw, zorder=z + 0.5, solid_capstyle="round")


def level(ax, x, y, w, kind):
    """One line for a singlet, three lines for a triplet."""
    if kind == "triplet":
        for dy in (-0.085, 0, 0.085):
            glow(ax, [x, x + w], [y + dy, y + dy], TRIPLET, 4, 0.7)
    else:
        first = kind == "singlet"
        glow(ax, [x, x + w], [y, y], SINGLET if first else WHITE, 5.5, 1.0 if first else 0.4)


def badge(ax, x, y, good, r=0.29):
    ax.add_patch(plt.Circle((x, y), r, color=GREEN if good else SINGLET, zorder=4, lw=0))
    k, style = r / 0.29, dict(color="white", lw=5 * r / 0.29, zorder=5, solid_capstyle="round", solid_joinstyle="round")
    if good:
        ax.plot([x - 0.13 * k, x - 0.03 * k, x + 0.14 * k], [y - 0.01 * k, y - 0.11 * k, y + 0.11 * k], **style)
    else:
        for s in (1, -1):
            ax.plot([x - 0.1 * k, x + 0.1 * k], [y - 0.1 * s * k, y + 0.1 * s * k], **style)


def question(ax, x0, good, text):
    badge(ax, x0 + 0.62, 6.3, good)
    d.say(ax, x0 + 1.08, 6.29, text, 24, weight="bold", color=WHITE)


def answer(ax, x0, kind, text, small):
    level(ax, x0 + 0.42, 2.39, 0.4, kind)
    d.say(ax, x0 + 1.08, 2.38, text, 22.5, weight="bold", color=WHITE)
    d.say(ax, x0 + 1.09, 1.93, small, 15.5, color=SOFT)


def ladder(ax, x0, r):
    """Ground state, lowest triplet (energy 1) and excited singlet (energy r)."""
    ground, x, w = 3.14, x0 + 4.72, 1.08
    d.arrow(ax, (x0 + 4.0, ground - 0.12), (x0 + 4.0, 5.98), color=DIM, lw=1.8, size=16)
    d.say(ax, x0 + 3.84, 5.6, "energy", 13.5, color=DIM, ha="center", rotation=90)
    for kind, e in (("ground", 0), ("triplet", 1), ("singlet", r)):
        y, state = ground + e, kind != "ground"
        level(ax, x, y, w, kind)
        d.say(ax, x + w + 0.2, y, kind, 17.5, color=WHITE if state else SOFT, weight="bold" if state else "normal")
        if state:
            for k, up in ((-1, True), (1, kind == "triplet")):
                d.spin(ax, (x - 0.36 + 0.1 * k, y), up, 0.36, color=SOFT, lw=2.4, size=15)


def footer(ax, y, text, right=None):
    d.say(ax, 0.78, y, text, 13.5, color=DIM)
    if right:
        d.say(ax, 15.27, y, right, 13.5, color=DIM, ha="right")


def check_line(ax, y, text, size=20.5):
    ax.plot([0.8, 0.9, 1.07], [y - 0.01, y - 0.11, y + 0.11], color=GREEN, lw=5, solid_capstyle="round",
            solid_joinstyle="round")
    d.say(ax, 1.3, y, text, size, weight="bold", color=GREEN)


# -------------------------------------------------------------------------------------- pictures
def molecule(ax, name, x, y, scale, r):
    V, edges = m.MOLECULES[name]
    pos = m.shape(name)
    p = (pos - (pos.max(0) + pos.min(0)) / 2) * scale + [x, y]
    for a, b in edges:
        if (a - b) % 2:
            ax.plot(*zip(p[a], p[b]), color=BOND, lw=9, zorder=2, solid_capstyle="round")
        else:
            glow(ax, *zip(p[a], p[b]), SINGLET, 11, 1.7, z=1)
    for a in range(V):
        ball(ax, p[a], r, BLUE if a % 2 == 0 else PEARL)


def social(margin=0.0):
    with open(os.path.join(HERE, "..", "data", "isomers.json")) as f:
        D = json.load(f)
    k = D["U"].index(3)
    fig, ax = page(margin=margin)
    heading(ax, "Which excited state comes first?",
            "Color half of the atoms blue and half white. Can every bond join blue to white?")
    for x0, name, good in ((0.7, "benzocyclobutadiene", True), (8.15, "pentalene", False)):
        card(ax, x0)
        question(ax, x0, good, "Yes" if good else "No, two blue atoms meet")
        molecule(ax, name, x0 + 2.0, 4.62, 0.93, 0.255)
        d.say(ax, x0 + 2.0, 3.24, "8 carbon atoms" if good else "same atoms, one bond moved", 16, ha="center", color=DIM)
        ladder(ax, x0, D[name]["levels"][k]["ratio"])
    answer(ax, 0.7, "triplet", "The triplet always comes first", "whatever the size, the shape and the bond strengths")
    answer(ax, 8.15, "singlet", "The singlet can come first", "the order that OLED research is looking for")
    check_line(ax, 1.04, "Proved in standard models of molecules and magnets, machine-checked in Lean 4")
    footer(ax, 0.46, "Half-filled Hubbard model and unfrustrated Heisenberg antiferromagnets. Levels: Hubbard model, "
           "U = 3t, triplet = 1.", "Sinan Gökmen, 2026")
    return fig


def social_card():
    return social(1.0)


def magnets():
    n, extra = 8, 0.4
    fig, ax = page(0.75)
    heading(ax, "Magnets obey the same rule",
            "Turn half of the spins up and half down. Can every bond join up to down?")
    for x0, good in ((0.7, True), (8.15, False)):
        card(ax, x0)
        question(ax, x0, good, "Yes" if good else "No, equal spins meet")
        p = d.polygon_ring(n, x0 + 2.0, 4.66, 1.13, turn=112.5)
        for i in range(n):
            ax.plot(*zip(p[i], p[(i + 1) % n]), color=BOND, lw=8, zorder=2, solid_capstyle="round")
            if not good:
                glow(ax, *zip(p[i], p[(i + 2) % n]), SINGLET, 4, 0.8, z=1)
        for i in range(n):
            up = i % 2 == 0
            ball(ax, p[i], 0.27, BLUE if up else PEARL)
            tip = 0.18 if up else -0.18
            d.arrow(ax, (p[i][0], p[i][1] - tip), (p[i][0], p[i][1] + tip), color=WHITE if up else NIGHT, lw=3.4, size=19, z=9)
        d.say(ax, x0 + 2.0, 3.12, "8 spins in a ring" if good else "second neighbors joined too", 16, ha="center", color=DIM)
        ladder(ax, x0, float(ratio(m.magnet_levels(ring_couplings(n, 1.0, 0 if good else extra), (1,) * n))))
    answer(ax, 0.7, "triplet", "The triplet always comes first", "any number of atoms, any lattice, spins of any size")
    answer(ax, 8.15, "singlet", "The singlet can come first", "physicists call such a magnet frustrated")
    footer(ax, 1.13, f"Levels: Heisenberg model with spins 1/2, triplet = 1. Right: second-neighbor coupling {extra} J.")
    return fig


def wave(ax, x, y1, y0, color=LIGHT, lw=4.0):
    """Light: a wavy arrow from y1 down to y0."""
    s = np.linspace(0, 1, 300)
    y = y1 + (y0 + 0.2 - y1) * s
    shape = 0.075 * np.sin(2 * np.pi * s * 4.5) * np.clip(np.minimum(s, 1 - s) * 8, 0, 1)
    glow(ax, x + shape, y, color, lw, 1.1, z=4)
    d.arrow(ax, (x, y0 + 0.24), (x, y0 + 0.02), color=color, lw=lw, size=24, z=6)


def oled():
    fig, ax = page(0.75)
    heading(ax, "Why the order matters: OLED light",
            "Electric current makes three triplets for every singlet. Only the singlet shines.")
    for x0, usual in ((0.7, True), (8.15, False)):
        card(ax, x0)
        d.say(ax, x0 + 0.42, 6.29, "Usual order: triplet below" if usual else "Reversed order: singlet below", 24,
              weight="bold", color=WHITE)
        ground, high, low = 3.1, 5.35, 4.55
        ys, yt = (high, low) if usual else (low, high)
        a, b, w = x0 + 0.75, x0 + 4.3, 1.9  # columns of the singlet and of the triplet
        level(ax, a, ground, b + w - a, "ground")
        level(ax, a, ys, w, "singlet"), level(ax, b, yt, w, "triplet")
        d.say(ax, a + w / 2, ys + 0.42, "singlet", 17.5, weight="bold", color=WHITE, ha="center")
        d.say(ax, b + w / 2, yt + 0.42, "triplets", 17.5, weight="bold", color=WHITE, ha="center")
        for k in (-1, 0, 1):
            ball(ax, (b + w / 2 + 0.55 * k, yt), 0.17, TRIPLET, z=8)
        ball(ax, (a + w / 2, ys), 0.17, SINGLET, z=8)
        if usual:
            wave(ax, a + w / 2, ys - 0.22, ground)
            d.say(ax, a + w / 2 + 0.3, (ys + ground) / 2, "light", 17.5, color=LIGHT, weight="bold")
            ax.plot([b + w / 2] * 2, [yt - 0.3, ground + 0.12], color=DIM, lw=2.5, ls=(0, (2, 2.2)), zorder=3)
            badge(ax, b + w / 2, (yt + ground) / 2 - 0.03, False, 0.2)
            d.say(ax, b + w / 2 + 0.38, (yt + ground) / 2 - 0.03, "dark", 17.5, color=SOFT, weight="bold")
        else:
            for k in (-1.5, -0.5, 0.5, 1.5):
                wave(ax, a + w / 2 + 0.42 * k, ys - 0.24, ground)
            d.arrow(ax, (b - 0.12, yt - 0.02), (a + w + 0.16, ys + 0.06), color=TRIPLET, lw=4, size=26, bend=0.28, z=5)
            d.say(ax, b + 0.05, 4.62, "triplets fall in", 16, color=SOFT)
            d.say(ax, a + w + 0.22, 3.78, "light", 17.5, color=LIGHT, weight="bold")
    answer(ax, 0.7, "triplet", "3 of 4 excitations stay dark", "the only order that the two-color rule allows")
    answer(ax, 8.15, "singlet", "All 4 can shine", "only a molecule that breaks the rule can do this")
    footer(ax, 1.13, "A sketch. Heavy atoms or heat can also rescue triplets. The rule is proved in the half-filled Hubbard model.")
    return fig


def zeros():
    n, count, eps = 10, 14, 0.3
    G, T, X, flips = ring_states(n, 0.0)
    fig, ax = page(0.35)
    heading(ax, "Why it is true: follow the zeros",
            "Write a state as a polynomial. Cooling can never push one of its zeros into the disc.")
    t = np.linspace(0, 2 * np.pi, 400)
    panels = [("ground state", G, "all zeros on the circle", None),
              ("add a little triplet", G + eps * T, "all move out: allowed", True),
              ("add a little singlet", G + 1j * eps * X, "some move in: forbidden", False)]
    for x0, (title, psi, note, good) in zip((0.7, 5.65, 10.6), panels):
        w, R, cy = 4.7, 1.38, 4.28
        cx = x0 + w / 2
        card(ax, x0, w)
        d.say(ax, cx, 6.38, title, 21, weight="bold", color=WHITE, ha="center")
        ax.fill(cx + R * np.cos(t), cy + R * np.sin(t), color="#263156", lw=0, zorder=1)
        ax.plot(cx + R * np.cos(t), cy + R * np.sin(t), color=DIM, lw=1.6, zorder=2)
        z = slices(psi, flips, count, 1)
        inside = abs(z) < 1 - 1e-6
        for sel, color in ((~inside, TRIPLET), (inside, SINGLET)):
            x, y = cx + R * z[sel].real, cy + R * z[sel].imag
            for size, alpha in ((19, 0.05), (14.5, 0.09), (11, 0.16)):
                ax.plot(x, y, "o", color=color, ms=size, alpha=alpha, mew=0, zorder=3)
            ax.plot(x, y, "o", color=color, ms=6.8, mec=NIGHT, mew=0.5, zorder=4)
        if good is None:
            d.say(ax, cx, cy, "no zeros\nin the disc", 16, color=SOFT, ha="center")
            d.say(ax, cx, 2.0, note, 17.5, color=SOFT, ha="center")
        else:
            badge(ax, x0 + 0.52, 2.0, good, 0.2)
            d.say(ax, x0 + 0.86, 2.0, note, 17.5, color=WHITE, weight="bold")
    check_line(ax, 1.05, "So the excited singlet must fade first: its energy cannot be lower than the triplet's", 19)
    footer(ax, 0.62, "Computed for a ring of ten spins 1/2. For molecules the polynomial is replaced by overlaps with pair states.")
    return fig


PICTURES = {f.__name__: f for f in (social, social_card, magnets, oled, zeros)}

if __name__ == "__main__":
    for name in sys.argv[1:] or PICTURES:
        fig = PICTURES[name]()
        fig.savefig(os.path.join(HERE, "..", "figures", name + ".png"), dpi=150, facecolor=NIGHT)
        plt.close(fig)
        print(name, flush=True)
