"""Picture for sharing: ../figures/social.png (2400 x 1350), and the same picture with wider margins
for the link preview of the repository: ../figures/social_card.png (2700 x 1350).

Run:  python make_social.py

Two molecules with the same eight carbon atoms; one bond is in a different place.  The levels are
those of the Hubbard model with U = 3 t (../data/isomers.json), in units of the triplet energy.
"""
import json
import os

import numpy as np

import draw as d
import models as m
from draw import plt

HERE = os.path.dirname(os.path.abspath(__file__))

NIGHT, CARD, EDGE = "#12182A", "#1C2440", "#303B60"
WHITE, SOFT, DIM = "#FFFFFF", "#C5CBE0", "#98A1C0"
BLUE, PEARL, BOND = "#2F7DF6", "#EEF1F8", "#8E98B8"  # two colors of atoms, normal bonds
TRIPLET, SINGLET, GREEN = "#56C7F2", "#FF8A3D", "#2CC58A"


def rgb(c):
    return np.array([int(c[i:i + 2], 16) / 255 for i in (1, 3, 5)])


def background(ax, left, right, h):
    y, x = np.mgrid[0:1:180j, 0:1:320j]
    light = np.exp(-((x - 0.5) ** 2 / 0.35 + (y - 0.62) ** 2 / 0.3))[..., None]
    ax.imshow(rgb(NIGHT) * (1 - 0.55 * light) + rgb("#1B2542") * 0.55 * light, extent=(left, right, 0, h),
              origin="lower", zorder=-5, interpolation="bicubic", aspect="auto")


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


def molecule(ax, name, x, y, scale, r):
    V, edges = m.MOLECULES[name]
    pos = m.shape(name)
    p = (pos - (pos.max(0) + pos.min(0)) / 2) * scale + [x, y]
    bad = [e for e in edges if (e[0] - e[1]) % 2 == 0]
    for a, b in edges:
        if (a, b) not in bad:
            ax.plot(*zip(p[a], p[b]), color=BOND, lw=9, zorder=2, solid_capstyle="round")
    for a, b in bad:
        glow(ax, *zip(p[a], p[b]), SINGLET, 11, 1.7, z=1)
    for a in range(V):
        ball(ax, p[a], r, BLUE if a % 2 == 0 else PEARL)
    return p


def level(ax, x, y, w, kind):
    """One line for a singlet, three lines for a triplet."""
    if kind == "triplet":
        for dy in (-0.085, 0, 0.085):
            glow(ax, [x, x + w], [y + dy, y + dy], TRIPLET, 4, 0.7)
    else:
        glow(ax, [x, x + w], [y, y], SINGLET if kind == "singlet" else WHITE, 5.5, 1.0 if kind == "singlet" else 0.4)


def spins(ax, x, y, parallel):
    for k, up in ((-1, True), (1, parallel)):
        d.spin(ax, (x + 0.1 * k, y), up, 0.36, color=SOFT, lw=2.4, size=15)


def badge(ax, x, y, good):
    ax.add_patch(plt.Circle((x, y), 0.29, color=GREEN if good else SINGLET, zorder=4, lw=0))
    if good:
        ax.plot([x - 0.13, x - 0.03, x + 0.14], [y - 0.01, y - 0.11, y + 0.11], color="white", lw=5,
                zorder=5, solid_capstyle="round", solid_joinstyle="round")
    else:
        for s in (1, -1):
            ax.plot([x - 0.1, x + 0.1], [y - 0.1 * s, y + 0.1 * s], color="white", lw=5, zorder=5, solid_capstyle="round")


def picture(filename, margin):
    with open(os.path.join(HERE, "..", "data", "isomers.json")) as f:
        D = json.load(f)
    k = D["U"].index(3)
    W, H = 16, 9
    fig, ax = d.canvas(W + 2 * margin, H)
    background(ax, -margin, W + margin, H)
    ax.set_xlim(-margin, W + margin), ax.set_ylim(0, H)

    d.say(ax, 0.75, 8.22, "Which excited state comes first?", 41, weight="bold", color=WHITE)
    d.say(ax, 0.78, 7.38, "Color half of the atoms blue and half white. Can every bond join blue to white?", 20.5, color=SOFT)

    ground, unit = 3.14, 1.0
    for x0, name, good in ((0.7, "benzocyclobutadiene", True), (8.15, "pentalene", False)):
        ax.add_patch(d.FancyBboxPatch((x0, 1.55), 7.15, 5.3, boxstyle="round,pad=0,rounding_size=0.22",
                                      fc=CARD, ec=EDGE, lw=1.6, zorder=0))
        badge(ax, x0 + 0.62, 6.3, good)
        d.say(ax, x0 + 1.08, 6.29, "Yes" if good else "No, two blue atoms meet", 24, weight="bold", color=WHITE)
        molecule(ax, name, x0 + 2.0, 4.62, 0.93, 0.255)
        d.say(ax, x0 + 2.0, 3.24, "8 carbon atoms" if good else "same atoms, one bond moved", 16, ha="center", color=DIM)

        ratio = D[name]["levels"][k]["ratio"]
        xl, wl = x0 + 4.72, 1.08
        d.arrow(ax, (x0 + 4.0, ground - 0.12), (x0 + 4.0, 5.98), color=DIM, lw=1.8, size=16)
        d.say(ax, x0 + 3.84, 5.6, "energy", 13.5, color=DIM, ha="center", rotation=90)
        for kind, e in (("ground", 0), ("triplet", 1), ("singlet", ratio)):
            y = ground + unit * e
            level(ax, xl, y, wl, kind)
            d.say(ax, xl + wl + 0.2, y, {"ground": "ground"}.get(kind, kind), 17.5, color=SOFT if kind == "ground" else WHITE,
                  weight="normal" if kind == "ground" else "bold")
            if kind != "ground":
                spins(ax, xl - 0.36, y, kind == "triplet")

        # the answer, with the symbol of the state
        kind = "triplet" if good else "singlet"
        level(ax, x0 + 0.42, 2.39, 0.4, kind)
        d.say(ax, x0 + 1.08, 2.38, "The triplet always comes first" if good else "The singlet can come first", 22.5,
              weight="bold", color=WHITE)
        d.say(ax, x0 + 1.09, 1.93, "whatever the size, the shape and the bond strengths" if good
              else "the order that OLED research is looking for", 15.5, color=SOFT)

    ax.plot([0.8, 0.9, 1.07], [1.03, 0.93, 1.15], color=GREEN, lw=5, solid_capstyle="round", solid_joinstyle="round")
    d.say(ax, 1.3, 1.04, "Proved in standard models of molecules and magnets, machine-checked in Lean 4", 20.5, weight="bold", color=GREEN)
    d.say(ax, 0.78, 0.46, "Half-filled Hubbard model and unfrustrated Heisenberg antiferromagnets. Levels: Hubbard model, U = 3t, triplet = 1.", 13.5, color=DIM)
    d.say(ax, 15.27, 0.46, "Sinan Gökmen, 2026", 13.5, color=DIM, ha="right")

    fig.savefig(os.path.join(HERE, "..", "figures", filename + ".png"), dpi=150, facecolor=NIGHT)
    plt.close(fig)
    print(filename)


if __name__ == "__main__":
    picture("social", 0)
    picture("social_card", 1)
