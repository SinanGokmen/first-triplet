"""Drawing helpers shared by the figures.

Colours   blue    the hypotheses hold
          orange  a hypothesis is broken, or the rule fails
          black and white discs are the two classes of atoms
Levels    one line is a singlet, three lines are a triplet
"""
import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch

INK, MUTE, FAINT, ROOM = "#22221F", "#5F5F5A", "#C9C9C4", "#F4F4F0"
BLUE, ORANGE = "#0072B2", "#D55E00"
PALE_BLUE, PALE_ORANGE = "#DCEBF5", "#FBE6D9"

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 8.5, "text.color": INK, "axes.labelcolor": INK,
    "axes.edgecolor": FAINT, "axes.linewidth": 0.8, "xtick.color": MUTE, "ytick.color": MUTE,
    "xtick.labelsize": 8, "ytick.labelsize": 8, "axes.spines.top": False,
    "axes.spines.right": False, "axes.titlesize": 9.5, "axes.titleweight": "bold",
    "axes.titlelocation": "left", "legend.frameon": False, "figure.facecolor": "white",
    "pdf.fonttype": 42, "svg.fonttype": "none", "mathtext.default": "regular"})


def canvas(w, h):
    """An empty page of w x h inches; one unit is one inch."""
    fig = plt.figure(figsize=(w, h))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, w), ax.set_ylim(0, h), ax.axis("off")
    return fig, ax


def say(ax, x, y, text, size=9, **k):
    return ax.text(x, y, text, fontsize=size,
                   **{"ha": "left", "va": "center", "color": INK, "linespacing": 1.35, **k})


def card(ax, x, y, w, h, color=ROOM, r=0.08):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle=f"round,pad=0,rounding_size={r}",
                                fc=color, ec="none", zorder=0))


def arrow(ax, p, q, color=MUTE, lw=1.1, size=9, style="-|>", z=2, bend=0.0):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=size, color=color, lw=lw,
                                 shrinkA=0, shrinkB=0, zorder=z,
                                 connectionstyle=f"arc3,rad={bend}"))


def bond(ax, p, q, color=INK, lw=1.6, z=2, **k):
    ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=lw, zorder=z, solid_capstyle="round", **k)


def atom(ax, p, dark, r, lw=1.2, edge=INK, z=4):
    ax.add_patch(Circle(p, r, fc=INK if dark else "white", ec=edge, lw=lw, zorder=z))


def polygon_ring(n, x, y, r, turn=90.0):
    t = np.radians(turn + 360 / n * np.arange(n))
    return np.c_[x + r * np.cos(t), y + r * np.sin(t)]


def molecule(ax, V, edges, pos, x, y, scale, r=0.055, lw=1.5):
    """Black and white atoms; a bond between two atoms of the same class is orange."""
    p = (pos - (pos.max(0) + pos.min(0)) / 2) * scale + [x, y]
    for a, b in edges:
        wrong = (a - b) % 2 == 0
        bond(ax, p[a], p[b], ORANGE if wrong else INK, lw * (2.2 if wrong else 1), z=3 if wrong else 2)
    for a in range(V):
        atom(ax, p[a], a % 2 == 0, r, lw=lw * 0.75)
    return p


def spin(ax, p, up, length, color=INK, lw=1.6, size=9):
    d = length / 2 * (1 if up else -1)
    arrow(ax, (p[0], p[1] - d), (p[0], p[1] + d), color, lw, size, z=5)


def level(ax, x, y, w, triplet=False, color=INK, lw=1.8, gap=0.045):
    for d in ((-gap, 0, gap) if triplet else (0,)):
        ax.plot([x, x + w], [y + d, y + d], color=color, lw=lw, zorder=3, solid_capstyle="butt")
