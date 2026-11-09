#!/usr/bin/env python3
"""Generate the lesson figures with NumPy and Matplotlib.

Run: python3 doc/figures/generate_lesson26_27.py
Add --preview-dir /tmp/lesson-previews to also render PNG previews.
"""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
import numpy as np


BLUE = "#2563a6"
TEAL = "#137d73"
ORANGE = "#c35a20"
INK = "#243746"
MUTED = "#596b79"
GRID = "#dce4e9"
OUTPUT = Path(__file__).resolve().parent

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 12,
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.titleweight": "normal",
    "axes.titlesize": 14,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "svg.fonttype": "none",
    "svg.hashsalt": "proof-drill-lessons-26-27",
    "savefig.facecolor": "white",
})


def axes_style(ax, xlabel="x", ylabel="y"):
    ax.set_facecolor("#fbfcfd")
    ax.grid(color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    ax.spines[["top", "right"]].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color("#aebcc6")
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel, rotation=0, labelpad=13)


def point(ax, x, y, color, hollow=False):
    ax.scatter([x], [y], s=105, facecolors="white" if hollow else color,
               edgecolors=color, linewidths=2.2, zorder=6)


def note(ax, text, xy, xytext, color=INK):
    ax.annotate(text, xy=xy, xytext=xytext, color=color, fontsize=12,
                arrowprops={"arrowstyle": "->", "color": color,
                            "lw": 1.2, "shrinkB": 9},
                bbox={"facecolor": "white", "edgecolor": "none", "pad": 2},
                zorder=7)


def save(fig, name, preview_dir):
    fig.savefig(OUTPUT / f"{name}.svg", metadata={"Date": None})
    if preview_dir is not None:
        preview_dir.mkdir(parents=True, exist_ok=True)
        fig.savefig(preview_dir / f"{name}.png", dpi=150)
    plt.close(fig)


def quotient(preview_dir):
    fig, axes = plt.subplots(1, 2, figsize=(11, 5.3), sharex=True, sharey=True)
    fig.subplots_adjust(left=0.075, right=0.975, bottom=0.19, top=0.77, wspace=0.2)
    fig.suptitle("Устранимая особенность: меняется одна точка", fontsize=19, y=0.96)
    fig.text(0.5, 0.875, r"Пример при $a=1$: вне $x=1$ дробь равна $x+1$",
             ha="center", color=MUTED)
    x = np.linspace(-0.7, 2.7, 300)
    for ax in axes:
        axes_style(ax)
        ax.set(xlim=(-0.7, 2.7), ylim=(-0.35, 3.9), xticks=[0, 1, 2], yticks=[0, 1, 2, 3])
        ax.axvline(1, color=MUTED, linestyle=":", linewidth=1)
    axes[0].set_title(r"Исходная дробь $q_1$ в Lean", pad=15)
    axes[0].plot(x, x + 1, color=BLUE, lw=2.5)
    point(axes[0], 1, 2, BLUE, hollow=True)
    point(axes[0], 1, 0, ORANGE)
    note(axes[0], "Значения рядом\nстремятся к 2", (1, 2), (-0.5, 2.8), BLUE)
    note(axes[0], r"$q_1(1)=0$", (1, 0), (1.5, 0.5), ORANGE)
    axes[1].set_title(r"Продолжение $F_{1,2}(x)=x+1$", pad=15)
    axes[1].plot(x, x + 1, color=TEAL, lw=2.5)
    point(axes[1], 1, 2, TEAL)
    note(axes[1], r"$F_{1,2}(1)=2$", (1, 2), (-0.5, 2.8), TEAL)
    fig.text(0.5, 0.055,
             "Пустой кружок — точка исключена; закрашенный — значение функции.",
             ha="center", color=MUTED, fontsize=11)
    save(fig, "lesson26-removable", preview_dir)


def eventual_equality(preview_dir):
    fig, ax = plt.subplots(figsize=(11, 5.4))
    fig.subplots_adjust(left=0.085, right=0.97, bottom=0.18, top=0.75)
    fig.suptitle("Первые члены различаются, хвост совпадает", fontsize=19, y=0.96)
    fig.text(0.5, 0.865,
             r"$a=1$;  $u_n=1$ при $n<3$;  $u_n=1+1/(n+1)$ при $n\geq 3$",
             ha="center", color=MUTED)
    axes_style(ax, "n", "Значение")
    ax.yaxis.set_label_coords(0.015, 1.04)
    n = np.arange(18)
    u = np.where(n < 3, 1.0, 1 + 1 / (n + 1))
    summed = u + 1
    # Lean's real division assigns zero when the denominator is zero.
    quotient_values = np.where(n < 3, 0.0, summed)
    ax.axvspan(2.5, 17.8, color=TEAL, alpha=0.07)
    ax.axvline(2.5, color=TEAL, linestyle=":", lw=1.3)
    ax.axhline(2, color=MUTED, linestyle="--", lw=1.3)
    ax.scatter(n, summed, s=115, facecolors="white", edgecolors=BLUE,
               linewidths=2, label=r"$u_n+1$", zorder=4)
    ax.scatter(n, quotient_values, s=50, marker="x", color=ORANGE,
               linewidths=2, label=r"$q_1(u_n)$", zorder=5)
    ax.set(xlim=(-0.7, 17.8), ylim=(-0.25, 3.0), xticks=[0, 1, 2, 3, 5, 10, 15],
           yticks=[0, 1, 2])
    ax.text(9.4, 2.65, r"С $N=3$ кружок и крестик совпадают", color=TEAL,
            ha="center")
    ax.text(16.8, 1.73, r"Предел $2$", ha="right", color=MUTED)
    ax.legend(loc="upper left", frameon=True, facecolor="white", edgecolor=GRID)
    fig.text(0.5, 0.055,
             "Конечное число отличающихся членов не меняет предел последовательности.",
             ha="center", color=MUTED, fontsize=11)
    save(fig, "lesson26-eventual-equality", preview_dir)


def approach_and_image(preview_dir):
    fig, axes = plt.subplots(1, 2, figsize=(11, 5.5))
    fig.subplots_adjust(left=0.075, right=0.97, bottom=0.19, top=0.76, wspace=0.26)
    fig.suptitle("Приближение к точке и к значению функции", fontsize=19, y=0.96)
    fig.text(0.5, 0.875, r"Пример: $a=1$,  $u_n=1+1/(n+1)$,  $f(x)=x^2$",
             ha="center", color=MUTED)
    left, right = axes
    axes_style(left, "n", r"$u_n$")
    axes_style(right, "x", "y")
    left.set_title(r"$u_n\to 1$, но $u_n\ne 1$", pad=15)
    n = np.arange(25)
    left.scatter(n, 1 + 1 / (n + 1), color=BLUE, s=28, zorder=4)
    left.axhline(1, color=TEAL, linestyle="--", lw=1.5)
    left.set(xlim=(-1, 25), ylim=(0.85, 2.2), xticks=[0, 5, 10, 15, 20, 24],
             yticks=[1, 1.5, 2])
    left.text(17.5, 0.915, r"$a=1$", color=TEAL)
    left.text(7, 1.76, "Все члены выше 1;\nрасстояние до 1 убывает.", color=BLUE)
    right.set_title(r"$f(u_n)\to f(1)=1$", pad=15)
    x = np.linspace(0.65, 2.12, 300)
    right.plot(x, x**2, color=BLUE, lw=2.3)
    samples = 1 + 1 / (np.array([0, 1, 2, 4, 9, 19]) + 1)
    for value in samples[[0, 1, 3]]:
        right.plot([value, value, 0.65], [0.45, value**2, value**2],
                   color=BLUE, alpha=0.3, linestyle=":", lw=1)
    right.scatter(samples, samples**2, color=BLUE, s=40, zorder=4)
    right.set(xlim=(0.65, 2.12), ylim=(0.45, 4.5), xticks=[1, 1.5, 2],
              yticks=[1, 2, 3, 4])
    point(right, 1, 1, TEAL)
    note(right, r"$(a,f(a))=(1,1)$", (1, 1), (1.25, 0.65), TEAL)
    right.text(0.78, 3.5, r"$y=f(x)=x^2$", color=BLUE)
    fig.text(0.5, 0.055,
             "Справа отмечены несколько точек (uₙ, f(uₙ)); они приближаются к (1, 1).",
             ha="center", color=MUTED, fontsize=11)
    save(fig, "lesson27-approach", preview_dir)


def point_override(preview_dir):
    fig, axes = plt.subplots(1, 2, figsize=(11, 5.3), sharex=True, sharey=True)
    fig.subplots_adjust(left=0.075, right=0.975, bottom=0.19, top=0.76, wspace=0.2)
    fig.suptitle("Замена значения в одной точке", fontsize=19, y=0.96)
    fig.text(0.5, 0.875, r"$f(x)=x^2$,  $a=1$;  $h(x)=f(x)$ при $x\ne 1$,  $h(1)=c$",
             ha="center", color=MUTED)
    x = np.linspace(-0.6, 2.05, 300)
    for ax in axes:
        axes_style(ax)
        ax.set(xlim=(-0.6, 2.05), ylim=(-0.2, 4.4), xticks=[0, 1, 2], yticks=[0, 1, 2, 3, 4])
        ax.axvline(1, color=MUTED, linestyle=":", lw=1)
    axes[0].set_title(r"$c=2$: непрерывности нет", pad=15)
    axes[0].plot(x, x**2, color=BLUE, lw=2.5)
    point(axes[0], 1, 1, BLUE, hollow=True)
    point(axes[0], 1, 2, ORANGE)
    note(axes[0], r"$h(1)=2$", (1, 2), (-0.35, 2.75), ORANGE)
    note(axes[0], "Значения рядом\nстремятся к 1", (1, 1), (-0.45, 1.25), BLUE)
    axes[1].set_title(r"$c=f(1)=1$: непрерывность есть", pad=15)
    axes[1].plot(x, x**2, color=TEAL, lw=2.5)
    point(axes[1], 1, 1, TEAL)
    note(axes[1], r"$h(1)=f(1)=1$", (1, 1), (-0.4, 2), TEAL)
    fig.text(0.5, 0.055,
             "Для непрерывности значение в точке должно совпасть с пределом в этой точке.",
             ha="center", color=MUTED, fontsize=11)
    save(fig, "lesson27-point-override", preview_dir)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview-dir", type=Path)
    args = parser.parse_args()
    for draw in (quotient, eventual_equality, approach_and_image, point_override):
        draw(args.preview_dir)
