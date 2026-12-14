# Exact even cycle lengths under edge expansion

**Nostos** · Lean 4.24.0 · [Paper-to-Lean correspondence](correspondence.md)

The library proves that every even integer in a specified interval occurs as the length of a simple cycle. The constants $C,c>0$ and the order threshold depend only on the fixed parameters in the chosen row.

In all four rows $G$ is a sufficiently large finite simple 2-connected graph of order $n$, with minimum degree at least three. At least $\eta n$ distinct vertices lie on cycles of length at most $m_0$, where $\eta>0$ and $m_0$ are fixed. Logarithms are natural.

| Result | Additional hypotheses | Interval |
| --- | --- | --- |
| Theorem A, constant | Maximum degree at most $D$, edge expansion at least $h$ | $[C\log n,c\sqrt n]$ |
| Theorem A, logarithmic | Maximum degree at most $D$, edge expansion at size $k$ at least $\kappa(\log(2k))^{-a}$ | $[C(\log(2n))^{2a+1},c\sqrt n]$ |
| Theorem A, power | Maximum degree at most $D$, edge expansion at size $k$ at least $\kappa k^{-1/d}$ | $[Cn^{2/d},c\sqrt n]$ |
| Theorem B | Degree moment of order $1+\alpha$ at most $A$, conductance at least $\phi$ | $[C\log n,cH]$ |

* Edge expansion at size $k$ means the minimum number of edges leaving a set of size $k$, divided by $k$, for $1\le k\le n/2$. Here $D$ is fixed, $h,\kappa>0$, $a\ge0$ and $d>4$.
* In Theorem B, $0<\alpha\le1$, $\sum_x\deg(x)^{1+\alpha}\le An$ and every cut has at least $\phi>0$ times the smaller of its two volumes in crossing edges. Volume is the sum of degrees. With $\pi(x)=\deg(x)/\sum_y\deg(y)$ we have $H=(\sum_x\pi(x)^2)^{-1/2}$.
* **Corollary 1.1.** In each row of Theorem A the expansion and degree conditions on sufficiently large 2-connected graphs force a power-of-two cycle even without the short-cycle density assumption. The proof uses the [short-cycle packing theorem](https://doi.org/10.5281/zenodo.24635956), whose Lean proof is included here.

## Checking the proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run the following in a fresh shell.

```sh
git clone --branch v1.0.1 https://github.com/Prixkuri/exact-even-cycles-expanders.git
cd exact-even-cycles-expanders
lake exe cache get
lake build
lake env lean checks/Paper.lean
```

The first run needs network access and disk space for Lean and mathlib. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin the versions. The cache command retrieves prebuilt mathlib dependencies. The local modules are built from source.

[The audit](checks/Paper.lean) counts 250 local modules and follows the axiom dependencies of all 8,622 theorem constants in them, including private and generated ones. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also prints seven selected theorem types and their individual axiom dependencies. The supporting modules may emit linter and simplification warnings.

## Source and acknowledgments

The [entry point](Erdos64.lean) imports the results above and their dependencies. The proof modules were extracted without changes from the [research archive](https://github.com/Prixkuri/Erdos-64/tree/3d7dbb25bd097990361d79d4498d298ed2d31fc8/lean). Source comments use that archive's numbering. The [proof revision](https://github.com/Prixkuri/exact-even-cycles-expanders/tree/42267e551080e1a3872ee55ca04de34c95173c22) is pinned separately from the documentation.

The proof of the packing theorem uses a formalization of the result of Liu and Montgomery on cycle lengths in graphs of large average degree. The adapted sources in [Erdos64/LiuMontgomery](Erdos64/LiuMontgomery) retain their original notices, including the attribution to Boris Alexeev and OpenAI Codex, the [upstream revision](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e) and the [Apache 2.0 license](Erdos64/LiuMontgomery/LICENSE). The toolchain versions in those upstream comments describe the originals. This project builds with Lean 4.24.0.

The author helped set the research direction, tested proposed arguments and corrected errors. OpenAI Codex was used for proof exploration, Lean formalization, manuscript drafting and review.
