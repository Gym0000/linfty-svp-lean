# $\ell_\infty$ norm SVP in $\widetilde{O}(3^n)$: Lean 4 formalization

This repository contains a Lean 4 formalization of the two main theorems of

> Yiming Gao, $\ell_\infty$ norm SVP in $\widetilde{O}(3^n)$, [arXiv:2611.00811](https://arxiv.org/abs/2611.00811) ([PDF](paper/linfty_svp.pdf)).

The formalization proves that **fixed, concrete programs** for a randomized machine satisfy the
stated time, space and success bounds. It does not use any assumption beyond Lean's three
standard axioms.

## What is proved

| Paper theorem | Formal statements | Log-cost RAM proof | Word RAM proof |
|---|---|---|---|
| 1.1: Find one shortest vector | [Log-cost RAM](LinftySVP/Algorithm/Specification.lean#L201) / [Word RAM](LinftySVP/Layered/WordRAMSpec.lean#L59) | [theorem_1_1](LinftySVP/Layered/Assembly/FinalMain.lean#L18) | [theorem_1_1_wordRAM](LinftySVP/Layered/WordRAMFinal.lean#L309) |
| 1.2: List all shortest vectors | [Log-cost RAM](LinftySVP/Layered/Enumeration/Specification.lean#L120) / [Word RAM](LinftySVP/Layered/WordRAMSpec.lean#L77) | [allShortest](LinftySVP/Layered/Enumeration/Assembly/Final.lean#L24) | [allShortest_wordRAM](LinftySVP/Layered/WordRAMFinal.lean#L440) |

Compilation to the word RAM preserves the output distribution of each program, as shown by
[theorem_1_1_compiled](LinftySVP/Layered/WordRAMFinal.lean#L315) and
[allShortest_compiled](LinftySVP/Layered/WordRAMFinal.lean#L445).

In words, both theorems concern a randomized algorithm whose input is a nonsingular rational
basis of a full-rank lattice in $\mathbb{R}^n$:

* **Theorem 1.1:** every execution returns a nonzero lattice vector. With probability at least
  $2/3$ that vector is a shortest nonzero vector in the $\ell_\infty$ norm.
* **Theorem 1.2:** every execution returns a nonempty list of distinct nonzero lattice vectors.
  With probability at least $2/3$ the list consists exactly of all shortest nonzero vectors in the
  $\ell_\infty$ norm.
* In both theorems, every execution uses at most $C\cdot 3^n(n+S+1)^k$ time and space, where $S$ is
  the bit length of the input and $C$ and $k$ are fixed constants.

The formal statements are [`InfinitySVPSpec`](LinftySVP/Algorithm/Specification.lean#L201) and
[`AllShortestSpec`](LinftySVP/Layered/Enumeration/Specification.lean#L120). Their word-RAM versions
are in [WordRAMSpec.lean](LinftySVP/Layered/WordRAMSpec.lean), together with
`CompiledOutputLawSpec` for the compiled programs. In all of them the columns of $B$ generate the
lattice $L=B\mathbb{Z}^n$, and `IsShortestInfinity B v` means that $v$ is a nonzero vector of $L$
of minimal $\ell_\infty$ norm.

Section 9.1 of the paper tests prime candidates deterministically using AKS. The
[Lean program](LinftySVP/Layered/Main/Model.lean#L188) uses a bounded number of Miller–Rabin
rounds instead, and its [failure analysis](LinftySVP/Layered/Proofs/PrimeLoss.lean#L406)
includes the probability of accepting a composite.

## Reusable results for lattice algorithms

The preprocessing step constructs a short lattice basis using exact Euclidean SVP and slide
reduction. Banaszczyk’s transference bound controls the size of the initial sampling cube.

* **Deterministic exact Euclidean SVP via Voronoi cells.** The [Micciancio–Voulgaris algorithm](https://doi.org/10.1137/100811970)
  is deterministic and [returns a shortest vector](LinftySVP/Layered/Proofs/C5/Slide.lean#L1591) in rank $d$ with a
  [work bound](LinftySVP/Layered/Proofs/C5/Cost.lean#L3748) of $4^d\cdot\mathrm{poly}(m,d,S)$,
  where $m$ is the ambient dimension and $S$ is the input bit length. Its
  [Voronoi vector filter](LinftySVP/Layered/Proofs/C5/Voronoi.lean#L1629) implements their Theorem 3.2:
  it keeps a nonzero vector $v$ exactly when $v$ and $-v$ are the only shortest vectors in $v+2L$.
* **Slide reduction.** For [Aggarwal, Li, Nguyen and Stephens-Davidowitz’s Algorithm 2](https://arxiv.org/abs/1908.03724),
  the proof gives [termination](LinftySVP/Layered/Proofs/C5/Slide.lean#L1085) and the
  [approximation bound for the returned vector](LinftySVP/Layered/Proofs/C5/Slide.lean#L1508)
  with exact block SVP calls, slack one, and block size $k$ satisfying $2\le d-k\le k$.
* **Banaszczyk’s Euclidean transference bound.** For a full-rank rational lattice and its dual,
  the [Gaussian-tail proof](LinftySVP/Layered/Proofs/Banaszczyk/Transference.lean#L92) gives
  $\lambda_n(L)\lambda_1(L^*)\le n$, the $i=n$ case of
  [Banaszczyk’s Theorem 2.1](https://doi.org/10.1007/BF01445125).

## Machine models

* **Randomized log-cost RAM** (`FastersvpLean/CostModel/RAM.lean`). Memory is a finitely supported
  map $M\colon\mathbb{N}\to\mathbb{Z}$. An instruction is charged $1$ plus the bit lengths of its
  addresses and operands. For multiplication, division and remainder the operand charge is
  $(\ell(x)+1)(\ell(y)+1)$, where $\ell$ denotes bit length. Space is the peak over the run of
  $\sum_{a\in\mathrm{supp}(M)}(\ell(a)+\ell(M(a))+1)$.
* **Randomized word RAM** (`FastersvpLean/GDD26/WordRAM.lean`). Every instruction costs one unit of
  time, and space is the peak over the run of $w$ times the extent of the used address range. The
  word-RAM statements use word size $w=c(n+\lfloor\log_2 S\rfloor+2)=\Theta(n+\log S)$ for a fixed
  constant $c$.

The verified compiler `LinftySVP.WordRAM.Compiler.ABI` (`LinftySVP/WordRAM/`) translates log-cost
RAM programs to word-RAM programs, and its correctness theorem `ABI.spec` connects the two models.

## Building

For a full build, we recommend **128 GB of RAM**.

```sh
lake exe cache get                   # fetch the prebuilt Mathlib for the pinned revision
lake build LinftySVP FastersvpLean   # builds the specifications, the proofs and the final theorems
```

[LinftySVP.lean](LinftySVP.lean) imports the specifications and final theorems. The record of the
[clean build of 28 November 2026](verification/2026-11-28/README.md) includes the full log and the
axiom checks.

## Repository layout

| Directory | Contents |
|---|---|
| `LinftySVP/Algorithm/` | The specifications, and a structured-programming layer used to write the RAM programs |
| `LinftySVP/Layered/Main/`, `.../Assembly/` | Theorem 1.1: interface, obligations, assembly |
| `LinftySVP/Layered/Enumeration/` | Theorem 1.2: interface, program, rows, assembly |
| `LinftySVP/Layered/Impl/` | Machine-level components of the programs, with simulation proofs |
| `LinftySVP/Layered/Proofs/` | The mathematical analysis: probability, geometry, loss bounds, cardinality, costs |
| `LinftySVP/WordRAM/` | The verified compiler to the word RAM |
| `FastersvpLean/` | The two machine models, encodings and shared library code |
| other `LinftySVP/*` | Lattice, grid and geometry library modules used by the proofs |

The tree is the dependency cone of the final theorems, about 313,000 lines of Lean.

## Notes

The formalization was developed with substantial AI assistance, as described in the paper’s
AI methodology section.

## Citation

```bibtex
@misc{gao2026linfty,
  author        = {Yiming Gao},
  title         = {$\ell_\infty$ norm {SVP} in $\widetilde{O}(3^n)$},
  year          = {2026},
  eprint        = {2611.00811},
  archivePrefix = {arXiv},
  url           = {https://arxiv.org/abs/2611.00811}
}
```

## License

The Lean code in this repository is released under the [Apache License 2.0](LICENSE).

Two files adapt Apache-2.0 code from other projects and keep the original notices in their headers:

* [MillerRabin.lean](LinftySVP/Layered/Proofs/MillerRabin.lean) ports the bound on strong liars from
  Hanwen Zhu’s [miller-rabin](https://github.com/hanwenzhu/miller-rabin).
* [WeakPrimeDensity.lean](LinftySVP/Layered/Proofs/WeakPrimeDensity.lean) follows the central binomial
  estimate in Mathlib’s [proof of Bertrand’s postulate](https://github.com/leanprover-community/mathlib4/blob/625d8914199bc567cca9b91f90e8e5afafa5ae51/Mathlib/NumberTheory/Bertrand.lean)
  by Patrick Stevens and Bolton Bailey.
