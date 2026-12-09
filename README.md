# Neural Expressivity Atlas

This project formalizes theorems about what neural networks can compute and how their expressive power depends on depth, precision, and computation time. We check published results first and build a shared library for comparing papers and proving original results.

The [interactive expressivity atlas](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/index.html) ([Markdown edition](docs/expressivity/README.md)) compares transformer and recurrent models by their assumptions, indexes the known bounds by complexity class, and tracks research gaps alongside Lean evidence.

[Formal languages](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/index.html#map=formal) · [Compare architectures on classes and state tracking](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/architectures.html) · [Browse by paper](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html) · [Global proof map](https://yurakuratov.github.io/neural-expressivity-atlas/docs/proof-map/index.html) · [Paper 01 proof map](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=01&section=map) · [Paper 13 proof map](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=13&section=map)

## Public atlas and library

[Explore tasks and architectures](https://yurakuratov.github.io/neural-expressivity-atlas/) · [Contribute a paper, setup, or proof](CONTRIBUTING.md).

Run `python3 scripts/check_lean.py` to build the pinned library, check registered axioms, and compile a separate Lake client. Run `python3 scripts/build_site.py --serve` to validate the audited sources, build the Pages artifact, and preview it at http://127.0.0.1:8000. The site build uses Python 3.10+, curl, and Node 20+. Its initial run downloads the two pinned paper submissions.

Use the atlas Lean toolchain. Add the dependency below to a client’s `lakefile.toml`, run `lake update`, and then `import NNExpressivity`. Pin a tag or full commit for reproducibility.

```toml
[[require]]
name = "nn_expressivity"
git = "https://github.com/yurakuratov/neural-expressivity-atlas"
rev = "v0.1.0"
```

Project-authored code, records, documentation, and diagrams use the [Apache License 2.0](LICENSE). Cited papers and dependencies retain their original licenses.

## Proof coverage

| Materials | Status in this project |
| --- | --- |
| 01 · Merrill and Sabharwal, *The Parallelism Tradeoff* (arXiv:2207.00729v4) | All 12 numbered results have been examined in Lean. Nine have positive proofs. Lemmas 2, 3, and 4 have checked counterexamples under the interpretations specified in the [result index](lean/Papers/01-2207.00729v4-ParallelismTradeoff/RESULTS.md). The [proof map](lean/Papers/01-2207.00729v4-ParallelismTradeoff/proof-map.pdf) shows the dependencies. |
| [13 · Saturated Transformers](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=13) | All ten numbered statements audited. Eight positive results and two Lean-checked statement counterexamples. At a quadratic local clock, Theorem 2’s upper inclusion fails and its reverse inclusion holds for both [exact rationals](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=13&item=theorem-2) and [dyadic floats](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=13&item=theorem-2-dyadic). Theorem 4’s counterexample concerns the pointwise interpretation. [Proof map](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=13&section=map) · [Builds and scope](lean/Papers/13-2106.16213v3-SaturatedTransformers/RESULTS.md). |
| 02–07, 14 · Padding, chain of thought, state tracking, automata, and RNN hierarchies | Source material collected. These papers have no paper-specific Lean development here yet. |
| 15–43 · Additional atlas literature | Primary sources for the atlas grids and research gaps, including the S4 and S6 state-tracking search. See the [PDF and LaTeX inventory](catalog/papers/). |
| [44 · DeltaProduct](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=44) | Indexed in the atlas. S₅ and A₅ final and prefix products, and the Gated DeltaProduct lower bound for regular languages. Lean formalization pending. |
| 45–67 · Formal languages | [Strobl survey and original papers](catalog/papers/). The [Table 1 comparison](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=45) links the survey’s 22 rows to whole-word recognition, generation, prediction loss, logic and machine bounds. [Beyond Table 1](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/papers.html#paper=45&section=prose) adds finite-horizon automata, bounded-Dyck generators, transcript computation and prediction criteria, with links to the original experiments and methods. |
| Background references and project notes | Reading material. See the [materials index](catalog/papers/) for the individual works, PDFs, and available LaTeX sources. |
| Original research beyond the papers | [L-uniform TC⁰ simulation of the one-layer PARITY tracker](docs/expressivity/README.md#new-xor), advice-free rounded prefix counts, ℤ₆₀ and A₄ × ℤ₅ tracking, a positionless obstruction, and the exact one-versus-two-layer separation for indexed Boolean heads on A₄ × ℤ₅. [Compare the new Lean results](https://yurakuratov.github.io/neural-expressivity-atlas/docs/expressivity/architectures.html#direction=lower&target=a4z5&model=track-indexed&output=prefix) · [Theorems and assumptions](docs/expressivity/README.md#new-results-checked-in-this-project). |

## Build and reuse

From the repository root, run:

```sh
lake build
```

The [toolchain pin](lean-toolchain) selects Lean 4.37.0-rc1. The project pins CSLib Frontier to `15add5fb895eaf6d4ea9b52deb5c29f37a4d0e98`. The default target checks every module under [Core](lean/Core/), [Papers](lean/Papers/) and [Research](lean/Research/) with warnings treated as errors. The same build checks Paper 13’s CSLib Frontier proofs and emits the axiom reports for each paper.

A later paper can import a single shared definition or an earlier paper theorem. For example, this applies Lemma 1 to an arbitrary function on bit words:

```lean
import Core.Word
import Papers.«01-2207.00729v4-ParallelismTradeoff».lean.SharedDNF

open SharedDNF

example (f : Word k → Word m) :
    ∃ C : Circuit k m, (∀ x, C.eval x = f x) ∧
      C.size = k + 2^k + m ∧ C.DepthAtMost 3 :=
  lemma_one f
```

## Where new work goes

- Put reusable definitions and proofs in `lean/Core/`. It currently contains bit words, binary encoding and decoding, layered Boolean circuits, and threshold circuits.
- Keep `RESULTS.md` and the proof map (PDF, TeX source, and preview) at the top of `lean/Papers/<number>-<arXiv ID and version>-<ShortName>/`. Put the paper’s Lean modules in its `lean/` subfolder. Use `<number>-<ShortName>` for a paper without an arXiv record. Quote the paper directory with `«…»` in Lean imports.
- Put versioned source links and audited checksums in `catalog/papers/`. The public checkout resolves the required sources into an ignored cache.
- Use `lean/Research/` for independently developed theorems. The [global proof map](https://yurakuratov.github.io/neural-expressivity-atlas/docs/proof-map/index.html) connects paper results to project proofs. Its result records and viewer live in `docs/proof-map/`. Refresh the embedded Lean proofs with `python3 docs/expressivity/build_catalog.py`.
