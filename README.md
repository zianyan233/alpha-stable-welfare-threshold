# The welfare threshold for approximate stability in two-sided matching

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25135865.svg)](https://doi.org/10.5281/zenodo.25135865)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · December 2026 · Research preprint

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Main Lean theorem](lean/Guarantee.lean#L61) · [Proof audit](AUDIT.md) · [Exact replay](verification/replay.txt)

## Result

The [IJCAI 2026 paper by Fernandez Abad, Klumper and Schäfer](https://www.ijcai.org/proceedings/2026/0379.pdf#page=7) asks in §6 about computing a welfare-maximizing α-stable matching when μ/(1+μ) < α < 1. Here α controls when a pair can block, and μ is the smallest ratio of the two positive valuations of an acceptable pair, smaller over larger.

For every fixed rational 0 < μ ≤ 1 and every fixed rational α in this interval, **the welfare threshold decision is strongly NP-complete and maximization is APX-complete** under PTAS reductions. Even the following simultaneous restrictions suffice:

- all pairs acceptable, all preference lists strict;
- integer valuations positive and at most a parameter-dependent constant times the side size;
- exact tight ratio μ;
- one order of the *pairs* induces all local rankings. In particular there is a unique ordinary stable matching.

At and below μ/(1+μ) an unrestricted optimum already works, as proved in the original paper. At α = 1, strict lists are tractable; ties permit the hardness construction with a constant-size alphabet. The paper explains the hardness extension by rational bracketing for fixed real parameters. It does not claim an optimal approximation constant for the best stable benchmark.

## How the reduction works

One private pair per site makes every stable solution encode a **maximal**, not necessarily maximum, matching in a bipartite graph. Every extra high edge costs the same positive amount of welfare. Small tags break all local ties, but the sum of tag contributions is the same for every perfect matching.

A graph with v vertices and m edges and no isolated vertices gives v + 4m sites on each side. An edge guard and three ports per edge force the uncovered original vertices to form an independent set. Conversely, every independent set I can be realized. The exact welfare spectrum is

    T(|I|) = B₀ − λ (v + m − |I|),      λ > 0.

This lets one recover a large independent set from any good stable matching. On graphs of maximum degree three the number of sites is at most 28 times the independence number, so the additive identity transfers relative error.

## Reproduce

Use Lean 4.33.1 and Mathlib v4.33.1 as pinned in [the manifest](lean/lake-manifest.json), plus Python 3.10 or newer with its standard library. From the repository root:

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake build Threshold
lake env python3 -B ../verification/replay.py
```

The replay rebuilds all local modules in an empty temporary directory, treats warnings as errors, checks 34 named axiom reports against the standard whitelist, then byte-compares the three exact test outputs with their JSON records. See [build output](verification/build.log) and [the replay transcript](verification/replay.txt).

| Script | Exact cross-check |
| :--- | :--- |
| [markets.py](verification/markets.py) | 6,450 markets; direct two-sided blocking checks on 4,016,900 permutations and 71,255 separate nonperfect rejections |
| [incidence.py](verification/incidence.py) | All 814 isolate-free labelled graphs on two through five vertices; independent sets versus maximal-match counts |
| [joint.py](verification/joint.py) | Complete markets of 6, 11 and 15 sites per side at five parameter settings; direct blocking-pair pruning and factorial coverage checks |

The tests are finite diagnostics. The general rational reduction is proved in Lean. Complexity classes, bit bounds, the approximation source theorem and the real-parameter extension are addressed in the paper. See [the audit](AUDIT.md) for the exact boundary.

## Citation and license

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE). The paper discloses the use of AI assistance. This is a preprint, not a peer-reviewed publication.
