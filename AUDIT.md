# Reduction audit

## Source and scope

The target is the complexity and approximability question in the [official paper](https://www.ijcai.org/proceedings/2026/0379.pdf), §6, printed p. 3416, also present in [arXiv:2607.17949](https://arxiv.org/abs/2607.17949). Read it with pp. 3412–3413 and the decision problem on p. 3416:

- two equally large sides, mutual positive acceptability and zero payoff when unmatched;
- a block needs **two strict inequalities** against α times the prospective payoffs. Equality prevents that deviation;
- welfare adds both sides, and μ is the largest valid symmetry parameter, not an arbitrarily loose promise;
- an empty matching cannot be α-stable on a nonempty market. The formal model allows it as an input assignment, then excludes it;
- the source lower bound requires α > (N−1)/N. The present reduction keeps μ and α fixed as N grows;
- approximation is measured against the **best α-stable matching**, not unrestricted welfare. APX-completeness does not identify the best polynomial-time approximation constant.

No many-to-one, learning-augmented or behavioral extension is claimed. The source lists those separately.

## Attempts to break the proof

1. **Vacuous perturbation margins.** [Margins](lean/Margins.lean#L41) constructs all levels. The lower endpoint requires a strict gap. At α = 1 the tag budget vanishes; the strict-list claim excludes that endpoint. [Market](lean/Market.lean#L92) proves positivity and bounds for all entries, equality of a ratio on every diagonal, and strictness below one. [Order](lean/Order.lean#L31) checks the common ranking in both directions; disjoint pairs can tie in score.
2. **Omitted nonperfect matchings or unilateral improvement.** [Assignments](lean/Assignments.lean#L8) uses reciprocal optional assignments and zero unmatched payoff. An unmatched row entails an unmatched column and they block. [Blocking](lean/Blocking.lean#L51) tests the negation of the joint strict block. A missing private pair at an uncovered site and a high edge with two uncovered ends are the two forbidden configurations. No requirement that a single endpoint can veto an allocation is added.
3. **Filler assignments or tag bias.** [Payoff](lean/Payoff.lean#L46) sums the tag identity over an arbitrary permutation, not just the exhibited completion. [Bridge](lean/Bridge.lean#L62) proves a transposition completion. The count of h! possible bijections of remaining copies is a separate paper corollary, unnecessary for hardness.
4. **Independent-set direction and converse.** [Source](lean/Source.lean#L8) requires an incident endpoint for every vertex; isolates are dealt with before construction. The private port forces every guard to match. Two uncovered endpoints would both require the same guard at distinct ports. [Paths](lean/Paths.lean#L53) proves extraction and the cardinality identity. [Dichotomy](lean/Dichotomy.lean#L20) gives the reverse construction, full welfare spectrum and size identity. The map need not be bijective.
5. **Threshold sign, scale and rounding.** [Guarantee](lean/Guarantee.lean#L29) proves target positivity and [the combined theorem](lean/Guarantee.lean#L61) includes the reciprocal-assignment decision equivalence. For 0 ≤ k ≤ v, the paper's multiplier C(N+1) gives integral valuations of order N and target of order N². All comparisons scale together. There is no rounding.
6. **Approximation transfer.** For the subcubic source the greedy size bound p ≥ v/4 and m ≤ 3v/2 give N ≤ 28p. [Transfer](lean/Guarantee.lean#L45) assumes this numerical bound and p ≤ v, and bounds loss directly. The reduction cancels the multiplier before transferring ratios. It is a PTAS reduction, not a uniform additive-error claim about the scaled instance.
7. **Parameters beyond the rationals.** The manuscript brackets α strictly below one by two rational parameters, using the smaller for profitable deviations and the larger to exclude within-tier deviations. It does not assert exact irrational tightness for a rational table, or computational membership for arbitrary real comparisons.

The cited APX-hard source is Alimonti and Kann, *Some APX-completeness results for cubic graphs*, Theorem 3.2, on maximum independent set at maximum degree three. The proof in the manuscript also gives a separate decision source via variable cycles and clause triangles. The class-theoretic conclusions, size encoding, greedy bound, ordinary strict matching algorithms, counting corollary and real extension are paper arguments. They are not attributed to the Lean kernel.

## Prior work and reproducibility

The December 2026 check covered arXiv, public articles and preprints, repository metadata including the previous 30 days, and indexed public source files. Search strings included the title, conference identifier, authors, SMCTI, α-stable welfare, greedy matching and minimum maximal matching. No matching full fixed-parameter result was identified. This is a search report, not a priority guarantee. Related results and their limits:

- [The source paper](https://doi.org/10.24963/ijcai.2026/379) provides the efficiency theorem and the size-dependent hardness regime.
- [Deligkas, Mertzios and Spirakis](https://doi.org/10.1609/aaai.v31i1.10561) study weighted greedy matching. The symmetric weak-stability interpretation at α = 1 and two-weight hardness on sparse bipartite graphs should not be mistaken for the strict complete fixed-α result.
- [Yannakakis and Gavril](https://doi.org/10.1137/0138030) establish bipartite minimum maximal matching hardness. The incidence argument here gives an explicit spectrum and approximation transfer.

A separate internal adversarial pass checked the source definitions, proof and cited bounded-degree result, and replayed the 11 modules and three exact scripts on a clean copy. The replay exited successfully and matched [the transcript](verification/replay.txt) byte for byte. Of 34 axiom checks, 32 use all three standard axioms, and two use only propext and Quot.sound. The test scripts use exact arithmetic; their coverage counts include grouped or pruned completions, not literal enumeration where the script says otherwise. The final text incorporates the audit's clarifications on denominator clearing and the variable-cycle size bound. This check is not external peer review.
