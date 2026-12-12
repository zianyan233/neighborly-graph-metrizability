# Neighborly Graph Metrizability via Punctured Triangle Diagrams

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25133652.svg)](https://doi.org/10.5281/zenodo.25133652)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Research preprint · 12 December 2026

[Paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [Detailed proof](PROOF.md) · [Sharp density bound](SHARP.md) · [Verification log](verification/verification.log)

We characterize finite graphs in which every consistent choice of paths using each edge between its endpoints is realizable by strictly positive edge lengths, with ties permitted. Signed triangles generate a graph-independent catalogue. A graph fails exactly when one entry admits compatible induced paths on marked pairs and on pairs at distance at least three. Equivalently, the graph lies in a generated interval of required, forbidden and optional edges. The test has a kernel of at most 2r+1 vertices for r missing edges. We also show that, for each n at least seven, the densest failing graphs have exactly eight missing edges.

## Scope

**Target.** A proposed exact combinatorial characterization for the question
on p.69 of Oberwolfach Report 1/2026. See [PROOF.md](PROOF.md) for the
theorem, examples, complexity, and original papers. The criterion is a
recursive family of graph intervals, equivalently a colored-clique test
against a list of minimal, graph-independent marked diagrams. This is not
a short finite list, not a polynomial-time recognition claim, and not a
claim to have resolved any different strict or unrestricted problem.

**Sharp application.** [SHARP.md](SHARP.md) shows that every graph with
at most seven missing edges passes, and eight missing edges can already
fail at every order n ≥ 7.

## Replay

* Lean 4.33.1, Mathlib commit
  `0df444a360eaa60ab8c11dca51a86af692955474`.
* Python 3.10 or newer, standard library only, ordinary mode.
* With elan, Git and Bash installed, fetch the pinned dependencies and run a cold check of the local modules:

```bash
(cd lean && lake exe cache get)
bash verification/verify.sh
```

* The script builds the eleven local modules without relying on pre-existing
  local oleans, requires an explicit axiom report for each named theorem
  and rejects axioms outside propext, Classical.choice and Quot.sound.
  A reference run is in [verification.log](verification/verification.log).
* To run the exact tests without Lean:

```bash
(cd verification && for f in verify sharp_check trilevel check_charts; do python3 -B "$f.py" || exit 1; done)
```

The function
  `recognize(V,E)` is the exact exponential host test, with V a nonempty
  sorted tuple of distinct and mutually comparable labels and E a set
  of increasing pairs forming a connected graph. None means no
  obstruction. A negative certificate comprises a pivot, a map of
  marks, a counter of signed face types and a tuple of compatible words.
  This script prioritizes small verifiable examples over practical speed.

## Kernel-to-paper crosswalk

All theorem names are in namespace `Neighborly`.

1. `Ledger.lean`: `Packet` is the additive closure of a set of integer
   rows, generated one tile at a time. `packet_alternative` and
   `simultaneous` prove the integral obstruction without assuming LP
   duality. Positivity is strictly required at the designated coordinates.
2. `Routes.lean`: a table on unordered pairs gives the finite set of
   internal letters. `Word` recursively checks a simple path by peeling
   off an edge and checking every prefix against the same table.
   `Word.reverse` and `Word.cut` prove reversal and substring validity.
   `Literal.lean` gives the direct list bridge: `Word.iff_unique_literal`
   proves equivalence with a unique simple adjacency-chain ordered
   interior list, `Literal.substring` checks every contiguous slice,
   and `Literal.agree`, `Literal.reverse`, `Literal.induced` and
   `Literal.chosen` certify subpath order, reversal, chordlessness under
   edge blankness and agreement with the ordinary sum of edge lengths.
   `Sketch.complete` extends supported substrings using only direct edges
   and certified wedges. `Trip` allows nonempty walks; `Chosen` permits
   any recursive cut at interior letters, and `Word.unique_cost` shows
   that this freedom does not change the prescribed cost.
   `Metrizable` quantifies over full neighborly routings, asks for positive
   edge weights, and compares against all walks by **≤**, not strict <.
   A walk between distinct vertices can be shortened to a simple path by
   deleting repeated-vertex sections. The Lean relation asks for paths
   between all distinct vertices, so invoke it only on each connected
   component, not on a disconnected union.
3. `Triangles.lean`: `no_digon_iff` identifies the metric property
   exactly with exclusion of a histogram whose sum is −2E at one graph
   edge. Equalities come from interior letters, never from nonedges by
   default. The three-or-more-vertex hypothesis supplies a spare label;
   singleton and connected two-vertex hosts are immediate positive cases.
4. `Grammar.lean`: `Cover` checks only marked or distant pairs. After
   `prune` erases unsupported entries, `Cover.extend` produces a full
   routing. `Cover.keep_word` proves the extended table preserves the
   selected words, not only their marks. `forbidden_intervals` and
   `host_test` give the preliminary, nonminimal versions of the theorem.
5. `Sparse.lean`: `Routing.one_split` and `one_split_optimal` prove
   that one first-step split per nonedge suffices. `Stencil` has at
   most one marked apex per pair and the mark set is inclusion-minimal
   for its pivot independent of any host. `classify_by_bands` proves
   both directions of the interval theorem. It allows harmless extra
   required edges in L. Unused entries of a cover can exclude extra
   edges at U; pruning before taking U removes that restriction for
   literal patterns, and §3 of the proof explicitly generates a
   canonical pattern for any violating host.
6. `Clique.lean`: each color is a demanded unordered pair. A vertex
   holds a single word's alphabet and a table blank outside that alphabet;
   `Agree` tests only common labels. `cover_iff_rainbow` proves
   equivalence by restricting and pasting local words.
   `classify_by_cliques` is the final sharpened host criterion.
   Unused diagonal entries can always be normalized to empty. Equating
   them causes no loss since the forward direction pastes from a common
   table and the reverse direction requires no nonempty diagonal.

The kernel checks the combinatorial histogram criterion, not topological
language. Pairing signs, taking the boundary component, the determinant
size bound, induced inheritance, kernelization, running times, and the
infinite induced-antichain corollary are paper arguments. The Python
checks are independent exact arithmetic and not Lean proof by evaluation.
The sharp application has its own four modules. `SharpStructure.lean`
proves midpoint and leaf extension, triangle-free window counting and
the residual arithmetic. `SharpTier.lean` checks the three-level metric
and both short/long costs. `SharpCharts.lean` checks the seven tables
of residual choices; `SharpDense.lean` proves the size and failure of the
seven-vertex obstruction. See §5 of [SHARP.md](SHARP.md) for the precise
remaining paper interfaces and the independent exact scripts.
Neither automated testing nor the literature screen establishes priority.


## Reuse

AI tools assisted substantially in mathematical exploration, drafting, formalization and checking. This is a preprint, not a claim of peer review or priority. The software and accompanying documentation are available under the [MIT license](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata. To rebuild the manuscript use `tectonic paper/main.tex` from the repository root.
