# The sharp threshold is eight missing edges

## Statement

For each n ≥ 7, the largest number of edges in a simple n-vertex graph
that fails neighborly metrizability is

> n(n−1)/2 − 8.

Equivalently, every graph with at most seven missing edges is neighborly
metrizable, and at eight missing edges there are counterexamples in every
order n ≥ 7. This is an extremal assertion, **not** a claim that deleting
arbitrary edges preserves the property. Interpret disconnected graphs
component by component.

The upper example is the seven-letter interval in §5 of [PROOF.md](PROOF.md)
with all optional edges present. On labels a,b,c,s,t,x,y delete precisely
ac, bc, ax, ay, bx, by, sy, tx from the complete graph. The four comparisons
there force the length of xy to be zero. See also the kernel proofs
`Sharp.dense_count` and `Sharp.dense_forbidden`. For larger orders add
universal vertices and invoke induced inheritance. Thus the substantive
direction left to prove is positivity for at most seven missing edges.

We give a structural reduction followed by a small certificate calculation.
The word *length* in the reduction counts edges, not vertices. All metric
realizations use strictly positive lengths and allow ties.

## 1. Suppression and small order

Suppose a counterexample with at most seven missing edges exists. Take
one of least order, pass to a failing component if necessary, and fix its
bad routing. Its order n is at least seven by the previously known
ordinary metrizability of graphs on at most six vertices
([Liu–Zhang–Li, Proposition 3.3](https://arxiv.org/pdf/2612.08585)).
This is an external mathematical input, not a new small-order theorem.

Call the prescribed paths of length at least two that are maximal by
subpath inclusion **words**. A positive metric on the labels in which
each word has endpoint distance equal to its sum of steps suffices:
every prescribed nonedge route is a substring of a word and is tight by
the triangle inequality. Assign every graph edge its endpoint distance.
Edges that occur in no word cause no difficulty.

**Every vertex is in at least two words.** Suppose v is in at most one.
Erase v from the graph and all surviving prescriptions. If it is internal
in its only word, add the edge xy joining its two neighbors in that
word. This is the only possible new step: every route through v was
a substring of the same word. The old xy route was xvy by consistency,
so the new edge is prescribed directly. Old edges remain prescribed
directly. Substrings are still consistent because cutting at two retained
vertices commutes with erasing v. Thus this is a full neighborly routing
on a smaller connected graph with no more missing pairs.

Realize it by minimality and take its shortest-path metric d. If v was
internal, set δ=d(x,y)/2 and attach v to x and y by distances δ,
leaving all old distances unchanged. Explicitly,

> d′(v,u) = min(δ+d(x,u), δ+d(y,u)).

The two new legs exactly span d(x,y), so this gives a positive metric and
a tight word traversing xy stays tight upon inserting v. If v was an
endpoint, attach v by one unit at its word neighbor; if it was unused
attach it to any retained label. Every original word is now tight. This
contradicts the choice of the routing.

## 2. Counting windows

A length-j word contains j(j−1)/2 nonconsecutive pairs. All are
nonedges by neighborliness, so j ≤ 4. A length-four word would leave
only one further nonedge. Every other maximal word must have an
endpoint outside it (otherwise it would be a substring); any other
word of length ≥3 would therefore add at least two new nonedges.
With at most one extra two-step word the number of incidences is
at most 5+3=8, contradicting 2n ≥ 14 required incidences.

We may now suppose there are L ≥ 1 long (three-step) words and S short
(two-step) words; if L=0 the unit edge weights work. Let H be the
number of distinct two-step windows in the long words. The count
of missing pairs is exactly L+H+S, because the routing prescribes
the unique substring on each nonconsecutive pair. Also 2n ≤ 4L+3S.

Make a graph on the H windows, each long word joining its two windows.
There are no loops or repeated edges: the two windows of a long word
share its middle edge and together determine the whole path up to
reversal. Moreover this graph is triangle-free. The centers of
consecutive windows are adjacent, and each is an endpoint of the
other window. In a triangle the other two centers would therefore
be distinct adjacent endpoints of the first window, impossible
for a chordless two-step path.

It follows that H ≥ 2. If H ≥ 4 then L+S ≤ 3, giving at most 12
incidences. If H=3 then L ≤ 2 by triangle-freeness; the incidence
bound forces L=2, S=2 and n=7. If H=2 then L=1 and the same count
forces S=4 and n in {7,8}. In particular all remaining cases have
precisely seven missing edges.

## 3. Three levels suffice

Let T consist of the steps of the words, **not** necessarily all edges of
the host. Select a subset A of T as unit steps. Define a symmetric
distance with diagonal zero and the following off-diagonal values:

* 1 on A;
* 2 on other pairs that lie in T or have a common neighbor in A;
* 3 otherwise.

It is a metric: a violation at three distinct points would have to be
3 > 1+1, precluded by the common-neighbor test. To realize the words it
suffices that:

1. Every long word uses three unit steps and its endpoints have no
   common neighbor in A.
2. Every short word uses at least one unit step. If just one, its ends
   have no common neighbor in A.

Indeed the endpoint pair of a word is not in T. A short word using two
unit steps has endpoint distance 2, and the other two cases have
endpoint distance 3.

If L=2, the long words share one two-step window. Their union is a
five-label tree: the two fourth letters must be distinct since a
chordless path on four labels determines its order up to reversal.
Each label occurs exactly twice among all words, so the three shared
labels cannot occur in the short words. The remaining two fresh labels
occur in both short words; each short word has one of the two unshared
long labels. No short step can consequently make a two-step shortcut
for either long word: each has one endpoint inside the shared window,
and no short step joins that window or connects the two unshared labels.
Take A=T.

For L=1 write the long word as 0123. Again A=T works unless 0 and 3
have a common neighbor in T. Normalize such a neighbor to label 4;
it cannot be 1 or 2 because of the required nonedges 02 and 13.
Two distinct short words must then contain steps 04 and 34. They
cannot be the same word since 03 already has a different prescription.

The word containing 04 has three forms up to reversal and relabeling:
401, 045, 405. Indeed, if the third letter is on the long path it
can only be 1 in 401: two letters shared with the long path must be
consecutive in both. The word containing 34 obeys the reflected rule.
If both use the same fresh third letter they must both use 4 as
their center: otherwise the fresh letter and 4 prescribe conflicting
routes or a required step is forbidden. After possibly reflecting
0123, these are exactly the following seven seeds. The last column
counts unordered pairs of possible remaining short words in this
normalization, not isomorphism classes.

| Seed | Two fixed short words | Row codes | Residual pairs |
|---:|:---|:---|---:|
| 0 | 401, 432 | 96, 163 | 40 |
| 1 | 401, 345 | 96, 236 | 88 |
| 2 | 401, 435 | 96, 299 | 89 |
| 3 | 045, 345 | 44, 236 | 80 |
| 4 | 045, 346 | 44, 244 | 148 |
| 5 | 045, 436 | 44, 307 | 127 |
| 6 | 405, 436 | 296, 307 | 117 |

## 4. A finite certificate, not a sampling step

Here is the exact reduction to 689 checks. Use labels 0 through 7;
for n=7 the last label is simply absent. A short word xzy with x<y
has the code 64x+8y+z. The four fixed long letters, the pivot 4, and
all fresh seed letters are assigned consecutive labels as in the table.
For fixed seed codes p,q:

* For each code in 0 through 511 retain distinct x,z,y with x<y.
  The new base xy must be neither a step nor a nonconsecutive pair
  already present; neither new step may be a forbidden nonconsecutive
  pair. Any label from 0 through 6 still absent from all three fixed
  words must occur in this row, since it has to occur twice. These
  conditions give the list `domain p q`.
* Among two such rows u<v, bases must differ and neither can be a step
  of the other. Every label 0 through 6 with fewer than two occurrences
  in the fixed words must be present in at least one of u,v. Label 7
  must be present in both or in neither. This is the predicate
  `pair p q u v`. All conditions are necessary, so the test cannot miss
  a routing even if one ignores sufficiency.
* The stored certificate supplies one small integer for each retained
  pair. Its successive two-bit digits choose legs of p,q,u,v as unit
  steps: 1 selects the first leg, 2 the second, and 0 or 3 both.
  Include all three long steps, and take the **union** of selected
  steps, so that a leg included elsewhere also counts here. At least
  one leg survives in each row. Check condition 1 and the remaining
  implication of condition 2 above.

In [SharpCharts.lean](lean/SharpCharts.lean), a label mask has bit x for
label x. The symmetric adjacency mask has bit 8x+y for an ordered pair;
the two low bytes after shifts by 8x and 8y have zero intersection
exactly if x and y have no common unit neighbor. Theorems
`input0`–`input6` check the enumerated row lists. Theorems
`table0`–`table6` evaluate the certificate, checking list lengths
before pairing entries. The general lemma `checked` then yields
`chart0`–`chart6`: every eligible pair admits the required choice.
No external solver, generated proof axiom, or search for the leg
choices occurs in this kernel replay.

These cases exhaust all possibilities for a minimal bad host and
supply a positive metric in each, the desired contradiction.

## 5. Independent checks and scope

* [sharp_check.py](verification/sharp_check.py) ignores the seven-seed reduction,
  generating all 26,296 residual labelled records from §2 by tracking
  nonedges and steps. For every record and every pair it finds a
  separating semimetric preserving the words. Binary cuts suffice
  except at 306 pair-records in 30 symmetry classes. For these it
  reconstructs exact bounded integer semimetrics and checks every
  triangle and word after undoing the relabeling. Summing one
  separating semimetric per pair gives a positive metric.
* [trilevel.py](verification/trilevel.py) instead uses overlap of literal words,
  enumerates the same counts, searches the small supports for unit
  subsets, and verifies the resulting full metrics directly.
* [check_charts.py](verification/check_charts.py) decodes the actual Lean data with
  Python sets, reconstructs all 689 certificates and compares their
  relabelings with all residual labelled records. The 7,170 records
  with a shortcut are exactly covered. For the other 19,126 the
  all-unit support gives a direct three-level metric.
* The mathematical reduction, the external base case through order
  six, connection of the counting interface to literal maximal words,
  the relabeling argument and the interpretation of packed masks are
  paper arguments. The kernel certifies the metric-lift and counting
  lemmas, the three-level metric criterion, the finite chart theorem
  on those masks and the explicit seven-label obstruction. We do **not**
  claim a single end-to-end Lean theorem for the extremal corollary.
