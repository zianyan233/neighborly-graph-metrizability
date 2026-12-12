# Neighborly metrizability via punctured triangle diagrams

**Scope.** This is a proposed combinatorial characterization, not a polynomial-time
recognition claim, finite obstruction list, or assertion of priority. The graph
is finite, undirected and simple. Throughout take connected hosts; a
disconnected input is tested on each connected component separately.
A path is simple and identified with its reverse. A routing chooses one path
for every unordered distinct pair, uses the edge itself at every adjacent pair,
and agrees with itself on every subpath. We ask whether *every* such routing
can be made shortest by strictly positive lengths that may depend on the
routing. Equal length alternatives are allowed. This is the question on
printed p.69 of Oberwolfach Report 1/2026.

**Main idea.** A usable entry of the catalogue has a distinguished pair
and a partial function from other pairs to individual vertices. One mark
per marked pair suffices; we require every mark to be indispensable
independently of the graph. A histogram of signed triples certifies the
puncture; single-mark deletions suffice to test minimality. A graph test
then uses only induced words on specified pairs and their pairwise
overlaps. It need not list the graph's consistent path systems.

## 1. A forbidden graph grammar

The following rules generate graph patterns on a label set of size n ≥ 3.
They use no input graph, weights, shortest-path oracle, or full routing.

1. Make a connected triangular patch. Every corner bears a label; the three
   labels of a triangle must be distinct. Designate a base on each triangle.
   On a blue triangle put sign − on the base, + on its two legs. On a red
   one reverse all signs. Match sides in pairs with *equal unordered label
   pair* and *opposite signs*. The only free sides must be two negative
   sides of the same label pair e. Connected means connected by side
   matches. Repeated triangles and nonorientable gluings are allowed.
   Equivalently, glue paired sides respecting endpoint labels, splitting
   a vertex into its link components if necessary. The result is a compact
   surface with a triangular cellulation and one boundary digon, not
   necessarily a disk or a simplicial complex.
   Side matching, not a choice of topology, is the definition.
2. **Stencil restriction.** All red faces with the same base xy must
   have the same apex z. Record M(xy) = z. Retain only minimal maps:
   deleting any one mark must leave no possible patch for e using only
   the remaining red types, with all blue types still allowed. This is
   a test on labels alone, not on graph edges. The resulting pair (e,M)
   is called a stencil. For each marked xy choose one simple word from x
   to y containing M(xy) immediately after x or immediately before y.
   Optionally choose connector words for other endpoint pairs. Each word
   has two or more steps. Two words containing the same two labels must
   agree between those labels, up to reversal. These are direct comparisons
   of substrings, not shortest-path tests.
3. Require e and every consecutive pair of a word as edges. Forbid every
   nonconsecutive pair in a word. For each pair that is not together in
   any word, require either its direct edge or the two edges of a wedge
   through some third label. These wedge choices do not prescribe routes.
   Discard the construction if a required edge is forbidden. Let L be the
   required edges and U all pairs except the forbidden edges. Connector
   words need only be allowed when their endpoints are neither adjacent
   nor have a common neighbor in L.

Output the **entire graph interval** [L,U]: one pattern with edges,
nonedges and unrestricted pairs. The rules are finite at each order:
with N = n(n−1)/2 one may restrict the patch to at most
**2(N+1)·3^(N/2)** triangles, and there is at most one word per pair.
Labels need not all occur on the patch; words and wedges may use them.

**Theorem.** A connected graph G is neighborly metrizable if and only if
it belongs to none of the intervals on its label set. One may also impose
additional required edges within an interval; this merely refines it.
Equivalently the graph
contains no induced occurrence of any interval generated on any subset.
Orders one and two always pass.

There is also a useful host-side test without generating the optional
connectors or wedges. For any stencil with e an edge of G, form D consisting
of its marked bases and all pairs at graph distance at least three.
For each pair in D take as vertices of one color all chordless paths
between its endpoints containing its mark, if present, next to an endpoint.
Equivalently, test the mark's adjacency to an endpoint in G first and then
test just membership in the path: any such adjacency is consecutive by
chordlessness. No vertices of the same color are adjacent.
Join paths of different colors
exactly when their substrings between any two common labels agree. The
test rejects if and only if some such graph has a clique of size |D|.
In particular, at diameter two only red bases need consideration.
The far pairs ensure extension even when local word choices would not on
their own extend.

## 2. Soundness and extension

Each prescribed route in a neighborly routing is chordless: a chord
would create two different prescriptions on its endpoints.

Fix L ⊆ G ⊆ U. Every word is an induced path in G. Prescribe its
substrings for every pair of its letters. This is unambiguous by the
word rule. For a pair not yet prescribed choose its edge if present,
otherwise any two-step route promised by its wedge. A two-step route
has only edges as proper nontrivial subpaths. All previously prescribed
pairs that are edges already use their edge, by absence of chords.
This proves full consistency and neighborliness, without assuming any
general extension theorem for partial systems. The clique test gives
the identical extension: all noncovered pairs are at distance ≤2.
This is why a shared word imposes no condition on how to choose any
remaining two-step routes.

Suppose the resulting prescribed paths are shortest. On each side
write the distance of its labels. Sum these distances with their signs.
Every blue triangle contributes a nonnegative amount. Every red triangle
contributes zero because its apex lies on the prescribed shortest path
for its base. Cancellations leave only −2d(e), strictly negative. This
is impossible. Moreover a bad induced subgraph is enough: extend its
routing one vertex at a time along a connected order. To add v pick an
old neighbor u. For each old x follow the old x-to-u path until its
first neighbor of v and then hop to v. Subpath consistency is preserved
since any vertex on the old prefix sees the same suffix to u, hence
the same first neighbor. The old inequalities are unchanged as
requirements, and any metric on the larger instance restricts to a
realization on the old graph. This is the induced-extension argument
of Cizma and Linial, not a new inheritance assertion.

## 3. Completeness and a single puncture

Fix a nonrealizable routing on G. Write E_xy for the unit token of
the unordered pair xy in integer N-space. Make available all blue rows
E_xz + E_zy − E_xy for distinct x,y,z. Permit their red negatives
when z lies on the prescribed xy path. A vector d nonnegative on
these rows is a semimetric, with the designated equalities. Indeed,
two blue rows on the same three labels sum to 2E_xy, giving d_xy≥0.
If d is positive on the graph edges, assign them those lengths. Along
each prescribed path the equalities telescope. Along any alternative
the triangle inequalities give a lower bound by d_xy. Conversely every
realization gives such a d from its shortest-path distances.

**One mark per base.** Before eliminating, actually keep only the following
red types: for every nonedge xy choose an orientation and keep only the
type marking the first internal vertex z from that end. These equalities
suffice. By induction on prescribed path length the resulting d satisfies
d_xy = length of the prescribed route in the assigned edge values: split
off xz, then use the already certified shorter suffix zy. Consistency
identifies this suffix even if the chosen orientation for zy is reversed.
Consequently the smaller alphabet still does not permit positivity on
every graph edge. It also ensures that every retained red mark is
adjacent to one of its base endpoints.

Some graph edge e is zero for every vector d satisfying this smaller
alphabet: otherwise adding a witness positive on each separate edge
gives a simultaneous witness.
Consequently −E_e is a nonnegative combination of the available rows,
by the alternative for a finitely generated cone (or the integral
elimination argument below). First discard red types until the permitted
set of them is inclusion-minimal for obtaining −E_e, keeping all blue
types. This operation no longer refers to the host graph. From the
remaining alphabet choose an inclusion-minimal conic support. Its s≤N
rows are linearly independent: any dependence allows movement of the
positive coefficients until one vanishes, keeping all nonnegative.
Choose s independent coordinates. By Cramer's rule after clearing the
nonzero minor there are positive integers m and c_i with
Σ c_i row_i = −m E_e and m,c_i ≤ 3^(s/2). Indeed each restricted row
has norm at most √3 and the replaced row has norm at most 1;
Hadamard's inequality applies equally to the transposed system.

Duplicate all these triangles. With any spare label z, two ordinary
blue triangles of bases xz and yz have sum 2E_xy for e=xy. Add m−1
copies of this two-triangle pair. We now have exactly −2E_e. The
number of faces is 2Σc_i + 2(m−1) ≤ 2(N+1)3^(N/2). Match opposite
signs independently within each unordered pair. Only two free
e-sides remain. In *each* side-connected component the free degree
at each label is even: every incident triangle contributes two and
every matched pair removes two. Hence the two free sides are in the
same component. Retain just that component. Every retained red type
is still present: omitting one would give −2E_e, hence also a conic
expression for −E_e, without that type. This proves the equivalence of
conic minimality and the purely combinatorial minimality in §1: a patch
gives −E_e by halving, and the construction turns any conic witness into
a patch using a subset of its red types. For the topological
description, vertex links after pairing are unions of circles and
intervals; separating components of links gives a surface, with no
change of side data. The two boundary edges have distinct endpoints
and therefore form a single digon. No extra zero-sum components are
needed to encode the stencil. The component contains red triangles:
a blue-only sum cannot be negative on the all-ones vector.

For each remaining red base take just its prescribed path. Add
prescribed paths for the still-uncovered pairs at graph distance ≥3.
All other uncovered pairs have an edge or wedge in G; require those.
Every required edge is in G and no forbidden chord is, so L ⊆ G ⊆ U.
The connectors retain distance ≥3 even in L ⊆ G. Equivalently take
the prescribed paths on D: they directly give the clique in §1.
Together with §2 this proves both characterizations.

*Integral elimination.* For the unbounded version, one does not even
need separation or LP duality as an external premise. Keep coordinate
e fixed at one. Eliminate each other coordinate: retain rows zero there,
and combine each positive row a and negative row b as
(−b_i)a + a_i b. Interpolation between all lower and upper bounds
lifts any solution of the projected rows. A final negative coefficient
on e is therefore forced, and is a natural sum of the original rows.
Doubling and adding blue pairs gives the digon. The corresponding
Lean proofs use this elementary argument. The smaller size bound above
uses the ordinary determinant estimate separately.

## 4. Recognition and limits

**Where the extension check matters.** In K₃,₃ with sides 034 and 125,
delete 05. The four words 013, 024, 145, 235 are pairwise compatible
and chordless. Every candidate induced route for 05 is 0ab5 for
a in {1,2} and b in {3,4}; the two prescribed inner choices exclude
all four combinations. This is a counterexample to *automatic extension*
of compatible partial words, not to metrizability of this graph. In
particular the host test does not replace extension with a local assumption.

Instead of expanding patches, for each pivot edge enumerate
independent subsets of at most N signed triangle types from the
universal alphabet on n labels. Solve the *square nonsingular*
coordinate subsystems for −E_e by exact elimination; retain positive
solutions satisfying all coordinates. The two extra blue types used
to close the boundary require no red marks. Check the clique condition
for the red types of the candidate, rejecting supports that use two
different red apices at a base. One may drop the minimality filter in this
test: any such support is sound, and a minimal one suffices for completeness.
No LP depending on a full routing is needed. This works because an
independent positive support suffices
by §3, and a successful support itself gives −d(e)≥0 by §2. One
may test the clique by constructing partial cliques on two halves of
the ordered colors and intersecting their bit sets of compatible
opposite halves. Equivalently one can precompute the graph intervals
at each order, then compare edges and nonedges only. These procedures
are exponential, not claimed practical on arbitrary large hosts.

**Universal-vertex kernel.** Keep only one universal vertex if there
is any such vertex. This preserves neighborly metrizability in both
directions. One direction is induced inheritance. Conversely a universal
vertex cannot occur on any chordless path of three or more edges.
In a routing, replace every two-edge segment through a deleted universal
vertex by a two-edge route through the retained one, on the retained
endpoints. These changed paths have no longer extensions, so the result
is consistent. Take realizing distances on the retained graph. Give all
universal copies the same distances to nonuniversals as the retained
vertex, and give distinct copies a common positive mutual distance at
most twice the least of these distances (use 1 if none). This is a metric:
the only new triangle requiring a check has two copies and one external
point. The required paths have their prescribed distances, including any
path originally using an erased vertex as internal point. This proves
the converse.

For r missing edges the resulting order is at most 2r+1. An elementary
bound from basis enumeration is 2^O(r² log(r+2)) plus polynomial
preprocessing: there are O(n³) candidate types and at most N basis
rows, with polynomial determinant bit lengths. At most r demand pairs
are viable, so even n! candidates per color and their products fit.

A faster theoretical bound is **2^O(r log(r+2)) plus polynomial
preprocessing**. Try every pivot and every partial tip map on missing
pairs (at most (n+1)^r maps); test −E_e membership by ordinary rational
linear feasibility on the signed rows, and optionally test the removal
of every single mark. This uses the classical polynomial-time theorem
for rational linear programming [Khachiyan, 1979](https://www.mathnet.ru/eng/dan42319).
For each map process demand colors in a fixed order extending compatible
partial cliques only. At any fixed depth their number is at most (n+1)^r:
encode every nonedge appearing in any chosen word by the first step of
its substring, oriented from the lesser endpoint in a fixed label order.
Use a blank otherwise. This encoding is injective for a fixed set of
processed colors: starting at each such pair, recover the word recursively
by peeling off its recorded end-edge, reversing the shorter reconstructed
substring when needed. The recursion terminates on actual edges; it is
applied here only to codes coming from compatible families. Each extension
step has at most O(n!) candidates, still within the bound. Count literal
words, not arbitrary table encodings: if using interval tables, put ∅ on
the unused diagonal as well as outside the word. This count is
for the theoretical algorithm, not a polynomial pivot bound for the
exact rational simplex used for small tests.

**No finite forbidden induced-graph list.** For every t≥4, the theta
graph with internally disjoint arm lengths 3,3,t is nonmetrizable by
Wang's theta theorem. Any nonneighborly routing in a theta graph omits
an edge, leaving the support inside a cycle with pendant paths and
hence outerplanar. Such a routing is realizable (Wang, Proposition 2.4). Thus a
nonrealizable routing on this theta must be neighborly. Every proper
induced subgraph is a subgraph of an edge-deleted theta, hence outerplanar
and metrizable. This proves that the minimal forbidden induced graphs
have unbounded order. It does **not** preclude a finite basis under a
different containment relation or assert that our grammar is irredundant.

## 5. Explicit intervals and tests

For the seven labels a,b,c,s,t,x,y take as required pairs the edges in
atc, bsc, btyx and asxy. Mark ac→t, bc→s, bx→t, tx→y, ay→s and sy→x.
Compare the four words, in order, against asc, btc, bsx and aty. Expand
each prescribed word from its first letter in red triangles (base the
current endpoints, apex the first internal letter), and expand each
alternative in blue. The result is ten faces with puncture xy. All
optional pairs ab, cx, cy, st can be switched independently. This gives
sixteen forbidden hosts containing the example of Liu–Zhang–Li.
The same test on the Petersen drawing in the report makes fifteen
optional pairs and gives 32,768 forbidden hosts. For that example,
the five route comparisons leave the negative inner five-cycle; add
three blue faces along the detour 6,9,7,10,8 to puncture at 6,8.

The accompanying exact script rechecks every one of these hosts, the
connectivity of both side pairings, the indispensability of all 16 marks
across the two stencils via explicit 0/1 semimetrics, the small negative
extension control, and automatic recognition on every labelled connected
graph through five vertices and on a seven-vertex graph given by its
edge set alone. Such finite checks do not replace the proof. In particular,
a 0/1 cut test alone is insufficient: the script also checks a unit-weighted
K₄,₄ routing with no cut semimetric separating one specific edge and
preserving all of its marked equalities.

## 6. Background and novelty boundaries

* [Oberwolfach 1/2026, pp.67–69](https://publications.mfo.de/bitstream/handle/mfo/4435/OWR_2026_01.pdf?isAllowed=y&sequence=1#page=65),
  [Cizma–Linial, Open Problem 11.8 and Proposition 4.3](https://arxiv.org/pdf/2007.13782),
  [Chudnovsky–Cizma–Linial, Open Problem 5.5](https://arxiv.org/pdf/2311.09364#page=13).
* [Wang, theta graphs](https://arxiv.org/pdf/2606.16357);
  [Liu–Zhang–Li, Definition 2.3 and Lemma 4.14](https://arxiv.org/pdf/2612.08585).
  Classification of the unrestricted graph property does not give this one:
  K_n is neighborly metrizable even when n≥7.
* [Bodwin, On the Structure of Unique Shortest Paths in Graphs](https://arxiv.org/abs/1804.09745)
  is an important precedent for surface obstructions. Its unique-shortest
  path-system question is different. Here equalities are allowed, the
  obstruction must expose a positive boundary rather than cancel all rows,
  and extending to a full neighborly assignment on the actual graph is
  essential. A consistent partial system need not extend (Cizma–Linial,
  Fig.2). The graph interval and far-pair rules avoid that error.
