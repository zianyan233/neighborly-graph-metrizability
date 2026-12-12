import Triangles

/-! The marked pairs and distance-at-least-three pairs alone need words.
An auxiliary common table on substrings certifies pairwise agreement.
Pruning deletes all unsupported entries of this table *before* completing
the sketch. No hypothesis that an arbitrary partial family extends is used. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G H : SimpleGraph V} {I M : Table V} {a b : V}

theorem Word.grow (s : G ≤ H) (p : Word G I a b) : Word H I a b := by
  induction p with
  | edge h e => exact .edge (s h) e
  | cons h bl ne fr _ eq pre ih => exact .cons (s h) bl ne fr ih eq pre

theorem Word.nonempty (p : Word G I a b) (h : ¬G.Adj a b) : (I s(a,b)).Nonempty := by
  cases p with
  | edge g _ => contradiction
  | @cons _ z _ _ _ _ _ _ eq _ => exact ⟨z,by rw [eq]; exact mem_insert_self _ _⟩

def Far (G : SimpleGraph V) (x y : V) :=
  ¬G.Adj x y ∧ ¬∃ z, G.Adj x z ∧ G.Adj z y

def Need (G : SimpleGraph V) (M : Table V) (x y : V) :=
  (M s(x,y)).Nonempty ∨ Far G x y

/-- The red apex marks M are not a proposed routing. Only demanded words
are checked. Even the substring table can be arbitrary off these words,
apart from the blank-edge condition used to exclude chords. -/
structure Cover (G : SimpleGraph V) (M : Table V) where
  code : Table V
  clean : ∀ x, M s(x,x) = ∅
  marked : ∀ p, M p ⊆ code p
  blank : ∀ x y, G.Adj x y → code s(x,y) = ∅
  words : ∀ x y, x ≠ y → Need G M x y → Word G code x y

def Active (G : SimpleGraph V) (I : Table V) (p : Sym2 V) :=
  ∃ x y, p = s(x,y) ∧ Word G I x y

def prune (G : SimpleGraph V) (I : Table V) (p : Sym2 V) : Finset V :=
  if Active G I p then I p else ∅

theorem Word.active (h : Word G I a b) : Active G I s(a,b) := ⟨a,b,rfl,h⟩

theorem Word.kept (h : Word G I a b) : prune G I s(a,b) = I s(a,b) := by
  simp only [prune,if_pos h.active]

theorem Word.pruned (h : Word G I a b) : Word G (prune G I) a b :=
  h.preserve (fun _ _ w => w.kept)

theorem Active.word (h : Active G I s(a,b)) : Word G I a b := by
  obtain ⟨x,y,e,p⟩ := h
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact p.reverse

def Cover.sketch (c : Cover G M) : Sketch G where
  table := prune G c.code
  edge := by
    intro x y g
    simp [prune,c.blank x y g]
  word := by
    intro x y h
    by_cases hw : Active G c.code s(x,y)
    · exact hw.word.pruned
    · simp [prune,hw] at h
  near := by
    intro x y ne ng e
    by_contra h
    have w := c.words _ _ ne (.inr ⟨ng,h⟩)
    exact (w.pruned.nonempty ng).ne_empty e

theorem Cover.still_marked (c : Cover G M) (p : Sym2 V) :
    M p ⊆ c.sketch.table p := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    intro z hz
    have ne : x ≠ y := by rintro rfl; simp [c.clean] at hz
    have w := c.words x y ne (.inl ⟨z,hz⟩)
    change z ∈ prune G c.code s(x,y)
    rw [w.kept]
    exact c.marked _ hz

theorem Cover.extend (c : Cover G M) : ∃ r : Routing G, ∀ p, M p ⊆ r.table p := by
  obtain ⟨r,h⟩ := c.sketch.complete
  exact ⟨r,fun p => (c.still_marked p).trans (h p)⟩

theorem Cover.keep_word (c : Cover G M) (w : Word G c.code a b) :
    Word G (fill G c.sketch.table) a b ∧ fill G c.sketch.table s(a,b) = c.code s(a,b) :=
  ⟨w.pruned.preserve (fun _ _ q => fill_agrees q), (fill_agrees w.pruned).trans w.kept⟩

def Sketch.cover (s : Sketch G) : Cover G s.table where
  code := s.table
  clean := by
    intro x
    by_contra h
    exact (s.word x x (nonempty_iff_ne_empty.mpr h)).proper.1 rfl
  marked := fun _ => Subset.rfl
  blank := s.edge
  words := by
    intro x y ne h
    apply s.word
    rcases h with h|⟨ng,nw⟩
    · exact h
    · exact nonempty_iff_ne_empty.mpr (fun e => nw (s.near x y ne ng e))

/-- The upper endpoint contains all edges except nontrivial intervals
of the common substring table (and, as always, no loops). -/
def upper (I : Table V) : SimpleGraph V where
  Adj := fun x y => x ≠ y ∧ I s(x,y) = ∅
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Cover.lower_le_upper (c : Cover G M) : G ≤ upper c.code :=
  fun _ _ g => ⟨g.ne,c.blank _ _ g⟩

def Cover.inside (c : Cover G M) (lo : G ≤ H) (hi : H ≤ upper c.code) :
    Cover H M where
  code := c.code
  clean := c.clean
  marked := c.marked
  blank := fun _ _ e => (hi e).2
  words := by
    intro x y ne h
    apply Word.grow lo
    apply c.words x y ne
    rcases h with h|⟨ng,nw⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun g => ng (lo g),fun ⟨z,f,g⟩ => nw ⟨z,lo f,lo g⟩⟩

variable [Fintype V]

theorem Bad.grow (lo : G ≤ H) (h : Bad G M) : Bad H M := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨p,?_,hb⟩
  induction p using Sym2.inductionOn with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset,G.mem_edgeSet] at hp
    rw [SimpleGraph.mem_edgeFinset,H.mem_edgeSet]
    exact lo hp

/-- A compact obstruction specifying an entire graph interval. The
low endpoint can contain extra required edges (a harmless refinement). -/
structure Pattern (V : Type*) [Fintype V] where
  low : SimpleGraph V
  mark : Table V
  cover : Cover low mark
  puncture : Bad low mark

def Pattern.contains (P : Pattern V) (G : SimpleGraph V) :=
  P.low ≤ G ∧ G ≤ upper P.cover.code

theorem Pattern.forbids (n : 3 ≤ Fintype.card V) (P : Pattern V)
    (h : P.contains G) : ¬Metrizable G := by
  have c := P.cover.inside h.1 h.2
  have b := P.puncture.grow h.1
  obtain ⟨s,hs⟩ := c.extend
  intro hm
  obtain ⟨p,hp,bad⟩ := b
  exact (no_digon_iff n G).mp hm s.toSketch ⟨p,hp,bad.enlarge (tiles_extend hs)⟩

theorem forbidden_intervals (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Metrizable G ↔ ¬∃ P : Pattern V, P.contains G := by
  constructor
  · exact fun h ⟨P,q⟩ => P.forbids n q h
  · intro h
    apply (no_digon_iff n G).mpr
    intro s b
    exact h ⟨⟨G,s.table,s.cover,b⟩,le_rfl,s.cover.lower_le_upper⟩

/-- Equivalently test a single host with words only on marked and far pairs. -/
theorem host_test (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Metrizable G ↔ ¬∃ M : Table V, Bad G M ∧ Nonempty (Cover G M) := by
  rw [forbidden_intervals n G]
  constructor
  · exact fun h ⟨M,b,⟨c⟩⟩ => h ⟨⟨G,M,c,b⟩,le_rfl,c.lower_le_upper⟩
  · exact fun h ⟨P,s⟩ => h ⟨P.mark,P.puncture.grow s.1,⟨P.cover.inside s.1 s.2⟩⟩

#print axioms Word.grow
#print axioms Word.nonempty
#print axioms Word.active
#print axioms Word.kept
#print axioms Word.pruned
#print axioms Active.word
#print axioms Cover.still_marked
#print axioms Cover.extend
#print axioms Cover.keep_word
#print axioms Cover.lower_le_upper
#print axioms Bad.grow
#print axioms Pattern.forbids
#print axioms forbidden_intervals
#print axioms host_test
end
end Neighborly
