import Grammar
import Mathlib.Order.Minimal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! A graph-independent minimal red pattern. Even if a prescribed route
is very long, the elimination can use only one red face type over each
unordered base, and that face has a leg which is an actual graph edge. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {I M : Table V} {a b : V}

def Sparse (M : Table V) := ∀ p, (M p).card ≤ 1

def Anchored (G : SimpleGraph V) (M : Table V) :=
  ∀ x y z, z ∈ M s(x,y) → G.Adj x z ∨ G.Adj y z

def Tip (G : SimpleGraph V) (I : Table V) (p : Sym2 V) (z : V) :=
  z ∈ I p ∧ ∀ x y, p = s(x,y) → G.Adj x z ∨ G.Adj y z

def seed (G : SimpleGraph V) (I : Table V) (p : Sym2 V) : Finset V :=
  if h : ∃ z, Tip G I p z then {Classical.choose h} else ∅

theorem seed_sparse (G : SimpleGraph V) (I : Table V) : Sparse (seed G I) := by
  intro p
  unfold seed
  split <;> simp

theorem seed_tip {p : Sym2 V} {z : V} (m : z ∈ seed G I p) : Tip G I p z := by
  unfold seed at m
  split at m
  next h =>
    rw [mem_singleton] at m
    rw [m]
    exact Classical.choose_spec h
  next => contradiction

theorem seed_anchored (G : SimpleGraph V) (I : Table V) : Anchored G (seed G I) :=
  fun _ _ _ h => (seed_tip h).2 _ _ rfl

theorem seed_le (G : SimpleGraph V) (I : Table V) : seed G I ≤ I :=
  fun _ _ h => (seed_tip h).1

theorem Word.seed_nonempty (w : Word G I a b) (h : ¬G.Adj a b) :
    (seed G I s(a,b)).Nonempty := by
  cases w with
  | edge g _ => contradiction
  | @cons a z b g _ _ _ _ eq _ =>
    have ht : ∃ z, Tip G I s(a,b) z := by
      refine ⟨z,by rw [eq]; exact mem_insert_self _ _,?_⟩
      intro x y e
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl g
      · exact Or.inr g
    simp [seed,ht]

theorem Word.shrink (w : Word G I a b) {z : V} (j : z ∈ I s(a,b)) :
    (I s(a,z)).card < (I s(a,b)).card ∧ (I s(z,b)).card < (I s(a,b)).card := by
  have left : ∀ {x y : V}, Word G I x y → z ∈ I s(x,y) →
      (I s(x,z)).card < (I s(x,y)).card := by
    intro x y p m
    refine card_lt_card ((ssubset_iff_of_subset (fun _ hw => p.subset m hw)).mpr ?_)
    exact ⟨z,m,(p.cut m).1.proper.2.2⟩
  refine ⟨left w j,?_⟩
  rw [Sym2.eq_swap (a:=z) (b:=b),Sym2.eq_swap (a:=a) (b:=b)]
  exact left w.reverse (by rw [Sym2.eq_swap]; exact j)

variable [Fintype V]

/-- A single split at each nonedge recovers all the other prescribed splits. -/
theorem Routing.one_split (s : Routing G) {d : Sym2 V → ℝ}
    (good : Feasible (seed G s.table) d) {x y : V} (ne : x ≠ y) :
    Chosen G s.table d x y (d s(x,y)) := by
  suffices ∀ n : ℕ, ∀ a b : V, a ≠ b → (s.table s(a,b)).card = n →
      Chosen G s.table d a b (d s(a,b)) from this _ x y ne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ab sz
    by_cases g : G.Adj a b
    · exact .edge g
    have w := s.full _ _ ab
    obtain ⟨z,m⟩ := w.seed_nonempty g
    have j := seed_le _ _ _ m
    have t := s.toSketch.away j
    obtain ⟨i,k⟩ := w.shrink j
    have equal : d s(a,b) = d s(a,z) + d s(z,b) := by
      have hr := good (-tri a z b) ⟨a,z,b,t,Or.inr ⟨m,rfl⟩⟩
      rw [red_value] at hr
      exact le_antisymm (good.blue t) (by linarith)
    rw [equal]
    exact .split j (ih _ (i.trans_eq sz) a z t.1 rfl) (ih _ (k.trans_eq sz) z b t.2.1 rfl)

theorem Routing.one_split_optimal (s : Routing G) {d : Sym2 V → ℝ}
    (pos : Positive G d) (good : Feasible (seed G s.table) d) :
    Shortest G s.table d := by
  intro x y c t p tr
  have ne : x ≠ y := by
    cases p with
    | edge g => exact g.ne
    | split m _ _ => exact (s.toSketch.away m).2.2
  have e := (s.full x y ne).unique_cost s.toSketch p (s.one_split good ne)
  exact e.trans_le (good.lower pos tr ne)

/-- A bare tile diagram: neither an input graph nor a routing occurs here. -/
def Digon (e : Sym2 V) (M : Table V) :=
  Packet (tiles M) (-(token e + token e))

structure Stencil (V : Type*) where
  pivot : Sym2 V
  marks : Table V
  one : Sparse marks
  essential : Minimal (Digon pivot) marks

def Stencil.hits (A : Stencil V) (G : SimpleGraph V) :=
  A.pivot ∈ G.edgeFinset ∧ Anchored G A.marks ∧ Nonempty (Cover G A.marks)

theorem Stencil.forbids (n : 3 ≤ Fintype.card V) (A : Stencil V)
    (h : A.hits G) : ¬Metrizable G := by
  intro hm
  exact (host_test n G).mp hm ⟨A.marks,⟨A.pivot,h.1,A.essential.1⟩,h.2.2⟩

omit [Fintype V] in
theorem Routing.cover_restrict (s : Routing G) (inc : M ≤ s.table) :
    Nonempty (Cover G M) := by
  have h : ∀ x, M s(x,x) = ∅ := by
    intro x
    have t := inc s(x,x)
    rw [s.toSketch.cover.clean] at t
    exact subset_empty.mp t
  exact ⟨⟨s.table,h,inc,s.edge,fun x y ne _ => s.full x y ne⟩⟩

/-- The marks are individually necessary for the labelled boundary, a
condition independent of the host and of all possible route choices. -/
theorem obstruction_of_seed (s : Routing G) (h : Bad G (seed G s.table)) :
    ∃ A : Stencil V, A.hits G := by
  obtain ⟨e,he,b⟩ := h
  obtain ⟨M,sub,mini⟩ := exists_minimal_le_of_wellFoundedLT (Digon e) (seed G s.table) b
  have sparse : Sparse M := fun p => (card_le_card (sub p)).trans (seed_sparse G s.table p)
  have anchor : Anchored G M := fun x y z hz => seed_anchored G s.table x y z (sub _ hz)
  exact ⟨⟨e,M,sparse,mini⟩,he,anchor,s.cover_restrict (sub.trans (seed_le _ _))⟩

theorem classify (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Metrizable G ↔ ¬∃ A : Stencil V, A.hits G := by
  constructor
  · exact fun h ⟨A,q⟩ => A.forbids n q h
  · intro h s
    have good : ¬Bad G (seed G s.table) := fun bad => h (obstruction_of_seed s bad)
    obtain ⟨d,pos,feas⟩ := (positive_iff n G _).mp good
    exact ⟨d,pos,s.one_split_optimal pos feas⟩

/-- Host-independent stencil plus a low endpoint and a common substring
table. Every intermediate graph is forbidden, including the endpoints. -/
structure Band (V : Type*) [Fintype V] where
  st : Stencil V
  low : SimpleGraph V
  edge : st.pivot ∈ low.edgeFinset
  anchor : Anchored low st.marks
  cover : Cover low st.marks

def Band.contains (B : Band V) (G : SimpleGraph V) :=
  B.low ≤ G ∧ G ≤ upper B.cover.code

theorem Band.hit (B : Band V) (h : B.contains G) : B.st.hits G := by
  have subset := h.1
  have contains : B.st.pivot ∈ G.edgeFinset := by
    have t : ∀ p ∈ B.low.edgeFinset, p ∈ G.edgeFinset := by
      intro p
      induction p using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset,
          B.low.mem_edgeSet,G.mem_edgeSet]
        exact fun g => subset g
    exact t _ B.edge
  exact ⟨contains,fun x y z m => (B.anchor x y z m).imp (fun g => subset g)
    (fun g => subset g),⟨B.cover.inside h.1 h.2⟩⟩

theorem classify_by_bands (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Metrizable G ↔ ¬∃ B : Band V, B.contains G := by
  rw [classify n G]
  constructor
  · exact fun h ⟨B,q⟩ => h ⟨B.st,B.hit q⟩
  · rintro h ⟨A,hg,ha,⟨c⟩⟩
    exact h ⟨⟨A,G,hg,ha,c⟩,le_rfl,c.lower_le_upper⟩

#print axioms seed_sparse
#print axioms seed_tip
#print axioms seed_anchored
#print axioms seed_le
#print axioms Word.seed_nonempty
#print axioms Word.shrink
#print axioms Routing.one_split
#print axioms Routing.one_split_optimal
#print axioms Stencil.forbids
#print axioms Routing.cover_restrict
#print axioms obstruction_of_seed
#print axioms classify
#print axioms Band.hit
#print axioms classify_by_bands
end
end Neighborly
