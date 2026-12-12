import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Finite.Basic

/-! Partial word data and the two-step completion. Open intervals
are indexed by unordered pairs. The inductive word check consumes the
first edge and checks all its prefixes against the same interval table.
A missing nonedge is not presumed fillable unless it has a common neighbor. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}
abbrev Table (V : Type*) := Sym2 V → Finset V

/-- A single list, encoded recursively by its first edge and remaining
list. Prefixes must agree, hence every nontrivial substring agrees. -/
inductive Word (G : SimpleGraph V) (I : Table V) : V → V → Prop
  | edge {a b} : G.Adj a b → I s(a,b) = ∅ → Word G I a b
  | cons {a z b} : G.Adj a z → I s(a,z) = ∅ → a ≠ b → a ∉ I s(z,b) →
      Word G I z b → I s(a,b) = insert z (I s(z,b)) →
      (∀ w ∈ I s(z,b), I s(a,w) = insert z (I s(z,w))) → Word G I a b

variable {I J : Table V} {a b : V}

theorem Word.proper (p : Word G I a b) :
    a ≠ b ∧ a ∉ I s(a,b) ∧ b ∉ I s(a,b) := by
  induction p with
  | edge g e => exact ⟨g.ne,by simp [e]⟩
  | cons g _ ne fresh _ eq _ ih =>
    exact ⟨ne,by simp [eq,g.ne,fresh],by simp [eq,ih.1.symm,ih.2.2]⟩


theorem Word.subset (p : Word G I a b) {c w : V} (hc : c ∈ I s(a,b))
    (hw : w ∈ I s(a,c)) : w ∈ I s(a,b) := by
  induction p generalizing c w with
  | edge _ e => simp [e] at hc
  | @cons a z b _ blank _ _ _ eq pre ih =>
    rw [eq,mem_insert] at hc ⊢
    rcases hc with rfl|hc
    · simp [blank] at hw
    · rw [pre c hc,mem_insert] at hw
      exact hw.imp_right (ih hc)

/-- Consistency is kept on both pieces of an arbitrary interior cut. -/
theorem Word.cut (p : Word G I a b) {c : V} (hc : c ∈ I s(a,b)) :
    Word G I a c ∧ Word G I c b := by
  induction p generalizing c with
  | edge _ e => simp [e] at hc
  | @cons a z b g blank ne fresh tail eq pre ih =>
    rw [eq,mem_insert] at hc
    rcases hc with rfl|hc
    · exact ⟨.edge g blank,tail⟩
    · obtain ⟨left,right⟩ := ih hc
      have inside : ∀ w ∈ I s(z,c), w ∈ I s(z,b) := by
        intro w hw
        -- Every interior letter of a prefix occurs in the original tail.
        exact tail.subset hc hw
      exact ⟨.cons g blank (fun h => fresh (h.symm ▸ hc))
        (fun ha => fresh (inside _ ha)) left (pre c hc)
        (fun w hw => pre w (inside w hw)),right⟩


/-- Append an edge to an already checked suffix, reading the column
of prefix data in reverse. -/
theorem Word.snoc {z : V} (p : Word G I b z) (g : G.Adj a z)
    (blank : I s(a,z) = ∅) (ne : a ≠ b) (fresh : a ∉ I s(z,b))
    (eq : I s(a,b) = insert z (I s(z,b)))
    (pre : ∀ c ∈ I s(z,b), I s(a,c) = insert z (I s(z,c))) :
    Word G I b a := by
  induction p with
  | @edge b z adj emp =>
    have last : I s(z,a) = ∅ := by rw [Sym2.eq_swap]; exact blank
    refine .cons adj emp ne.symm (by simp [last]) (.edge g.symm last) ?_ (by simp [last])
    rw [Sym2.eq_swap (a:=b) (b:=a),eq,Sym2.eq_swap (a:=z) (b:=b),emp,last]
  | @cons b c z edge eb nb inside tail he pe ih =>
    rw [Sym2.eq_swap (a:=z) (b:=b),he] at fresh eq pre
    obtain ⟨ac,af⟩ := not_or.mp (mt mem_insert.mpr fresh)
    have ca : I s(c,a) = insert z (I s(c,z)) := by
      rw [Sym2.eq_swap (a:=c) (b:=a),pre c (mem_insert_self _ _),Sym2.eq_swap (a:=z) (b:=c)]
    have azc : a ∉ I s(z,c) := by rw [Sym2.eq_swap]; exact af
    have t := ih g blank ac azc (pre c (mem_insert_self _ _))
      (fun r hr => pre r (mem_insert_of_mem (by rw [Sym2.eq_swap]; exact hr)))
    refine .cons edge eb ne.symm (by simp [ca,nb,inside]) t ?_ ?_
    · rw [Sym2.eq_swap (a:=b) (b:=a),eq,ca,insert_comm]
    · intro w hw
      rw [ca,mem_insert] at hw
      rcases hw with rfl|hw
      · exact he
      · exact pe w hw

theorem Word.reverse (p : Word G I a b) : Word G I b a := by
  induction p with
  | edge g e => exact .edge g.symm (by rw [Sym2.eq_swap]; exact e)
  | cons g bl ne fr _ eq pre ih => exact ih.snoc g bl ne fr eq pre

#print axioms Word.snoc
#print axioms Word.reverse

theorem Word.preserve
    (same : ∀ x y, Word G I x y → J s(x,y) = I s(x,y))
    (p : Word G I a b) : Word G J a b := by
  induction p with
  | edge g e => exact .edge g ((same _ _ (.edge g e)).trans e)
  | @cons a z b g blank ne fresh tail eq pre ih =>
    refine .cons g ((same _ _ (.edge g blank)).trans blank) ne
      (by rw [same _ _ tail]; exact fresh) ih ?_ ?_
    · rw [same _ _ (.cons g blank ne fresh tail eq pre),same _ _ tail,eq]
    · intro w hw
      rw [same _ _ tail] at hw
      have h := (Word.cons g blank ne fresh tail eq pre).cut
        (c := w) (by rw [eq]; exact mem_insert_of_mem hw)
      rw [same _ _ h.1, same _ _ (tail.cut hw).1, pre w hw]

structure Sketch (G : SimpleGraph V) where
  table : Table V
  edge : ∀ x y, G.Adj x y → table s(x,y) = ∅
  word : ∀ x y, (table s(x,y)).Nonempty → Word G table x y
  near : ∀ x y, x ≠ y → ¬G.Adj x y → table s(x,y) = ∅ → ∃ z, G.Adj x z ∧ G.Adj z y

structure Routing (G : SimpleGraph V) extends Sketch G where
  full : ∀ x y, x ≠ y → Word G table x y

def Wedge (G : SimpleGraph V) (p : Sym2 V) (z : V) : Prop :=
  ∀ x y, p = s(x,y) → x ≠ y ∧ ¬G.Adj x y ∧ G.Adj x z ∧ G.Adj z y

def fill (G : SimpleGraph V) (I : Table V) (p : Sym2 V) : Finset V :=
  if I p = ∅ then
    if h : ∃ z, Wedge G p z then {Classical.choose h} else ∅
  else I p

theorem fill_edge (h : G.Adj a b) (I : Table V) (e : I s(a,b) = ∅) :
    fill G I s(a,b) = ∅ := by
  have nh : ¬∃ z, Wedge G s(a,b) z := fun ⟨_,hw⟩ => (hw _ _ rfl).2.1 h
  simp [fill,e,nh]

theorem fill_agrees (p : Word G I a b) : fill G I s(a,b) = I s(a,b) := by
  cases p with
  | edge g e => rw [fill_edge g I e,e]
  | cons _ _ _ _ _ eq _ => simp [fill,eq]

theorem fill_includes (G : SimpleGraph V) (I : Table V) (p : Sym2 V) :
    I p ⊆ fill G I p := by
  by_cases e : I p = ∅
  · rw [e]; exact empty_subset _
  · simp [fill,e]

theorem Sketch.fill_word (s : Sketch G) (a b : V) (ne : a ≠ b) :
    Word G (fill G s.table) a b := by
  by_cases h : G.Adj a b
  · exact .edge h (fill_edge h _ (s.edge _ _ h))
  by_cases t : s.table s(a,b) = ∅
  · obtain ⟨z,hz,zh⟩ := s.near a b ne h t
    have ex : ∃ z, Wedge G s(a,b) z := by
      refine ⟨z,?_⟩
      intro x y e
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ne,h,hz,zh⟩
      · exact ⟨ne.symm,fun p => h p.symm,zh.symm,hz.symm⟩
    obtain ⟨_,_,ac,cb⟩ := Classical.choose_spec ex a b rfl
    have left := fill_edge ac _ (s.edge _ _ ac)
    have right := fill_edge cb _ (s.edge _ _ cb)
    refine .cons ac left ne (by simp [right]) (.edge cb right) ?_ ?_
    · rw [right]
      simp [fill,t,ex]
    · simp [right]
  · exact (s.word _ _ (nonempty_iff_ne_empty.mpr t)).preserve
      (fun _ _ p => fill_agrees p)

theorem Sketch.complete (s : Sketch G) :
    ∃ r : Routing G, ∀ p, s.table p ⊆ r.table p := by
  have wd : ∀ x y, (fill G s.table s(x,y)).Nonempty → Word G (fill G s.table) x y := by
    intro x y h
    by_cases ne : x ≠ y
    · exact s.fill_word x y ne
    have e : x = y := not_not.mp ne
    subst y
    have empty : s.table s(x,x) = ∅ := by
      by_contra ht
      exact (s.word x x (nonempty_iff_ne_empty.mpr ht)).proper.1 rfl
    have nh : ¬∃ z, Wedge G s(x,x) z := fun ⟨_,hw⟩ => (hw x x rfl).1 rfl
    simp [fill,empty,nh] at h
  have nr : ∀ x y, x ≠ y → ¬G.Adj x y →
      fill G s.table s(x,y) = ∅ → ∃ z, G.Adj x z ∧ G.Adj z y := by
    intro x y ne hn e
    apply s.near x y ne hn
    have inc := fill_includes G s.table s(x,y)
    rw [e] at inc
    exact subset_empty.mp inc
  exact ⟨⟨⟨fill G s.table,fun x y g => fill_edge g _ (s.edge _ _ g),wd,nr⟩,
    s.fill_word⟩,fill_includes _ _⟩

/-- All nonempty walks. They may repeat vertices; a positive-weight
shortest simple path is just as short as any such walk. -/
inductive Trip (G : SimpleGraph V) (w : Sym2 V → ℝ) : V → V → ℝ → Prop
  | edge {x y} : G.Adj x y → Trip G w x y (w s(x,y))
  | join {x z y t u} : Trip G w x z t → Trip G w z y u → Trip G w x y (t+u)

/-- Traversing the unique word, cut at any of its letters. The prefix
check in Word ensures the pieces are its actual substrings. -/
inductive Chosen (G : SimpleGraph V) (I : Table V) (w : Sym2 V → ℝ) : V → V → ℝ → Prop
  | edge {x y} : G.Adj x y → Chosen G I w x y (w s(x,y))
  | split {x z y t u} : z ∈ I s(x,y) → Chosen G I w x z t → Chosen G I w z y u →
      Chosen G I w x y (t+u)

variable {w : Sym2 V → ℝ} {t : ℝ}

def Positive (G : SimpleGraph V) (w : Sym2 V → ℝ) := ∀ a b, G.Adj a b → 0 < w s(a,b)

def Shortest (G : SimpleGraph V) (I : Table V) (w : Sym2 V → ℝ) :=
  ∀ {x y c d}, Chosen G I w x y c → Trip G w x y d → c ≤ d

def Metrizable (G : SimpleGraph V) :=
  ∀ s : Routing G, ∃ w, Positive G w ∧ Shortest G s.table w

theorem Trip.pos (h : Positive G w) (tr : Trip G w a b t) : 0 < t := by
  induction tr with
  | edge adj => exact h _ _ adj
  | join _ _ left right => exact add_pos left right

theorem Chosen.trip (p : Chosen G I w a b t) : Trip G w a b t := by
  induction p with
  | edge g => exact .edge g
  | split _ _ _ left right => exact .join left right

theorem Chosen.reverse (p : Chosen G I w a b t) : Chosen G I w b a t := by
  induction p with
  | edge g => rw [Sym2.eq_swap]; exact .edge g.symm
  | @split x z y c d m _ _ left right =>
    rw [add_comm]
    exact .split (by rw [Sym2.eq_swap]; exact m) right left

theorem Word.chosen (p : Word G I a b) (w : Sym2 V → ℝ) :
    ∃ t, Chosen G I w a b t := by
  induction p with
  | edge g _ => exact ⟨_,.edge g⟩
  | cons g _ _ _ _ eq _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨_,.split (by rw [eq]; exact mem_insert_self _ _) (.edge g) ht⟩

theorem Sketch.away (s : Sketch G) {x z y : V} (hz : z ∈ s.table s(x,y)) :
    x ≠ z ∧ z ≠ y ∧ x ≠ y := by
  obtain ⟨ne,l,r⟩ := (s.word x y ⟨z,hz⟩).proper
  exact ⟨fun e => l (e.symm ▸ hz),fun e => r (e ▸ hz),ne⟩

/-- From any realization take distances, indexed symmetrically. -/
theorem Routing.distances (s : Routing G) (hw : Shortest G s.table w) :
    ∃ d : Sym2 V → ℝ, ∀ x y, x ≠ y → Chosen G s.table w x y (d s(x,y)) := by
  choose! f hf using fun x y h => (s.full x y h).chosen w
  have symm : ∀ x y, f x y = f y x := by
    intro x y
    by_cases ne : x ≠ y
    · exact le_antisymm (hw (hf x y ne) (hf y x ne.symm).reverse.trip)
        (hw (hf y x ne.symm) (hf x y ne).reverse.trip)
    · rw [not_not.mp ne]
  exact ⟨Sym2.lift ⟨f,symm⟩,fun x y h => hf x y h⟩


theorem Chosen.direct (s : Sketch G) (h : G.Adj a b)
    (p : Chosen G s.table w a b t) : t = w s(a,b) := by
  cases p with
  | edge _ => rfl
  | split m _ _ => simp [s.edge _ _ h] at m

/-- Any binary parenthesization starts with the same edge. -/
theorem Chosen.peel (s : Sketch G) (p : Chosen G s.table w a b t)
    {z : V} (g : G.Adj a z) (tail : Word G s.table z b)
    (eq : s.table s(a,b) = insert z (s.table s(z,b)))
    (pre : ∀ c ∈ s.table s(z,b), s.table s(a,c) = insert z (s.table s(z,c))) :
    ∃ u, Chosen G s.table w z b u ∧ t = w s(a,z)+u := by
  induction p generalizing z with
  | edge h =>
    rw [s.edge _ _ h] at eq
    exact (show False by simpa using eq.symm).elim
  | @split x c y i j m left right ih _ =>
    rw [eq,mem_insert] at m
    rcases m with rfl|m
    · exact ⟨_,right,by rw [Chosen.direct s g left]⟩
    · obtain ⟨u,hu,he⟩ := ih g (tail.cut m).1 (pre c m)
        (fun r hr => pre r (tail.subset m hr))
      exact ⟨u+j,.split m hu right,by rw [he,add_assoc]⟩

theorem Word.unique_cost (s : Sketch G) (h : Word G s.table a b)
    {v : ℝ} (p : Chosen G s.table w a b t) (r : Chosen G s.table w a b v) : t = v := by
  induction h generalizing t v with
  | edge g _ => rw [p.direct s g,r.direct s g]
  | cons g _ _ _ tail eq pre ih =>
    obtain ⟨i,pi,pe⟩ := p.peel s g tail eq pre
    obtain ⟨j,rj,re⟩ := r.peel s g tail eq pre
    rw [pe,re,ih pi rj]

#print axioms Chosen.direct
#print axioms Chosen.peel
#print axioms Word.unique_cost

#print axioms Word.proper
#print axioms Word.subset
#print axioms Word.cut
#print axioms Word.preserve
#print axioms fill_edge
#print axioms fill_agrees
#print axioms fill_includes
#print axioms Sketch.fill_word
#print axioms Sketch.complete
#print axioms Trip.pos
#print axioms Chosen.trip
#print axioms Chosen.reverse
#print axioms Word.chosen
#print axioms Sketch.away
#print axioms Routing.distances
end
end Neighborly
