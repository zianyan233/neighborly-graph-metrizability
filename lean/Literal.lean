import Routes
import Mathlib.Data.List.Chain

/-! Ordered simple lists and their contiguous substrings.
The table stores only interior sets, not an ordering. Requiring those
sets on every substring recovers the entire order uniquely. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {I : Table V}
variable {a b z : V} {L R : List V}

/-- Between any two positions, the intervening labels are exactly the
corresponding table entry. Symmetric indexing handles reversed paths. -/
def Segments (I : Table V) (P : List V) : Prop :=
  ∀ (xs ys zs : List V) (x y : V), P = xs ++ x :: (ys ++ y :: zs) →
    I s(x,y) = ys.toFinset

/-- An ordinary ordered simple path with prescribed open intervals.
`L` omits the two endpoints. -/
structure Literal (G : SimpleGraph V) (I : Table V) (a b : V) (L : List V) : Prop where
  simple : (a :: (L ++ [b])).Nodup
  chain : (a :: (L ++ [b])).IsChain G.Adj
  sub : Segments I (a :: (L ++ [b]))

theorem Literal.whole (p : Literal G I a b L) : I s(a,b) = L.toFinset :=
  p.sub [] L [] a b rfl

theorem Literal.tail (p : Literal G I a b (z :: L)) : Literal G I z b L := by
  refine ⟨(List.nodup_cons.mp p.simple).2, (List.isChain_cons_cons.mp p.chain).2, ?_⟩
  intro xs ys zs x y eq
  exact p.sub (a :: xs) ys zs x y (congrArg (List.cons a) eq)

theorem Literal.word (p : Literal G I a b L) : Word G I a b := by
  induction L generalizing a with
  | nil => exact .edge (List.isChain_pair.mp p.chain) p.whole
  | cons z L ih =>
    have f := (List.nodup_cons.mp p.simple).1
    have fresh : a ∉ L ∧ a ≠ b := by simp at f; exact f.2
    refine .cons (List.isChain_cons_cons.mp p.chain).1
      (p.sub [] [] (L ++ [b]) a z rfl) fresh.2 ?_ (ih p.tail) ?_ ?_
    · simpa only [p.tail.whole, List.mem_toFinset] using fresh.1
    · rw [p.whole, p.tail.whole, List.toFinset_cons]
    · intro w hw
      rw [p.tail.whole, List.mem_toFinset] at hw
      obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp hw
      rw [p.sub [] (z :: xs) (ys ++ [b]) a w (by simp),
          p.tail.sub [] xs (ys ++ [b]) z w (by simp), List.toFinset_cons]

theorem Word.literal (p : Word G I a b) : ∃ L, Literal G I a b L := by
  induction p with
  | @edge a b g blank =>
    refine ⟨[], by simp [g.ne], List.isChain_pair.mpr g, ?_⟩
    intro xs ys zs x y e
    have lengths := congrArg List.length e
    simp only [List.length_cons, List.length_append, List.length_nil] at lengths
    have lx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have ly : ys = [] := List.length_eq_zero_iff.mp (by omega)
    have lz : zs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys zs
    simp only [List.nil_append, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact blank
  | @cons a z b g blank ne fresh _ eq pre ih =>
    obtain ⟨L,t⟩ := ih
    rw [t.whole,List.mem_toFinset] at fresh
    refine ⟨z :: L, List.nodup_cons.mpr ⟨by simp [g.ne, ne, fresh], t.simple⟩,
      List.isChain_cons_cons.mpr ⟨g,t.chain⟩, ?_⟩
    intro xs ys zs x y e
    cases xs with
    | cons u xs => exact t.sub xs ys zs x y (List.cons.inj e).2
    | nil =>
      obtain ⟨rfl,et⟩ := List.cons.inj e
      cases ys with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj et
        exact blank
      | cons v ys =>
        obtain ⟨rfl,em⟩ := List.cons.inj et
        have ty := t.sub [] ys zs z y (congrArg (List.cons z) em)
        change L ++ [b] = ys ++ (y :: zs) at em
        have hy : y ∈ L ++ [b] := by rw [em]; simp
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · rw [pre y (by rw [t.whole, List.mem_toFinset]; exact hy), ty, List.toFinset_cons]
        · rw [eq, ty, List.toFinset_cons]

/-- A first letter is detected by its empty initial interval; every
later interior letter has the first one in its initial interval. -/
theorem Literal.first (p : Literal G I a b (z :: L)) {w : V}
    (inner : w ∈ I s(a,b)) (blank : I s(a,w) = ∅) : w = z := by
  rw [p.whole, List.mem_toFinset, List.mem_cons] at inner
  rcases inner with h | h
  · exact h
  obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp h
  rw [p.sub [] (z :: xs) (ys ++ [b]) a w (by simp), List.toFinset_cons] at blank
  exact ((insert_nonempty _ _).ne_empty blank).elim

theorem Literal.unique (p : Literal G I a b L) (q : Literal G I a b R) : L = R := by
  have sets := p.whole.symm.trans q.whole
  induction L generalizing a R with
  | nil => exact (List.toFinset_eq_empty_iff _).mp sets.symm |>.symm
  | cons z L ih =>
    cases R with
    | nil => simp at sets
    | cons w R =>
      have e : w = z := p.first (by rw [q.whole]; simp)
        (q.sub [] [] (R ++ [b]) a w rfl)
      subst w
      exact congrArg (List.cons z) (ih p.tail q.tail (p.tail.whole.symm.trans q.tail.whole))

theorem Word.iff_unique_literal : Word G I a b ↔ ∃! L, Literal G I a b L := by
  constructor
  · intro p
    obtain ⟨L,q⟩ := p.literal
    exact ⟨L,q,fun _ h => h.unique q⟩
  · rintro ⟨_,p,_⟩
    exact p.word

/-- An arbitrary contiguous segment is a path for the same table, not
just a list with the correct set of interior vertices. -/
theorem Literal.substring (p : Literal G I a b L) {x y : V} {xs ys zs : List V}
    (e : a :: (L ++ [b]) = xs ++ x :: (ys ++ y :: zs)) : Literal G I x y ys := by
  have eq : a :: (L ++ [b]) = xs ++ ((x :: (ys ++ [y])) ++ zs) := by
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using e
  have s := p.simple
  have c := p.chain
  rw [eq] at s c
  refine ⟨s.of_append_right.of_append_left, c.right_of_append.left_of_append, ?_⟩
  intro us vs ws u v h
  apply p.sub (xs ++ us) vs (ws ++ zs) u v
  rw [eq, h]
  simp

/-- Thus two differently recorded paths in one table agree in order on
any common segment endpoints, after orienting both the same way. -/
theorem Literal.agree {c d x y : V} (p : Literal G I a b L) (q : Literal G I c d R)
    {xs ys zs us vs ws : List V}
    (e : a :: (L ++ [b]) = xs ++ x :: (ys ++ y :: zs))
    (f : c :: (R ++ [d]) = us ++ x :: (vs ++ y :: ws)) : ys = vs :=
  (p.substring e).unique (q.substring f)

theorem Literal.induced (p : Literal G I a b L)
    (blank : ∀ u v, G.Adj u v → I s(u,v) = ∅)
    {x y : V} {xs ys zs : List V}
    (e : a :: (L ++ [b]) = xs ++ x :: (ys ++ y :: zs)) (edge : G.Adj x y) :
    ys = [] := by
  have h := blank x y edge
  rw [p.sub xs ys zs x y e] at h
  exact (List.toFinset_eq_empty_iff _).mp h

theorem Literal.reverse (p : Literal G I a b L) : Literal G I b a L.reverse := by
  have eq : b :: (L.reverse ++ [a]) = (a :: (L ++ [b])).reverse := by simp
  constructor
  · rw [eq]
    exact p.simple.reverse.imp (fun h => Ne.symm h)
  · rw [eq, List.isChain_reverse]
    exact p.chain.imp (fun _ _ g => g.symm)
  · intro xs ys zs x y e
    rw [eq] at e
    have h := congrArg List.reverse e
    have er : a :: (L ++ [b]) = zs.reverse ++ y :: (ys.reverse ++ x :: xs.reverse) := by
      simpa using h
    rw [Sym2.eq_swap, p.sub _ _ _ _ _ er,List.toFinset_reverse]

/-- The literal cost is the sum of edge weights along the ordered list. -/
def wordCost (w : Sym2 V → ℝ) (b : V) : V → List V → ℝ
  | a, [] => w s(a,b)
  | a, z :: L => w s(a,z) + wordCost w b z L

theorem Literal.chosen (p : Literal G I a b L) (w : Sym2 V → ℝ) :
    Chosen G I w a b (wordCost w b a L) := by
  induction L generalizing a with
  | nil => exact .edge (List.isChain_pair.mp p.chain)
  | cons z L ih =>
    exact .split (z := z) (by rw [p.whole]; simp)
      (.edge (List.isChain_cons_cons.mp p.chain).1) (ih p.tail)

/-- Routing data choose one and only one ordered list for every pair
of distinct vertices. The reverse orientation is the reversed list. -/
theorem Routing.ordered (s : Routing G) (ne : a ≠ b) :
    ∃! L, Literal G s.table a b L := Word.iff_unique_literal.mp (s.full _ _ ne)

#print axioms Literal.whole
#print axioms Literal.tail
#print axioms Literal.word
#print axioms Word.literal
#print axioms Literal.first
#print axioms Literal.unique
#print axioms Word.iff_unique_literal
#print axioms Literal.substring
#print axioms Literal.agree
#print axioms Literal.induced
#print axioms Literal.reverse
#print axioms Literal.chosen
#print axioms Routing.ordered

end
end Neighborly
