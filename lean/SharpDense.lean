import Triangles

/-! An exact seven-label obstruction with 13 edges. Labels 0,1,2,3,4,5,6
stand respectively for a,b,c,s,t,x,y. Four optional chords have all been
added to the familiar subdivided K₂,₄. -/
namespace Neighborly.Sharp

abbrev Point := Fin 7
def NA (p : Sym2 Point) : Finset Point :=
  if p = s(0,2) then {4} else
  if p = s(1,2) then {3} else
  if p = s(1,5) then {4,6} else
  if p = s(4,5) then {6} else
  if p = s(1,6) then {4} else
  if p = s(0,6) then {3,5} else
  if p = s(3,6) then {5} else
  if p = s(0,5) then {3} else ∅

def dense : SimpleGraph Point where
  Adj x y := x ≠ y ∧ NA s(x,y) = ∅
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel dense.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ NA s(x,y) = ∅))

theorem dense_count : dense.edgeFinset.card = 13 := by decide +kernel

theorem wedge (a b c : Point) (l : dense.Adj a b) (r : dense.Adj b c)
    (ne : a ≠ c) (m : NA s(a,c) = {b}) : Word dense NA a c := by
  refine .cons l l.2 ne (by simp [r.2]) (.edge r r.2) ?_ ?_
  · rw [m,r.2]; rfl
  · simp [r.2]

theorem four (a b c d : Point) (l : dense.Adj a b) (mid : dense.Adj b c)
    (r : dense.Adj c d) (ne : a ≠ d) (ac : a ≠ c) (bd : b ≠ d)
    (f : NA s(a,c) = {b}) (suf : NA s(b,d) = {c})
    (m : NA s(a,d) = {b,c}) : Word dense NA a d := by
  refine .cons l l.2 ne (by simp [suf,ac]) (wedge _ _ _ mid r bd suf) ?_ ?_
  · rw [m,suf]; congr 2
    exact Subsingleton.elim _ _
  · intro w hw
    rw [suf,Finset.mem_singleton] at hw
    subst w
    rw [f,mid.2]; rfl

theorem support : ∀ a b : Point, NA s(a,b) ≠ ∅ →
    (a=0 ∧ b=2) ∨ (a=1 ∧ b=2) ∨ (a=1 ∧ b=5) ∨ (a=4 ∧ b=5) ∨
    (a=1 ∧ b=6) ∨ (a=0 ∧ b=6) ∨ (a=3 ∧ b=6) ∨ (a=0 ∧ b=5) ∨
    (a=2 ∧ b=0) ∨ (a=2 ∧ b=1) ∨ (a=5 ∧ b=1) ∨ (a=5 ∧ b=4) ∨
    (a=6 ∧ b=1) ∨ (a=6 ∧ b=0) ∨ (a=6 ∧ b=3) ∨ (a=5 ∧ b=0) := by decide +kernel

theorem dense_words : ∀ a b : Point, (NA s(a,b)).Nonempty → Word dense NA a b := by
  have ac : Word dense NA 0 2 := by apply wedge 0 4 2 <;> decide +kernel
  have bc : Word dense NA 1 2 := by apply wedge 1 3 2 <;> decide +kernel
  have bx : Word dense NA 1 5 := by apply four 1 4 6 5 <;> decide +kernel
  have tx : Word dense NA 4 5 := by apply wedge 4 6 5 <;> decide +kernel
  have byy : Word dense NA 1 6 := by apply wedge 1 4 6 <;> decide +kernel
  have ay : Word dense NA 0 6 := by apply four 0 3 5 6 <;> decide +kernel
  have sy : Word dense NA 3 6 := by apply wedge 3 5 6 <;> decide +kernel
  have ax : Word dense NA 0 5 := by apply wedge 0 3 5 <;> decide +kernel
  intro a b h
  rcases support a b h.ne_empty with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ac
  · exact bc
  · exact bx
  · exact tx
  · exact byy
  · exact ay
  · exact sy
  · exact ax
  · exact ac.reverse
  · exact bc.reverse
  · exact bx.reverse
  · exact tx.reverse
  · exact byy.reverse
  · exact ay.reverse
  · exact sy.reverse
  · exact ax.reverse

def denseSketch : Sketch dense where
  table := NA
  edge := fun _ _ h => h.2
  word := dense_words
  near := fun _ _ ne na e => (na ⟨ne,e⟩).elim

theorem dense_forbidden : ¬Metrizable dense := by
  intro h
  have n : 3 ≤ Fintype.card Point := by decide
  obtain ⟨d,pos,f⟩ := (positive_iff n dense denseSketch.table).mp
    ((no_digon_iff n dense).mp h denseSketch)
  have red (a z b : Point) (m : z ∈ NA s(a,b)) :
      d s(a,b) = d s(a,z) + d s(z,b) := Feasible.red (s:=denseSketch) f m
  have blue (a z b : Point) (t : Apart a z b) :
      d s(a,b) ≤ d s(a,z) + d s(z,b) := f.blue t
  have xy := pos 5 6 (by decide)
  have rev : d s(6,5) = d s(5,6) := by rw [Sym2.eq_swap]
  linarith [red 0 4 2 (by decide), red 1 3 2 (by decide),
    red 1 4 5 (by decide), red 4 6 5 (by decide),
    red 0 3 6 (by decide), red 3 5 6 (by decide),
    blue 0 3 2 (by unfold Apart;decide), blue 1 4 2 (by unfold Apart;decide),
    blue 1 3 5 (by unfold Apart;decide), blue 0 4 6 (by unfold Apart;decide)]

#print axioms dense_count
#print axioms wedge
#print axioms four
#print axioms support
#print axioms dense_words
#print axioms dense_forbidden
end Neighborly.Sharp
