import Mathlib.Tactic.Abel
import Ledger
import Routes
import Mathlib.Data.Set.Finite.Range

/-! The signed triangular alphabet gives positive shortest routes exactly
when no pair of negative boundary tokens can be assembled on a graph edge. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

def tri (x z y : V) : Row (Sym2 V) :=
  token s(x,z) + token s(z,y) - token s(x,y)

def Apart (x z y : V) := x ≠ z ∧ z ≠ y ∧ x ≠ y

def tiles (I : Table V) : Set (Row (Sym2 V)) :=
  {r | ∃ x z y, Apart x z y ∧
      (r = tri x z y ∨ (z ∈ I s(x,y) ∧ r = -tri x z y))}

theorem tiles_finite [Fintype V] (I : Table V) : (tiles I).Finite := by
  let f := fun u : V × V × V × Bool => if u.2.2.2 then
    tri u.1 u.2.1 u.2.2.1 else -tri u.1 u.2.1 u.2.2.1
  apply (Set.finite_range f).subset
  rintro r ⟨x,z,y,_,g|⟨_,g⟩⟩
  · exact ⟨(x,z,y,true),g.symm⟩
  · exact ⟨(x,z,y,false),g.symm⟩

theorem Packet.enlarge {D : Type*} {A B : Set (Row D)} {r : Row D}
    (h : Packet A r) (sub : A ⊆ B) : Packet B r := by
  induction h with
  | nil => exact .nil
  | tile t => exact .tile (sub t)
  | glue _ _ h₁ h₂ => exact .glue h₁ h₂

theorem tiles_extend {I J : Table V} (h : ∀ p, I p ⊆ J p) : tiles I ⊆ tiles J := by
  rintro r ⟨x,z,y,t,g|⟨hz,g⟩⟩
  · exact ⟨x,z,y,t,Or.inl g⟩
  · exact ⟨x,z,y,t,Or.inr ⟨h _ hz,g⟩⟩

theorem tiles_double (I : Table V) {x y z : V} (h : Apart x z y) :
    Packet (tiles I) (token s(x,y) + token s(x,y)) := by
  have h₁ : tri x y z ∈ tiles I :=
    ⟨x,y,z,⟨h.2.2,h.2.1.symm,h.1⟩,Or.inl rfl⟩
  have h₂ : tri y x z ∈ tiles I :=
    ⟨y,x,z,⟨h.2.2.symm,h.1,h.2.1.symm⟩,Or.inl rfl⟩
  have eq : tri x y z + tri y x z = token s(x,y) + token s(x,y) := by
    unfold tri
    rw [Sym2.eq_swap (a:=y) (b:=x)]
    abel
  rw [← eq]
  exact .glue (.tile h₁) (.tile h₂)

variable [Fintype V]

theorem tiles_edges (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) (I : Table V) :
    ∀ p ∈ G.edgeFinset, Packet (tiles I) (token p + token p) := by
  intro p
  induction p using Sym2.inductionOn with
  | _ x y =>
    intro e
    have adj := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp e)
    have h : ({x,y} : Finset V).card < (univ : Finset V).card := by
      rw [card_pair adj.ne,card_univ]; omega
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card h
    simp only [mem_insert, mem_singleton, not_or] at hz
    exact tiles_double I (z := z) ⟨Ne.symm hz.1,hz.2,adj.ne⟩

theorem tri_value (d : Sym2 V → ℝ) (x z y : V) :
    value (tri x z y) d = d s(x,z) + d s(z,y) - d s(x,y) := by
  have eq : ∀ r t : Row (Sym2 V), value (r-t) d = value r d - value t d := by
    intro r t
    simp only [value, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]
  rw [tri,eq,value_add,value_token,value_token,value_token]

theorem red_value (d : Sym2 V → ℝ) (x z y : V) :
    value (-tri x z y) d = -(d s(x,z) + d s(z,y) - d s(x,y)) := by
  rw [← tri_value]
  simp only [value,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]

def Feasible (I : Table V) (d : Sym2 V → ℝ) :=
  ∀ r ∈ tiles I, 0 ≤ value r d

variable {d : Sym2 V → ℝ} {s : Sketch G}

theorem Feasible.blue {I : Table V} {x z y : V} (h : Feasible I d) (t : Apart x z y) :
    d s(x,y) ≤ d s(x,z) + d s(z,y) := by
  have h₁ := h (tri x z y) ⟨x,z,y,t,Or.inl rfl⟩
  rw [tri_value] at h₁
  exact sub_nonneg.mp h₁

theorem Feasible.red {x z y : V} (h : Feasible s.table d)
    (m : z ∈ s.table s(x,y)) : d s(x,y) = d s(x,z) + d s(z,y) := by
  have t := s.away m
  have h₂ := h (-tri x z y) ⟨x,z,y,t,Or.inr ⟨m,rfl⟩⟩
  rw [red_value] at h₂
  exact le_antisymm (h.blue t) (by linarith)

theorem Feasible.lower {I : Table V} {x y : V} {t : ℝ} (h : Feasible I d)
    (pos : Positive G d) (tr : Trip G d x y t) (ne : x ≠ y) :
    d s(x,y) ≤ t := by
  induction tr with
  | edge _ => exact le_rfl
  | @join x z y a b l r ih ik =>
    by_cases xz : x = z
    · subst z
      exact (ik ne).trans (le_add_of_nonneg_left (l.pos pos).le)
    by_cases zy : z = y
    · subst z
      exact (ih ne).trans (le_add_of_nonneg_right (r.pos pos).le)
    exact (h.blue ⟨xz,zy,ne⟩).trans (add_le_add (ih xz) (ik zy))

theorem Feasible.tight {x y : V} {t : ℝ} (h : Feasible s.table d)
    (p : Chosen G s.table d x y t) : x ≠ y ∧ t = d s(x,y) := by
  induction p with
  | edge g => exact ⟨g.ne,rfl⟩
  | split m _ _ ih ik =>
    exact ⟨(s.away m).2.2,by rw [ih.2,ik.2,← h.red m]⟩

theorem Feasible.optimal (h : Feasible s.table d) (pos : Positive G d) :
    Shortest G s.table d := by
  intro _ _ _ _ p tr
  obtain ⟨ne,e⟩ := h.tight p
  exact e.trans_le (h.lower pos tr ne)

theorem Routing.realizes (s : Routing G) {w : Sym2 V → ℝ} (pos : Positive G w)
    (short : Shortest G s.table w) : ∃ d, Positive G d ∧ Feasible s.table d := by
  obtain ⟨d,hw⟩ := s.distances short
  refine ⟨d,fun x y adj => (hw x y adj.ne).trip.pos pos,?_⟩
  rintro r ⟨x,z,y,t,h⟩
  have left := hw x z t.1
  have right := hw z y t.2.1
  have main := hw x y t.2.2
  rcases h with rfl|⟨m,rfl⟩
  · rw [tri_value]
    exact sub_nonneg.mpr (short main (.join left.trip right.trip))
  · rw [red_value]
    exact neg_nonneg.mpr (sub_nonpos.mpr (short (.split m left right) main.trip))

def Bad (G : SimpleGraph V) (I : Table V) :=
  ∃ p ∈ G.edgeFinset, Packet (tiles I) (-(token p + token p))

theorem positive_iff (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) (I : Table V) :
    ¬Bad G I ↔ ∃ d, Positive G d ∧ Feasible I d := by
  have eq : ∀ d, (∀ p ∈ G.edgeFinset, 0 < d p) ↔ Positive G d := by
    intro d
    constructor
    · exact fun h x y g => h _ (SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr g))
    · intro h p
      induction p using Sym2.inductionOn with
      | _ x y => exact fun he => h x y ((G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he))
  unfold Bad Feasible
  simp only [not_exists,not_and]
  rw [simultaneous (tiles_finite I) G.edgeFinset (tiles_edges n G I)]
  simp only [eq]

theorem no_digon_iff (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Metrizable G ↔ ∀ s : Sketch G, ¬Bad G s.table := by
  constructor
  · intro hm s
    obtain ⟨r,sub⟩ := s.complete
    obtain ⟨w,pos,short⟩ := hm r
    have hf := (positive_iff n G r.table).mpr (r.realizes pos short)
    rintro ⟨p,hp,packet⟩
    exact hf ⟨p,hp,packet.enlarge (tiles_extend sub)⟩
  · intro h r
    obtain ⟨d,pos,feas⟩ := (positive_iff n G r.table).mp (h r.toSketch)
    exact ⟨d,pos,Feasible.optimal (s := r.toSketch) feas pos⟩

#print axioms tiles_finite
#print axioms Packet.enlarge
#print axioms tiles_extend
#print axioms tiles_double
#print axioms tiles_edges
#print axioms tri_value
#print axioms red_value
#print axioms Feasible.blue
#print axioms Feasible.red
#print axioms Feasible.lower
#print axioms Feasible.tight
#print axioms Feasible.optimal
#print axioms Routing.realizes
#print axioms positive_iff
#print axioms no_digon_iff
end
end Neighborly
