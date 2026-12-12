import Routes
import Mathlib.Tactic.Linarith

/-! Structural ingredients of the small-deficit theorem: the one-point
metric extension for suppression, and counting in the window graph. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V W : Type*}

/-- A distance on a label set, kept explicit to allow several metrics on
the same set. -/
structure LabelDist (V : Type*) where
  d : V → V → ℝ
  diag : ∀ u, d u u = 0
  symm : ∀ u v, d u v = d v u
  pos : ∀ u v, u ≠ v → 0 < d u v
  tri : ∀ u v t, d u t ≤ d u v + d v t

theorem LabelDist.nonneg (m : LabelDist V) (x y : V) : 0 ≤ m.d x y := by
  by_cases h : x = y
  · subst y; exact (m.diag x).symm.le
  · exact (m.pos x y h).le

/-- Adjoin a point with specified distances to old vertices. -/
def LabelDist.adjoin (m : LabelDist V) (r : V → ℝ)
    (pos : ∀ u, 0 < r u)
    (lip : ∀ u v, r u ≤ m.d u v + r v)
    (span : ∀ u v, m.d u v ≤ r u + r v) : LabelDist (Option V) where
  d i j := match i,j with
    | none, none => 0
    | none, some v => r v
    | some u, none => r u
    | some u, some v => m.d u v
  diag := by rintro (_|u); exact rfl; exact m.diag u
  symm := by rintro (_|u) (_|v) <;> first | rfl | exact m.symm u v
  pos := by
    rintro (_|u) (_|v) h
    · exact (h rfl).elim
    · exact pos v
    · exact pos u
    · exact m.pos u v (fun e => h (congrArg some e))
  tri := by
    rintro (_|u) (_|v) (_|t)
    · exact le_add_of_nonneg_right le_rfl
    · exact le_add_of_nonneg_left le_rfl
    · exact add_nonneg (pos v).le (pos v).le
    · simpa only [m.symm t v, add_comm (m.d v t)] using lip t v
    · exact le_add_of_nonneg_right le_rfl
    · exact span u t
    · exact lip u v
    · exact m.tri u v t

/-- Distances to a new point attached at equal length `t` to each of
`x,y`. The old metric is unchanged if the two new legs span `d x y`. -/
theorem LabelDist.insert_between (m : LabelDist V) (x y : V) {t : ℝ}
    (ht : 0 < t) (hxy : m.d x y ≤ t + t) :
    ∃ D : LabelDist (Option V),
      (∀ u v, D.d (some u) (some v) = m.d u v) ∧
      (∀ u, D.d none (some u) = t + min (m.d x u) (m.d y u)) := by
  let r := fun u => t + min (m.d x u) (m.d y u)
  have pos : ∀ u, 0 < r u := fun u =>
    add_pos_of_pos_of_nonneg ht (le_min (m.nonneg x u) (m.nonneg y u))
  have lip : ∀ u v, r u ≤ m.d u v + r v := by
    intro u v
    unfold r
    rcases le_total (m.d x v) (m.d y v) with h|h
    · rw [min_eq_left h]
      linarith only [min_le_left (m.d x u) (m.d y u), m.tri x v u, m.symm v u]
    · rw [min_eq_right h]
      linarith only [min_le_right (m.d x u) (m.d y u), m.tri y v u, m.symm v u]
  have choice : ∀ u, ∃ a, (a = x ∨ a = y) ∧ r u = t + m.d a u := by
    intro u
    rcases le_total (m.d x u) (m.d y u) with h|h
    · exact ⟨x,Or.inl rfl,congrArg (t + ·) (min_eq_left h)⟩
    · exact ⟨y,Or.inr rfl,congrArg (t + ·) (min_eq_right h)⟩
  have span : ∀ u v, m.d u v ≤ r u + r v := by
    intro u v
    obtain ⟨a,ha,ea⟩ := choice u
    obtain ⟨b,hb,eb⟩ := choice v
    have ab : m.d a b ≤ t + t := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · rw [m.diag]; exact add_nonneg ht.le ht.le
      · exact hxy
      · rw [m.symm]; exact hxy
      · rw [m.diag]; exact add_nonneg ht.le ht.le
    linarith only [ea,eb,ab,m.tri u a v,m.tri a b v,m.symm u a]
  exact ⟨m.adjoin r pos lip span, fun _ _ => rfl, fun _ => rfl⟩

/-- Subdivision lifts *all* old geodesic equalities that traverse xy.
All edges of the augmented graph, including arbitrary other incidences
of the inserted vertex, may be given the resulting metric distances. -/
theorem LabelDist.subdivide (m : LabelDist V) {x y : V} (h : x ≠ y) :
    ∃ D : LabelDist (Option V),
      (∀ u v, D.d (some u) (some v) = m.d u v) ∧
      D.d (some x) none + D.d none (some y) = m.d x y ∧
      ∀ u v, m.d u v = m.d u x + m.d x y + m.d y v →
        D.d (some u) (some v) =
        D.d (some u) (some x) + D.d (some x) none +
        D.d none (some y) + D.d (some y) (some v) := by
  obtain ⟨D,old,rad⟩ := m.insert_between x y
    (half_pos (m.pos x y h)) (by rw [add_halves])
  have split : D.d (some x) none + D.d none (some y) = m.d x y := by
    rw [D.symm (some x), rad, rad, m.diag, m.diag,
      min_eq_left (m.nonneg y x), min_eq_right (m.nonneg x y), add_zero, add_halves]
  refine ⟨D,old,split,?_⟩
  intro u v huv
  rw [old, old, old, huv, ← split, ← add_assoc]

/-- If the removed vertex was an endpoint, a single new leg suffices. -/
theorem LabelDist.leaf (m : LabelDist V) (x : V) :
    ∃ D : LabelDist (Option V),
      (∀ u v, D.d (some u) (some v) = m.d u v) ∧
      ∀ u, D.d none (some u) = D.d none (some x) + D.d (some x) (some u) := by
  obtain ⟨D,old,rad⟩ := m.insert_between x x (t := 1) zero_lt_one
    (by rw [m.diag]; exact add_nonneg zero_le_one zero_le_one)
  refine ⟨D,old,?_⟩
  intro u
  simp only [rad, old, min_self, m.diag, add_zero]

/-- Vertices of J are distinct two-step windows of three-step words.
Each edge of J is a pair of consecutive windows. Their two centers
are adjacent and each is an outer letter of the other window.
This is an abstract interface, not a numerical assertion about J. -/
structure WindowData (G : SimpleGraph V) (J : SimpleGraph W) where
  mid : W → V
  left : W → V
  right : W → V
  chordless : ∀ i, ¬ G.Adj (left i) (right i)
  meet : ∀ {i j}, J.Adj i j → G.Adj (mid i) (mid j)
  arm : ∀ {i j}, J.Adj i j → mid j = left i ∨ mid j = right i

variable {G : SimpleGraph V} {J : SimpleGraph W}

/-- If three windows pairwise concatenate, the other two centers are
the first window's endpoints and adjacent, contradicting chordlessness. -/
theorem WindowData.no_triangle (p : WindowData G J) {i j k : W}
    (a : J.Adj i j) (b : J.Adj i k) (c : J.Adj j k) : False := by
  have e := p.meet c
  rcases p.arm a with h|h <;> rcases p.arm b with t|t <;> rw [h,t] at e
  · exact e.ne rfl
  · exact p.chordless i e
  · exact p.chordless i e.symm
  · exact e.ne rfl

theorem WindowData.three [Fintype W] (p : WindowData G J) (h : Fintype.card W = 3) :
    J.edgeFinset.card ≤ 2 := by
  obtain ⟨i,j,k,a,b,c,_⟩ := card_eq_three.mp
    (show (univ : Finset W).card = 3 from card_univ.trans h)
  have lt : J < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    exact p.no_triangle (by rw [e]; exact (SimpleGraph.top_adj i j).mpr a)
      (by rw [e]; exact (SimpleGraph.top_adj i k).mpr b)
      (by rw [e]; exact (SimpleGraph.top_adj j k).mpr c)
  have t := card_lt_card (SimpleGraph.edgeFinset_strict_mono lt)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,h] at t
  exact Nat.le_of_lt_succ t

/-- In the absence of longer words, H windows and S maximal short words
account for H+S+#E(J) nonedges. All vertices occur at least twice in the
maximal words following suppression. The only non-unit cases left by a
budget of seven nonedges have the following exact sizes. -/
theorem WindowData.residual [Fintype W] (p : WindowData G J)
    {n S : ℕ} (large : 7 ≤ n) (long : 0 < J.edgeFinset.card)
    (budget : J.edgeFinset.card + S + Fintype.card W ≤ 7)
    (twice : 2*n ≤ 4*J.edgeFinset.card + 3*S) :
    (J.edgeFinset.card = 1 ∧ Fintype.card W = 2 ∧ S = 4 ∧ (n = 7 ∨ n = 8)) ∨
    (J.edgeFinset.card = 2 ∧ Fintype.card W = 3 ∧ S = 2 ∧ n = 7) := by
  have t := J.card_edgeFinset_le_card_choose_two
  have small : Fintype.card W = 0 ∨ Fintype.card W = 1 ∨
      Fintype.card W = 2 ∨ Fintype.card W = 3 := by omega
  rcases small with h|h|h|h
  · rw [h] at t
    change J.edgeFinset.card ≤ 0 at t
    omega
  · rw [h] at t
    change J.edgeFinset.card ≤ 0 at t
    omega
  · rw [h] at t
    change J.edgeFinset.card ≤ 1 at t
    omega
  · have := p.three h
    omega

#print axioms LabelDist.nonneg
#print axioms LabelDist.insert_between
#print axioms LabelDist.subdivide
#print axioms LabelDist.leaf
#print axioms WindowData.no_triangle
#print axioms WindowData.three
#print axioms WindowData.residual

end
end Neighborly
