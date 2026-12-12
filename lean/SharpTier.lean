import SharpStructure

/-! The distance associated with a unit subgraph. H contains all steps
of the displayed words; A consists of the selected unit steps. H need
not contain unused host edges. -/
namespace Neighborly.Sharp
open scoped Classical
noncomputable section

variable {V : Type*} {A H : SimpleGraph V} {w x y z : V}

def Via (A : SimpleGraph V) (x y : V) := ∃ z, A.Adj x z ∧ A.Adj z y

theorem via_comm (A : SimpleGraph V) (x y : V) : Via A x y ↔ Via A y x :=
  ⟨fun ⟨z,g,h⟩ => ⟨z,h.symm,g.symm⟩,fun ⟨z,g,h⟩ => ⟨z,h.symm,g.symm⟩⟩

def tier (A H : SimpleGraph V) (x y : V) : ℝ :=
  if x = y then 0 else if A.Adj x y then 1 else if H.Adj x y ∨ Via A x y then 2 else 3

theorem tier_bounds (A H : SimpleGraph V) (h : x ≠ y) :
    1 ≤ tier A H x y ∧ tier A H x y ≤ 3 := by
  rw [tier, if_neg h]
  split_ifs <;> norm_num

theorem tier_two (g : ¬A.Adj x y) (n : x ≠ y) :
    2 ≤ tier A H x y := by
  rw [tier,if_neg n,if_neg g]
  split <;> norm_num

theorem tier_one (g : A.Adj x y) (H : SimpleGraph V) : tier A H x y = 1 := by
  rw [tier,if_neg g.ne,if_pos g]

theorem tier_three (sub : A ≤ H) (n : x ≠ y) (miss : ¬H.Adj x y) (blocked : ¬ Via A x y) :
    tier A H x y = 3 := by
  rw [tier,if_neg n,if_neg (fun g => miss (sub g)),if_neg (not_or.mpr ⟨miss,blocked⟩)]

theorem tier_diag (A H : SimpleGraph V) (x : V) : tier A H x x = 0 := by simp [tier]

theorem tier_nonneg (A H : SimpleGraph V) (x y : V) : 0 ≤ tier A H x y := by
  by_cases n : x = y
  · subst y; rw [tier_diag]
  · exact zero_le_one.trans (tier_bounds A H n).1

theorem tier_triangle (A H : SimpleGraph V) (x y z : V) :
    tier A H x z ≤ tier A H x y + tier A H y z := by
  by_cases a : x = y
  · subst y; rw [tier_diag,zero_add]
  by_cases b : y = z
  · subst z; rw [tier_diag,add_zero]
  by_cases c : x = z
  · subst z; rw [tier_diag]; exact add_nonneg (tier_nonneg _ _ _ _) (tier_nonneg _ _ _ _)
  by_cases l : A.Adj x y
  · by_cases r : A.Adj y z
    · rw [tier_one l,tier_one r,tier,if_neg c,if_pos (Or.inr (show Via A x z from ⟨y,l,r⟩))]
      split <;> norm_num
    · linarith [(tier_bounds A H c).2,(tier_bounds A H a).1,tier_two (H:=H) r b]
  · linarith [(tier_bounds A H c).2,(tier_bounds A H b).1,tier_two (H:=H) l a]

def metric (A H : SimpleGraph V) : Neighborly.LabelDist V where
  d := tier A H
  diag := tier_diag _ _
  symm := by
    intro x y
    by_cases e : x = y
    · subst y;rfl
    simp only [tier,if_neg e,if_neg (Ne.symm e)]
    have a : A.Adj x y ↔ A.Adj y x := ⟨fun g => g.symm,fun g => g.symm⟩
    have h : H.Adj x y ↔ H.Adj y x := ⟨fun g => g.symm,fun g => g.symm⟩
    rw [a,h,via_comm]
  pos := fun _ _ n => zero_lt_one.trans_le (tier_bounds _ _ n).1
  tri := tier_triangle _ _

theorem long_cost (sub : A ≤ H) (n : x ≠ y) (miss : ¬H.Adj x y)
    (blocked : ¬Via A x y) (l : A.Adj x z) (m : A.Adj z w) (r : A.Adj w y) :
    (metric A H).d x y = (metric A H).d x z + (metric A H).d z w + (metric A H).d w y := by
  change tier A H x y = tier A H x z + tier A H z w + tier A H w y
  rw [tier_three sub n miss blocked,tier_one l,tier_one m,tier_one r]
  norm_num

theorem short_cost (sub : A ≤ H) (n : x ≠ y) (miss : ¬H.Adj x y)
    (l : H.Adj x z) (r : H.Adj z y)
    (keep : A.Adj x z ∨ A.Adj z y)
    (test : (A.Adj x z ∧ A.Adj z y) ∨ ¬Via A x y) :
    (metric A H).d x y = (metric A H).d x z + (metric A H).d z y := by
  change tier A H x y = tier A H x z + tier A H z y
  rcases test with ⟨a,b⟩|none
  · rw [tier_one a,tier_one b,tier,if_neg n,if_neg (fun g => miss (sub g)),
      if_pos (Or.inr (show Via A x y from ⟨z,a,b⟩))]
    norm_num
  · rw [tier_three sub n miss none]
    rcases keep with a|b
    · have notb : ¬A.Adj z y := fun b => none ⟨z,a,b⟩
      rw [tier_one a,tier,if_neg r.ne,if_neg notb,if_pos (Or.inl r)]
      norm_num
    · have nota : ¬A.Adj x z := fun a => none ⟨z,a,b⟩
      rw [tier_one b,tier,if_neg l.ne,if_neg nota,if_pos (Or.inl l)]
      norm_num

#print axioms via_comm
#print axioms tier_bounds
#print axioms tier_two
#print axioms tier_one
#print axioms tier_three
#print axioms tier_diag
#print axioms tier_nonneg
#print axioms tier_triangle
#print axioms long_cost
#print axioms short_cost

end
end Neighborly.Sharp
