import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Integral elimination for signed pair ledgers. A packet uses only addition,
so it is an actual finite collection of atomic signed tiles, not an arbitrary
combination with real coefficients. -/
namespace Neighborly
noncomputable section
open Finset
open scoped Classical

abbrev Row (D : Type*) := D → ℤ

variable {D : Type*}

def token (p : D) : Row D := fun j => if j = p then 1 else 0

inductive Packet (A : Set (Row D)) : Row D → Prop
  | nil : Packet A 0
  | tile {r} : r ∈ A → Packet A r
  | glue {r s} : Packet A r → Packet A s → Packet A (r+s)

theorem Packet.repeat {A : Set (Row D)} {r : Row D}
    (hr : Packet A r) (n : ℕ) : Packet A (n • r) := by
  induction n with
  | zero => simpa using (Packet.nil (A := A))
  | succ n ih => rw [succ_nsmul]; exact .glue ih hr

variable [Fintype D]

def value (r : Row D) (x : D → ℝ) : ℝ := ∑ j, (r j : ℝ) * x j

theorem value_add (r s : Row D) (x : D → ℝ) :
    value (r+s) x = value r x + value s x := by
  simp [value,add_mul,sum_add_distrib]

theorem value_repeat (n : ℕ) (r : Row D) (x : D → ℝ) :
    value (n • r) x = (n:ℝ) * value r x := by
  simp [value,mul_sum,mul_assoc]

theorem value_token (p : D) (x : D → ℝ) : value (token p) x = x p := by
  simp [value,token]

theorem value_right_add (r : Row D) (x y : D → ℝ) :
    value r (x+y) = value r x + value r y := by
  simp [value,mul_add,sum_add_distrib]

theorem value_bump (r : Row D) (x : D → ℝ) (i : D) (t : ℝ) :
    value r (x + fun j => if j = i then t else 0) = value r x + (r i:ℝ) * t := by
  rw [value_right_add]
  simp [value]

theorem Packet.sound {A : Set (Row D)} {r : Row D} {x : D → ℝ}
    (hr : Packet A r) (hx : ∀ a ∈ A, 0 ≤ value a x) : 0 ≤ value r x := by
  induction hr with
  | nil => simp [value]
  | tile ha => exact hx _ ha
  | glue _ _ ih ik => rw [value_add]; exact add_nonneg ih ik

omit [Fintype D] in
def cross (i : D) (a b : Row D) : Row D := (-b i).toNat • a + (a i).toNat • b

omit [Fintype D] in
theorem cross_at {i : D} {a b : Row D} (ha : 0 < a i) (hb : b i < 0) (j : D) :
    cross i a b j = (-b i)*a j + a i*b j := by
  change (-b i).toNat • a j + (a i).toNat • b j = _
  simp only [nsmul_eq_mul,
    Int.toNat_of_nonneg (neg_nonneg.mpr hb.le),Int.toNat_of_nonneg ha.le]

theorem cross_value {i : D} {a b : Row D} (ha : 0 < a i) (hb : b i < 0) (x : D → ℝ) :
    value (cross i a b) x = -(b i:ℝ)*value a x + (a i:ℝ)*value b x := by
  unfold value
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [cross_at ha hb]
  push_cast
  ring

def cut (i : D) (s : Finset (Row D)) : Finset (Row D) :=
  (s.filter (fun a => a i = 0)) ∪
    ((s.filter (fun a => 0 < a i)) ×ˢ (s.filter (fun b => b i < 0))).image
      (fun p => cross i p.1 p.2)

theorem cut_cases {i : D} {s : Finset (Row D)} {r : Row D} (hr : r ∈ cut i s) :
    (r ∈ s ∧ r i = 0) ∨
      (∃ a ∈ s, ∃ b ∈ s, 0 < a i ∧ b i < 0 ∧ r = cross i a b) := by
  rcases mem_union.mp hr with h|h
  · exact Or.inl (mem_filter.mp h)
  · obtain ⟨⟨a,b⟩,hmem,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hmem
    exact Or.inr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,
      (mem_filter.mp ha).2,(mem_filter.mp hb).2,rfl⟩

theorem cut_packet {A : Set (Row D)} {s : Finset (Row D)} (i : D)
    (hs : ∀ r ∈ s, Packet A r) : ∀ r ∈ cut i s, Packet A r := by
  intro r hr
  rcases cut_cases hr with h|⟨a,ha,b,hb,_,_,rfl⟩
  · exact hs r h.1
  · exact .glue ((hs a ha).repeat _) ((hs b hb).repeat _)


/-- With all rows involving one variable projected away, the remaining
lower and upper bounds for that variable can always be interpolated. -/
theorem lift_cut {i : D} {s : Finset (Row D)} {x : D → ℝ}
    (hx : ∀ r ∈ cut i s, 0 ≤ value r x) :
    ∃ t : ℝ, ∀ r ∈ s, 0 ≤ value r x + (r i : ℝ) * t := by
  let P := s.filter (fun r => 0 < r i)
  let N := s.filter (fun r => r i < 0)
  let lo := fun r => -value r x / (r i : ℝ)
  let hi := fun r => value r x / -(r i : ℝ)
  have crossok : ∀ a ∈ P, ∀ b ∈ N, lo a ≤ hi b := by
    intro a ha b hb
    have pa := (mem_filter.mp ha).2
    have nb := (mem_filter.mp hb).2
    have hu := hx (cross i a b) (mem_union_right _ (mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
    rw [cross_value pa nb] at hu
    apply (div_le_div_iff₀ (by exact_mod_cast pa : 0 < (a i:ℝ))
      (neg_pos.mpr (Int.cast_lt_zero.mpr nb))).mpr
    linarith
  have sep : ∃ t, (∀ a ∈ P, lo a ≤ t) ∧ (∀ b ∈ N, t ≤ hi b) := by
    rcases P.eq_empty_or_nonempty with h|h
    · rcases N.eq_empty_or_nonempty with g|g
      · exact ⟨0,by simp [h,g]⟩
      · obtain ⟨b,_,hb⟩ := N.exists_min_image hi g
        exact ⟨hi b,by simp [h],hb⟩
    · obtain ⟨a,ha,hh⟩ := P.exists_max_image lo h
      exact ⟨lo a,hh,crossok a ha⟩
  obtain ⟨t,lower,upper⟩ := sep
  refine ⟨t,?_⟩
  intro r hr
  rcases lt_trichotomy (r i) 0 with hn|hz|hp
  · have hu := (le_div_iff₀ (neg_pos.mpr (Int.cast_lt_zero.mpr hn))).mp
      (upper r (mem_filter.mpr ⟨hr,hn⟩))
    linarith
  · have hv := hx r (mem_union_left _ (mem_filter.mpr ⟨hr,hz⟩))
    simpa [hz] using hv
  · have hl := (div_le_iff₀ (by exact_mod_cast hp : 0 < (r i:ℝ))).mp
      (lower r (mem_filter.mpr ⟨hr,hp⟩))
    linarith

theorem supports_cut {p i : D} {s : Finset (Row D)} {J : Finset D}
    (hs : ∀ r ∈ s, ∀ j ∉ insert i J, j ≠ p → r j = 0) :
    ∀ r ∈ cut i s, ∀ j ∉ J, j ≠ p → r j = 0 := by
  intro r hr j hj ne
  rcases cut_cases hr with ⟨hmem,hz⟩|⟨a,ha,b,hb,hp,hn,rfl⟩
  · by_cases e : j = i
    · rw [e,hz]
    · exact hs _ hmem j (by simp [e,hj]) ne
  · rw [cross_at hp hn]
    by_cases e : j = i
    · rw [e]; ring
    · have hj' : j ∉ insert i J := by simp [e,hj]
      rw [hs _ ha j hj' ne,hs _ hb j hj' ne]
      simp

omit [Fintype D] in
/-- Two positive tokens are available for any label pair from two
ordinary triangles. This reduces any forced-zero certificate at p to a
boundary of exactly two negative copies of p. -/
theorem digon_reduce {A : Set (Row D)} {p : D} (hp : Packet A (token p + token p))
    {r : Row D} (hr : Packet A r) (zero : ∀ j, j ≠ p → r j = 0) (neg : r p < 0) :
    Packet A (-(token p + token p)) := by
  let n := (-r p - 1).toNat
  have hn : (n : ℤ) = -r p - 1 := Int.toNat_of_nonneg (by omega)
  have he : r+r+n • (token p + token p) = -(token p + token p) := by
    funext j
    change r j + r j + n • (token p j + token p j) = -(token p j + token p j)
    by_cases h : j = p
    · rw [h]
      simp only [nsmul_eq_mul,token,if_true,hn]
      ring
    · simp [zero _ h,token,h]
  rw [← he]
  exact .glue (.glue hr hr) (hp.repeat n)

/-- No negative digon means a positive evaluation at p, even when the
other rows have zero slack. -/
theorem lift_all {A : Set (Row D)} {p : D} (hp : Packet A (token p + token p))
    (ok : ¬Packet A (-(token p + token p))) (J : Finset D) (off : p ∉ J)
    (s : Finset (Row D)) (hs : ∀ r ∈ s, Packet A r)
    (supp : ∀ r ∈ s, ∀ j ∉ J, j ≠ p → r j = 0) :
    ∃ x : D → ℝ, x p = 1 ∧ ∀ r ∈ s, 0 ≤ value r x := by
  induction J using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨fun _ => 1,rfl,?_⟩
    intro r hr
    have hzero : ∀ j, j ≠ p → r j = 0 := fun j => supp r hr j (by simp)
    have hnon : 0 ≤ r p := le_of_not_gt fun hn =>
      ok (digon_reduce hp (hs r hr) hzero hn)
    unfold value
    rw [sum_eq_single p]
    · simpa using hnon
    · exact fun j _ hj => by simp [hzero j hj]
    · simp
  | @insert i J _ ih =>
    obtain ⟨hne,off'⟩ := not_or.mp (mt mem_insert.mpr off)
    obtain ⟨x,xp,hx⟩ := ih off' (cut i s) (cut_packet i hs) (supports_cut supp)
    obtain ⟨t,ht⟩ := lift_cut hx
    refine ⟨x + fun j => if j = i then t else 0, by simp [hne,xp],?_⟩
    intro r hr
    rw [value_bump]
    exact ht r hr

theorem packet_alternative {A : Set (Row D)} (fin : A.Finite) {p : D}
    (hp : Packet A (token p + token p)) :
    (¬Packet A (-(token p + token p))) ↔
      ∃ x : D → ℝ, x p = 1 ∧ ∀ r ∈ A, 0 ≤ value r x := by
  constructor
  · intro h
    obtain ⟨x,hp',hx⟩ := lift_all hp h (univ.erase p) (by simp)
      fin.toFinset (fun _ h => .tile (fin.mem_toFinset.mp h))
      (by intro _ _ j hj hn; simp [hn] at hj)
    exact ⟨x,hp',fun _ h => hx _ (fin.mem_toFinset.mpr h)⟩
  · rintro ⟨x,hx,h⟩ bad
    have hh := bad.sound h
    have eq : value (-(token p + token p)) x = -(value (token p + token p) x) := by
      simp only [value,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]
    rw [eq,value_add,value_token,hx] at hh
    linarith


theorem value_sum {I : Type*} (U : Finset I) (r : Row D) (x : I → D → ℝ) :
    value r (fun p => ∑ j ∈ U, x j p) = ∑ j ∈ U, value r (x j) := by
  simp only [value,mul_sum]
  exact sum_comm

/-- It suffices to exclude one-pair negative digons: witnesses positive
on separate designated edges can be added without cancellation. -/
theorem simultaneous {A : Set (Row D)} (fin : A.Finite) (S : Finset D)
    (hp : ∀ p ∈ S, Packet A (token p + token p)) :
    (∀ p ∈ S, ¬Packet A (-(token p + token p))) ↔
      ∃ x : D → ℝ, (∀ p ∈ S, 0 < x p) ∧ ∀ r ∈ A, 0 ≤ value r x := by
  constructor
  · intro h
    choose! x hx hy using fun p ph => (packet_alternative fin (hp p ph)).mp (h p ph)
    refine ⟨(fun i => ∑ p ∈ S, x p i),?_,?_⟩
    · intro p ph
      apply sum_pos'
      · intro j jh
        have hn := (hp p ph).sound (hy j jh)
        rw [value_add,value_token] at hn
        linarith
      · exact ⟨p,ph,by rw [hx p ph]; norm_num⟩
    · intro r hr
      rw [value_sum]
      exact sum_nonneg fun j jh => hy j jh r hr
  · rintro ⟨x,hx,h⟩ p ph bad
    have hn := bad.sound h
    have eq : value (-(token p + token p)) x = -(value (token p + token p) x) := by
      simp only [value,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]
    rw [eq,value_add,value_token] at hn
    linarith [hx p ph]

#print axioms value_add
#print axioms value_repeat
#print axioms value_token
#print axioms value_right_add
#print axioms value_bump
#print axioms value_sum
#print axioms simultaneous
#print axioms Packet.repeat
#print axioms Packet.sound
#print axioms cross_at
#print axioms cross_value
#print axioms cut_cases
#print axioms cut_packet
#print axioms lift_cut
#print axioms supports_cut
#print axioms digon_reduce
#print axioms lift_all
#print axioms packet_alternative
end
end Neighborly
