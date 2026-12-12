import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic

/-! Verified residual charts. The fixed long word is 0123. A row a-z-b
is indexed by 64*a+8*b+z for a<b in 0,...,7. Each chart fixes two rows
witnessing the presence of 04 and 34. The entries below supply unit-edge
choices for the two remaining rows, *not* a search performed by Lean. -/
namespace Neighborly.Sharp

def X (p : ℕ) := p >>> 6
def Y (p : ℕ) := (p >>> 3) &&& 7
def Z (p : ℕ) := p &&& 7
def valid (p : ℕ) : Bool := X p < Y p && Z p != X p && Z p != Y p

def edge (x y : ℕ) : ℕ := (1 <<< (8*x+y)) ||| (1 <<< (8*y+x))
def base (p : ℕ) := edge (X p) (Y p)
def left (p : ℕ) := edge (X p) (Z p)
def right (p : ℕ) := edge (Z p) (Y p)
def legs (p : ℕ) := left p ||| right p
def bits (p : ℕ) : ℕ := (1 <<< X p) ||| (1 <<< Y p) ||| (1 <<< Z p)

def chain := edge 0 1 ||| edge 1 2 ||| edge 2 3
def chords := edge 0 2 ||| edge 0 3 ||| edge 1 3
def support (p q : ℕ) := chain ||| legs p ||| legs q
def ban (p q : ℕ) := chords ||| base p ||| base q
def once (p q : ℕ) := 15 ||| bits p ||| bits q
def twice (p q : ℕ) := (15 &&& (bits p ||| bits q)) ||| (bits p &&& bits q)

def row (p q u : ℕ) : Bool :=
  valid u && (base u &&& (support p q ||| ban p q)) == 0 &&
  (legs u &&& ban p q) == 0 && ((once p q ||| bits u) &&& 127) == 127

def pair (p q u v : ℕ) : Bool :=
  u < v && (base u &&& (base v ||| legs v)) == 0 &&
  (base v &&& legs u) == 0 &&
  (bits u &&& 128) == (bits v &&& 128) &&
  ((twice p q ||| bits u ||| bits v) &&& 127) == 127

def domain (p q : ℕ) := (List.range 512).filter (row p q)

/-- At least one leg from each row is kept. -/
def select (t p : ℕ) :=
  if t &&& 3 == 1 then left p else if t &&& 3 == 2 then right p else legs p

def units (p q u v t : ℕ) :=
  chain ||| select t p ||| select (t >>> 2) q ||| select (t >>> 4) u ||| select (t >>> 6) v

def disjoint (a x y : ℕ) : Bool := ((a >>> (8*x)) &&& (a >>> (8*y)) &&& 255) == 0

def fits (a u : ℕ) : Bool := (a &&& legs u) == legs u || disjoint a (X u) (Y u)

def accepts (p q u v t : ℕ) : Bool :=
  let a := units p q u v t
  disjoint a 0 3 && fits a p && fits a q && fits a u && fits a v

def checkRow (ok : ℕ → ℕ → Bool) (good : ℕ → ℕ → ℕ → Bool) (u : ℕ) (ds : List ℕ) (ts : List ℕ) : Bool :=
  let vs := ds.filter (ok u)
  vs.length == ts.length && (vs.zip ts).all fun x => good u x.1 x.2

def check (ok : ℕ → ℕ → Bool) (good : ℕ → ℕ → ℕ → Bool) (ds : List ℕ) (cert : List (List ℕ)) : Bool :=
  ds.length == cert.length &&
  (ds.zip cert).all fun x => checkRow ok good x.1 ds x.2

theorem readZip {α β : Type*} {s : List α} {t : List β} (h : s.length = t.length)
    {x : α} (hx : x ∈ s) : ∃ y, (x,y) ∈ s.zip t := by
  induction s generalizing t with
  | nil => simp at hx
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,List.mem_cons_self⟩
      obtain ⟨y,hy⟩ := ih h hx
      exact ⟨y,List.mem_cons_of_mem _ hy⟩

theorem checked {ok : ℕ → ℕ → Bool} {good : ℕ → ℕ → ℕ → Bool} {u v : ℕ} {ds : List ℕ} {cert : List (List ℕ)}
    (h : check ok good ds cert = true)
    (hu : u ∈ ds) (hv : v ∈ ds) (hp : ok u v = true) :
    ∃ t, good u v t = true := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨length,all⟩ := h
  obtain ⟨ts,ht⟩ := readZip length hu
  have hr : checkRow ok good u ds ts = true := List.all_eq_true.mp all _ ht
  rw [checkRow,Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨len,rows⟩ := hr
  obtain ⟨t,ht⟩ := readZip len (List.mem_filter.mpr ⟨hv,hp⟩)
  exact ⟨t,List.all_eq_true.mp rows _ ht⟩

def Covers (p q : ℕ) := ∀ u ∈ domain p q, ∀ v ∈ domain p q,
  pair p q u v = true → ∃ t, accepts p q u v t = true

#print axioms readZip
#print axioms checked

def labels0 : List ℕ := [46,53,110,117,174,181,238,245,302,309,368,369,370,371,372,375,382,445]
def cert0 : List (List ℕ) := [[1,1,1,1,33,1,1,1],[1,1,1,1,1,33,1,1],[1,1,1,1,4,1],[1,1,1,1,1,4],[1,1,1,1],[1,1,1,1],[1,1],[1,1],[],[],[],[],[],[],[],[],[],[]]
theorem input0 : domain 96 163 = labels0 := by decide +kernel
theorem table0 : check (pair 96 163) (accepts 96 163) labels0 cert0 = true := by decide +kernel
theorem chart0 : Covers 96 163 := by
  unfold Covers
  rw [input0]
  intro u hu v hv hp
  exact checked table0 hu hv hp

#print axioms input0
#print axioms table0
#print axioms chart0


def labels1 : List ℕ := [46,49,52,53,55,62,110,112,114,117,119,126,166,174,177,179,180,181,183,190,242,244,247,254,304,306,307,309,311,318,368,369,370,372,375,382,440,441,442,443,444,445]
def cert1 : List (List ℕ) := [[1,1,1,1,33,8,1,1,8],[1,1,1],[33,33,33],[1,1,1,1,1,8,1,1,8],[],[],[8,1,1,1,8,1,1,8],[1,1,1],[1,1,1,1,1],[8,8,33,8,33,8,8],[],[],[1,1,8,1,1],[1,1,8,8,1,1],[1,1,8,8],[1,65,8,1],[8,8,8],[1,145,1,1],[1,1],[1,1],[1,1,8,1,1],[1],[],[],[33],[8,8,33],[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem input1 : domain 96 236 = labels1 := by decide +kernel
theorem table1 : check (pair 96 236) (accepts 96 236) labels1 cert1 = true := by decide +kernel
theorem chart1 : Covers 96 236 := by
  unfold Covers
  rw [input1]
  intro u hu v hv hp
  exact checked table1 hu hv hp

#print axioms input1
#print axioms table1
#print axioms chart1


def labels2 : List ℕ := [46,49,52,53,55,62,110,112,114,117,119,126,166,174,177,179,180,181,183,190,242,244,245,247,254,304,306,307,311,318,368,369,370,371,375,382,440,441,442,443,444,445]
def cert2 : List (List ℕ) := [[1,1,1,1,33,129,1,1,8],[1,1,1],[33,33,33],[33,33,33,5,33,161,33,33,40],[],[],[33,1,1,1,24,1,1,8],[1,1,1],[1,1,129,1,1],[1,1,1,129,1,1,8],[],[],[1,1,129,8,1,1],[1,1,1,129,8,1],[1,129,1,1],[145,1,1],[33,136,8,8],[1,1,129,1],[1,1],[1,1],[129,1,1],[1],[8],[],[],[33],[136,8,33,8],[1],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem input2 : domain 96 299 = labels2 := by decide +kernel
theorem table2 : check (pair 96 299) (accepts 96 299) labels2 cert2 = true := by decide +kernel
theorem chart2 : Covers 96 299 := by
  unfold Covers
  rw [input2]
  intro u hu v hv hp
  exact checked table2 hu hv hp

#print axioms input2
#print axioms table2
#print axioms chart2


def labels3 : List ℕ := [49,52,55,62,102,110,112,114,116,117,119,126,166,174,177,179,180,181,183,190,242,244,247,254,304,305,306,307,309,311,318,369,370,372,375,382,440,441,442,443,444,445]
def cert3 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2],[34,8],[],[],[2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2],[2,8,18,2,18,2,2,2],[2,2,2,2,130,2,2,2,2,2],[2,2,2,2,2,2,2],[8,8,34,8,34,8,8],[2,2],[2,2],[8],[2],[2,130,2,2,2,8,2],[2,8],[8],[2],[],[],[2,8],[],[],[],[],[2],[8],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem input3 : domain 44 236 = labels3 := by decide +kernel
theorem table3 : check (pair 44 236) (accepts 44 236) labels3 cert3 = true := by decide +kernel
theorem chart3 : Covers 44 236 := by
  unfold Covers
  rw [input3]
  intro u hu v hv hp
  exact checked table3 hu hv hp

#print axioms input3
#print axioms table3
#print axioms chart3


def labels4 : List ℕ := [49,52,55,57,60,62,96,98,101,102,103,106,108,110,111,112,114,116,117,119,120,122,124,125,126,161,163,165,166,167,169,171,172,174,175,177,180,181,183,185,187,188,189,190,234,236,239,250,252,253,312,313,314,315,317,318,369,370,372,375,377,378,379,380,382,440,441,442,444,445]
def cert4 : List (List ℕ) := [[2,2,8,2,2,2,2,2,2],[34,8],[],[],[],[],[18,18,18],[2,8,2,2,8,2,2],[34,34,34,8,8,8,34],[2,2,8,2,2,2,2,2,2],[],[2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2],[2,2,2],[2,8,2,2,66,8,2,2],[2,66,2,2,2,2,2,2,2],[2,8,2,2,2,2,2,2],[8,72,8,136,8,34,8,162,8,8,8],[2,2,2],[],[2,2,2],[],[8,34,136],[2,2,2],[2,2,8,2,2],[24],[2,8],[66,40],[],[8,8,8,8],[2,8],[2,8],[],[2],[2,2,8,2],[8],[],[8],[2,2,2],[],[],[2],[130],[8],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[34],[2],[],[],[],[],[],[],[],[]]
theorem input4 : domain 44 244 = labels4 := by decide +kernel
theorem table4 : check (pair 44 244) (accepts 44 244) labels4 cert4 = true := by decide +kernel
theorem chart4 : Covers 44 244 := by
  unfold Covers
  rw [input4]
  intro u hu v hv hp
  exact checked table4 hu hv hp

#print axioms input4
#print axioms table4
#print axioms chart4


def labels5 : List ℕ := [49,55,57,60,62,96,98,101,103,106,108,110,111,112,114,117,119,120,122,124,125,126,161,163,165,167,169,171,172,174,175,177,179,181,183,185,187,188,189,190,234,236,238,239,250,252,253,254,312,313,314,315,317,369,370,371,375,377,378,379,380,382,440,441,442,443,445]
def cert5 : List (List ℕ) := [[2,2,8,2,2,2,2,2,2],[],[],[],[],[18,18,18],[2,130,2,2,2,8,2,2],[8,34,8,8,34,8],[],[66,2,2,2,2,2,2,2],[2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2],[2,2,2],[18,24,18,18,146,18,18,6],[2,8,2,2,2,2,2,2,2,2],[34,34,34,98,34,34,162,34,34,34],[2,2,2],[],[2,2,2],[],[8,8,8],[2,2,2],[2,2,2,130,2,2],[24],[2,8],[],[8,8,18,8,8],[2,8],[2,8],[],[2],[2,2,2,8,2],[8],[],[8],[2,2,2],[],[],[2],[8],[8],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[8],[2],[],[],[],[],[],[],[],[]]
theorem input5 : domain 44 307 = labels5 := by decide +kernel
theorem table5 : check (pair 44 307) (accepts 44 307) labels5 cert5 = true := by decide +kernel
theorem chart5 : Covers 44 307 := by
  unfold Covers
  rw [input5]
  intro u hu v hv hp
  exact checked table5 hu hv hp

#print axioms input5
#print axioms table5
#print axioms chart5


def labels6 : List ℕ := [49,53,55,57,60,61,62,96,98,103,104,106,110,111,112,114,117,119,120,122,124,125,126,161,163,167,169,171,174,175,177,179,181,183,185,187,188,189,190,234,238,239,250,252,253,254,312,313,314,315,368,369,370,371,375,376,377,378,379,382,440,441,442,443,445]
def cert6 : List (List ℕ) := [[2,2,66,2,2,2,2],[2,2,2,2,2,2],[],[],[],[],[],[18,18,18],[2,2,2,8,2,66,2,18,130],[],[2,2,2,2,2,2],[66,2,2,2,2,2,66,2,130],[2,2,66,2,2,2,2,2],[2,2,2],[18,82,6,18,18,6],[2,66,2,2,2,66,2,130],[8,2,2,9,2,2,2,2],[2,2,2],[],[2,2,2],[],[2,2,2],[2,2,2],[2,2,2,66,130,2,130],[2],[],[2,2,2,66,2,130],[18,9],[],[2],[2,2,66,2,130],[2],[],[2],[2,2,2],[],[],[2],[2],[2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2],[2],[],[],[],[],[],[],[]]
theorem input6 : domain 296 307 = labels6 := by decide +kernel
theorem table6 : check (pair 296 307) (accepts 296 307) labels6 cert6 = true := by decide +kernel
theorem chart6 : Covers 296 307 := by
  unfold Covers
  rw [input6]
  intro u hu v hv hp
  exact checked table6 hu hv hp

#print axioms input6
#print axioms table6
#print axioms chart6

end Neighborly.Sharp
