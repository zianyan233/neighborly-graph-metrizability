import Sparse

/-! An explicit local compatibility test. Each vertex of a color is a
single word, with no entries at all outside its own alphabet. A rainbow
clique chooses one such vertex per marked or distant unordered pair. -/
namespace Neighborly
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {I J M : Table V} {a b : V}

def Inside (S : Finset V) (p : Sym2 V) := ∃ x ∈ S, ∃ y ∈ S, p = s(x,y)

theorem inside_pair {S : Finset V} : Inside S s(a,b) ↔ a ∈ S ∧ b ∈ S := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  · exact fun h => ⟨a,h.1,b,h.2,rfl⟩

def Localize (S : Finset V) (I : Table V) (p : Sym2 V) :=
  if Inside S p then I p else ∅

theorem Word.local_transfer (w : Word G I a b) {S : Finset V} (ha : a ∈ S)
    (hb : b ∈ S) (hm : I s(a,b) ⊆ S) (eq : ∀ x ∈ S, ∀ y ∈ S, J s(x,y) = I s(x,y)) :
    Word G J a b := by
  induction w with
  | edge g e => exact .edge g ((eq _ ha _ hb).trans e)
  | @cons a z b g bl ne fr tail t pre ih =>
    rw [t,insert_subset_iff] at hm
    obtain ⟨hz,hsub⟩ := hm
    refine .cons g ((eq _ ha _ hz).trans bl) ne (by rw [eq _ hz _ hb]; exact fr)
      (ih hz hb hsub) ?_ ?_
    · rw [eq _ ha _ hb,eq _ hz _ hb,t]
    · intro c hc
      rw [eq _ hz _ hb] at hc
      rw [eq _ ha _ (hsub hc),eq _ hz _ (hsub hc),pre c hc]

def Color (G : SimpleGraph V) (M : Table V) :=
  {p : Sym2 V // ∃ x y, p = s(x,y) ∧ x ≠ y ∧ Need G M x y}

structure Vertex (k : Color G M) where
  S : Finset V
  code : Table V
  path : ∃ x y, k.val = s(x,y) ∧ Word G code x y ∧ S = insert x (insert y (code k.val))
  marked : M k.val ⊆ code k.val
  blank : ∀ x y, G.Adj x y → code s(x,y) = ∅
  outside : ∀ p, ¬Inside S p → code p = ∅

variable {k l : Color G M}

theorem Vertex.on_color (c : Vertex k) (e : k.val = s(a,b)) :
    Word G c.code a b ∧ a ∈ c.S ∧ b ∈ c.S ∧ c.code s(a,b) ⊆ c.S := by
  obtain ⟨x,y,h,w,he⟩ := c.path
  rw [he,h]
  rcases Sym2.eq_iff.mp (e.symm.trans h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w,by simp,by simp,fun _ ht => mem_insert_of_mem (mem_insert_of_mem ht)⟩
  · refine ⟨w.reverse,by simp,by simp,?_⟩
    rw [Sym2.eq_swap (a:=a) (b:=b)]
    exact fun _ ht => mem_insert_of_mem (mem_insert_of_mem ht)

def Agree (c : Vertex k) (d : Vertex l) :=
  ∀ p, Inside c.S p → Inside d.S p → c.code p = d.code p

def Rainbow (G : SimpleGraph V) (M : Table V) :=
  (∀ x, M s(x,x) = ∅) ∧ ∃ f : ∀ i : Color G M, Vertex i,
    ∀ i j, i ≠ j → Agree (f i) (f j)

theorem Cover.vertex (c : Cover G M) (i : Color G M) :
    ∃ v : Vertex i, ∀ p, Inside v.S p → v.code p = c.code p := by
  obtain ⟨x,y,he,ne,h⟩ := i.property
  let S := insert x (insert y (c.code i.val))
  let J := Localize S c.code
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have ins : Inside S i.val := by rw [he]; exact inside_pair.mpr ⟨hx,hy⟩
  have agree : ∀ p, Inside S p → J p = c.code p :=
    fun p hp => if_pos hp
  have mid : c.code s(x,y) ⊆ S := by
    rw [← he]
    exact fun _ ht => mem_insert_of_mem (mem_insert_of_mem ht)
  have w : Word G J x y := (c.words x y ne h).local_transfer hx hy mid
    (fun _ ha _ hb => agree _ (inside_pair.mpr ⟨ha,hb⟩))
  have marked : M i.val ⊆ J i.val := by rw [agree _ ins]; exact c.marked _
  have blank : ∀ a b, G.Adj a b → J s(a,b) = ∅ := by
    intro a b g
    simp [J,Localize,c.blank a b g]
  exact ⟨⟨S,J,⟨x,y,he,w,by rw [agree _ ins]⟩,marked,blank,fun _ hp => if_neg hp⟩,agree⟩

theorem Cover.rainbow (c : Cover G M) : Rainbow G M := by
  choose f hf using c.vertex
  exact ⟨c.clean,f,fun i j _ p h t => (hf i p h).trans (hf j p t).symm⟩

def paste (f : ∀ i : Color G M, Vertex i) (p : Sym2 V) : Finset V :=
  if h : ∃ i, Inside (f i).S p then (f (Classical.choose h)).code p else ∅

theorem paste_agrees {f : ∀ i : Color G M, Vertex i}
    (h : ∀ i j, i ≠ j → Agree (f i) (f j)) (i : Color G M) (p : Sym2 V)
    (hp : Inside (f i).S p) : paste f p = (f i).code p := by
  have ex : ∃ j, Inside (f j).S p := ⟨i,hp⟩
  rw [paste,dif_pos ex]
  by_cases same : Classical.choose ex = i
  · rw [same]
  · exact h _ _ same _ (Classical.choose_spec ex) hp

theorem Rainbow.cover (r : Rainbow G M) : Nonempty (Cover G M) := by
  obtain ⟨clean,f,h⟩ := r
  refine ⟨⟨paste f,clean,?_,?_,?_⟩⟩
  · intro p
    induction p using Sym2.inductionOn with
    | _ x y =>
      intro z hz
      have ne : x ≠ y := by rintro rfl; simp [clean] at hz
      let i : Color G M := ⟨s(x,y),x,y,rfl,ne,Or.inl ⟨z,hz⟩⟩
      obtain ⟨_,hx,hy,_⟩ := (f i).on_color (a:=x) (b:=y) rfl
      rw [paste_agrees h i _ (inside_pair.mpr ⟨hx,hy⟩)]
      exact (f i).marked hz
  · intro x y g
    unfold paste
    split
    next hs => exact (f (Classical.choose hs)).blank _ _ g
    next => rfl
  · intro x y ne need
    let i : Color G M := ⟨s(x,y),x,y,rfl,ne,need⟩
    obtain ⟨w,hx,hy,hm⟩ := (f i).on_color (a:=x) (b:=y) rfl
    exact w.local_transfer hx hy hm
      (fun _ ha _ hb => paste_agrees h i _ (inside_pair.mpr ⟨ha,hb⟩))

theorem cover_iff_rainbow : Nonempty (Cover G M) ↔ Rainbow G M :=
  ⟨fun ⟨c⟩ => c.rainbow, Rainbow.cover⟩

/-- Exact graph criterion. Stencils are host-independent minimal
partial functions on pairs. A vertex tests only one candidate word;
rainbow adjacency tests only common letters of two such words. -/
theorem classify_by_cliques [Fintype V] (n : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Metrizable G ↔ ¬∃ A : Stencil V,
      A.pivot ∈ G.edgeFinset ∧ Anchored G A.marks ∧ Rainbow G A.marks := by
  simp only [classify n G,Stencil.hits,cover_iff_rainbow]

#print axioms inside_pair
#print axioms Word.local_transfer
#print axioms Vertex.on_color
#print axioms Cover.vertex
#print axioms Cover.rainbow
#print axioms paste_agrees
#print axioms Rainbow.cover
#print axioms cover_iff_rainbow
#print axioms classify_by_cliques
end
end Neighborly
