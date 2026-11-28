import Graffiti64

/-! The numerical reduction for the minimum order of a counterexample. -/

namespace Graffiti64

private theorem foldMax_le (xs : List Nat) (z u : Nat) (hz : z ≤ u)
    (hx : ∀ x ∈ xs, x ≤ u) : xs.foldl Nat.max z ≤ u := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    exact ih _ (Nat.max_le.mpr ⟨hz, hx x (by simp)⟩) (by grind)

private theorem degree_le_of_counts {n} (g : Graph n) (u : Nat)
    (h : ∀ x, (List.finRange n).countP (g x) ≤ u) : maxDegree g ≤ u := by
  apply foldMax_le _ _ u (Nat.zero_le _)
  intro k hk
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
  exact h x

theorem maxDegree_le_order {n} (g : Graph n) : maxDegree g ≤ n := by
  apply degree_le_of_counts
  intro x
  simpa only [List.length_finRange] using List.countP_le_length (p := g x) (l := List.finRange n)

theorem maximum_le_order {n} {P : List (Fin n) → Prop} {k} (h : IsMaximumSize P k) :
    k ≤ n := by
  obtain ⟨s, nd, _, rfl⟩ := h.1
  have sub : s ⊆ List.finRange n := fun x _ => List.mem_finRange x
  simpa only [List.length_finRange] using nd.length_le_of_subset sub

/-- Adding one vertex to an independent set induces a star with isolated vertices. -/
theorem forest_insert_independent {n} (g : Graph n) {s : List (Fin n)}
    (hs : Independent g s) (v : Fin n) : InducesForest g (v::s) := by
  have incident (x y : Fin n) (hx : x ∈ v::s) (hy : y ∈ v::s)
      (e : g x y = true) : x = v ∨ y = v := by
    rcases List.mem_cons.mp hx with hx | hx
    · exact Or.inl hx
    rcases List.mem_cons.mp hy with hy | hy
    · exact Or.inr hy
    rw [hs x hx y hy] at e
    contradiction
  intro a b c t nd inside edges
  cases t with
  | nil =>
    have eab := incident a b (inside a (by simp)) (inside b (by simp)) edges.1
    have ebc := incident b c (inside b (by simp)) (inside c (by simp)) edges.2.1
    have eca := incident c a (inside c (by simp)) (inside a (by simp)) edges.2.2.1
    simp [List.nodup_cons] at nd
    grind
  | cons d t =>
    have eab := incident a b (inside a (by simp)) (inside b (by simp)) edges.1
    have ebc := incident b c (inside b (by simp)) (inside c (by simp)) edges.2.1
    have ecd := incident c d (inside c (by simp)) (inside d (by simp)) edges.2.2.1
    simp [List.nodup_cons] at nd
    grind

theorem forest_gt_independence {n} {g : Graph n} (hd : 0 < maxDegree g)
    {a f} (ha : IsMaximumSize (Independent g) a)
    (hf : IsMaximumSize (InducesForest g) f) : a < f := by
  obtain ⟨s, nd, ind, hlen⟩ := ha.1
  have outside : ∃ v, v ∉ s := by
    apply Classical.byContradiction
    intro no
    have allmem (x : Fin n) : x ∈ s := Classical.byContradiction (fun hx => no ⟨x,hx⟩)
    have none : ∀ (x : Fin n), g x = fun _ => false :=
      fun x => funext (fun y => ind x (allmem x) y (allmem y))
    have le : maxDegree g ≤ 0 := by
      apply degree_le_of_counts
      intro x
      simp [none x]
    omega
  obtain ⟨v, hv⟩ := outside
  have bound := hf.2 (v::s) (List.nodup_cons.mpr ⟨hv,nd⟩) (forest_insert_independent g ind v)
  simp only [List.length_cons, hlen] at bound
  omega

private def completeGraph (n : Nat) : Graph n := fun x y => decide (x ≠ y)

private theorem complete_of_independence_one {n} (g : Graph n) (hs : IsSimple g)
    (ha : IsMaximumSize (Independent g) 1) : g = completeGraph n := by
  funext x y
  by_cases e : x = y
  · subst y
    simpa [completeGraph] using hs.1 x
  · simp only [completeGraph, ne_eq, e, not_false_eq_true, decide_true]
    cases h : g x y with
    | true => rfl
    | false =>
      have ind : Independent g [x,y] := by
        intro u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hs.1 _
        · exact h
        · exact (hs.2 _ _).trans h
        · exact hs.1 _
      have := ha.2 [x,y] (by simp [e]) ind
      simp at this

private theorem small_complete_remainder : ∀ n : Fin 12,
    n.val % maxDegree (completeGraph n.val) ≤ 1 := by decide

private theorem small_numeric_cases : ∀ n d a f : Fin 12,
    0 < d.val → d.val ≤ n.val → a.val < f.val →
    f.val * f.val < a.val * (1 + n.val % d.val) →
    (a.val = 1 ∧ f.val = 2) ∨ (a.val = 2 ∧ f.val = 3) ∨
      (a.val = 3 ∧ f.val = 4 ∧ n.val = 11 ∧ d.val = 6) := by
  decide


/-- Every candidate below order 12 falls into one of two remaining
    graph-theoretic cases. The finite computation enumerates four integers,
    independently of the graph's adjacency matrix. -/
theorem reduce_small_counterexample {n a f : Nat} (g : Graph n) (hn : n < 12)
    (hs : IsSimple g) (hd : 0 < maxDegree g)
    (ha : IsMaximumSize (Independent g) a) (hf : IsMaximumSize (InducesForest g) f)
    (bad : f*f < a*(1+n % maxDegree g)) :
    (a = 2 ∧ f = 3) ∨ (a = 3 ∧ f = 4 ∧ n = 11 ∧ maxDegree g = 6) := by
  have db := maxDegree_le_order g
  have ab := maximum_le_order ha
  have fb := maximum_le_order hf
  let N : Fin 12 := ⟨n,hn⟩
  let D : Fin 12 := ⟨maxDegree g,by omega⟩
  let A : Fin 12 := ⟨a,by omega⟩
  let F : Fin 12 := ⟨f,by omega⟩
  have all := small_numeric_cases N D A F hd db (forest_gt_independence hd ha hf) bad
  change (a = 1 ∧ f = 2) ∨ _ at all
  rcases all with ⟨rfl, rfl⟩ | rest
  · have rem := small_complete_remainder N
    rw [complete_of_independence_one g hs ha] at bad
    change n % maxDegree (completeGraph n) ≤ 1 at rem
    omega
  · exact rest

end Graffiti64
