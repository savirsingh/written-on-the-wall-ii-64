import Graffiti64

set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 4096

/-!
# An order-12 counterexample to Written on the Wall II, conjecture 64

The complement has a triangle A = {0,1,2}, six vertices X = {3,...,8} in three
pairs attached to the three respective members of A, and Y = {9,10,11}.
Every vertex of X is joined to every vertex of Y. These are all its edges.
The finite certificates below assert that every four vertices contain an edge
and every five vertices contain a simple cycle of length three, four or five.
-/

namespace WowWitness
open Graffiti64

abbrev V := Fin 12
private abbrev inComplement (a b : V) : Prop :=
  (a.val < 3 ∧ b.val < 3) ∨
  (a.val < 3 ∧ 3 ≤ b.val ∧ b.val < 9 ∧ (b.val-3)/2 = a.val) ∨
  (3 ≤ a.val ∧ a.val < 9 ∧ 9 ≤ b.val)

def graph (a b : V) : Bool :=
  decide (a ≠ b ∧ ¬(inComplement a b ∨ inComplement b a))

theorem simple : IsSimple graph := by
  unfold IsSimple
  decide

theorem maximum_degree : maxDegree graph = 7 := by decide

private theorem reachZero (x : V) : Reach graph x 0 := by
  have paths : ∀ x : Fin 12, x = 0 ∨ graph x 0 = true ∨
      (graph x 9 = true ∧ graph 9 0 = true) ∨
      (graph x 5 = true ∧ graph 5 0 = true) := by decide
  rcases paths x with rfl | e | h | h
  · exact .refl 0
  · exact .step e (.refl 0)
  · exact .step h.1 (.step h.2 (.refl 0))
  · exact .step h.1 (.step h.2 (.refl 0))

theorem connected : Connected graph := by
  have join {x y z : V} (p : Reach graph x y) (q : Reach graph y z) :
      Reach graph x z := by
    induction p with
    | refl => exact q
    | step e _ ih => exact .step e (ih q)
  have rev {x y : V} (p : Reach graph x y) : Reach graph y x := by
    induction p with
    | refl x => exact .refl x
    | @step x y z e _ ih => exact join ih (.step ((simple.2 y x).trans e) (.refl x))
  intro x y
  exact join (reachZero x) (rev (reachZero y))

private theorem edgeAmongFour : ∀ a b c d : Fin 12,
    a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d →
    graph a b = true ∨ graph a c = true ∨ graph a d = true ∨ graph b c = true ∨ graph b d = true ∨ graph c d = true := by
  decide +kernel

/-- One of these ten cyclic orders occurs on every increasing five-tuple. -/
private def cyclePattern (a b c d e : V) : Bool :=
  (graph b c && graph c d && graph d b) ||
  (graph a d && graph d e && graph e a) ||
  (graph a b && graph b c && graph c a) ||
  (graph a d && graph d c && graph c b && graph b e && graph e a) ||
  (graph a c && graph c d && graph d a) ||
  (graph c d && graph d e && graph e c) ||
  (graph a d && graph d b && graph b e && graph e a) ||
  (graph a d && graph d c && graph c e && graph e a) ||
  (graph b d && graph d c && graph c e && graph e b) ||
  (graph b d && graph d e && graph e b)

private theorem cycleTable : ∀ a b : Fin 12, a < b → ∀ c, b < c → ∀ d, c < d →
    ∀ e, d < e → cyclePattern a b c d e = true := by decide +kernel

private theorem cycleAmongFive :
    ∀ a b : Fin 12, a < b → ∀ c, b < c → ∀ d, c < d → ∀ e, d < e →
    (graph b c = true ∧ graph c d = true ∧ graph d b = true) ∨
    (graph a d = true ∧ graph d e = true ∧ graph e a = true) ∨
    (graph a b = true ∧ graph b c = true ∧ graph c a = true) ∨
    (graph a d = true ∧ graph d c = true ∧ graph c b = true ∧ graph b e = true ∧ graph e a = true) ∨
    (graph a c = true ∧ graph c d = true ∧ graph d a = true) ∨
    (graph c d = true ∧ graph d e = true ∧ graph e c = true) ∨
    (graph a d = true ∧ graph d b = true ∧ graph b e = true ∧ graph e a = true) ∨
    (graph a d = true ∧ graph d c = true ∧ graph c e = true ∧ graph e a = true) ∨
    (graph b d = true ∧ graph d c = true ∧ graph c e = true ∧ graph e b = true) ∨
    (graph b d = true ∧ graph d e = true ∧ graph e b = true) := by
  intro a b ab c bc d cd e de
  simpa only [cyclePattern, Bool.and_eq_true, Bool.or_eq_true, and_assoc, or_assoc] using
    cycleTable a b ab c bc d cd e de

private theorem independentUpper (s : List V) (nd : s.Nodup) (ind : Independent graph s) :
    s.length ≤ 3 := by
  match s with
  | [] | [_] | [_, _] | [_, _, _] => simp
  | a :: b :: c :: d :: t =>
    simp [List.nodup_cons] at nd
    have edges := edgeAmongFour a b c d
      (by grind : a ≠ b)
      (by grind : a ≠ c)
      (by grind : a ≠ d)
      (by grind : b ≠ c)
      (by grind : b ≠ d)
      (by grind : c ≠ d)
    rcases edges with h | h | h | h | h | h
    · exact False.elim (Bool.noConfusion ((ind a (by simp) b (by simp)).symm.trans h))
    · exact False.elim (Bool.noConfusion ((ind a (by simp) c (by simp)).symm.trans h))
    · exact False.elim (Bool.noConfusion ((ind a (by simp) d (by simp)).symm.trans h))
    · exact False.elim (Bool.noConfusion ((ind b (by simp) c (by simp)).symm.trans h))
    · exact False.elim (Bool.noConfusion ((ind b (by simp) d (by simp)).symm.trans h))
    · exact False.elim (Bool.noConfusion ((ind c (by simp) d (by simp)).symm.trans h))

private theorem forestUpperSorted (s : List V) (sorted : s.Pairwise (· ≤ ·))
    (nd : s.Nodup) (forest : InducesForest graph s) :
    s.length ≤ 4 := by
  match s with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp
  | a :: b :: c :: d :: e :: t =>
    simp [List.nodup_cons] at nd
    simp [List.pairwise_cons] at sorted
    have cycles := cycleAmongFive a b (by grind) c (by grind) d (by grind) e (by grind)
    rcases cycles with h | h | h | h | h | h | h | h | h | h
    · exact False.elim (forest b c d [] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2, trivial⟩)
    · exact False.elim (forest a d e [] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2, trivial⟩)
    · exact False.elim (forest a b c [] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2, trivial⟩)
    · exact False.elim (forest a d c [b, e] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, trivial⟩)
    · exact False.elim (forest a c d [] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2, trivial⟩)
    · exact False.elim (forest c d e [] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2, trivial⟩)
    · exact False.elim (forest a d b [e] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩)
    · exact False.elim (forest a d c [e] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩)
    · exact False.elim (forest b d c [e] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩)
    · exact False.elim (forest b d e [] (by simp [List.nodup_cons]; grind)
        (by intro v hv; simp at hv ⊢; grind) ⟨h.1, h.2.1, h.2.2, trivial⟩)

private theorem forestUpper (s : List V) (nd : s.Nodup) (forest : InducesForest graph s) :
    s.length ≤ 4 := by
  let cmp (a b : V) := decide (a ≤ b)
  have perm := List.mergeSort_perm s cmp
  have sorted : (s.mergeSort cmp).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp only [cmp, decide_eq_true_eq]; exact Fin.le_trans)
      (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact Fin.le_total a b) s
    simpa [cmp] using h
  have h := forestUpperSorted (s.mergeSort cmp) sorted (perm.nodup_iff.mpr nd)
    (by intro a b c t dis subset; exact forest a b c t dis (fun x hx => perm.mem_iff.mp (subset x hx)))
  simpa only [perm.length_eq] using h

theorem independence_number : IsMaximumSize (Independent graph) 3 := by
  refine ⟨⟨[0, 1, 2], by decide, ?_, rfl⟩, independentUpper⟩
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

/-- {0,1,2,9} induces a three-leaf star with center 9. Any simple cycle in a
star would need two distinct neighbors of a leaf. -/
theorem forest_number : IsMaximumSize (InducesForest graph) 4 := by
  let s : List V := [0, 1, 2, 9]
  have edgeStar : ∀ a b : Fin 12, a ∈ [0, 1, 2, 9] → b ∈ [0, 1, 2, 9] →
      graph a b = true → a = 9 ∨ b = 9 := by decide
  refine ⟨⟨s, by decide, ?_, rfl⟩, forestUpper⟩
  intro a b c t nd subset cycle
  have ha := subset a (by simp)
  have hb := subset b (by simp)
  have hc := subset c (by simp)
  have e₁ := edgeStar a b ha hb cycle.1
  have e₂ := edgeStar b c hb hc cycle.2.1
  have ac : a ≠ c := by simp [List.nodup_cons] at nd; grind
  have b9 : b = 9 := by grind
  cases t with
  | nil =>
    have e₃ := edgeStar c a hc ha cycle.2.2.1
    simp [List.nodup_cons] at nd
    grind
  | cons d t =>
    have hd := subset d (by simp)
    have e₃ := edgeStar c d hc hd cycle.2.2.1
    simp [List.nodup_cons] at nd
    grind

theorem order_twelve_invariants :
    ∃ g : Graph 12, IsSimple g ∧ Connected g ∧ maxDegree g = 7 ∧
      IsMaximumSize (Independent g) 3 ∧ IsMaximumSize (InducesForest g) 4 :=
  ⟨graph, simple, connected, maximum_degree, independence_number, forest_number⟩

theorem counterexample_of_order_twelve :
    ∃ (g : Graph 12) (α f : Nat), IsSimple g ∧ Connected g ∧
      IsMaximumSize (Independent g) α ∧ IsMaximumSize (InducesForest g) f ∧
      f*f < α * (1 + 12 % maxDegree g) := by
  refine ⟨graph, 3, 4, simple, connected, independence_number, forest_number, ?_⟩
  rw [maximum_degree]
  decide

#print axioms counterexample_of_order_twelve
end WowWitness
