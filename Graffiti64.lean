import Std

/-! Basic definitions for finite simple graphs and the two extremal invariants
    in Written on the Wall II, conjecture 64. -/

namespace Graffiti64

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def IsSimple {n} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ (∀ v w, g v w = g w v)

inductive Reach {n} (g : Graph n) : Fin n → Fin n → Prop where
  | refl (x) : Reach g x x
  | step {x y z} : g x y = true → Reach g y z → Reach g x z

def Connected {n} (g : Graph n) : Prop := ∀ x y, Reach g x y

def maxDegree {n} (g : Graph n) : Nat :=
  ((List.finRange n).map fun x => (List.finRange n).countP (g x)).foldl Nat.max 0

def Independent {n} (g : Graph n) (s : List (Fin n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, g x y = false

/-- All successive steps along the listed vertices must be edges. -/
def WalkAlong {n} (g : Graph n) (start : Fin n) : List (Fin n) → Prop
  | [] => True
  | next :: tail => g start next = true ∧ WalkAlong g next tail

/-- A vertex subset induces a forest iff it contains no simple cycle.
The cycle visits at least three distinct vertices, then returns to its start. -/
def InducesForest {n} (g : Graph n) (s : List (Fin n)) : Prop :=
  ∀ a b c t, (a :: b :: c :: t).Nodup →
    (∀ v ∈ a :: b :: c :: t, v ∈ s) →
    ¬ WalkAlong g a (b :: c :: (t ++ [a]))

/-- Vertex subsets are represented by lists without repeated entries. -/
def IsMaximumSize {n} (p : List (Fin n) → Prop) (k : Nat) : Prop :=
  (∃ s, s.Nodup ∧ p s ∧ s.length = k) ∧
    (∀ s, s.Nodup → p s → s.length ≤ k)

end Graffiti64
