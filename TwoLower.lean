import Graffiti64

namespace Graffiti64

private theorem degree_bounds {n : Nat} (g : Graph n) (x : Fin n) :
    (List.finRange n).countP (g x) ≤ maxDegree g ∧ maxDegree g ≤ n := by
  let l := (List.finRange n).map fun y => (List.finRange n).countP (g y)
  have hx : (List.finRange n).countP (g x) ∈ l :=
    List.mem_map_of_mem (List.mem_finRange x)
  have hm := List.le_max_of_mem hx
  have hmax := List.max_mem (List.ne_nil_of_mem hx)
  rcases List.mem_map.mp hmax with ⟨v,hv,hh⟩
  have hvn := List.countP_le_length (p := g v) (l := List.finRange n)
  simp only [List.length_finRange] at hvn
  change _ ≤ l.foldl max 0 ∧ l.foldl max 0 ≤ _
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem hx)]
  simp only [Nat.zero_max]
  exact ⟨hm, hh ▸ hvn⟩

private theorem min_degree_from_two_exceptions {n : Nat} (g : Graph n) (x y : Fin n)
    (h : ∀ z, g x z = false → z = x ∨ z = y) : n ≤ maxDegree g + 2 := by
  let l := List.finRange n
  let p : Fin n → Bool := fun z => !g x z
  have hsub : l.filter p ⊆ [x,y] := by
    intro z hz
    have hp := (List.mem_filter.mp hz).2
    simp only [p, Bool.not_eq_true'] at hp
    simpa using h z hp
  have hnd : (l.filter p).Nodup := by
    exact List.Nodup.sublist (List.filter_sublist) (List.nodup_finRange n)
  have hc := hnd.length_le_of_subset hsub
  have hct := List.length_eq_countP_add_countP (g x) (l := l)
  change l.length = l.countP (g x) + l.countP p at hct
  rw [List.countP_eq_length_filter (p := p)] at hct
  have hd := (degree_bounds g x).1
  change l.countP (g x) ≤ maxDegree g at hd
  simp only [l, List.length_finRange] at hct
  simp only [List.length_cons, List.length_nil] at hc
  dsimp only [l] at hc hd
  omega

private theorem no_three_independent {n} {g : Graph n} (hs : IsSimple g)
    (ha : IsMaximumSize (Independent g) 2) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e₁ : g x y = false) (e₂ : g x z = false) (e₃ : g y z = false) : False := by
  have hi : Independent g [x,y,z] := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> grind [hs.1, hs.2]
  have h := ha.2 _ (by simp [hxy, hxz, hyz]) hi
  simp at h

/-- The three excluded pairs are the complement of a path on four vertices. -/
private theorem four_forest {n} {g : Graph n} (hs : IsSimple g) {x y a b : Fin n}
    (hxy : g x y = false) (hxa : g x a = false) (hyb : g y b = false) :
    InducesForest g [x,y,a,b] := by
  intro u v w t hu ht he
  have len := hu.length_le_of_subset ht
  simp at len
  have hu' : u = x ∨ u = y ∨ u = a ∨ u = b := by simpa using ht u (by simp)
  have hv' : v = x ∨ v = y ∨ v = a ∨ v = b := by simpa using ht v (by simp)
  have hw' : w = x ∨ w = y ∨ w = a ∨ w = b := by simpa using ht w (by simp)
  have hsym := hs.2
  have hloop := hs.1
  cases t with
  | nil =>
    simp [WalkAlong] at he
    simp [List.nodup_cons] at hu
    grind
  | cons z t =>
    have hnil : t = [] := by cases t <;> simp_all
    subst t
    have hz' : z = x ∨ z = y ∨ z = a ∨ z = b := by simpa using ht z (by simp)
    simp [WalkAlong] at he
    simp [List.nodup_cons] at hu
    grind (splits := 1000)

private theorem lower_of_pair {n} {g : Graph n} (hs : IsSimple g)
    (ha : IsMaximumSize (Independent g) 2) (hf : IsMaximumSize (InducesForest g) 3)
    {x y : Fin n} (hxy : x ≠ y) (hne : g x y = false) : n ≤ maxDegree g + 2 := by
  classical
  by_cases hx : ∀ z, g x z = false → z = x ∨ z = y
  · exact min_degree_from_two_exceptions g x y hx
  by_cases hy : ∀ z, g y z = false → z = y ∨ z = x
  · exact min_degree_from_two_exceptions g y x hy
  simp only [Classical.not_forall, not_or] at hx hy
  obtain ⟨a,hxa,hax,hay⟩ := hx
  obtain ⟨b,hyb,hby,hbx⟩ := hy
  have hab : a ≠ b := by
    rintro rfl
    exact no_three_independent hs ha hxy (Ne.symm hax) (Ne.symm hay) hne hxa hyb
  have hfour := four_forest hs hne hxa hyb
  have h := hf.2 _ (by simp [hxy, Ne.symm hax, Ne.symm hay, Ne.symm hby, Ne.symm hbx, hab]) hfour
  simp at h

/-- With independence number two and induced forest number three, some
vertex is adjacent to all but at most one of the other vertices. -/
theorem two_degree_lower {n} (g : Graph n) (hs : IsSimple g)
    (ha : IsMaximumSize (Independent g) 2) (hf : IsMaximumSize (InducesForest g) 3) :
    n ≤ maxDegree g + 2 := by
  obtain ⟨s,hsd,hsi,hsl⟩ := ha.1
  match s with
  | [x,y] =>
    have hxy : x ≠ y := by simpa using hsd
    exact lower_of_pair hs ha hf hxy (hsi x (by simp) y (by simp))
  | [] | [_] | _::_::_::_ => simp at hsl

theorem two_not_counter {n : Nat} (_hn : n ≤ 11) (g : Graph n) (hs : IsSimple g)
    (ha : IsMaximumSize (Independent g) 2) (hf : IsMaximumSize (InducesForest g) 3) :
    2*(1+n % maxDegree g) ≤ 9 := by
  have hlow := two_degree_lower g hs ha hf
  obtain ⟨s,hsd,hsi,hsl⟩ := ha.1
  have hnpos : 0 < n := by
    cases n with
    | zero =>
      cases s with
      | nil => simp at hsl
      | cons x _ => exact Fin.elim0 x
    | succ => omega
  have hu := (degree_bounds g ⟨0,hnpos⟩).2
  have hr := Nat.mod_le (n - maxDegree g) (maxDegree g)
  rw [Nat.mod_eq_sub_mod hu]
  omega

#print axioms two_not_counter

end Graffiti64
