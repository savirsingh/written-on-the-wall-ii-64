import Graffiti64

namespace Graffiti64

/-- If a vertex has at most six neighbors among eleven vertices, at least four
other vertices are its nonneighbors. A list of length three cannot contain all four. -/
theorem freshComplementNeighbor (g : Graph 11) (hd : maxDegree g = 6) (x : Fin 11)
    (s : List (Fin 11)) (ls : s.length ≤ 3) :
    ∃ y, y ≠ x ∧ g x y = false ∧ y ∉ s := by
  classical
  let all := List.finRange 11
  let degrees := all.map fun v => all.countP (g v)
  have hx : all.countP (g x) ∈ degrees := List.mem_map_of_mem (List.mem_finRange x)
  have hxle := List.le_max_of_mem hx
  change degrees.foldl max 0 = 6 at hd
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem hx), Nat.zero_max] at hd
  have hdeg : all.countP (g x) ≤ 6 := hd ▸ hxle
  apply Classical.byContradiction
  intro h
  let p : Fin 11 → Bool := fun z => !g x z
  have hsub : all.filter p ⊆ x::s := by
    intro y hy
    have hp := (List.mem_filter.mp hy).2
    simp only [p, Bool.not_eq_true'] at hp
    by_cases hyx : y = x
    · simp [hyx]
    by_cases hys : y ∈ s
    · exact List.mem_cons_of_mem x hys
    exact False.elim (h ⟨y,hyx,hp,hys⟩)
  have nd : (all.filter p).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange 11)
  have hcap := nd.length_le_of_subset hsub
  have hcount := List.length_eq_countP_add_countP (g x) (l := all)
  change 11 = all.countP (g x) + all.countP p at hcount
  rw [List.countP_eq_length_filter (p := p)] at hcount
  simp only [List.length_cons] at hcap
  omega

end Graffiti64
