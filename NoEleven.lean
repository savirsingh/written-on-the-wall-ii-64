import FreshNeighbor

/-!
# The exceptional order-eleven case of Written on the Wall II conjecture 64

An independent triple gives a triangle in the complement. If the largest
induced forest has size four, certain configurations on five vertices cannot
occur: their possible edges lie in a tree. This forces the triangle to have
six private neighbors and at least three further vertices outside all three
neighborhoods. Together these are twelve distinct vertices.
-/
namespace Graffiti64
namespace OrderEleven

private abbrev V := Fin 11
private abbrev H (g : Graph 11) (x y : V) : Prop := x ≠ y ∧ g x y = false

private theorem flip {g : Graph 11} (sg : IsSimple g) {x y} (h : H g x y) : H g y x :=
  ⟨Ne.symm h.1, (sg.2 y x).trans h.2⟩

private instance walkDec {n} (g : Graph n) (a : Fin n) (l : List (Fin n)) :
    Decidable (WalkAlong g a l) := match l with
  | [] => isTrue trivial
  | b :: t =>
    letI := walkDec g b t
    inferInstanceAs (Decidable (g a b = true ∧ WalkAlong g b t))

private def CheckedFive (p : Graph 5) : Prop :=
  (∀ a b c, [a,b,c].Nodup → ¬WalkAlong p a [b,c,a]) ∧
  (∀ a b c d, [a,b,c,d].Nodup → ¬WalkAlong p a [b,c,d,a]) ∧
  (∀ a b c d e, [a,b,c,d,e].Nodup → ¬WalkAlong p a [b,c,d,e,a])

private theorem length_bound {n} {l : List (Fin n)} (h : l.Nodup) : l.length ≤ n := by
  simpa using h.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)

private theorem checked_forest (p : Graph 5) (h : CheckedFive p) :
    InducesForest p (List.finRange 5) := by
  intro a b c t nd _
  have le := length_bound nd
  match t with
  | [] => exact h.1 a b c nd
  | [d] => exact h.2.1 a b c d nd
  | [d,e] => exact h.2.2 a b c d e nd
  | _ :: _ :: _ :: _ => simp at le

private theorem mapWalk {m n} (g : Graph n) (p : Graph m)
    (k : Fin n → Fin m) (s : List (Fin n))
    (edge : ∀ a ∈ s, ∀ b ∈ s, g a b = true → p (k a) (k b) = true)
    (a : Fin n) (t : List (Fin n)) (ha : a ∈ s) (ht : t ⊆ s)
    (h : WalkAlong g a t) : WalkAlong p (k a) (t.map k) := by
  induction t generalizing a with
  | nil => trivial
  | cons b t ih =>
    exact ⟨edge a ha b (ht (by simp)) h.1, ih b (ht (by simp)) (by
      intro z hz
      exact ht (by simp [hz])) h.2⟩

private theorem image_forest {n} (g : Graph n) (e : Fin 5 → Fin n) (p : Graph 5)
    (edge : ∀ i j, g (e i) (e j) = true → p i j = true) (check : CheckedFive p) :
    InducesForest g ((List.finRange 5).map e) := by
  classical
  let k (v : Fin n) : Fin 5 := if h : ∃ i, e i = v then Classical.choose h else 0
  have inv {v} (hv : v ∈ (List.finRange 5).map e) : e (k v) = v := by
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hv
    have hx : ∃ j, e j = v := ⟨i,hi⟩
    simp only [k, hx, dite_eq_left]
    exact Classical.choose_spec hx
  intro a b c t hn into walk
  have inj : (a::b::c::t).Pairwise (fun u v => k u ≠ k v) := by
    apply hn.imp_of_mem
    intro x y hx hy ne heq
    apply ne
    rw [←inv (into x hx), ←inv (into y hy), heq]
  have hn' : ((a::b::c::t).map k).Nodup := List.pairwise_map.mpr inj
  have ha := into a (by simp)
  have inside : b::c::(t++[a]) ⊆ ((List.finRange 5).map e) := by
    intro x hx
    apply into
    simpa [or_assoc,or_left_comm,or_comm] using hx
  have wk := mapWalk g p k ((List.finRange 5).map e) (fun x hx y hy he => by
    apply edge; simpa [inv hx,inv hy] using he) a _ ha inside walk
  apply checked_forest p check (k a) (k b) (k c) (t.map k) hn'
    (fun x _ => List.mem_finRange x)
  simpa using wk

/-- On vertices a,b,c,x,y, all edges lie in one of two trees. -/
private def tree (cross : Bool) (i j : Fin 5) : Bool :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  if cross then decide ((lo = 0 ∧ hi = 4) ∨ (lo = 1 ∧ hi = 3) ∨
     (lo = 2 ∧ hi = 3) ∨ (lo = 2 ∧ hi = 4))
  else decide ((lo = 0 ∧ hi = 4) ∨ (lo = 1 ∧ hi = 4) ∨
     (lo = 2 ∧ hi = 3) ∨ (lo = 2 ∧ hi = 4))

private theorem tree_ok (c : Bool) : CheckedFive (tree c) := by
  cases c <;> unfold CheckedFive <;> decide

private theorem local_ban {g : Graph 11} (sg : IsSimple g)
    (hf : IsMaximumSize (InducesForest g) 4) {a b c x y : V}
    (nd : [a,b,c,x,y].Nodup) (ab : H g a b) (ac : H g a c) (bc : H g b c)
    (xy : H g x y) (xa : H g x a) (second : H g x b ∨ H g y b) : False := by
  let e : Fin 5 → V := fun i => [a,b,c,x,y][i.val]'(by have := i.isLt; simp)
  have he : (List.finRange 5).map e = [a,b,c,x,y] := rfl
  have finish (cross : Bool) (edge : ∀ i j, g (e i) (e j) = true → tree cross i j = true) :
      False := by
    have f := image_forest g e (tree cross) edge (tree_ok cross)
    rw [he] at f
    have le := hf.2 _ nd f
    simp at le
  rcases second with h | h
  · apply finish false
    intro i j
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases ei with h₀|h₀|h₀|h₀|h₀ <;> subst i <;>
      rcases ej with h₀|h₀|h₀|h₀|h₀ <;> subst j <;>
      first | exact fun _ => rfl | (simp only [e, List.getElem_cons_zero, List.getElem_cons_succ]; grind [IsSimple])
  · apply finish true
    intro i j
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases ei with h₀|h₀|h₀|h₀|h₀ <;> subst i <;>
      rcases ej with h₀|h₀|h₀|h₀|h₀ <;> subst j <;>
      first | exact fun _ => rfl | (simp only [e, List.getElem_cons_zero, List.getElem_cons_succ]; grind [IsSimple])

private theorem counting (R : V → V → Prop)
    (symm : ∀ x y, R x y → R y x)
    (apart : ∀ x y, R x y → x ≠ y)
    (fresh : ∀ (x : V) (s : List V), s.length ≤ 3 → ∃ y, R x y ∧ y ∉ s)
    (single : ∀ a b u v, R a b → R a u → R b u → R a v → R b v → u = v)
    (cross : ∀ a b c x y, [a,b,c,x,y].Nodup → R a b → R a c → R b c →
      R x y → R x a → R y b → False)
    (a b c : V) (ab : R a b) (ac : R a c) (bc : R b c) : False := by
  classical
  let outside (v : V) := v ≠ a ∧ v ≠ b ∧ v ≠ c
  let free (v : V) := outside v ∧ ¬R a v ∧ ¬R b v ∧ ¬R c v
  -- Each member of the triangle has two neighbors outside it.
  have two (u v w : V) : ∃ x y, x ≠ y ∧ R u x ∧ R u y ∧
      x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w := by
    obtain ⟨x,ux,hx⟩ := fresh u [v,w] (by simp)
    obtain ⟨y,uy,hy⟩ := fresh u [v,w,x] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    exact ⟨x,y,by grind,ux,uy,by grind,by grind,by grind,by grind,by grind,by grind⟩
  obtain ⟨x₁,x₂,xd,ax₁,ax₂,hx₁a,hx₁b,hx₁c,hx₂a,hx₂b,hx₂c⟩ := two a b c
  obtain ⟨z₁,z₂,zd,bz₁,bz₂,hz₁b,hz₁a,hz₁c,hz₂b,hz₂a,hz₂c⟩ := two b a c
  obtain ⟨w₁,w₂,wd,cw₁,cw₂,hw₁c,hw₁a,hw₁b,hw₂c,hw₂a,hw₂b⟩ := two c a b
  have noAB {v} (hv : outside v) (av : R a v) (bv : R b v) : False :=
    hv.2.2 (single a b v c ab av bv ac bc)
  have noAC {v} (hv : outside v) (av : R a v) (cv : R c v) : False :=
    hv.2.1 (single a c v b ac av cv ab (symm b c bc))
  have noBC {v} (hv : outside v) (bv : R b v) (cv : R c v) : False :=
    hv.1 (single b c v a bc bv cv (symm a b ab) (symm a c ac))
  -- A neighbor of x outside the cluster of a is adjacent to none of a,b,c.
  have external {x z} (xo : outside x) (ax : R a x) (xz : R x z)
      (za : z ≠ a) (na : ¬R a z) : free z := by
    have zo : outside z := ⟨za,by grind,by grind⟩
    have nodup : [a,b,c,x,z].Nodup := by
      simp only [outside] at xo zo
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        and_true, not_or]
      grind
    refine ⟨zo,na,?_,?_⟩
    · intro bz
      exact cross a b c x z nodup ab ac bc xz (symm a x ax) (symm b z bz)
    · intro cz
      have nd : [a,c,b,x,z].Nodup := by
        simp_all only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, and_true, not_or]
        grind
      exact cross a c b x z nd ac ab (symm b c bc) xz (symm a x ax) (symm c z cz)
  have xo : outside x₁ := ⟨hx₁a,hx₁b,hx₁c⟩
  have threeFree : ∃ y₁ y₂ y₃, [y₁,y₂,y₃].Nodup ∧ free y₁ ∧ free y₂ ∧ free y₃ := by
    by_cases mate : ∃ u, R x₁ u ∧ R a u
    · obtain ⟨u,xu,au⟩ := mate
      -- The common-neighbor condition on edge a--x₁ forces u outside the triangle.
      have uo : outside u := by
        refine ⟨Ne.symm (apart _ _ au),?_,?_⟩
        · intro e
          subst u
          exact noAB xo ax₁ (symm x₁ b xu)
        · intro e
          subst u
          exact noAC xo ax₁ (symm x₁ c xu)
      obtain ⟨v₁,xv₁,n₁⟩ := fresh x₁ [a,u] (by simp)
      obtain ⟨v₂,xv₂,n₂⟩ := fresh x₁ [a,u,v₁] (by simp)
      obtain ⟨v₃,uv₃,n₃⟩ := fresh u [a,x₁] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n₁ n₂ n₃
      have f₁ := external xo ax₁ xv₁ n₁.1 (fun av => n₁.2 (single a x₁ v₁ u ax₁ av xv₁ au xu))
      have f₂ := external xo ax₁ xv₂ n₂.1 (fun av => n₂.2.1 (single a x₁ v₂ u ax₁ av xv₂ au xu))
      have f₃ := external uo au uv₃ n₃.1 (fun av => n₃.2 (single a u v₃ x₁ au av uv₃ ax₁ (symm x₁ u xu)))
      have common {v} (xv : R x₁ v) (uv : R u v) : v = a :=
        single x₁ u v a xu xv uv (symm a x₁ ax₁) (symm a u au)
      have d₁ : v₁ ≠ v₃ := by intro e; subst v₃; exact n₁.1 (common xv₁ uv₃)
      have d₂ : v₂ ≠ v₃ := by intro e; subst v₃; exact n₂.1 (common xv₂ uv₃)
      exact ⟨v₁,v₂,v₃,by simp [d₁,d₂,Ne.symm n₂.2.2],f₁,f₂,f₃⟩
    · obtain ⟨v₁,xv₁,n₁⟩ := fresh x₁ [a] (by simp)
      obtain ⟨v₂,xv₂,n₂⟩ := fresh x₁ [a,v₁] (by simp)
      obtain ⟨v₃,xv₃,n₃⟩ := fresh x₁ [a,v₁,v₂] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n₁ n₂ n₃
      exact ⟨v₁,v₂,v₃,by simp [Ne.symm n₂.2,Ne.symm n₃.2.1,Ne.symm n₃.2.2],
        external xo ax₁ xv₁ n₁ (fun h => mate ⟨_,xv₁,h⟩),
        external xo ax₁ xv₂ n₂.1 (fun h => mate ⟨_,xv₂,h⟩),
        external xo ax₁ xv₃ n₃.1 (fun h => mate ⟨_,xv₃,h⟩)⟩
  obtain ⟨y₁,y₂,y₃,yd,fy₁,fy₂,fy₃⟩ := threeFree
  have distinct : [a,b,c,x₁,x₂,z₁,z₂,w₁,w₂,y₁,y₂,y₃].Nodup := by
    have ab' := apart _ _ ab
    have ac' := apart _ _ ac
    have bc' := apart _ _ bc
    have bx₁ := noAB (v := x₁) ⟨hx₁a,hx₁b,hx₁c⟩ ax₁
    have bx₂ := noAB (v := x₂) ⟨hx₂a,hx₂b,hx₂c⟩ ax₂
    have cx₁ := noAC (v := x₁) ⟨hx₁a,hx₁b,hx₁c⟩ ax₁
    have cx₂ := noAC (v := x₂) ⟨hx₂a,hx₂b,hx₂c⟩ ax₂
    have cz₁ := noBC (v := z₁) ⟨hz₁a,hz₁b,hz₁c⟩ bz₁
    have cz₂ := noBC (v := z₂) ⟨hz₂a,hz₂b,hz₂c⟩ bz₂
    simp only [free, outside] at fy₁ fy₂ fy₃
    clear symm apart fresh single cross two noAB noAC noBC external
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      and_true, not_or] at yd ⊢
    repeat' apply And.intro
    all_goals grind only
  have h := length_bound distinct
  simp at h

end OrderEleven
/-- No order-11 graph with independence number three and maximum degree six
has maximum induced forest order four. -/
theorem noElevenThree (g : Graph 11) (hs : IsSimple g)
    (ha : IsMaximumSize (Independent g) 3) (hf : IsMaximumSize (InducesForest g) 4)
    (hd : maxDegree g = 6) : False := by
  have run := @OrderEleven.counting
  obtain ⟨l, nd, ind, len⟩ := ha.1
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, l = [a,b,c] := by
    match l with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  have ab : OrderEleven.H g a b :=
    ⟨by intro e; subst b; simp at nd, ind a (by simp) b (by simp)⟩
  have ac : OrderEleven.H g a c := ⟨by intro e; subst c; simp at nd, ind a (by simp) c (by simp)⟩
  have bc : OrderEleven.H g b c := ⟨by intro e; subst c; simp at nd, ind b (by simp) c (by simp)⟩
  apply run (OrderEleven.H g) (fun _ _ h => OrderEleven.flip hs h) (fun _ _ h => h.1)
    _ _ _ a b c ab ac bc
  · intro x s h
    obtain ⟨y,yx,e,ny⟩ := freshComplementNeighbor g hd x s h
    exact ⟨y,⟨Ne.symm yx,e⟩,ny⟩
  · intro i j u v ij iu ju iv jv
    by_cases eq : u = v
    · exact eq
    · exfalso
      obtain ⟨y,yv,vy,ny⟩ := freshComplementNeighbor g hd v [i,j,u] (by simp)
      have nd' : [i,j,u,v,y].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,
          and_true,not_or] at ny ⊢
        grind
      exact OrderEleven.local_ban hs hf nd' ij iu ju ⟨Ne.symm yv,vy⟩
        (OrderEleven.flip hs iv) (Or.inl (OrderEleven.flip hs jv))
  · intro i j k x y nd' ij ik jk xy xi yj
    exact OrderEleven.local_ban hs hf nd' ij ik jk xy xi (Or.inr yj)

end Graffiti64
#print axioms Graffiti64.noElevenThree
