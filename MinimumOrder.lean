import OrderReduction
import TwoLower
import NoEleven
import WowWitness

namespace Graffiti64

/-- Conjecture 64 fails at order n when a finite simple connected graph of
    that order and positive maximum degree strictly violates its squared
    inequality. Positive degree makes the original remainder well-defined. -/
def HasCounterexample (n : Nat) : Prop :=
  ∃ (g : Graph n) (a f : Nat), IsSimple g ∧ Connected g ∧ 0 < maxDegree g ∧
    IsMaximumSize (Independent g) a ∧ IsMaximumSize (InducesForest g) f ∧
    f*f < a*(1+n % maxDegree g)

/-- Twelve is attained, and every counterexample has at least twelve vertices. -/
theorem minimum_counterexample_order :
    HasCounterexample 12 ∧ ∀ n, HasCounterexample n → 12 ≤ n := by
  constructor
  · obtain ⟨g, hs, hc, hd, ha, hf⟩ := WowWitness.order_twelve_invariants
    refine ⟨g, 3, 4, hs, hc, by omega, ha, hf, ?_⟩
    rw [hd]
    decide
  · intro n witness
    obtain ⟨g,a,f,hs,_,hd,ha,hf,hbad⟩ := witness
    apply Nat.le_of_not_lt
    intro small
    rcases reduce_small_counterexample g small hs hd ha hf hbad with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,deg⟩
    · have bound := two_not_counter (by omega) g hs ha hf
      omega
    · exact noElevenThree g hs ha hf deg

end Graffiti64
