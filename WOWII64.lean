import MinimumOrder

/-! The minimum order and its transitive kernel axiom dependencies. -/

#check Graffiti64.minimum_counterexample_order

/-- info: 'Graffiti64.minimum_counterexample_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graffiti64.minimum_counterexample_order
