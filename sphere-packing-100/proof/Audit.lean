import Hybrid

#print axioms Hundred.lower_bound
#print axioms Hundred.shell_lower_bound
#print axioms Hundred.better_bound
#print axioms Hundred.hybrid_conditional
#print axioms Hundred.variable_pair

example {L : Hundred.P 3} {p : ℕ → Hundred.P 3}
    (h : Hundred.Packing L p) :
    (522.431284 : ℝ)^3 < L 0 * L 1 * L 2 :=
  Hundred.better_bound h
