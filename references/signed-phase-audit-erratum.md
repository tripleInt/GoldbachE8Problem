# Threshold correction to the signed-phase audit

Root caught one numerical error in signed_phase_audit_sol.result.md, Section2. The thresholds 2 cos(3 pi/34) and 2 cos(pi/34), approximately1.92365 and1.99147, exceed 2^(3/4), approximately1.68179, but do NOT exceed 3^(3/4), approximately2.27951.

The derivative example concerns the weighted perturbation of the two-input base support and remains valid in that scope. It is not an indicator three-input high-threshold counterexample. The separate INDICATOR own-high-set comparison uses lambda=3-epsilon, which is above 3^(3/4) for sufficiently small epsilon; that quotient-transport obstruction is unaffected. The Astra's original report stated only the correct two-input comparison. Retain the auditor's report as written and apply this explicit erratum. A short auditor recheck has been requested.
