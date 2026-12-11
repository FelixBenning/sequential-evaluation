module

import SequentialEvaluation
import GeneralizedInverses
import GaussianConditionalDistribution

-- Theorem 3.9 (Existence of plug-in consistent kernels)  --
#print axioms ProbabilityTheory.SequentialEvaluation.exists_plugin_consistent

-- Theorem 3.10 (Sequential disintegration criterion) --
#print axioms ProbabilityTheory.SequentialEvaluation.sequential_disintegration_criterion

/- Equivalence of conditional independence definition of matlib and own
Matlib assumes Standard Borel Spaces in definition, which we do not
-/
#print axioms ProbabilityTheory.SequentialEvaluation.condIndependent_iff_condIndepFun

-- Corollary 3.14, including singular and off-support histories.
#print axioms ProbabilityTheory.SequentialEvaluation.canonical_gaussian_plugin_consistent
