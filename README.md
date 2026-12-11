# Sequential evaluation in Lean

Formalization of Theorem 3.9 [paper:thm: PIC Existence] (existence of plug-in
consistent kernels) and Theorem 3.10 [paper:thm: sequential disintegration]
(sequential disintegration criterion) in the current draft [`ms.tex`](../ms.tex).

The initial formalization used the frozen reference `ms copy.pdf`, whose SHA-256
was `90023f424bc985784e06d0fa99915a5a754ec81d5c7474b25ddf7435555dfdd8`.
The theorem references below follow the current draft.

Lean and mathlib are pinned to **4.36.0**. From this directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The Lake package is named `sequentialEvaluation`. Import `SequentialEvaluation`
to obtain all results; the declarations use the namespace
`ProbabilityTheory.SequentialEvaluation`:

```lean
import SequentialEvaluation
open ProbabilityTheory.SequentialEvaluation

#check exists_plugin_consistent
#check sequential_disintegration_criterion
#check canonical_gaussian_plugin_consistent
```

| Paper | Lean declaration |
| --- | --- |
| Recursive posterior construction | `posterior`, `predictive`, `posterior_recursion` |
| Theorem 3.9 [paper:thm: PIC Existence], existence uniform over evaluation policies | `exists_plugin_consistent` |
| Tail pushforward representation | `tail_pushforward` |
| Theorem 3.10 [paper:thm: sequential disintegration], existence of continuous tails | `canonical_tails_continuous`, `canonical_regularTails` |
| Theorem 3.10 [paper:thm: sequential disintegration], consistency criterion | `sequential_disintegration_criterion` |
| Common null set from separability and continuity | `ae_forall_eq_of_continuous` |
| Corollary 3.14 [paper:cor: gaussian case], canonical Gaussian predictions under sequential evaluation | `canonical_gaussian_plugin_consistent` |

## Additional libraries

The Lake project also contains [`GeneralizedInverses`](GeneralizedInverses/README.md)
and [`GaussianConditionalDistribution`](GaussianConditionalDistribution/README.md).
They provide generalized matrix inverses, their measurability, and singular Gaussian
vector conditional kernels. The Gaussian corollary is proved for jointly Gaussian
families of continuous random functions with varying domains and finite output
dimensions, including singular covariances and repeated observations.

## Reading order and supporting files

Start with [`SequentialEvaluation/Definitions.lean`](SequentialEvaluation/Definitions.lean)
for histories, conditional independence, and the one-step joint kernel. The main
results have their own short files:

- [`SequentialEvaluation/Existence.lean`](SequentialEvaluation/Existence.lean):
  the existence theorem. Its `Existence/` folder contains conditional-law tools,
  the recursive construction, and the correctness induction in `Proof.lean`.
- [`SequentialEvaluation/SeqDisCriterion.lean`](SequentialEvaluation/SeqDisCriterion.lean):
  the criterion. Its `SeqDisCriterion/` folder contains the finite-horizon
  definitions (`Definitions.lean`), continuity tools, tail identities, and the
  supporting induction (`Proof.lean`).
- [`SequentialEvaluation/MatlibDefEquivalence.lean`](SequentialEvaluation/MatlibDefEquivalence.lean):
  agreement of our conditional independence definition with mathlib's.
- [`SequentialEvaluation/CanonicalGaussian.lean`](SequentialEvaluation/CanonicalGaussian.lean):
  the Gaussian corollary. Its folder contains finite coordinate representations,
  the canonical history kernels, their tail factorization and continuity, and
  the application of the sequential disintegration criterion.

The criterion uses the existence theorem. All declarations remain in
`ProbabilityTheory.SequentialEvaluation`; the folders organize files without
changing theorem names or the umbrella import.

## Keeping paper references current

The `[paper:...]` markers associate a displayed theorem number with a stable
LaTeX label. After a successful `latexmk` build of `ms.tex`, the repository's
`.latexmkrc` runs `scripts/sync_paper_refs.py` to refresh marked numbers in Lean
docstrings, `Audit.lean`, and this README from the generated `.aux` file. No Lean
or LaTeX numbering is duplicated in the script.

From the repository root, build the paper and synchronize automatically:

```sh
latexmk -pdf -outdir=build ms.tex
```

When compiling by another method, synchronize explicitly after compilation:

```sh
python3 lean/scripts/sync_paper_refs.py --aux build/ms.aux
```

For a read-only check, add `--check`. With no `--aux`, the script uses the newest
of `build/ms.aux` and `ms.aux`. Missing labels are errors; unmarked prose is left
untouched. Number synchronization updates documentation only, not theorem statements
or proofs.

## Representation

- `𝕋` is the standard Borel parameter space. `𝕎` is an arbitrary measurable
  space for initial information. The sample space and the location spaces
  in the existence theorem are arbitrary measurable spaces.
- `𝕏 n` and `𝕐 n` may vary with the evaluation index. Histories and finite
  vectors are nested products, avoiding index casts and list bookkeeping.
- `HasCondDistrib` is mathlib's conditional-law predicate, expressed by a
  joint-law disintegration identity. Consequently the conclusions identify
  conditional probability measures, rather than only individual set probabilities.
- `CondIndependent` uses Doob's characterization: adding the location to the
  history leaves the parameter's conditional law unchanged. The theorem
  `condIndependent_iff_condIndepFun` proves agreement with mathlib's
  `CondIndepFun` when that definition's standard Borel assumptions hold.
  Those additional assumptions are not imposed on the main theorems.
- The criterion assumes second countability of location topologies, which
  follows from the paper's separable metrizability. Outputs are Polish with
  their Borel sigma-algebras. Evaluation continuity is required only through
  the finite horizon, as in the paper. `RegularTails` keeps the exceptional null set
  independent of all histories over a given initial state. `PICFrom` states
  the conditional-law conclusion at every step of the finite horizon;
  `PICFrom.last` extracts the final prediction in the paper's statement.
  The location sigma-algebras need not be Borel: only the specified
  measurability and topological assumptions are used.

## Notation

The statements use the paper's symbols wherever possible:

Use blackboard-bold Unicode letters for spaces, such as `𝕏`, `𝕐`, `𝔼`, and `𝔸`,
to distinguish them from random variables such as `X` and `Y`. Retain the conventional
sample-space symbol `Ω` and index types such as `ι`, `κ`, `m`, and `n`. Use `f` for
a random function; `Θ` denotes a random parameter that need not be a function.
Name location values `x : 𝕏` (or `x : 𝕏 n` for indexed location spaces).

| Mathematical object | Lean notation |
| --- | --- |
| Underlying probability measure | `P` |
| Parameter space and random parameter | `𝕋`, `Θ : Ω → 𝕋` |
| A deterministic parameter value | `θ : 𝕋` |
| Location and observation spaces | `𝕏 n`, `𝕐 n` |
| Random evaluation locations | `X n : Ω → 𝕏 n` |
| Initial information | `W : Ω → 𝕎` |
| History space | `ℍ n`, local notation for `History 𝕎 𝕏 𝕐 n` |
| Random history `Hₙ` | `history e Θ W X n` |
| Initial posterior | `Pi_init` |
| Posterior and prediction kernel families | `Pi n`, `π n` |
| Candidate kernels in the criterion (currently `λ` in the paper) | `π n` |
| Tail kernel `Λ` | `tail π k m` |

Lean writes indexed families as `X n` and `π n`, rather than using variable
subscripts. The descriptive construction names `posterior`, `predictive`,
`history`, and `tail` are retained. The space `𝕎` allows arbitrary initial
information; the paper's identity map into `(Ω, ℋ)` is a special case.
No escaped identifiers are needed. The `μ` in a mathlib named argument such
as `(μ := P.map H)` belongs to mathlib's interface; the measure passed to it
is still expressed using `P`. Lean does not accept `Π` as an ordinary identifier,
so the posterior family is named `Pi`. The initial kernel is named `Pi_init`;
`Pi 0 = Pi_init` states their relation. The explicit construction of this family
is `posterior e Pi_init n`.

## Reused mathlib results

Kernel disintegration is already available as `Kernel.condKernel` and
`Kernel.disintegrate` in
[`Disintegration.StandardBorel`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean).
The construction needs a standard Borel parameter space and a countably
generated observation space, with no restriction on the history or location
spaces. Conditional-law composition and uniqueness use `HasCondDistrib` and
`Kernel.ae_eq_of_compProd_eq`. Weak continuity uses dominated convergence
and mathlib's bounded-continuous-test-function topology on `ProbabilityMeasure`.

The project contains only the additional lemmas and constructions needed here;
downloaded dependencies and build products remain in the ignored `.lake/` directory.

`Audit.lean` prints the axioms of the main results. They use only Lean's
standard `propext`, `Classical.choice`, and `Quot.sound`, with no proof placeholders
or project-specific axioms.
