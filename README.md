# Statistical Mechanics on the Space of Graph Covers

Selected Lean proofs for the series. Each tag includes the earlier parts.

| Part | Manuscript | Fixed version |
| --- | --- | --- |
| I | Two Entropy Scales and Phase Coexistence in Ising-Weighted Graph Covers | [v1.0.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.0.0) |
| II | Cycles, Surfaces, and Phase Diagrams of Ising-Weighted Graph Covers | [v1.1.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.1.0) |
| III | Equivalent Large Deviation Problems for Lee–Yang Zeros and Local Statistics of Random Cubic Graphs | [v1.2.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.2.0) |
| IV | Structural Transitions and Slow Rewiring in Ising-Weighted Graph Covers | [v1.3.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.3.0) |
| V | Critical Zeros of Ising Antiferromagnets on Random Lifts with the Same Limiting Pressure | [v1.4.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.4.0) |
| VI | How Lee–Yang Zeros Fluctuate and Respond to a Single Switch in Random Lifts | [v1.5.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.5.0) |
| VII | Counting Belief Propagation Fixed Points on Ising-Weighted Graph Covers | [v1.6.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.6.0) |
| VIII | Thompson's Group V as a Phase of Ising-Weighted Graph Covers | [v1.7.0](https://github.com/ywatanabex/ising-graph-covers-lean/tree/v1.7.0) |

Both Lean and Mathlib are pinned to **v4.37.0**. The lockfile records the resolved commits.

## Build

With [elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The default build includes the audit. The last command reruns it explicitly.
It checks transitive axiom dependencies in the series namespace, including
private declarations, allowing only `propext`, `Classical.choice` and `Quot.sound`.
The count includes generated theorems. It does not measure coverage of the papers.

## Using the library

```lean
import IsingGraphCovers.Paper01
open IsingGraphCovers

#check Circuit.TreeBalance.wiringLaw
#check Circuit.TreeBalance.nearest
#check Circuit.TreeBalance.twoSpeeds
#check Graph.ResidualEstimate.sheetTail
#check Graph.ResidualEstimate.sheetEquivalent
#check Graph.ResidualEstimate.twoSpeeds
#check Orbits.high_temperature
#check Orbits.balanced_high_temperature
#check Orbits.leading_of_estimates
#check Orbits.input
#check Graph.OrbitInput.first
#check Graph.OrbitInput.diagram
#check PhaseDiagram.Types.kink_bound
#check Polymer.Expansion.laws
#check Cold.Geometry.residual
#check Cold.PinningInput.laws
#check Graph.ResidualEstimate.wiringLaw
#check Graph.ResidualEstimate.nearest
#check Ensemble.Count.moving_offset
#check Ensemble.Count.coexistence
#check Ensemble.Count.localization
#check Ensemble.Peaks.local_zero
#check Selection.pressure_gap_bounds
```

[Common](IsingGraphCovers/Common.lean) supplies finite graphs with one orientation per
edge, labelled permutations on `Fin M`, lifts, the spin sum, probability laws,
closed walks and spanning-tree alignment. Edge IDs are retained, including
parallel edges. The simple bases of Part I fit this convention. The connected
ensemble normalizes on its own state space. A moment with a connectivity
indicator under the full uniform law also includes the uniform probability
of connectivity.

## Part I

### From temperature to the residual estimate

For **zero field and sufficiently small uniform positive J**, start at
[Circuit.TreeBalance.wiringLaw](IsingGraphCovers/Paper01/PressureRange.lean).
For a finite connected base of cycle rank at least two, the inputs are
combinatorial. The conclusion gives the two-sided bound for the entire
interval of powers, the positive pressure gap, the pressure range and A(a).
`Circuit.TreeBalance.nearest` continues to the closest finite replica zeros.
The threshold is existential.

[TreeBalance](IsingGraphCovers/Paper01/TreeBalance.lean) records the girth via
the leaf criterion for forests, a base distribution in which every shortest
cycle has a single chord with probability r/T_G, and the propagation inequality
in tree coordinates on lifts without a section. Only acyclicity of the trees
is used. [LiftGirth](IsingGraphCovers/Paper01/LiftGirth.lean) and
[LiftProjection](IsingGraphCovers/Paper01/LiftProjection.lean) derive the
girth and overlap bounds, projection of shortest cycles and uniqueness for
a given chord. Checking balance and propagation on particular families is
separate.

[BetheTables](IsingGraphCovers/Paper01/BetheTables.lean) defines the maximum
of the Bethe functional over the full binary local polytope, including the
boundary. [BetheWarm](IsingGraphCovers/Paper01/BetheWarm.lean) identifies
this maximum with `|V| log 2 + |E| log cosh J` in the stated regime.
The even-subgraph expansion gives the lower pressure bound. The
[circuit tail estimate](IsingGraphCovers/Paper01/CircuitTail.lean) and
[propagation](IsingGraphCovers/Paper01/Propagation.lean) give a deterministic
upper bound for each lift without a section.

The proof uses the largest number K of edges that can be removed together
while leaving a detour of at most R steps for each removed edge. With
`U = log Z_H − m pB` and `a = log Z_G − pB`, the key input to
[Graph.CutBound.residual](IsingGraphCovers/Paper01/ResidualCriterion.lean) is

```text
U ≤ b K + C m exp(−c R),    b ≥ 0,    r b < a.
```

[HiddenInputs](IsingGraphCovers/Paper01/HiddenInputs.lean) counts the
permutations on removed inputs and [ShortPaths](IsingGraphCovers/Paper01/ShortPaths.lean)
encodes the detours. The bound on the exponential moment allows the removed
set to depend on the wiring. Independently, [CapacityRank](IsingGraphCovers/Paper01/CapacityRank.lean)
proves K ≤ r m by recovering a spin configuration from the root fibre and
spin differences on exposed edges. Letting R grow for each fixed lift and
restoring one-sheet components gives the upper pressure bound.

Two further regimes of Proposition 3.3 have explicit inputs.

* **Small uniform positive J at fixed field.**
  [Polymer.Expansion.laws](IsingGraphCovers/Paper01/FieldGas.lean) uses
  tree balance and a positive finite expansion of the spin sum divided
  by the variational Bethe value. The identities and individual activity
  estimates in `Polymer.Expansion` remain assumptions. Lean counts
  [connected sets](IsingGraphCovers/Paper01/AnimalCount.lean), sums the
  [tails on lifts](IsingGraphCovers/Paper01/PolymerTail.lean), derives
  both pressure estimates in `Bethe.PolymerBounds` and uses the empty
  configuration for the lower pressure bound. The conclusions include
  the uniform residual bound and A(a,b). The zero-field theorem above
  needs no expansion hypothesis.
* **All couplings sufficiently large at fixed field, with arbitrary ratios.**
  [Cold.Geometry.residual](IsingGraphCovers/Paper01/ColdGeometry.lean)
  assumes that every short-cycle hitting set S admits at most 2|S| pins
  with two properties, small-set expansion including pins and an upper
  bound on the pinned pressure. This geometric and pressure comparison
  is still open in Lean. No tree balance is needed. The proof derives
  the [finite random-cluster expansion](IsingGraphCovers/Paper01/BondExpansion.lean),
  the [pinning identity](IsingGraphCovers/Paper01/BondMeasure.lean), a
  closed-boundary probability bound and the [cost of pinning](IsingGraphCovers/Paper01/Pinning.lean).
  These imply the large-component estimate of Lemma 3.9. The
  [ground-state limit](IsingGraphCovers/Paper01/BetheCold.lean) and
  [assembly over components](IsingGraphCovers/Paper01/ColdPieces.lean)
  give (R) at the endpoint. With nonnegative gains as an extra input,
  apply `H.pinning.laws` to a witness H of `Cold.Geometry` for the uniform
  estimate and A(a,b).

### From the residual estimate to the count

The main entry point is [Graph.ResidualEstimate.wiringLaw](IsingGraphCovers/Paper01/FromResidual.lean).
For a connected base with cycle rank `r ≥ 2`, let `a = log Z_G - pB`,
`U = log Z_H - M pB` and `X = U/(aM)`. The inputs are `a > 0`, the pressure
bounds `0 ≤ X ≤ 1` for every positive sheet count and wiring, and (R).
The real number `pB` is a parameter.

[Graph.residualMoment](IsingGraphCovers/Paper01/OneSheet.lean) averages
`exp(q U)` times the indicator of no one-sheet component over **all**
`(m!)^|E|` labelled wirings. A section assigns one sheet to each vertex,
consistently along every edge. The indicator excludes exactly these sections.
(R) bounds the logarithm of this moment at `q = (r/a + ε) log m` by
`C m^(1−δ)` for some positive ε and δ and all sufficiently large m.

The conclusion includes Theorem A(a). With `M = n+1` and `P_M(x)` the
fraction of all labelled wirings satisfying `|X−x| ≤ (log M)⁻²`, Lean proves
eventual positivity and, uniformly on the closed unit interval,

```text
log P_M(x) = −r x M log M + M [r x − x log x + (r−1)(1−x) log(1−x)] + o(M).
```

* [OneSheet](IsingGraphCovers/Paper01/OneSheet.lean) and
  [SplitSpin](IsingGraphCovers/Paper01/SplitSpin.lean) derive tree alignment,
  the common fixed point criterion and the factorization of the spin sum.
* [FixedSheets](IsingGraphCovers/Paper01/FixedSheets.lean) counts the exact
  fixed sets and proves the half-mass lower bound for at least two remaining sheets.
  [LogWeight](IsingGraphCovers/Paper01/LogWeight.lean) bounds the log-weight error
  by `(1 + 2 |r−1|)(1 + log M)`.
* [UniformMoment](IsingGraphCovers/Paper01/UniformMoment.lean) derives a uniform
  upper bound `exp(o(M/log M))` at a slope strictly above r in units of `U/a`.
  [ResidualBand](IsingGraphCovers/Paper01/ResidualBand.lean) and
  [LocalCount](IsingGraphCovers/Paper01/LocalCount.lean) give both window bounds.
  The lower bound uses `min(floor(Mx), M−2)` fixed sheets. The rounding error
  is at most `2/M`, including at x = 1.

### The one-sheet fraction in A(b)

[Graph.ResidualEstimate.twoSpeeds](IsingGraphCovers/Paper01/SheetLDP.lean)
uses the same inputs as A(a). On a connected base, `Graph.sheetFraction`
counts [sections](IsingGraphCovers/Paper01/SheetCount.lean) divided by M.
For any convergent sequence of offsets from (r/a) log M and any fixed
δ > 0, the tilted probability of a discrepancy of at least δ between
X and this fraction is eventually at most exp(−c M log M) for some c > 0.
The [centered log moment divided by M](IsingGraphCovers/Paper01/CriticalMoment.lean)
converges to the maximum of the same score used in the rate function.
The proof compares
[tilted masses at each fixed set](IsingGraphCovers/Paper01/SheetTilt.lean)
and [transfers the rate function](IsingGraphCovers/Paper01/ExponentialTransfer.lean)
at speed M. `Circuit.TreeBalance.twoSpeeds` specializes the result to
zero field and small positive uniform J.

### From the count to the zeros

`Graph.ResidualEstimate.nearest` deduces existence of finite replica zeros
for all sufficiently large M and the limit of M times their distance to
the real axis, `π / (a (1 − xᵣ))`. It uses the same hypotheses as the count.
[Graph.WiringLaw](IsingGraphCovers/Paper01/WiringLaw.lean) is the intermediate
statement containing the gap, the support and the count.

`Graph.WiringLaw.toCount` gives the abstract `Ensemble.Count` hypothesis.
The table uses names relative to `IsingGraphCovers.Ensemble`.

| Part | Lean declarations | Conclusions |
| --- | --- | --- |
| A(b) | [Count.untilted, Count.moving_offset](IsingGraphCovers/Paper01/PressureLDP.lean) | The two pressure large deviation principles at speeds M log M and M. The critical offset can be any convergent sequence |
| A(c) | [Count.unreachable](IsingGraphCovers/Paper01/TheoremA.lean) | Exponential suppression of each compact subset of the skipped interval, uniformly over all real powers |
| A(d) | [Count.coexistence](IsingGraphCovers/Paper01/TheoremA.lean) | Eventual uniqueness, the constant term of the center, the two-point limit and logistic odds throughout the 1/M window, and stability to o(1/M) under a change of cut |
| A(e) | [Peaks.local_zero, Peaks.no_extra_zeros](IsingGraphCovers/Paper01/LocalZeros.lean) | Each sufficiently small disk around a limiting lattice point eventually contains a unique simple finite zero. Compact sets away from the lattice eventually contain none |
| A(e) | [Count.nearest](IsingGraphCovers/Paper01/Height.lean), [Count.localization](IsingGraphCovers/Paper01/Localization.lean) | Global closest height and confinement of all zeros of height O(1/M) to a bounded rescaled real interval |

[Count.peaks](IsingGraphCovers/Paper01/TheoremA.lean) derives the two-phase
concentration estimates from the count at zero tilt. For other models,
including the application to C(a), [Peaks](IsingGraphCovers/Paper01/Peaks.lean)
can instead be supplied at a single reference tilt. It requires bounded
pressures, subexponential mass near both phases and exponentially small mass
away from them. [Transfer](IsingGraphCovers/Paper01/Transfer.lean) and
[WindowLaw](IsingGraphCovers/Paper01/WindowLaw.lean) then give the center
and limiting law, including equal weights at the center.

The local proof uses [convergence of the normalized finite sums and their
derivatives](IsingGraphCovers/Paper01/Replica.lean) and a
[contraction on a disk](IsingGraphCovers/Paper01/SimpleZero.lean).
The global lower bound uses a [rotated cosine estimate](IsingGraphCovers/Paper01/Strip.lean).
The separate localization proof uses [strict midpoint concavity on the low
branch](IsingGraphCovers/Paper01/LowBranch.lean) to rule out two well separated
windows of appreciable mass there, even for unbounded tilts.

### The first transition and the leading envelope in B

[Orbits.high_temperature](IsingGraphCovers/Paper01/DiagramWarm.lean)
proves the leading part of B on **every finite connected base of cycle rank
at least two at zero field and sufficiently small positive couplings**.
The threshold is uniform in the edge and couplings may differ. No balance,
propagation or residual bound is needed.

[Orbits.LeadingLaw](IsingGraphCovers/Paper01/LeadingLaw.lean) uses the
[limsup definitions](IsingGraphCovers/Paper01/ConnectedRate.lean) of τ
and σ. Both use the uniform law on all labelled wirings. The connected
moment has an indicator in the numerator. The conclusions are as follows.

* 0 < τ ≤ σ < ∞ and τ = min(σ, infᵢ (r − 1 + 1/dᵢ)/Δᵢ). The infimum
  runs over actual connected finite covers. `Orbits.profile_eq` identifies
  their degree and gain pairs with the entries of the table on any rooted tree.
* Below σ the centered log moment at power t log M divided by M log M
  converges to the maximum of zero and the type lines tΔᵢ − (r − 1 + 1/dᵢ).
  Large types have a uniform negative margin on each closed interval [0,t₀]
  below σ.
* When τ < σ a common finite set gives both centered and uncentered limits
  for all t ≥ 0. A type of maximum gain active at τ exists. Its degree d₀
  bounds the number of subsequent crossings with distinct active slopes by
  [d₀ − 1](IsingGraphCovers/Paper01/KinkBound.lean).

The finite counting argument works for arbitrary fields and couplings.
[Transitivity](IsingGraphCovers/Paper01/Transitivity.lean) and
[simultaneous conjugacy](IsingGraphCovers/Paper01/Conjugate.lean) describe
connected covers and isomorphisms over the base. The [class sum](IsingGraphCovers/Paper01/OrbitClasses.lean)
gives the inverse deck order. [Pointing](IsingGraphCovers/Paper01/Pointing.lean)
and [spin factorization](IsingGraphCovers/Paper01/OrbitSpin.lean) yield
the recurrence, including the empty remainder. [Orbits.input](IsingGraphCovers/Paper01/OrbitIdentity.lean)
supplies `Graph.OrbitInput` from strict excess on connected covers.

The [leading-order reduction](IsingGraphCovers/Paper01/RateBoundary.lean)
only needs a zero upper rate below σ. An arbitrarily small multiple of
d log d in the connected log moment contributes at most that multiple of
M log M after assembly. This bypasses the quantitative compression estimate
of Proposition 5.2 for this part of B. The second-order argument is separate.

For other parameter regimes, `Orbits.leading_of_estimates` isolates three
inputs. These are strict positive excess on connected covers, a
[fixed-radius bound](IsingGraphCovers/Paper01/LeadingCriterion.lean)
by recoverable edges with arbitrarily small error per sheet, and a
[connected family with extensive gain](IsingGraphCovers/Paper01/ExtensiveGain.lean).
At zero field the high-temperature proof supplies all three using the
[variational Bethe formula](IsingGraphCovers/Paper01/BetheWarm.lean)
and [even subgraphs](IsingGraphCovers/Paper01/EdgeGas.lean).

### Where A and B meet

[Orbits.two_lines](IsingGraphCovers/Paper01/OneTransition.lean) proves
τ = r/a < σ and the centered limit max(0,ta − r) for all t ≥ 0 from
(R), `Graph.WiringLaw` and `Orbits.LeadingLaw`. The uncentered limit is
max(t pB, t log Z_G − r). `Orbits.balanced_high_temperature` proves
this conclusion together with A(a,b) at zero field for small positive
uniform coupling, assuming only connectivity, rank and `Circuit.TreeBalance`.

### Additional results and remaining hypotheses

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §2 and Appendix A | `TreeGauge.connected_tree_alignment`, `Deficit.logZ_integral` | Finite gauge change and the magnetization integral for the true spin sum |
| §2, one cycle | `CycleLift.Z_highTemp`, `Monodromy.coverZ_cycleType` | Even-subgraph expansion and exact zero-field ring product, including fixed points |
| §§2–3 | `Ensemble.centered_derivative`, `balanced_margin` | Derivative of the finite log moment and the numerical inequality after the two counting bounds |
| A | `Rate.weight_eq`, `Phase.coexistence_root`, `Phase.coexistence` | Factorial identity and the scalar optimization for real D greater than one |
| C | `Selection.equalSheet_coexistence`, `Selection.selection_root`, `Selection.pressure_gap_bounds` | Equal-size optimization and comparison of roots for given active types and weights |
| D | `Ensemble.best_power` | Finite comparison with mixtures, given separating events and lower bounds on their mass |

Further paper proofs include B for unrestricted positive couplings and fields,
the general pressure range, the second-order
analysis at the breakpoints in B, the derivation of the two peaks from
active components for C, the full asymptotic cost in D and Appendix B.

## Part II

The [Part II module](IsingGraphCovers/Paper02.lean) includes the two leading
phase diagrams in A, the diamond window for all covers and the edge-sharing
criterion in B. The bowtie windows and the surface results use additional
estimates specified below. Theorems E and F are outside this release.

```lean
import IsingGraphCovers.Paper02
open IsingGraphCovers

#check Triangles.contrast
#check Triangles.two_triangles
#check Triangles.bowtie_remainder
#check Triangles.bowtie_all_window
#check Triangles.bowtie_connected_window
#check Circuit.edge_sharing
#check Ensemble.Nested.coexistence
#check Surfaces.selected_lift
#check Surfaces.torus_both
#check Surfaces.flat_pairs
#check Orbits.warm_witness
#check Surfaces.euler_criterion
```

### A. Two triangles

[Triangles.contrast](IsingGraphCovers/Paper02/Conditioning.lean) proves, at
zero field and sufficiently small uniform positive coupling, that

```text
τ(diamond) < σ(diamond) = σ(bowtie) = τ(bowtie).
```

[Triangles.two_triangles](IsingGraphCovers/Paper02/Conditioning.lean) starts
with the [two finite graphs](IsingGraphCovers/Paper02/Triangles.lean) and
the Ising spin sum. Set t = tanh J, A = log(1 + t³) and Δ = log(1 + 2t³ + t⁴).
The centered leading terms at scale M log M are

| Base | All covers | Connected covers |
| --- | --- | --- |
| Bowtie | 2 max(0, λA − 1) | max(0, λA − 1) |
| Diamond | max(0, λΔ − 2) | max(0, λA − 1) |

Each column uses its own uniform probability law. The proof combines a
[split of the circuit cuts](IsingGraphCovers/Paper02/SplitCuts.lean),
[uniform bounds on the gain](IsingGraphCovers/Paper02/FrameBound.lean),
[connected counting](IsingGraphCovers/Paper02/CapacityRate.lean) and
[matching lower bounds](IsingGraphCovers/Paper02/RankTwo.lean).
For the [diamond](IsingGraphCovers/Paper02/Diamond.lean) it also proves
the all-cover window, including its location, equal weights at the center,
logistic probabilities at distance s/M and exponential exclusion of the
intervening compact pressure intervals for every real tilt.

For the bowtie, [bowtie_remainder](IsingGraphCovers/Paper02/BowtieRemainder.lean)
proves the conditional residual estimate in the first window. Align the
four tree edges. Prescribe the **exact** fixed sets F₁ and F₂ on the two
remaining edges. Write U for log Z minus M times the Bethe pressure and
R = U − A(|F₁| + |F₂|). For some δ > 0 and B ≥ 0, for every sufficiently
large M, every feasible pair of sets and every 0 ≤ q ≤ 2 log M / A,

```text
0 ≤ log E[exp(qR) | F₁, F₂] ≤ B M^(1−δ).
```

[prescribed_count](IsingGraphCovers/Paper02/BowtieRemainder.lean) counts
both triangles on each sheet in the intersection. The
[weighted count](IsingGraphCovers/Paper02/WeightedInputs.lean) records
[one bit per hidden input](IsingGraphCovers/Paper02/Avoidance.lean) to undo
any extra matches. This preserves the entire family of
[shortest lifted circuits](IsingGraphCovers/Paper02/CircuitRemainder.lean).

The [bowtie window proofs](IsingGraphCovers/Paper02/Bowtie.lean) take the
two variational formulas as hypotheses. The connected calculation starts
with the fractions of sheets fixed by just one permutation. It proves the
entropy reduction, the maximizer with u − 1/u = exp(−vA), and concentration.
The resulting response is real analytic and strictly increasing. The
remaining step for each window is to derive its variational formula from
the counts of fixed sets and the spin sum, with transitivity in the
connected case.

### B. Circuits and entropy

[edge_sharing](IsingGraphCovers/Paper02/EdgeSharing.lean) proves the
first-transition criterion from the graph alone. For a finite connected
base of cycle rank r ≥ 2 in zero field, let g be the
[girth](IsingGraphCovers/Paper02/Girth.lean) and A = log(1 + tanh(J)^g).
At every sufficiently small uniform J > 0,

```text
τ < 1/A  ↔  two distinct shortest circuits share an edge.
```

* With s shared edges, τ ≤ 2/Bₛ < 1/A where
  Bₛ = log(1 + 2t^g + t^(2g−2s)) and t = tanh J. For r > 2 the same
  upper bound holds for σ. The proof finds a
  [forest in the union](IsingGraphCovers/Paper02/TwoChords.lean),
  [extends it to a tree](IsingGraphCovers/Paper02/TreeExtension.lean)
  and applies the [polynomial bound](IsingGraphCovers/Paper02/SheetGas.lean).
  A [free chord](IsingGraphCovers/Paper02/FreeChords.lean) suffices for
  transitivity at a cost of at most a factor M.
* Without a shared edge, τ = σ = 1/A. The proof
  [packs longer circuits](IsingGraphCovers/Paper02/Packing.lean) so that
  two selected circuits never touch the same shortest circuit. It then
  [reserves one input per circuit](IsingGraphCovers/Paper02/Reserve.lean)
  and [bounds the leading term at 1/A](IsingGraphCovers/Paper02/PackingBound.lean).

For general bases the full leading curves, first-window concentration and
the cycle-polynomial envelope remain outside the formalization.

[Nested](IsingGraphCovers/Paper02/Nested.lean) proves the entropy identity
for two nested maximizers. Given the variational formula and bounded
pressures, one extra circuit gives a continuous response and d ≥ 2 gives a
coexistence window with log x = d(x − 1).

### C. Comparison of thresholds

[Orbits.warm_witness](IsingGraphCovers/Paper02/FiniteTest.lean) proves
the following criterion at zero field for sufficiently weak positive
edge couplings. The strict inequality τ < σ holds exactly when some finite
connected m-sheet cover has total gain U satisfying σU > (r − 1)m + 1.
With the Part I leading law as input the same test applies to other fields.
[Surfaces.euler_criterion](IsingGraphCovers/Paper02/Euler.lean) derives
the sign test from that law and the short-cycle and local comparison
estimates. At Euler characteristic zero the error after accounting for
defects must be independent of m. The topological estimates themselves
remain outside this formalization.

### D. Surface windows

[Formula](IsingGraphCovers/Paper02/TwoPeaks.lean) is a Laplace principle
for every continuous pressure test, with one common centering. The
[pressure bound](IsingGraphCovers/Paper02/CoverBound.lean) follows directly
from the spin sum. The [window theorem](IsingGraphCovers/Paper02/SurfaceWindow.lean)
derives the two-point law and the uniform exclusion bound.

[Surfaces.selected_lift and torus_both](IsingGraphCovers/Paper02/Surfaces.lean)
apply this argument to the actual ensembles under the specified entropy
formulas. The exponent for a connected m-sheet phase is its cycle rank
1 + m(r − 1), including m = 1 and 2. The torus selects the endpoints in
both ensembles. [flat_pairs](IsingGraphCovers/Paper02/FlatPairs.lean)
independently proves that the number of commuting permutation pairs is
M! times the number of partitions of M. The full surface counts and the
derivation of the Laplace principles are not included.

## Part III

[Part III](IsingGraphCovers/Paper03.lean) formalizes the rank-one large
deviation principle and selected arguments for the equivalences.

```lean
import IsingGraphCovers.Paper03
open IsingGraphCovers

#check Disk.lee_yang
#check Cycles.main
#check Reading.coefficient_from_chords
#check Reading.decode
#check Reading.reading_limit
#check PairCode.joint
#check PairCode.exact_pairs
#check Colour.with_remainder
#check Cubic.regular
#check Cubic.count
#check Coding.colours
#check Coding.cubic
```

### A. Rank one

[Cycles.main](IsingGraphCovers/Paper03/Weak.lean) starts from a connected
finite base of cycle rank one and nonnegative couplings. It proves convergence
of the connected cyclic statistics, the large deviation bounds, and an exact
probability identity for the original uniform labelled wirings at each positive
size. No zero-location or convergence premise is needed.

* [Disk.lee_yang](IsingGraphCovers/Paper03/CircleTheorem.lean) proves
  the circle theorem. Scaling both endpoints by the same variable gives a
  quadratic. Adding a ferromagnetic edge damps its middle coefficient.
  [Disk.damp](IsingGraphCovers/Paper03/Disk.lean) proves the required
  nonvanishing, and spin reversal handles the exterior.
* [Cycles.factor](IsingGraphCovers/Paper03/Components.lean) factors the
  activity polynomial by the complete cycle type, including fixed points.
  [Cycles.wiring_probability](IsingGraphCovers/Paper03/Cover.lean)
  removes the tree variables and counts roots with multiplicity.
* [Cycles.almost_additive](IsingGraphCovers/Paper03/Splice.lean) splits a
  cycle by switching two images. This proves convergence of the real
  [logarithmic potentials](IsingGraphCovers/Paper03/Potentials.lean).
  The [moment argument](IsingGraphCovers/Paper03/TestLimits.lean) and
  conjugation symmetry give convergence for all continuous real tests.
* [Cycles.exact_count and uniform_error](IsingGraphCovers/Paper03/Types.lean)
  give the exact class size and a uniform error at most `4n` when replacing
  minus the log probability by the number of cycles times `log n`.
  [Cycles.recovery](IsingGraphCovers/Paper03/Profiles.lean) rounds the
  target profile along all sizes, using at most one extra cycle.

The topology is the product of the real coordinates indexed by continuous
tests on the complex plane. On the common compact support this represents
weak convergence. The limit is specified by its test values. The library
does not construct a separate Borel measure object or identify it with the
universal tree by a second construction. In [Cycles.LDP](IsingGraphCovers/Paper03/RankOne.lean)
the good rate is specified by compact sublevels and attained fibre minima.
The variable `y j` counts cycles of length `j` per sheet, so the paper's
sheet fraction is `x j = j * y j`. The cost is the sum of `y j`.
Missing sheet mass receives the limiting test values. The open and closed
bounds use positive exponential slack at speed `log (n!)`, including events
of probability zero. The additional transfer-matrix replica formula of
Theorem 8.1 is outside this statement.

### B. Reading fixed points and encoding tuples

[Reading.interpolation](IsingGraphCovers/Paper03/Reading.lean) evaluates
the multilinear replica sum at every natural number of replicas. The
polynomial is unique. Its linear coefficient selects connected spanning
subgraphs. [Reading.coefficient_from_chords](IsingGraphCovers/Paper03/FixedPoints.lean)
gives (4.2) in these coordinates using the exact bijection between sections
and joint chord fixed points. For the paper use the vertex prefactor and
edge excess from (4.2). `Reading.decode` inverts the subset measurements
once the intact and cut loop weights have been supplied.
[Reading.reading_limit](IsingGraphCovers/Paper03/Penalty.lean) proves
(4.1) given a defect-free extension, the linear observable bound and
the polynomial-in-size fibre bounds. The identification with the formal
logarithm, the simplicial construction and these geometric bounds remain
outside the formalization.

[PairCode.starts, word and joint](IsingGraphCovers/Paper03/Pair.lean)
recover the starts, signed words and joint fixed-point counts.
[Frames.count](IsingGraphCovers/Paper03/Frames.lean) and
[PairCode.exact_pairs](IsingGraphCovers/Paper03/ExactCodes.lean)
give the exact labelled multiplicity, including the factor of `m!` from
block numbering. These are the exact-code steps of Proposition 4.4.

### D(ii–iii). Exact codes

[Colour.with_remainder](IsingGraphCovers/Paper03/ExactCodes.lean)
counts three-layer codes with a remainder. [Cubic.regular](IsingGraphCovers/Paper03/Cubic.lean)
checks the 104-position template and proves simplicity and degree three
for every input pair. [Cubic.count](IsingGraphCovers/Paper03/CubicCount.lean)
bounds the count of uncoloured labelled images on `n = 104m` vertices
between `|S| n! / (m! 104^n)` and `|S| n! / m!` for a relabelling-invariant
input set. Auxiliary position marks recover the layout and can be
forgotten at a cost of at most `104^n`.

[Coding.pair, colours and cubic](IsingGraphCovers/Paper03/Exponents.lean)
transfer convergence of normalized log counts in both directions along
any subsequence, for eventually nonempty invariant input sets. The colour
and cubic exponents transform as `2/3 + h/3` and `1 + (h-1)/104`.
These results concern images of exact codes. Passing to neighbourhoods of
local laws also needs decoding and repair of approximate codes. The full
four-way equivalence in B, Theorem C and the other parts of D are not claimed.

## Part IV

[Part IV](IsingGraphCovers/Paper04.lean) treats the tetrahedron at zero
field with a common positive coupling. The same small-coupling interval
works for both macroscopic limits and the two mixing estimates.
[SharpWindows](IsingGraphCovers/Paper04/SharpWindows.lean) gives the
first correction to the exact median in B and the connected window in C
on a common interval, with both residual estimates proved.
[GlobalZeros](IsingGraphCovers/Paper04/GlobalZeros.lean) compares the
distances of the two replica zero sets to the entire real axis. The
variable is the complex order `q`. The external field stays zero.

```lean
import IsingGraphCovers.Paper04
open IsingGraphCovers IsingGraphCovers.Tetrahedron

#check Tetrahedron.main
#check exact_coexistence
#check structural_window
#check sharp_windows
#check global_zeros
#check Jump.axis_limit
#check Endpoint.localization
#check Endpoint.reference_free
#check Ensemble.SelectableInterval.strip
#check Diamond.interval
#check Diamond.zero_free
#check Diamond.real_discs
#check Diamond.nearest
#check residual_bounds
#check Law.triangle_bounds
#check Endpoint.triangle_window
#check Endpoint.correction_lower
#check Endpoint.shift_exceeds_window
#check FourFaces.finite_lower
#check Law.interior_lower
#check Inventory.Light.upper
#check Inventory.Light.interior
#check Endpoint.first_correction
#check Diamond.prescription_limit
#check Diamond.decomposition
#check Diamond.untilted_sandwich
#check Diamond.ratio_identity
#check Diamond.completion_bound
#check Diamond.critical_window
#check Diamond.variational
#check Diamond.concentration
#check Diamond.selectable
#check complete_iff_trivial
#check Endpoint.unique
#check Endpoint.equivalent
#check Endpoint.logistic
#check Endpoint.joint_window
#check Endpoint.local_zeros
#check Endpoint.no_extra_zeros
#check Endpoint.rewiring
#check Endpoint.slow_swaps
#check macroscopic
#check thresholds_chain
#check Law.variational
#check Law.sheet_window
#check Jump.local_zeros
#check unique_maximum
#check response_analytic
#check maximum_deriv
#check stability
#check Law.slow_mixture
#check Law.slow_swaps
#check Law.rewiring
#check Heat.spin_mixing
```

### A. Leading pressure

[macroscopic](IsingGraphCovers/Paper04/Macro.lean) proves both limits of
the centered log moment divided by `M log M` for all `q = λ log M`,
`λ ≥ 0`. They are `max(0, λ a₄ − 3)` for all covers and
`max(0, λ a◇ − 2)` conditional on connectedness. The starting quantities
are the spin sum on the lift and the variational Bethe pressure on the base.
[Four stars](IsingGraphCovers/Paper04/Stars.lean) give the certificate
needed for Part I. For the connected upper bound the
[triangle union](IsingGraphCovers/Paper04/Union.lean) is built from
isolated triangles and diamonds, keeping the exact even-subgraph sum.
A [cyclic wiring](IsingGraphCovers/Paper04/Ring.lean) gives the matching
lower bound. The weight comparisons include the ordering of the four
thresholds. The finer growth below the macroscopic thresholds, component
concentration and the finite classification of connected maximizers remain open
in this formalization.

### B. The window for all covers

[Law and Jump](IsingGraphCovers/Paper04/All.lean) give the two speeds,
the critical variational limit, and the coexistence root
`log x = 3(x − 1)` in `(0, 1/3)`. The index is `n = M − 1`.
[Exact](IsingGraphCovers/Paper04/Exact.lean) specifies a center `q°` by
requiring the probability that **every component is a tetrahedron** to
equal one half for each `M ≥ 2`. This event is equivalent to obtaining
the identity wiring after relabelling each fibre. The finite center exists,
is positive and is unique at every such size.

[Endpoint.equivalent](IsingGraphCovers/Paper04/Median.lean) proves that
`M (q° − p)` tends to zero for the median `p` of any fixed interior
pressure cut. In particular `q° = (3 log M + log(x(1−x)²))/a₄ + o(1)`.
The key estimate concerns the number `h` of residual sheets.
[Layers](IsingGraphCovers/Paper04/Layers.lean) computes its exact
probabilities. [Ratio](IsingGraphCovers/Paper04/Ratio.lean) bounds each
positive layer by `[C (h/M)^(1/8)]^h` throughout the window.
[Thin](IsingGraphCovers/Paper04/Thin.lean) excludes a nonempty remainder
of at most a sufficiently small fixed fraction of all sheets.

[ExactWindow](IsingGraphCovers/Paper04/ExactWindow.lean) gives the
logistic probability of the all-tetrahedral event and the joint limit of
normalized excess pressure and tetrahedral sheet fraction for
`M (q − q°) → s` finite. The atoms are `(x,x)` and `(1,1)` with odds
`exp(s a₄(1−x))` in favor of the latter.
[Wings](IsingGraphCovers/Paper04/Wings.lean) gives the conditional
interior limit at finite offsets and the endpoint probabilities at both
infinite offsets. [ExactZeros](IsingGraphCovers/Paper04/ExactZeros.lean)
proves local uniqueness and simplicity of the complex order zeros at
each limiting lattice point in the coordinate `M (q − q°)`. Compact
sets disjoint from the lattice are eventually zero-free.
The limiting nearest height times `M` is `π/(a₄(1−x))` by `Jump.nearest`
and Part I. [MedianStrip](IsingGraphCovers/Paper04/MedianStrip.lean)
transfers Part I's localization to the exact median. For every fixed
`A > 0`, every zero with `M |Im q| ≤ A` satisfies `M |Re q − q°| ≤ C(A)`
for all sufficiently large sizes. The disc of radius `A/M` about the
uncorrected center `r` is eventually zero-free.

[Structural window](IsingGraphCovers/Paper04/Main.lean) adds the actual
number `T` of three-edge circuits to the joint limit, under the same
small-coupling assumption. [TriangleGain](IsingGraphCovers/Paper04/TriangleGain.lean)
packs the extra triangles one base face at a time. If `l` sheets are
tetrahedral, then `0 ≤ a△(T−4l) ≤ 4(U−a₄l)`. Thus for finite `s`,
[TriangleWindow](IsingGraphCovers/Paper04/TriangleWindow.lean) gives atoms
`((x,x),4x)` and `((1,1),4)` for normalized excess pressure, tetrahedral
sheet fraction and `T/M`. The external-field zero measure is outside this proof.

Write `a = 3a△/a₄`, `r = 3 log(M)/a₄ + y_c` and
`C = 4 exp(a△ y_c)/(a₄(1−x))`. [WindowSeparation](IsingGraphCovers/Paper04/WindowSeparation.lean)
proves that `M(q°−r)/M^a` eventually exceeds every number below `C`.
In particular `M(q°−r) → +∞` and the probability of the all-tetrahedral
event at `r` tends to zero.

[FourCount](IsingGraphCovers/Paper04/FourCount.lean) prescribes `k` triangles
of each face type in a residual cover with `h` sheets. With the star edges
aligned, the three chord permutations can be completed in succession,
avoiding two forbidden targets at each free position. All four sets of
triangle labels can be recovered. This bounds the ordering multiplicity by
`(k!)⁴`. For `k = floor(exp(a△ q)) ≥ 1` and `6k+5 ≤ h`, the resulting bound is
`log R_h(q) ≥ 4k + 6k log(1−6k/h) − 4 − 16 log h`, where `R_h` includes
the indicator of no one-sheet components.
[FaceLimit](IsingGraphCovers/Paper04/FaceLimit.lean) transfers it to the
rounded interior layer.

**First correction.** [SharpWindows](IsingGraphCovers/Paper04/SharpWindows.lean)
proves `M(q°−r)/M^a → C` for all sufficiently small positive couplings.
For `h/M → 1−x` and `q−r → 0`, the residual estimate is
`log R_h(q)/exp(a△ q) → 4`.
[InteriorUpper](IsingGraphCovers/Paper04/InteriorUpper.lean) gives the
upper bound even when only `h → ∞` and `q/log h → 3/a₄` are specified.

The proof covers the triangle union by isolated triangles and diamonds.
For any fixed `u > 1`, [Sparse](IsingGraphCovers/Paper04/Sparse.lean)
handles configurations with more than `(1−1/u) h` pieces by increasing
the order by one and using the Part I residual bound. For the remaining
configurations, each prescribed pair costs at most a factor `u/h` in
the counting upper bound. [CatalogueSum](IsingGraphCovers/Paper04/CatalogueSum.lean)
sums the individual activities to `4u³ exp(a△ q) + 6u⁵ exp(a◇ q)/h`.
[Light](IsingGraphCovers/Paper04/Light.lean) bounds the additional
logarithmic cost of longer circuits by `O(h^(7/10))` on an interval where
`a > 7/10`. Only the triangle term survives on the leading scale.
Taking `u` arbitrarily close to one gives the coefficient four.

### C. The connected variational problem

[Response](IsingGraphCovers/Paper04/Response.lean) proves strict concavity
of the score on the closed density interval. With `c = a◇ y`, its unique
maximizer is `6p/(1+5p)`, where `p = exp(c)(1−p)⁴(1+5p)²` and `0 < p < 1`.
The response is analytic, strictly increasing and onto `(0,1)`.
[Envelope](IsingGraphCovers/Paper04/Envelope.lean) proves that it is the
derivative of the optimized value in `c` and that near-maximizers converge
for converging offsets.

[DiamondCount](IsingGraphCovers/Paper04/DiamondCount.lean) gives a uniform
logarithmic error bound on the six-colour factorial expression.
[Colours](IsingGraphCovers/Paper04/Colours.lean) optimizes the colour split.
[DiamondLimit](IsingGraphCovers/Paper04/DiamondLimit.lean) proves the
variational limit for this factorial sum, including all boundary types.
[DiamondCells](IsingGraphCovers/Paper04/DiamondCells.lean) partitions the
true connected Ising moment by the six counts of diamonds.

**Finite counts.** For colour counts `d`, let `h = M−∑ dᵢ` and let `W`
be the factorial prescription weight. Write `ρ(q)` for the connected
expectation of `exp(q(U−a◇∑ dᵢ))` restricted to this cell, divided by `W`.
[CompletionBound](IsingGraphCovers/Paper04/CompletionBound.lean) proves
`h³/M⁶ ≤ ρ(0) ≤ M` for every profile with `h ≥ 2`.
[SeedCount](IsingGraphCovers/Paper04/SeedCount.lean) starts with three
cyclic permutations on the chords. [InsertionCount](IsingGraphCovers/Paper04/InsertionCount.lean)
inserts diamonds one at a time without creating any others. In the reverse
direction, [Ordering](IsingGraphCovers/Paper04/Ordering.lean) counts each
ordering of the marked copies. [CompletionMean](IsingGraphCovers/Paper04/CompletionMean.lean)
expresses `ρ(q)` exactly as the residual moment at a single fixed placement
divided by the probability of connectedness. The free pairs are matched
independently in the six colours. The moment retains the indicator of
connectedness and absence of extra diamonds.

**Connected limit.** [TiltedUpper](IsingGraphCovers/Paper04/TiltedUpper.lean)
proves a uniform subexponential bound on `ρ(θ log M)` for some
`2/a◇ < θ < 1/a△`. The [conditional counting argument](IsingGraphCovers/Paper04/ConditionalCode.lean)
permutes only hidden matches that preserve the prescribed edges.
[Frozen](IsingGraphCovers/Paper04/Frozen.lean) excludes any further diamond
on the event being counted. [OutsideCost](IsingGraphCovers/Paper04/OutsideCost.lean)
charges each additional triangle to one recoverable edge, with cost
`a△ < a◇/2`, and controls longer circuits by short detours and a geometric tail.

[ConnectedWindow](IsingGraphCovers/Paper04/ConnectedWindow.lean)
gives the pressure limit for `q = (2/a◇) log M + y_M`, `y_M → y`.
[ConnectedSelection](IsingGraphCovers/Paper04/ConnectedSelection.lean)
proves joint concentration of the diamond fraction and the excess
pressure in diamond units, and selection of every interior density.
`Diamond.critical_window` combines these results for all sufficiently small
positive couplings. The local limit and the two-term count at prescribed
pressure are outside this proof.

[PressureGrid](IsingGraphCovers/Paper04/PressureGrid.lean) shows why
selection of all interior pressures suffices. For a pressure law supported
asymptotically in an interval, choose tilts concentrating at the points
of a finite mesh in its interior. Monotonicity of upper tails then
confines the pressure at *every* real tilt to a short interval up to a
uniformly small exceptional probability. Part I's arc bound excludes
complex zeros throughout each fixed strip `M |Im q| ≤ A` for large `M`.

[ConnectedStrip](IsingGraphCovers/Paper04/ConnectedStrip.lean) verifies
the support bound by the connected capacity estimate and applies this
argument to `[pB, pB + a◇]`. Thus `M` times the distance to the real
axis tends to infinity. [AxisDistance](IsingGraphCovers/Paper04/AxisDistance.lean)
takes the infimum in the extended nonnegative reals, so the distance is
infinite whenever the zero set is empty.

### D. Slow rewiring and fast spins

[Main](IsingGraphCovers/Paper04/Main.lean) combines the two dynamics at
the same coupling. [Rewiring](IsingGraphCovers/Paper04/Rewiring.lean)
uses an explicit Metropolis kernel on labelled covers. More generally,
[Law.slow_mixture](IsingGraphCovers/Paper04/Mixture.lean) permits auxiliary
states, nonreversible transitions and arbitrary probability mixtures of real
orders. Subexponential mass on both sides of one interior cut and uniformly
vanishing changes in normalized pressure give the maximum gap to the
concave majorant as a lower exponent. [Slow](IsingGraphCovers/Paper04/Slow.lean)
excludes every integer time up to `exp(b M)` for each strictly smaller
exponent `b` and all sufficiently large sizes.

[Swaps](IsingGraphCovers/Paper04/Swaps.lean) treats subexponentially many
independent replicas with arbitrary permutations and uniformly small changes
after matching. The proof uses the parity of the number above the cut.
[ExactDynamics](IsingGraphCovers/Paper04/ExactDynamics.lean) proves the
maximum barrier bound for Metropolis rewiring at `q°` and for swaps with
one replica at `q°`.
[Heat.spin_mixing](IsingGraphCovers/Paper04/Influence.lean) bounds worst-case
total variation by one quarter after at least
`4 M log(16 M)/(1−3 tanh J)` single-site updates on **every** wiring,
for `J ≥ 0` and `3 tanh J < 1`. Both dynamics use the same finite-kernel
definition of total variation. Theorem E and Appendix B are outside the
scope of this formalization.

## Part V

[Critical Zeros of Ising Antiferromagnets on Random Lifts with the Same Limiting Pressure](IsingGraphCovers/Paper05.lean)

The analytic results in [Results](IsingGraphCovers/Paper05/Results.lean)
apply the same quartic integral to the nearest complex zero and to derivatives of
the real pressure. **The convergence in Theorem B is an input.** The proofs
start with the integral for the limiting function and with convergence hypotheses
on the finite functions. They do not derive the convergence for random lifts.

```lean
import IsingGraphCovers.Paper05
open IsingGraphCovers.PaperV

#check singular_iff_bipartite
#check quarticIntegral_ode
#check integral_has_simple_zero
#check quartic_matching
#check first_radius_in_probability
#check integral_pressure_response
#check Switch.Prism.fixed_window
#check Switch.Prism.tuned_window
```

### Double covers and the critical direction

[Common.DoubleCover](IsingGraphCovers/Common/DoubleCover.lean) identifies
wirings of a lift of the double cover with wirings of the original graph
that exchange two fixed halves in every fibre. It preserves the spin sum.
[ComplexField](IsingGraphCovers/Paper05/ComplexField.lean) proves the
complex gauge transformation and evaluates the activity polynomial of
[Part III](IsingGraphCovers/Paper03/LeeYang.lean) at `exp(2h)`.
[Critical](IsingGraphCovers/Paper05/Critical.lean) connects these
identities to field zeros. For the reduced form in Lemma 2.4 it proves
the critical coefficient identity and, on a connected graph, singularity
exactly in the bipartite case. The kernel is then the line spanned by
the alternating sign vector. The comparison in total variation in
Proposition 2.2 and the variational derivation of the form are outside
the formalization.

### The quartic integral and Theorem C(a)

[Integral](IsingGraphCovers/Paper05/Integral.lean) defines
`F(T) = ∫ exp(−x⁴ + T x²) dx` over the real line. Differentiation under
the integral and integration by parts give the entire function and
`4F″ = 2TF′ + F`. The file also proves a growth bound and nonvanishing
on the real axis. [Existence](IsingGraphCovers/Paper05/Existence.lean)
uses the growth bound and the equation to rule out a zero-free entire
function. Together with [Quartic](IsingGraphCovers/Paper05/Quartic.lean)
this yields simplicity and a zero of minimum modulus.
For real `D`, the profile `F(−D w²)/F(0)` has no zeros on either axis.

[Probability](IsingGraphCovers/Paper05/Probability.lean) handles sample
spaces that vary with size. Assume local uniform convergence in probability
to the profile on an open set, with holomorphy there with high probability.
[Zeros](IsingGraphCovers/Paper05/Zeros.lean) and `quartic_matching`
give one simple zero per disjoint neighbourhood of a limit zero inside
a fixed compact window and exclude extra zeros there. The neighbourhoods
must fit inside the window. For `D ≠ 0`, take an open set containing the
closed disc through the first limit zeros. If the normalized function
has the same zeros there as `Z(b w)`, with `b ≠ 0`, then
`first_radius_in_probability` gives the limiting nearest distance
divided by `|b|` as `√(min{|T| : F(T) = 0} / |D|)`. In the paper
`b = N^(−1/4)`. The proof does not require a numerical identification
of a closest zero.

### Theorem D at orders two, four and six

[Response](IsingGraphCovers/Paper05/Response.lean) uses a local logarithm
at zero. Assume the same convergence near zero and an even normalized
function represented locally by `exp(N p(b w))`, where `p` is the analytic
pressure difference with its value at zero subtracted.
For `μ = F′(0)/F(0)`, `integral_pressure_response` gives the limits of
`N b^j p^(j)(0)` in probability.

| Order j | Limit |
| --- | --- |
| 2 | −2Dμ |
| 4 | 12D²(1/4 − μ²) |
| 6 | −240D³μ³ |

The proof uses neither a gamma-function evaluation of μ nor a global
logarithm. Theorem C(b,c), the enumeration of distant zeros, the
general-order assertion in D and the rate for law A are outside its scope.

### Example 6.9

[Allocation](IsingGraphCovers/Paper05/Allocation.lean) and
[Prism](IsingGraphCovers/Paper05/Prism.lean) verify the four-type
equation on the 72 directed edges of the Cartesian product of K₆ and K₂.
The fixed parameter `z = 2/√5` gives a cubic correction with coefficient
`−2/5` in `s = 4r/(3N)`. [Rounding](IsingGraphCovers/Paper05/Rounding.lean)
preserves the total and keeps the rounding error strictly below one on
each edge. [Window](IsingGraphCovers/Paper05/Window.lean) and
[Example](IsingGraphCovers/Paper05/Example.lean) then compare the inverse
eigenvalue to the linear centre for positive `r = o(N)`.

* `fixed_window` gives an error of order `o(N^(−1/2))` exactly when
  `r = o(N^(5/6))` for the fixed proportions and any such rounding.
* `tuned_window` constructs integer allocations with error at most `96/N`
  for all sufficiently large sizes.

Both conclusions assume a positive eigenvector equation for the rounded
weights. Existence of that eigenvector, identification with the spectral
radius and the probabilistic analysis of switches and cuts are not proved
here.

## Part VI

[Paper06](IsingGraphCovers/Paper06.lean) treats finite switches, algebraic
steps in the displacement estimates and consequences of the limiting cycle
laws. The finite sign identity (5.2) holds directly for ranked zeros of the
activity polynomial. The proofs of Theorems A–C are partial.

```lean
import IsingGraphCovers.Paper06
open IsingGraphCovers.PaperVI

#check ranked_sign_law
#check two_paths
#check root_step
#check stationary_covariance
#check cauchy_limit
#check FisherGaussian.difference_scale
#check lattice_full_signs
```

### Ranked zeros and finite switches

* [Poisson](IsingGraphCovers/Paper06/Poisson.lean) proves that switches on
  different base edges commute and that a fixed switch sequence preserves
  the uniform law. It also bounds the probability of hitting a given cycle.
* [Symmetry](IsingGraphCovers/Paper06/Symmetry.lean) constructs a
  measure-preserving involution for any prescribed list of base edges.
  `ranked_sign_law` gives equal probabilities of moving up and down, each
  half the probability of a change. The initial wiring and the ordered
  distinct row pairs are sampled independently and uniformly. Ranks in
  Lean start at zero and include multiplicities.
* [Displacement](IsingGraphCovers/Paper06/Displacement.lean) proves
  invariance of the number and product of roots. Its velocity formula
  assumes a differentiable branch through a simple root of a polynomial
  interpolation. The finite sign identity requires no such branch.

### Theorems A and B

[Consequences](IsingGraphCovers/Paper06/Consequences.lean) differentiates
the cycle series at the edge under locally uniform convergence.
`common_edge` uses uniform convergence to compare ranks approaching the
same edge. `critical_shift` checks the coefficient given the derivative
identities. For Corollary 4.2, `survivor_covariance` isolates the contribution
of survivors, and `stationary_covariance` sums the lag covariances assuming
orthogonality across cycle types and square summability of the weights.
The uniform approximation of all ranks and the process coupling are inputs.

### Theorem C and the response to a switch

* [Telescope](IsingGraphCovers/Paper06/Telescope.lean) and
  [Cancellation](IsingGraphCovers/Paper06/Cancellation.lean) prove the
  telescoping and row identities of Lemma 5.11, the overlap count (5.11),
  and the two-path sum (5.12) under the local splice and weight hypotheses.
  They retain the full diagonal term and verify the cancellations.
* [RootStep](IsingGraphCovers/Paper06/RootStep.lean) turns local derivative
  and remainder bounds into a root displacement estimate and controls
  accumulated errors. The analytic moment and localisation estimates for
  lifts and the Poisson approximation in Proposition 5.12 are outside the
  formalisation.
* [Increments](IsingGraphCovers/Paper06/Increments.lean),
  [Cauchy](IsingGraphCovers/Paper06/Cauchy.lean) and
  [CauchyLaw](IsingGraphCovers/Paper06/CauchyLaw.lean) give the Poisson
  exponent, evaluate the integral of Proposition 5.2 and identify the
  centred Cauchy law by Fourier inversion. Given convergence of the
  exponents to the renewal integral, `cauchy_limit` gives weak convergence
  with scale `π r g / (2 α²)`. Positive scale yields the two sign limits
  of Corollary 5.5.
* [Kernel](IsingGraphCovers/Paper06/Kernel.lean) and
  [Separation](IsingGraphCovers/Paper06/Separation.lean) handle identical
  transition matrices, the entropy gap for distinct matrices, separation
  given a path law of large numbers and independence from factorisation
  of characteristic functions. [TwoCouplings](IsingGraphCovers/Paper06/TwoCouplings.lean)
  treats Example 5.7 on the complete graph on four vertices, assuming the
  critical expansion and the differentiated Perron equation.
* [Fisher](IsingGraphCovers/Paper06/Fisher.lean) and
  [Limits](IsingGraphCovers/Paper06/Limits.lean) prove positivity in the
  semidefinite sense and compute the Gaussian likelihood integral in
  Proposition 5.3. The difference scale is `σ₀ (4 Φ(d/2) − 2)`, including
  zero distance. The stopped renewal limit is an input.
* [Lattice](IsingGraphCovers/Paper06/Lattice.lean) separates the phase
  measures of Proposition 5.6 and proves absence of atoms from independent
  Poisson components. In [Limits](IsingGraphCovers/Paper06/Limits.lean),
  `lattice_full_signs` assumes weak convergence along each phase, symmetry
  and the Poisson decompositions. It gives the sign limits on the full
  sequence. The nonconvergence result for the one-switch laws also
  assumes uniqueness of the Lévy measure.

## Part VII

[Counting Belief Propagation Fixed Points on Ising-Weighted Graph Covers](IsingGraphCovers/Paper07.lean)

The couplings that select a wiring can differ from those used to count
belief propagation (BP) fixed points. Proposition 3.2 counts roots on **every**
wiring. Theorem A uses the selection law to control the number of components
and hence the exponential rate of this count.

```lean
import IsingGraphCovers.Paper07
open IsingGraphCovers IsingGraphCovers.PaperVII

#check Cycles.lemma29
#check Cycles.factorial_window
#check Eulerian.card_eulerian
#check proposition32_weak
#check proposition32_strong
#check proposition32
#check Principle.theoremA
#check Principle.theoremA_small
#check Principle.theoremA_finite
#check Cluster.Z_eq_tuple_sum_graph
#check Phases.recover
#check Phases.affine_independent
```

### Lemma 2.9. The weighted permutation

[Cycles](IsingGraphCovers/Paper07/Cycles.lean) groups permutations of
`Fin M` by cycle type. Each cycle of length $j$ contributes
$(1+p^j)^{a_M}$ with $0<p<1$. For eventually nonnegative $a_M$ with
$a_M/\log M\to\lambda$, [CycleLaw](IsingGraphCovers/Paper07/CycleLaw.lean)
proves that the log mean weight divided by $\log(M!)$ tends to
$\max(\lambda\log(1+p)-1,0)$. Under the tilted law, the fixed-point
fraction concentrates at $\min(1,(1+p)^{a_M}/M)$ and the number of
nontrivial cycles divided by $M$ concentrates at zero. For each fixed
$\varepsilon>0$, the probability of either deviation by at least
$\varepsilon$ is eventually at most
$\exp(-M\min(\varepsilon^2/2,\varepsilon)/2)$.

[Window](IsingGraphCovers/Paper07/Window.lean) and
[CycleBounds](IsingGraphCovers/Paper07/CycleBounds.lean) supply the
finite estimates. In the factorial window, `Cycles.factorial_window`
gives the limit $e^{-1}$ for both the fixed-point fraction and the total
cycle count per sheet. This is a theorem on permutations. The reduction
of the cover law to this model is outside the formalization.

### Proposition 3.2. Real and positive roots

[BP](IsingGraphCovers/Paper07/BP.lean) defines admissibility in ratio
coordinates. Zero messages, poles and vanishing vertex normalizations
are excluded. For a connected loopless base of cycle rank $r$, nonzero
real couplings and any wiring with $M>0$, either test below suffices.

* **(W)** [Spectral](IsingGraphCovers/Paper07/Spectral.lean) constructs
  a strictly positive supersolution from the spectral radius bound on the
  base. [Weak](IsingGraphCovers/Paper07/Weak.lean) transfers the contraction
  to the lift for arbitrary fields.
* **(S)** [StrongField](IsingGraphCovers/Paper07/StrongField.lean) uses
  the derivative bound on the base and the field inequality at every
  lifted vertex. The field signs can vary across sheets.

Each Eulerian sign sector contains exactly one admissible real root.
[Jacobian](IsingGraphCovers/Paper07/Jacobian.lean) proves nonsingularity
for the rational equations and the equations with denominators cleared.
[Eulerian](IsingGraphCovers/Paper07/Eulerian.lean) counts sectors even
for disconnected lifts. Thus $N_+(H)=1$ and
$M^{-1}\log_2 R(H)=r-1+c(H)/M$, where $c(H)$ counts components.

### Theorem A. Consequences of the variational formula

[PhaseCost](IsingGraphCovers/Paper07/PhaseCost.lean) specifies the
variational formula, attainment, splitting and entropy hypotheses in
`Principle`. [Concentration](IsingGraphCovers/Paper07/Concentration.lean)
takes compactness, continuity of pressure, upper semicontinuity of entropy,
a closed-set upper bound and a finite-type lower bound as inputs.
`mass_eq_power` identifies the weights with $Z_H^q$ given the pressure
identity. The graph-specific construction of the local laws, the counting
estimates of Appendix A and the continuity and identification of the
empirical observables remain inputs.

At a positive differentiability point of $U$, write
$b=\lambda U'(\lambda)-U(\lambda)$. On subsequences attaining the
limiting upper exponent, [TheoremA](IsingGraphCovers/Paper07/TheoremA.lean)
proves exponential concentration at speed $M\log M$ of $c(H)/M$ at
$\max(b-r+1,0)$. Under (W) or (S), it applies Proposition 3.2 to obtain
the real-root rate $\max(r-1,b)$.

* If $b\le r-1$, the fraction of sheets in components of any fixed
  bounded size tends to zero along those subsequences.
* If $b>r-1$, the free exponent converges along the full sequence.
  The proof produces a positive integer $d$ with $1/d=b-r+1$ and shows
  that the fraction of sheets in $d$-sheet components concentrates at one.

### Further finite identities

[Cluster](IsingGraphCovers/Paper07/Cluster.lean) proves the finite tuple
expansion of a polymer partition function and factorization for independent
families. The connected-cluster argument for the logarithm remains external.
[Phases](IsingGraphCovers/Paper07/Phases.lean) recovers the tree, chain
and base weights from two Fourier coefficients under the separation
hypotheses of Theorem E. The finite-cover identity in Lemma 5.9 and
the probabilistic limits of Theorems B–E are outside this release.

## Part VIII

**Thompson's Group V as a Phase of Ising-Weighted Graph Covers**

[Paper08](IsingGraphCovers/Paper08.lean) covers two steps in the argument.
The first turns approximate relations into bounds on fixed points. The
second identifies the maximizing laws from pressure and counting bounds.
They have separate inputs.

```lean
import IsingGraphCovers.Paper08
open IsingGraphCovers IsingGraphCovers.PaperVIII

#check Repair.repair
#check Stabilize.repair_near
#check Approximate.card_twisted_fixed
#check trivial_of_simple
#check wiring_cost
#check proposition58
#check wiring_swap
#check nonfree_linear
#check Laws.theoremC
#check Laws.crossing_weight
```

### Lemma 5.6 and Proposition 5.7. Repair

[Repair](IsingGraphCovers/Paper08/Repair.lean) completes a partial
injection equivariantly. [Majority](IsingGraphCovers/Paper08/Majority.lean)
uses this completion to repair a permutation by majority vote.
[Stabilize](IsingGraphCovers/Paper08/Stabilize.lean) bounds the number of
changes given a nearby exact action. It also constructs an elementary
stabilization with a constant that depends on the group order. The
uniform stability theorem of Becker and Chapman remains an input.

### Propositions 5.8 and 5.9. Orbit contraction and the partial swap

[Presentation](IsingGraphCovers/Paper08/Presentation.lean) proves that
every finite action of an infinite simple presented group is trivial.
It identifies the cost `H = D + f` with the number of relator violations
plus the number of common fixed points of the wiring. Relations are
counted with multiplicity and words are read in walking order.

[Compression](IsingGraphCovers/Paper08/Compression.lean) splits a tuple
commuting with a finite group K into its actions on free and non-free
orbits. For a repaired tuple B with H(B) ≤ P H(T), `proposition58` gives
`|K| H(free) + H(non-free) ≤ P H(T)`.
[Approximate](IsingGraphCovers/Paper08/Approximate.lean) counts preserved
orbits by averaging fixed points, including orbits with stabilizers.

[Swap](IsingGraphCovers/Paper08/Swap.lean) defines `SwapInput`. It records
a repair with contracting cost, fixed-point comparisons from conjugacy,
and an estimate from Lemma 5.5, all uniform in the size of the tuple.
Under these inputs `wiring_swap` bounds the fixed-point count of the
distinguished generator by f + 4 C D. The proof uses induction on H and
removes common fixed points. `nonfree_linear` bounds the number of points
in non-free orbits given the further fixed-point comparison at that scale.

### Theorem C(a,b). Selection of the regular law

[Selection](IsingGraphCovers/Paper08/Selection.lean) works with an abstract
space of admissible laws. `Laws` specifies the regular and trivial laws,
the pressure and counting inequalities, a competitor of exponent above
one, and the bounds for splitting and mixing laws. `Laws.theoremC`
orders the two thresholds and identifies the maximizers. The regular
law remains optimal above entry for connected covers. For all covers it
is uniquely optimal in the open interval. At the exit the maximizers are
exactly the mixtures of the regular and trivial laws, with unique mixing
weight by `Laws.crossing_weight`. Above the exit only the trivial law
maximizes.

The formalization assumes the infinite simplicity of the presented group
and, for selection, the admissibility of the regular law. Soficity of V,
the bounds for general words and tuple counts in Theorem A, the pressure
expansion and Theorem C(c,d) are outside its scope.

## Adding later parts

Keep reusable definitions in `IsingGraphCovers/Common/`. Give each new part
its own directory and entry module, for example `IsingGraphCovers/Paper09.lean`.
Import Common or the individual modules needed. Common must not import a part.
Export the entry module from `IsingGraphCovers.lean` and add an `import all`
for each new proof module in [Audit.lean](Audit.lean) to include private helpers.
