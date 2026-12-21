# Statistical Mechanics on the Space of Graph Covers

Selected Lean proofs for the series. The first release covers parts of
*Two Entropy Scales and Phase Coexistence in Ising-Weighted Graph Covers* (Part I).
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

## Adding later parts

Keep reusable definitions in `IsingGraphCovers/Common/`. Give each new part
its own directory and entry module, for example `IsingGraphCovers/Paper02.lean`.
Import Common or the individual modules needed. Common must not import a part.
Export the entry module from `IsingGraphCovers.lean` and add an `import all`
for each new proof module in [Audit.lean](Audit.lean) to include private helpers.
