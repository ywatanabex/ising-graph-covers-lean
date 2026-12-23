module
import IsingGraphCovers
import all IsingGraphCovers.Common.Graph
import all IsingGraphCovers.Common.Ising
import all IsingGraphCovers.Common.DoubleCover
import all IsingGraphCovers.Common.Ensemble
import all IsingGraphCovers.Common.Returns
import all IsingGraphCovers.Common.Faces
import all IsingGraphCovers.Common.TreeGauge
import all IsingGraphCovers.Paper01.CycleLift
import all IsingGraphCovers.Paper01.Monodromy
import all IsingGraphCovers.Paper01.Deficit
import all IsingGraphCovers.Paper01.Tilt
import all IsingGraphCovers.Paper01.Coexistence
import all IsingGraphCovers.Paper01.Rate
import all IsingGraphCovers.Paper01.Window
import all IsingGraphCovers.Paper01.Selection
import all IsingGraphCovers.Paper01.Bounds
import all IsingGraphCovers.Paper01.Center
import all IsingGraphCovers.Paper01.Peaks
import all IsingGraphCovers.Paper01.Transfer
import all IsingGraphCovers.Paper01.WindowLaw
import all IsingGraphCovers.Paper01.Counts
import all IsingGraphCovers.Paper01.TheoremA
import all IsingGraphCovers.Paper01.Replica
import all IsingGraphCovers.Paper01.SimpleZero
import all IsingGraphCovers.Paper01.LocalZeros
import all IsingGraphCovers.Paper01.Strip
import all IsingGraphCovers.Paper01.Height
import all IsingGraphCovers.Paper01.LowBranch
import all IsingGraphCovers.Paper01.Localization
import all IsingGraphCovers.Paper01.PressureLDP
import all IsingGraphCovers.Paper01.WiringLaw
import all IsingGraphCovers.Paper01.FixedSheets
import all IsingGraphCovers.Paper01.SplitSpin
import all IsingGraphCovers.Paper01.OneSheet
import all IsingGraphCovers.Paper01.LogWeight
import all IsingGraphCovers.Paper01.UniformMoment
import all IsingGraphCovers.Paper01.ResidualBand
import all IsingGraphCovers.Paper01.LocalCount
import all IsingGraphCovers.Paper01.FromResidual
import all IsingGraphCovers.Paper01.HiddenInputs
import all IsingGraphCovers.Paper01.ShortPaths
import all IsingGraphCovers.Paper01.HiddenMoment
import all IsingGraphCovers.Paper01.ResidualCriterion
import all IsingGraphCovers.Paper01.Propagation
import all IsingGraphCovers.Paper01.Circuit
import all IsingGraphCovers.Paper01.EvenGas
import all IsingGraphCovers.Paper01.CircuitTail
import all IsingGraphCovers.Paper01.HighTemperature
import all IsingGraphCovers.Paper01.Pieces
import all IsingGraphCovers.Paper01.PieceSize
import all IsingGraphCovers.Paper01.PieceCost
import all IsingGraphCovers.Paper01.ColdSpins
import all IsingGraphCovers.Paper01.ColdPieces
import all IsingGraphCovers.Paper01.LowTemperature
import all IsingGraphCovers.Paper01.BetheTables
import all IsingGraphCovers.Paper01.BetheCold
import all IsingGraphCovers.Paper01.BetheEntropy
import all IsingGraphCovers.Paper01.BetheWarm
import all IsingGraphCovers.Paper01.FieldTemperature
import all IsingGraphCovers.Paper01.UniformResidual
import all IsingGraphCovers.Paper01.LiftGirth
import all IsingGraphCovers.Paper01.LiftProjection
import all IsingGraphCovers.Paper01.TreeBalance
import all IsingGraphCovers.Paper01.CapacityRank
import all IsingGraphCovers.Paper01.PressureRange
import all IsingGraphCovers.Paper01.ExponentialTransfer
import all IsingGraphCovers.Paper01.SheetCount
import all IsingGraphCovers.Paper01.FreeTail
import all IsingGraphCovers.Paper01.SheetTilt
import all IsingGraphCovers.Paper01.SheetLDP
import all IsingGraphCovers.Paper01.ComponentKernel
import all IsingGraphCovers.Paper01.ComponentUpper
import all IsingGraphCovers.Paper01.ComponentLower
import all IsingGraphCovers.Paper01.ComponentEnvelope
import all IsingGraphCovers.Paper01.FirstTransition
import all IsingGraphCovers.Paper01.OrbitPressure
import all IsingGraphCovers.Paper01.KinkBound
import all IsingGraphCovers.Paper01.AnimalCount
import all IsingGraphCovers.Paper01.PositiveGas
import all IsingGraphCovers.Paper01.PolymerTail
import all IsingGraphCovers.Paper01.FieldGas
import all IsingGraphCovers.Paper01.PinnedClusters
import all IsingGraphCovers.Paper01.ClusterCost
import all IsingGraphCovers.Paper01.Pinning
import all IsingGraphCovers.Paper01.ColdReduction
import all IsingGraphCovers.Paper01.BondLaw
import all IsingGraphCovers.Paper01.BondExpansion
import all IsingGraphCovers.Paper01.BondComponents
import all IsingGraphCovers.Paper01.BondMeasure
import all IsingGraphCovers.Paper01.BondGeometry
import all IsingGraphCovers.Paper01.ColdGeometry
import all IsingGraphCovers.Paper01.CriticalMoment
import all IsingGraphCovers.Paper01.SheetBlocks
import all IsingGraphCovers.Paper01.Pointing
import all IsingGraphCovers.Paper01.OrbitSpin
import all IsingGraphCovers.Paper01.Transitivity
import all IsingGraphCovers.Paper01.Conjugate
import all IsingGraphCovers.Paper01.OrbitClasses
import all IsingGraphCovers.Paper01.CoverTypes
import all IsingGraphCovers.Paper01.OrbitIdentity
import all IsingGraphCovers.Paper01.ConnectedMass
import all IsingGraphCovers.Paper01.MomentRange
import all IsingGraphCovers.Paper01.ConnectedRate
import all IsingGraphCovers.Paper01.RateBoundary
import all IsingGraphCovers.Paper01.LeadingLaw
import all IsingGraphCovers.Paper01.EvenWitness
import all IsingGraphCovers.Paper01.EdgeGas
import all IsingGraphCovers.Paper01.ExtensiveGain
import all IsingGraphCovers.Paper01.LeadingCriterion
import all IsingGraphCovers.Paper01.DiagramWarm
import all IsingGraphCovers.Paper01.ResidualGap
import all IsingGraphCovers.Paper01.OneTransition
import all IsingGraphCovers.Paper02.Aligned
import all IsingGraphCovers.Paper02.Avoidance
import all IsingGraphCovers.Paper02.Bowtie
import all IsingGraphCovers.Paper02.BowtieRemainder
import all IsingGraphCovers.Paper02.CapacityRate
import all IsingGraphCovers.Paper02.CircuitRemainder
import all IsingGraphCovers.Paper02.Conditioning
import all IsingGraphCovers.Paper02.CoverBound
import all IsingGraphCovers.Paper02.Diamond
import all IsingGraphCovers.Paper02.EdgeSharing
import all IsingGraphCovers.Paper02.Euler
import all IsingGraphCovers.Paper02.FiniteTest
import all IsingGraphCovers.Paper02.FlatPairs
import all IsingGraphCovers.Paper02.FrameBound
import all IsingGraphCovers.Paper02.FreeChords
import all IsingGraphCovers.Paper02.Girth
import all IsingGraphCovers.Paper02.Nested
import all IsingGraphCovers.Paper02.Overlap
import all IsingGraphCovers.Paper02.Packing
import all IsingGraphCovers.Paper02.PackingBound
import all IsingGraphCovers.Paper02.RankTwo
import all IsingGraphCovers.Paper02.RateFloor
import all IsingGraphCovers.Paper02.Reserve
import all IsingGraphCovers.Paper02.SheetGas
import all IsingGraphCovers.Paper02.SplitCuts
import all IsingGraphCovers.Paper02.SurfaceWindow
import all IsingGraphCovers.Paper02.Surfaces
import all IsingGraphCovers.Paper02.TreeExtension
import all IsingGraphCovers.Paper02.Triangles
import all IsingGraphCovers.Paper02.TwoChords
import all IsingGraphCovers.Paper02.TwoPeaks
import all IsingGraphCovers.Paper02.WeightedInputs
import all IsingGraphCovers.Paper03.CircleTheorem
import all IsingGraphCovers.Paper03.Components
import all IsingGraphCovers.Paper03.Cover
import all IsingGraphCovers.Paper03.Cubic
import all IsingGraphCovers.Paper03.CubicCount
import all IsingGraphCovers.Paper03.Disk
import all IsingGraphCovers.Paper03.ExactCodes
import all IsingGraphCovers.Paper03.Exponents
import all IsingGraphCovers.Paper03.FixedPoints
import all IsingGraphCovers.Paper03.Frames
import all IsingGraphCovers.Paper03.LeeYang
import all IsingGraphCovers.Paper03.Mixture
import all IsingGraphCovers.Paper03.Pair
import all IsingGraphCovers.Paper03.Penalty
import all IsingGraphCovers.Paper03.Potentials
import all IsingGraphCovers.Paper03.Pressure
import all IsingGraphCovers.Paper03.Profiles
import all IsingGraphCovers.Paper03.RankOne
import all IsingGraphCovers.Paper03.Reading
import all IsingGraphCovers.Paper03.Splice
import all IsingGraphCovers.Paper03.Switch
import all IsingGraphCovers.Paper03.TestLimits
import all IsingGraphCovers.Paper03.Types
import all IsingGraphCovers.Paper03.Weak
import all IsingGraphCovers.Paper04.All
import all IsingGraphCovers.Paper04.Avoidance
import all IsingGraphCovers.Paper04.AxisDistance
import all IsingGraphCovers.Paper04.Barrier
import all IsingGraphCovers.Paper04.Blocks
import all IsingGraphCovers.Paper04.Catalogue
import all IsingGraphCovers.Paper04.CatalogueSum
import all IsingGraphCovers.Paper04.Chain
import all IsingGraphCovers.Paper04.Colours
import all IsingGraphCovers.Paper04.CompletionBound
import all IsingGraphCovers.Paper04.CompletionMean
import all IsingGraphCovers.Paper04.ConditionalCode
import all IsingGraphCovers.Paper04.ConditionalMoment
import all IsingGraphCovers.Paper04.ConnectedSelection
import all IsingGraphCovers.Paper04.ConnectedStrip
import all IsingGraphCovers.Paper04.ConnectedTails
import all IsingGraphCovers.Paper04.ConnectedWindow
import all IsingGraphCovers.Paper04.DiamondCells
import all IsingGraphCovers.Paper04.DiamondCount
import all IsingGraphCovers.Paper04.DiamondGrid
import all IsingGraphCovers.Paper04.DiamondLimit
import all IsingGraphCovers.Paper04.Endpoint
import all IsingGraphCovers.Paper04.Envelope
import all IsingGraphCovers.Paper04.Exact
import all IsingGraphCovers.Paper04.ExactDynamics
import all IsingGraphCovers.Paper04.ExactWindow
import all IsingGraphCovers.Paper04.ExactZeros
import all IsingGraphCovers.Paper04.FaceLimit
import all IsingGraphCovers.Paper04.FaceOrders
import all IsingGraphCovers.Paper04.FacePacking
import all IsingGraphCovers.Paper04.FirstCorrection
import all IsingGraphCovers.Paper04.FixedTrial
import all IsingGraphCovers.Paper04.FourCount
import all IsingGraphCovers.Paper04.Frozen
import all IsingGraphCovers.Paper04.GlobalZeros
import all IsingGraphCovers.Paper04.Heat
import all IsingGraphCovers.Paper04.Influence
import all IsingGraphCovers.Paper04.InsertionCount
import all IsingGraphCovers.Paper04.InteriorBound
import all IsingGraphCovers.Paper04.InteriorLayer
import all IsingGraphCovers.Paper04.InteriorUpper
import all IsingGraphCovers.Paper04.LayerEntropy
import all IsingGraphCovers.Paper04.LayerRounding
import all IsingGraphCovers.Paper04.Layers
import all IsingGraphCovers.Paper04.Light
import all IsingGraphCovers.Paper04.Macro
import all IsingGraphCovers.Paper04.Main
import all IsingGraphCovers.Paper04.Matchings
import all IsingGraphCovers.Paper04.Median
import all IsingGraphCovers.Paper04.MedianStrip
import all IsingGraphCovers.Paper04.Mixing
import all IsingGraphCovers.Paper04.Mixture
import all IsingGraphCovers.Paper04.Ordering
import all IsingGraphCovers.Paper04.OutsideCost
import all IsingGraphCovers.Paper04.Packing
import all IsingGraphCovers.Paper04.Patterns
import all IsingGraphCovers.Paper04.PermitCount
import all IsingGraphCovers.Paper04.Pieces
import all IsingGraphCovers.Paper04.Prescription
import all IsingGraphCovers.Paper04.PressureGrid
import all IsingGraphCovers.Paper04.ProfileFloor
import all IsingGraphCovers.Paper04.Ratio
import all IsingGraphCovers.Paper04.RecoverFaces
import all IsingGraphCovers.Paper04.Replicas
import all IsingGraphCovers.Paper04.ResidualCorrection
import all IsingGraphCovers.Paper04.ResidualFloor
import all IsingGraphCovers.Paper04.Response
import all IsingGraphCovers.Paper04.Restricted
import all IsingGraphCovers.Paper04.Rewiring
import all IsingGraphCovers.Paper04.Ring
import all IsingGraphCovers.Paper04.SeedCount
import all IsingGraphCovers.Paper04.SharpWindows
import all IsingGraphCovers.Paper04.Sheets
import all IsingGraphCovers.Paper04.Slow
import all IsingGraphCovers.Paper04.Sparse
import all IsingGraphCovers.Paper04.Splice
import all IsingGraphCovers.Paper04.SpliceProfile
import all IsingGraphCovers.Paper04.Stars
import all IsingGraphCovers.Paper04.Swaps
import all IsingGraphCovers.Paper04.Tetrahedron
import all IsingGraphCovers.Paper04.Thin
import all IsingGraphCovers.Paper04.Thresholds
import all IsingGraphCovers.Paper04.TiltedUpper
import all IsingGraphCovers.Paper04.TriangleFibres
import all IsingGraphCovers.Paper04.TriangleGain
import all IsingGraphCovers.Paper04.TriangleScale
import all IsingGraphCovers.Paper04.TriangleWindow
import all IsingGraphCovers.Paper04.Union
import all IsingGraphCovers.Paper04.WindowSeparation
import all IsingGraphCovers.Paper04.Wings
import all IsingGraphCovers.Paper05.Allocation
import all IsingGraphCovers.Paper05.ComplexField
import all IsingGraphCovers.Paper05.Critical
import all IsingGraphCovers.Paper05.Example
import all IsingGraphCovers.Paper05.Existence
import all IsingGraphCovers.Paper05.Integral
import all IsingGraphCovers.Paper05.Prism
import all IsingGraphCovers.Paper05.Probability
import all IsingGraphCovers.Paper05.Quartic
import all IsingGraphCovers.Paper05.Response
import all IsingGraphCovers.Paper05.Results
import all IsingGraphCovers.Paper05.Rounding
import all IsingGraphCovers.Paper05.Window
import all IsingGraphCovers.Paper05.Zeros
import all IsingGraphCovers.Paper06.Cancellation
import all IsingGraphCovers.Paper06.Cauchy
import all IsingGraphCovers.Paper06.CauchyLaw
import all IsingGraphCovers.Paper06.Consequences
import all IsingGraphCovers.Paper06.Displacement
import all IsingGraphCovers.Paper06.Fisher
import all IsingGraphCovers.Paper06.Increments
import all IsingGraphCovers.Paper06.Kernel
import all IsingGraphCovers.Paper06.Lattice
import all IsingGraphCovers.Paper06.Limits
import all IsingGraphCovers.Paper06.Poisson
import all IsingGraphCovers.Paper06.RootStep
import all IsingGraphCovers.Paper06.Separation
import all IsingGraphCovers.Paper06.Symmetry
import all IsingGraphCovers.Paper06.Telescope
import all IsingGraphCovers.Paper06.TwoCouplings
import all IsingGraphCovers.Paper07.BP
import all IsingGraphCovers.Paper07.Chart
import all IsingGraphCovers.Paper07.Cluster
import all IsingGraphCovers.Paper07.Concentration
import all IsingGraphCovers.Paper07.Contraction
import all IsingGraphCovers.Paper07.Core
import all IsingGraphCovers.Paper07.Correspondence
import all IsingGraphCovers.Paper07.Cover
import all IsingGraphCovers.Paper07.CycleBounds
import all IsingGraphCovers.Paper07.CycleLaw
import all IsingGraphCovers.Paper07.Cycles
import all IsingGraphCovers.Paper07.Eulerian
import all IsingGraphCovers.Paper07.Jacobian
import all IsingGraphCovers.Paper07.PhaseCost
import all IsingGraphCovers.Paper07.Phases
import all IsingGraphCovers.Paper07.Scalar
import all IsingGraphCovers.Paper07.Sectors
import all IsingGraphCovers.Paper07.Signs
import all IsingGraphCovers.Paper07.Spectral
import all IsingGraphCovers.Paper07.StrongField
import all IsingGraphCovers.Paper07.TheoremA
import all IsingGraphCovers.Paper07.Weak
import all IsingGraphCovers.Paper07.Window
import all IsingGraphCovers.Paper08.Approximate
import all IsingGraphCovers.Paper08.Compression
import all IsingGraphCovers.Paper08.Majority
import all IsingGraphCovers.Paper08.Presentation
import all IsingGraphCovers.Paper08.Repair
import all IsingGraphCovers.Paper08.Selection
import all IsingGraphCovers.Paper08.Stabilize
import all IsingGraphCovers.Paper08.Swap
import Lean.Util.CollectAxioms

/-! Check transitive axiom dependencies of the entire series, including
auxiliary declarations. Also guard a few conventions on small examples. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`IsingGraphCovers).isPrefixOf ((privateToUserName? name).getD name) then
      let extra := (← collectAxioms name).filter (fun ax => !allowed.contains ax)
      unless extra.isEmpty do
        throwError "unexpected axioms for {name}: {extra}"
      if info.isTheorem then checked := checked + 1
  if checked == 0 then throwError "no series theorems found"
  logInfo m!"Series audit passed ({checked} theorem declarations, including generated ones)."

open IsingGraphCovers
open scoped Classical in
example {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (J : E → ℝ) (h : V → ℝ) (M : ℕ) [Nonempty (G.ConnectedWiring M)] (q : ℝ) :
    ∑ w, (G.connectedCovers J h M).prob q w = 1 :=
  Ensemble.sum_prob _ _
example : Fintype.card (Wiring (Fin 3) 2) = 8 := by rw [Wiring.count]; decide
example (w : Wiring Unit 2) :
    Wiring.fixed w [((), false), ((), true)] = 2 := by
  simp [Wiring.fixed, Wiring.follow]
example (w : Wiring Unit 2) (i j : Fin 2) :
    Wiring.switch w () i j () i = w () j := by simp [Wiring.switch]
example : Wiring.moved (fun _ : Unit => Equiv.swap (0 : Fin 2) 1) [((), true)] = 2 := by
  decide
example (D : ℝ) (h : 1 < D) :
    ∃! x, x ∈ Set.Ioo 0 (1/D) ∧ Real.log x = D * (x-1) :=
  Phase.coexistence_root h

-- At zero field, the high-temperature bound uses only combinatorial hypotheses.
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} (H : Circuit.TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
      G.UniformResidual (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) ∧
      G.WiringLaw (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) :=
  H.wiringLaw hc hr

-- Both speeds, including the geometric observable, with the same hypotheses.
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} (H : Circuit.TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
      G.TwoSpeeds (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) :=
  H.twoSpeeds hc hr

-- Theorem B, leading order. Couplings can differ and no balance data is supplied.
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J : E → ℝ, (∀ e, J e ∈ Set.Ioc (0:ℝ) j) →
      Orbits.LeadingLaw G J 0 (Bethe.pressure G 0 J) :=
  Orbits.high_temperature hc hr

-- On balanced bases the two entropy scales and the two lines hold together.
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} (bal : Circuit.TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ u ∈ Set.Ioc (0:ℝ) j,
      let J : E → ℝ := fun _ => u
      let p := Bethe.pressure G 0 J
      Orbits.TwoLines G J 0 p ∧ G.TwoSpeeds J 0 p := by
  obtain ⟨j,hj,law⟩ := Orbits.balanced_high_temperature bal hc hr
  exact ⟨j,hj,fun u hu => ⟨(law u hu).2.1,(law u hu).2.2.2.2⟩⟩

-- The finite graphs in Part II share the connected threshold.
example :
    ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
      Triangles.BowtieLaw J ∧ Triangles.ConditionedLaw Triangles.bowtie J ∧
      Triangles.DiamondLaw J ∧ Triangles.ConditionedLaw Triangles.diamond J :=
  Triangles.two_triangles

example (m : ℕ) :
    Nat.card {p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) // Commute p.1 p.2} =
      Nat.card (Nat.Partition m) * m.factorial :=
  Surfaces.flat_pairs m

-- The first transition from the graph alone, with no tree or girth certificate.
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
      Orbits.tau G (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) <
        1 / Real.log (1 + Real.tanh J ^ Circuit.girth G) ↔
      Circuit.Sharing G (Circuit.girth G) := by
  obtain ⟨j,hj,law⟩ := Circuit.edge_sharing hc hr
  exact ⟨j,hj,fun J hJ => (law J hJ).1⟩

-- The Part II finite-cover witness uses no surface hypothesis.
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J : E → ℝ, (∀ e, J e ∈ Set.Ioc (0:ℝ) j) →
      let p := Bethe.pressure G 0 J
      Orbits.tau G J 0 p < Orbits.sigma G J 0 p ↔
        ∃ (m : ℕ) (w : Wiring E m), (G.lift w).support.Connected ∧
          (G.cycleRank-1)*(m:ℝ)+1 < Orbits.sigma G J 0 p * G.gain J 0 p w :=
  Orbits.warm_witness hc hr

-- No circle or connected-cover convergence hypothesis.
open scoped Classical in
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} (hc : G.support.Connected) (hr : G.cycleRank = 1)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    ∃ (T : Faces.RootedTree G) (b : C(ℂ,ℝ) → ℝ),
      Cycles.LDP (Cycles.mixture (Cycles.tests T J Cycles.continuousTests) b) := by
  obtain ⟨T,b,_,law,_⟩ := Cycles.main J hc hr hJ
  exact ⟨T,b,law⟩

open scoped Classical in
example {m : ℕ} (w : Wiring (Fin 2) m) :
    Fintype.card (Cubic.Vertex m) = 104*m ∧ (Cubic.graph w).IsRegularOfDegree 3 := by
  classical
  exact ⟨by simp [Cubic.Vertex,Frames.Cells],Cubic.regular w⟩

-- Both time scales at the same coupling, with the wiring kernel specified.
open Tetrahedron in
example : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j, FastSpins J ∧
    ∃ q : ℕ → ℝ, ∃ b > (0:ℝ), Slow (moves J q) (μ J q) b := by
  obtain ⟨j,hj,h⟩ := Tetrahedron.main
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨_,_,_,fast,x,_,_,_,q,_,_,y,_,pos,_,slow⟩ := h J hJ
  exact ⟨fast,q,barrier x y,pos,slow⟩

open Tetrahedron in
example (c : ℝ) : ∃ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt maximum x c ∧
    ∀ y ∈ Set.Icc (0:ℝ) 1, y ≠ x → score c y < score c x :=
  ⟨response c,response_mem c,maximum_deriv c,fun _ hy ne => unique_maximum c hy ne⟩

-- The centering event uses every component, for every M at least two.
open Tetrahedron Filter Ensemble in
open scoped Topology in
example : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
    ∃ x ∈ Set.Ioo (0:ℝ) (1/3), Real.log x = 3*(x-1) ∧
    ∃ q : ℕ → ℝ, (∀ n, 1 ≤ n → (covers J n).eventMass (q n) (complete n) = 1/2) ∧
      ∀ s : ℝ, Tendsto (fun n => (covers J n).eventMass (q n+s/size n) (complete n))
        atTop (𝓝 (1/(1+Real.exp (-s*(gain J*(1-x)))))) := by
  obtain ⟨j,hj,h⟩ := exact_coexistence
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨_,_,_,x,jump,q,hq,_,_,logistic,_⟩ := h J hJ
  exact ⟨x,jump.small,jump.equation,q,hq,logistic⟩

-- The reference order falls outside the window even without a sharp
-- asymptotic expansion for the residual moment.
open Tetrahedron Filter Ensemble in
open scoped Topology in
example : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j, ∃ x, Jump J x ∧
    ∃ q, Exact J q ∧ Tendsto (fun n => size n*(q n-reference J x n)) atTop atTop := by
  obtain ⟨j,hj,h⟩ := structural_window
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨x,hx,q,hq,_,sep,_⟩ := h J hJ
  exact ⟨x,hx,q,hq,sep⟩

-- The lower coefficient and the untilted comparison require no residual estimates.
open Tetrahedron Filter in
example : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j, ∃ x, Jump J x ∧
    ∃ q, Exact J q ∧ ∀ z < coefficient J x, ∀ᶠ n in atTop, z < displacement J x q n := by
  obtain ⟨j,hj,h⟩ := structural_window
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨x,hx,q,hq,lower,_⟩ := h J hJ
  exact ⟨x,hx,q,hq,lower⟩

open Tetrahedron Ensemble in
example (J : ℝ) (n : ℕ) (d : Tetrahedron.E → ℕ) (h : Diamond.count d + 2 ≤ n+1) :
    ((n+1-Diamond.count d:ℕ):ℝ)^3 / size n^6 ≤ Diamond.ratio J n 0 d ∧
      Diamond.ratio J n 0 d ≤ size n :=
  Diamond.untilted_sandwich J h

-- Both windows start from the coupling alone. Check the actual median
-- event and the normalization of the connected pressure.
open Tetrahedron Filter Ensemble in
open scoped Classical Topology in
example : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
    (∃ x ∈ Set.Ioo (0:ℝ) (1/3), Real.log x = 3*(x-1) ∧
      ∃ q : ℕ → ℝ, (∀ n, 1 ≤ n → (covers J n).eventMass (q n) (complete n) = 1/2) ∧
      Tendsto (displacement J x q) atTop (𝓝 (coefficient J x))) ∧
    (∀ y : ℝ, Tendsto (fun n => (Diamond.model J n).centered (P J)
      (2/aDia (Real.tanh J)*Real.log (size n)+y)/size n)
      atTop (𝓝 (maximum (aDia (Real.tanh J)*y)))) := by
  obtain ⟨j,hj,h⟩ := sharp_windows
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨first,second,_⟩ := h J hJ
  exact ⟨first,fun y => (second _ y tendsto_const_nhds).1⟩

-- Both infima are over the whole real axis, with the empty infimum
-- evaluated in the extended nonnegative reals.
open Tetrahedron Filter Ensemble in
open scoped Classical Topology in
example : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
    ∃ x ∈ Set.Ioo (0:ℝ) (1/3), Real.log x = 3*(x-1) ∧
      (∀ᶠ n in atTop, (covers J n).heights.Nonempty) ∧
      Tendsto (fun n => ENNReal.ofReal (size n) * (covers J n).axisDistance)
        atTop (𝓝 (ENNReal.ofReal (Real.pi/(aK4 (Real.tanh J)*(1-x))))) ∧
      Tendsto (fun n => ENNReal.ofReal (size n) * (Diamond.model J n).axisDistance)
        atTop (𝓝 ⊤) := by
  obtain ⟨j,hj,on⟩ := global_zeros
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨x,hx,root,_,_,ne,all,con,_⟩ := on J hJ
  exact ⟨x,hx,root,ne,all,con⟩

-- The quartic integral has a closest simple zero without a convergence hypothesis.
open PaperV in
example : ∃ z, quarticIntegral z = 0 ∧ deriv quarticIntegral z ≠ 0 ∧
    ‖z‖ = zeroRadius quarticIntegral ∧ 0 < ‖z‖ :=
  integral_has_simple_zero

-- The minus sign in the quadratic substitution preserves both axis gaps.
open PaperV in
example (D x : ℝ) :
    normalized (-(D:ℂ) * (x:ℂ)^2) ≠ 0 ∧
    normalized (-(D:ℂ) * ((x:ℂ) * Complex.I)^2) ≠ 0 :=
  axes_zero_free D x

-- The finite sign law includes ties, even for an empty schedule.
open PaperVI in
example {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : ℕ} (hM : 2 ≤ M) (L : List E) (G : Graph V E) (J : E → ℝ)
    (j : Fin (Fintype.card V * M)) :
    prob L (fun x => 0 < delta L (ranked G J j) x) =
      (1 - prob L (fun x => delta L (ranked G J j) x = 0)) / 2 :=
  (ranked_sign_law L G J hM j).2
