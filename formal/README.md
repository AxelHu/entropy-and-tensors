# Formal proofs

[Home](../README.md) · [Papers](../papers/README.md) · [Reproduction](../tools/README.md)

All library names are stable. Each entry file imports a directory with the same stem. The last two columns distinguish direct Lean library imports from companion papers linked in the TeX. A citation need not be a formal dependency, and some mathematical dependencies have no import.

For the exact boundary between machine proofs, manuscript arguments and examples, follow a paper number. See also the [cross-paper dependency notes](../papers/dependencies.md).

| No. | Entry point | Source | Imports | Cites |
| ---: | --- | --- | --- | --- |
| [01](../papers/rank-gap/) | [`RankGap`](RankGap.lean) | [8 modules](RankGap/) | — | — |
| [02](../papers/group-codes/) | [`NormalCodes`](NormalCodes.lean) | [21 modules](NormalCodes/) | — | [01](../papers/rank-gap/) |
| [03](../papers/network-kernels/) | [`NetworkKernels`](NetworkKernels.lean) | [9 modules](NetworkKernels/) | [NormalCodes](NormalCodes.lean) | [01](../papers/rank-gap/) |
| [04](../papers/secret-forcing/) | [`SecretForcing`](SecretForcing.lean) | [25 modules](SecretForcing/) | [RankGap](RankGap.lean) | [01](../papers/rank-gap/), [03](../papers/network-kernels/) |
| [05](../papers/guarded-duality/) | [`GuardedDuality`](GuardedDuality.lean) | [49 modules](GuardedDuality/) | [SecretForcing](SecretForcing.lean) | [04](../papers/secret-forcing/) |
| [06](../papers/class-three/) | [`ClassThree`](ClassThree.lean) | [29 modules](ClassThree/) | — | — |
| [07](../papers/odd-cyclic/) | [`OddCyclic`](OddCyclic.lean) | [17 modules](OddCyclic/) | [ClassThree](ClassThree.lean) | — |
| [08](../papers/local-triple/) | [`LocalTriple`](LocalTriple.lean) | [29 modules](LocalTriple/) | [ClassThree](ClassThree.lean) | — |
| [09](../papers/quadratic-tpp/) | [`QuadraticTPP`](QuadraticTPP.lean) | [22 modules](QuadraticTPP/) | [ClassThree](ClassThree.lean) | [08](../papers/local-triple/) |
| [10](../papers/digit-tpp/) | [`DigitTPP`](DigitTPP.lean) | [20 modules](DigitTPP/) | — | — |
| [11](../papers/power-cover/) | [`PowerCover`](PowerCover.lean) | [27 modules](PowerCover/) | [DigitTPP](DigitTPP.lean), [QuadraticTPP](QuadraticTPP.lean) | [10](../papers/digit-tpp/) |
| [12](../papers/neumann-gap/) | [`NeumannGap`](NeumannGap.lean) | [11 modules](NeumannGap/) | [DigitTPP](DigitTPP.lean) | — |
| [13](../papers/flag-packing/) | [`FlagPacking`](FlagPacking.lean) | [14 modules](FlagPacking/) | [NeumannGap](NeumannGap.lean) | [12](../papers/neumann-gap/) |
| [14](../papers/matching-tpp/) | [`MatchTPP`](MatchTPP.lean) | [14 modules](MatchTPP/) | [DigitTPP](DigitTPP.lean), [QuadraticTPP](QuadraticTPP.lean) | [09](../papers/quadratic-tpp/) |
| [15](../papers/price-digits/) | [`PriceDigits`](PriceDigits.lean) | [15 modules](PriceDigits/) | [MatchTPP](MatchTPP.lean) | [14](../papers/matching-tpp/) |
| [16](../papers/character-profile/) | [`CharacterProfile`](CharacterProfile.lean) | [18 modules](CharacterProfile/) | [MatchTPP](MatchTPP.lean), [PriceDigits](PriceDigits.lean) | [14](../papers/matching-tpp/), [15](../papers/price-digits/) |
| [17](../papers/spectral-flags/) | [`SpectralFlags`](SpectralFlags.lean) | [9 modules](SpectralFlags/) | — | [15](../papers/price-digits/), [16](../papers/character-profile/) |
| [18](../papers/catalytic-codes/) | [`CatalyticCodes`](CatalyticCodes.lean) | [49 modules](CatalyticCodes/) | — | — |
| [19](../papers/replica-bounds/) | [`ReplicaBounds`](ReplicaBounds.lean) | [17 modules](ReplicaBounds/) | — | [18](../papers/catalytic-codes/) |
| [20](../papers/polar-signs/) | [`PolarSigns`](PolarSigns.lean) | [13 modules](PolarSigns/) | — | [18](../papers/catalytic-codes/) |
| [21](../papers/four-copies/) | [`FourCopies`](FourCopies.lean) | [28 modules](FourCopies/) | [PolarSigns](PolarSigns.lean) | [18](../papers/catalytic-codes/), [20](../papers/polar-signs/) |
| [22](../papers/wire-moments/) | [`WireMoments`](WireMoments.lean) | [21 modules](WireMoments/) | [FourCopies](FourCopies.lean) | [18](../papers/catalytic-codes/), [19](../papers/replica-bounds/), [20](../papers/polar-signs/), [21](../papers/four-copies/) |
| [23](../papers/dyadic-lift/) | [`DyadicLift`](DyadicLift.lean) | [12 modules](DyadicLift/) | — | [18](../papers/catalytic-codes/), [21](../papers/four-copies/) |
| [24](../papers/group-compression/) | [`GroupCompression`](GroupCompression.lean) | [26 modules](GroupCompression/) | — | — |
| [25](../papers/cyclic-covers/) | [`CyclicCovers`](CyclicCovers.lean) | [19 modules](CyclicCovers/) | — | [24](../papers/group-compression/) |
| [26](../papers/slice-descent/) | [`SliceDescent`](SliceDescent.lean) | [44 modules](SliceDescent/) | [CyclicCovers](CyclicCovers.lean) | [25](../papers/cyclic-covers/) |
| [27](../papers/bias-compression/) | [`BiasCompression`](BiasCompression.lean) | [13 modules](BiasCompression/) | — | — |
| [28](../papers/layer-criterion/) | [`LayerCriterion`](LayerCriterion.lean) | [55 modules](LayerCriterion/) | [BiasCompression](BiasCompression.lean) | [27](../papers/bias-compression/) |
| [29](../papers/countable-corner/) | [`CountableCorner`](CountableCorner.lean) | [72 modules](CountableCorner/) | [LayerCriterion](LayerCriterion.lean) | [28](../papers/layer-criterion/) |
| [30](../papers/quotient-baer/) | [`QuotientBaer`](QuotientBaer.lean) | [30 modules](QuotientBaer/) | [CountableCorner](CountableCorner.lean), [LayerCriterion](LayerCriterion.lean) | [28](../papers/layer-criterion/), [29](../papers/countable-corner/) |
| [31](../papers/layer-packing/) | [`LayerPacking`](LayerPacking.lean) | [29 modules](LayerPacking/) | [BiasCompression](BiasCompression.lean), [LayerCriterion](LayerCriterion.lean) | [27](../papers/bias-compression/), [28](../papers/layer-criterion/) |
| [32](../papers/sliding-pencil/) | [`SlidingPencil`](SlidingPencil.lean) | [29 modules](SlidingPencil/) | [LayerPacking](LayerPacking.lean) | [27](../papers/bias-compression/), [28](../papers/layer-criterion/), [31](../papers/layer-packing/) |
| [33](../papers/mixed-substitution/) | [`MixedSubstitution`](MixedSubstitution.lean) | [15 modules](MixedSubstitution/) | [LayerPacking](LayerPacking.lean), [SlidingPencil](SlidingPencil.lean) | [27](../papers/bias-compression/), [28](../papers/layer-criterion/), [31](../papers/layer-packing/), [32](../papers/sliding-pencil/) |
| [34](../papers/twin-filtration/) | [`TwinFiltration`](TwinFiltration.lean) | [31 modules](TwinFiltration/) | [LayerCriterion](LayerCriterion.lean), [LayerPacking](LayerPacking.lean), [MixedSubstitution](MixedSubstitution.lean), [SlidingPencil](SlidingPencil.lean) | [27](../papers/bias-compression/), [28](../papers/layer-criterion/), [31](../papers/layer-packing/), [32](../papers/sliding-pencil/), [33](../papers/mixed-substitution/) |
| [35](../papers/bias-spectrum/) | [`BiasSpectrum`](BiasSpectrum.lean) | [40 modules](BiasSpectrum/) | — | — |
| [36](../papers/primitive-inverse/) | [`PrimitiveInverse`](PrimitiveInverse.lean) | [15 modules](PrimitiveInverse/) | [BiasSpectrum](BiasSpectrum.lean) | [35](../papers/bias-spectrum/) |
| [37](../papers/local-decoder/) | [`LocalDecoder`](LocalDecoder.lean) | [19 modules](LocalDecoder/) | [BiasCompression](BiasCompression.lean), [LayerPacking](LayerPacking.lean), [TwinFiltration](TwinFiltration.lean) | [28](../papers/layer-criterion/), [34](../papers/twin-filtration/) |
| [38](../papers/bias-rigidity/) | [`BiasRigidity`](BiasRigidity.lean) | [12 modules](BiasRigidity/) | [BiasSpectrum](BiasSpectrum.lean), [PrimitiveInverse](PrimitiveInverse.lean) | [35](../papers/bias-spectrum/), [36](../papers/primitive-inverse/) |
| [39](../papers/arity-cost/) | [`ArityCost`](ArityCost.lean) | [17 modules](ArityCost/) | [LayerCriterion](LayerCriterion.lean), [LocalDecoder](LocalDecoder.lean) | [28](../papers/layer-criterion/), [34](../papers/twin-filtration/), [37](../papers/local-decoder/) |
| [40](../papers/commuting-graphs/) | [`CommutingGraph`](CommutingGraph.lean) | [68 modules](CommutingGraph/) | [GroupCompression](GroupCompression.lean) | [24](../papers/group-compression/) |
| [41](../papers/layer-tree/) | [`LayerTree`](LayerTree.lean) | [24 modules](LayerTree/) | [TwinFiltration](TwinFiltration.lean) | [28](../papers/layer-criterion/), [34](../papers/twin-filtration/), [37](../papers/local-decoder/), [39](../papers/arity-cost/) |
| [42](../papers/word-spectrum/) | [`WordSpectrum`](WordSpectrum.lean) | [55 modules](WordSpectrum/) | [BiasRigidity](BiasRigidity.lean), [BiasSpectrum](BiasSpectrum.lean), [PrimitiveInverse](PrimitiveInverse.lean) | [35](../papers/bias-spectrum/), [36](../papers/primitive-inverse/), [38](../papers/bias-rigidity/) |
| [43](../papers/block-descent/) | [`BlockDescent`](BlockDescent.lean) | [44 modules](BlockDescent/) | [BiasCompression](BiasCompression.lean), [LayerCriterion](LayerCriterion.lean) | [28](../papers/layer-criterion/), [34](../papers/twin-filtration/), [37](../papers/local-decoder/), [41](../papers/layer-tree/) |
| [44](../papers/polynomial-spectrum/) | [`PolynomialSpectrum`](PolynomialSpectrum.lean) | [52 modules](PolynomialSpectrum/) | [BiasSpectrum](BiasSpectrum.lean), [PrimitiveInverse](PrimitiveInverse.lean) | [35](../papers/bias-spectrum/), [36](../papers/primitive-inverse/) |
| [45](../papers/priced-cover/) | [`PricedCover`](PricedCover.lean) | [48 modules](PricedCover/) | [LocalDecoder](LocalDecoder.lean) | [39](../papers/arity-cost/), [43](../papers/block-descent/) |
| [46](../papers/nilpotent-systems/) | [`NilpotentSystems`](NilpotentSystems.lean) | [39 modules](NilpotentSystems/) | [BiasSpectrum](BiasSpectrum.lean), [PolynomialSpectrum](PolynomialSpectrum.lean), [WordSpectrum](WordSpectrum.lean) | [42](../papers/word-spectrum/), [44](../papers/polynomial-spectrum/) |
| [47](../papers/exterior-sieve/) | [`ExteriorSieve`](ExteriorSieve.lean) | [43 modules](ExteriorSieve/) | — | — |
| [48](../papers/valued-hulls/) | [`ValuedHulls`](ValuedHulls.lean) | [39 modules](ValuedHulls/) | — | — |
| [49](../papers/factorial-threshold/) | [`FactorialThreshold`](FactorialThreshold.lean) | [43 modules](FactorialThreshold/) | [ExteriorSieve](ExteriorSieve.lean) | [47](../papers/exterior-sieve/) |
| [50](../papers/tolerance-trees/) | [`ToleranceTrees`](ToleranceTrees.lean) | [12 modules](ToleranceTrees/) | — | — |
| [51](../papers/factorial-window/) | [`NullWindow`](NullWindow.lean) | [34 modules](NullWindow/) | [FactorialThreshold](FactorialThreshold.lean) | [49](../papers/factorial-threshold/) |
| [52](../papers/leray-colours/) | [`LerayColours`](LerayColours.lean) | [49 modules](LerayColours/) | — | — |
| [53](../papers/exterior-entropy/) | [`ExteriorEntropy`](ExteriorEntropy.lean) | [44 modules](ExteriorEntropy/) | [ExteriorSieve](ExteriorSieve.lean), [FactorialThreshold](FactorialThreshold.lean), [NullWindow](NullWindow.lean) | [49](../papers/factorial-threshold/) |
| [54](../papers/tolerance-pairs/) | [`TolerancePairs`](TolerancePairs.lean) | [18 modules](TolerancePairs/) | [ToleranceTrees](ToleranceTrees.lean) | — |
| [55](../papers/second-transition/) | [`SecondTransition`](SecondTransition.lean) | [25 modules](SecondTransition/) | [ExteriorSieve](ExteriorSieve.lean), [FactorialThreshold](FactorialThreshold.lean), [NullWindow](NullWindow.lean) | [49](../papers/factorial-threshold/), [51](../papers/factorial-window/), [53](../papers/exterior-entropy/) |
| [56](../papers/tolerance-clocks/) | [`ToleranceClocks`](ToleranceClocks.lean) | [34 modules](ToleranceClocks/) | [ToleranceTrees](ToleranceTrees.lean) | — |
| [57](../papers/bilinear-moments/) | [`BilinearMoments`](BilinearMoments.lean) | [44 modules](BilinearMoments/) | [NullWindow](NullWindow.lean) | [47](../papers/exterior-sieve/) |
| [58](../papers/extreme-balls/) | [`ExtremeBalls`](ExtremeBalls.lean) | [31 modules](ExtremeBalls/) | [ToleranceClocks](ToleranceClocks.lean), [ToleranceTrees](ToleranceTrees.lean) | [56](../papers/tolerance-clocks/) |
| [59](../papers/bilinear-explosion/) | [`BilinearExplosion`](BilinearExplosion.lean) | [43 modules](BilinearExplosion/) | [BilinearMoments](BilinearMoments.lean), [FactorialThreshold](FactorialThreshold.lean) | [57](../papers/bilinear-moments/) |
| [60](../papers/exact-tuza/) | [`ExactTuza`](ExactTuza.lean) | [48 modules](ExactTuza/) | [ExtremeBalls](ExtremeBalls.lean), [ToleranceClocks](ToleranceClocks.lean) | [56](../papers/tolerance-clocks/), [58](../papers/extreme-balls/) |
| [61](../papers/bilinear-tails/) | [`BilinearTails`](BilinearTails.lean) | [20 modules](BilinearTails/) | [BilinearExplosion](BilinearExplosion.lean), [BilinearMoments](BilinearMoments.lean) | [57](../papers/bilinear-moments/), [59](../papers/bilinear-explosion/) |
| [62](../papers/padic-overlap/) | [`PadicOverlap`](PadicOverlap.lean) | [19 modules](PadicOverlap/) | — | — |
| [63](../papers/bilinear-bulk/) | [`BilinearBulk`](BilinearBulk.lean) | [20 modules](BilinearBulk/) | [BilinearExplosion](BilinearExplosion.lean), [BilinearTails](BilinearTails.lean) | [57](../papers/bilinear-moments/), [59](../papers/bilinear-explosion/), [61](../papers/bilinear-tails/) |
| [64](../papers/real-overlap/) | [`RealOverlap`](RealOverlap.lean) | [14 modules](RealOverlap/) | [PadicOverlap](PadicOverlap.lean) | [62](../papers/padic-overlap/) |
| [65](../papers/spectral-residue/) | [`SpectralResidue`](SpectralResidue.lean) | [15 modules](SpectralResidue/) | — | [02](../papers/group-codes/), [18](../papers/catalytic-codes/) |
| [66](../papers/diagonal-overlap/) | [`DiagonalOverlap`](DiagonalOverlap.lean) | [23 modules](DiagonalOverlap/) | [PadicOverlap](PadicOverlap.lean) | [62](../papers/padic-overlap/), [64](../papers/real-overlap/), [70](../papers/diagonal-dimension/) |
| [67](../papers/marked-complexity/) | [`MarkedComplexity`](MarkedComplexity.lean) | [22 modules](MarkedComplexity/) | — | — |
| [68](../papers/affine-overlap/) | [`AffineOverlap`](AffineOverlap.lean) | [14 modules](AffineOverlap/) | [PadicOverlap](PadicOverlap.lean) | [64](../papers/real-overlap/), [66](../papers/diagonal-overlap/) |
| [69](../papers/eliminate/) | [`CircuitProof`](CircuitProof.lean) | [22 modules](CircuitProof/) | [MarkedComplexity](MarkedComplexity.lean) | [67](../papers/marked-complexity/) |
| [70](../papers/diagonal-dimension/) | [`DiagonalDimension`](DiagonalDimension.lean) | [156 modules](DiagonalDimension/) | [AffineOverlap](AffineOverlap.lean), [DiagonalOverlap](DiagonalOverlap.lean), [PadicOverlap](PadicOverlap.lean), [RealOverlap](RealOverlap.lean) | [64](../papers/real-overlap/), [66](../papers/diagonal-overlap/), [68](../papers/affine-overlap/), [70](../papers/diagonal-dimension/) |
| [72](../papers/similarity-overlap/) | [`SimilarityOverlap`](SimilarityOverlap.lean) | [24 modules](SimilarityOverlap/) | [DiagonalDimension](DiagonalDimension.lean) | [68](../papers/affine-overlap/), [70](../papers/diagonal-dimension/), [74](../papers/similarity-dimension/), [76](../papers/similarity-slices/) |
| [74](../papers/similarity-dimension/) | [`SimilarityDimension`](SimilarityDimension.lean) | [251 modules](SimilarityDimension/) | [DiagonalDimension](DiagonalDimension.lean), [DiagonalOverlap](DiagonalOverlap.lean), [SimilarityOverlap](SimilarityOverlap.lean) | — |
| [75](../papers/fixed-slices/) | [`FixedSlices`](FixedSlices.lean) | [52 modules](FixedSlices/) | [SimilarityDimension](SimilarityDimension.lean), [SimilaritySlices](SimilaritySlices.lean) | — |
| [76](../papers/similarity-slices/) | [`SimilaritySlices`](SimilaritySlices.lean) | [24 modules](SimilaritySlices/) | [SimilarityDimension](SimilarityDimension.lean) | — |
| [77](../papers/critical-slices/) | [`CriticalSlices`](CriticalSlices.lean) | [47 modules](CriticalSlices/) | [FixedSlices](FixedSlices.lean) | — |
| [78](../papers/additive-growth/) | [`AdditiveGrowth`](AdditiveGrowth.lean) | [22 modules](AdditiveGrowth/) | — | — |
| [79](../papers/tangent-median/) | [`TangentMedian`](TangentMedian.lean) | [8 modules](TangentMedian/) | — | — |
| [80](../papers/affine-embeddings/) | [`AffineEmbeddings`](AffineEmbeddings.lean) | [64 modules](AffineEmbeddings/) | [AdditiveGrowth](AdditiveGrowth.lean) | — |
| [81](../papers/graph-menus/) | [`GraphMenus`](GraphMenus.lean) | [14 modules](GraphMenus/) | — | — |
| [82](../papers/weak-embeddings/) | [`WeakEmbeddings`](WeakEmbeddings.lean) | [93 modules](WeakEmbeddings/) | [AffineEmbeddings](AffineEmbeddings.lean) | — |
| [83](../papers/steiner-matching/) | [`SteinerMatching`](SteinerMatching.lean) | [55 modules](SteinerMatching/) | — | — |
| [84](../papers/clock-projections/) | [`ClockProjections`](ClockProjections.lean) | [12 modules](ClockProjections/) | — | — |
| [85](../papers/star-ratio/) | [`StarRatio`](StarRatio.lean) | [20 modules](StarRatio/) | — | — |
| [86](../papers/parabolic-layers/) | [`ParabolicLayers`](ParabolicLayers.lean) | [23 modules](ParabolicLayers/) | [DiagonalDimension](DiagonalDimension.lean) | — |
| [87](../papers/planar-star/) | [`PlanarStar`](PlanarStar.lean) | [56 modules](PlanarStar/) | [StarRatio](StarRatio.lean) | — |
| [88](../papers/triangular-rates/) | [`TriangularRates`](TriangularRates.lean) | [7 modules](TriangularRates/) | — | [68](../papers/affine-overlap/) |
| [89](../papers/polygon-star/) | [`PolygonStar`](PolygonStar.lean) | [42 modules](PolygonStar/) | [PlanarStar](PlanarStar.lean) | — |
| [90](../papers/slow-direction/) | [`SlowDirection`](SlowDirection.lean) | [7 modules](SlowDirection/) | — | [68](../papers/affine-overlap/) |
| [91](../papers/vertex-pairs/) | [`VertexPairs`](VertexPairs.lean) | [10 modules](VertexPairs/) | — | — |
| [92](../papers/projective-renewal/) | [`ProjectiveRenewal`](ProjectiveRenewal.lean) | [single file](ProjectiveRenewal.lean) | — | [72](../papers/similarity-overlap/) |
| [93](../papers/reuleaux-gaps/) | [`ReuleauxGaps`](ReuleauxGaps.lean) | [22 modules](ReuleauxGaps/) | — | — |
| [94](../papers/plane-renewal/) | [`PlaneRenewal`](PlaneRenewal.lean) | [single file](PlaneRenewal.lean) | — | — |
| [95](../papers/plane-diameter/) | [`PlaneDiameter`](PlaneDiameter.lean) | [54 modules](PlaneDiameter/) | [SteinerMatching](SteinerMatching.lean) | — |
| [96](../papers/oscillating-box/) | [`OscillatingBox`](OscillatingBox.lean) | [27 modules](OscillatingBox/) | — | — |
| [97](../papers/slit-rendezvous/) | [`SlitRendezvous`](SlitRendezvous.lean) | [20 modules](SlitRendezvous/) | — | [93](../papers/reuleaux-gaps/), [95](../papers/plane-diameter/) |
| [98](../papers/planar-variational/) | [`PlanarVariational`](PlanarVariational.lean) | [single file](PlanarVariational.lean) | — | [70](../papers/diagonal-dimension/) |
| [99](../papers/peak-pressure/) | [`PeakPressure`](PeakPressure.lean) | [48 modules](PeakPressure/) | — | — |
| [100](../papers/orientation-rates/) | [`OrientationRates`](OrientationRates.lean) | [single file](OrientationRates.lean) | — | [68](../papers/affine-overlap/) |
| [101](../papers/arithmetic-cloud/) | [`ArithmeticCloud`](ArithmeticCloud.lean) | [21 modules](ArithmeticCloud/) | — | — |
| [103](../papers/anticipation/) | [`Anticipation`](Anticipation.lean) | [17 modules](Anticipation/) | — | — |
| [104](../papers/rotation-clouds/) | [`RotationClouds`](RotationClouds.lean) | [15 modules](RotationClouds/) | — | — |
| [105](../papers/pruned-pins/) | [`PrunedPins`](PrunedPins.lean) | [9 modules](PrunedPins/) | — | — |
| [106](../papers/triangle-clouds/) | [`TriangleClouds`](TriangleClouds.lean) | [21 modules](TriangleClouds/) | — | — |
| [107](../papers/assigned-gaps/) | [`AssignedGaps`](AssignedGaps.lean) | [17 modules](AssignedGaps/) | — | — |
| [108](../papers/delay-spectrum/) | [`DelaySpectrum`](DelaySpectrum.lean) | [single file](DelaySpectrum.lean) | — | [74](../papers/similarity-dimension/) |
| [109](../papers/pruning/) | [`Pruning`](Pruning.lean) | [35 modules](Pruning/) | — | — |
| [110](../papers/spectrum-projections/) | [`SlopeClouds`](SlopeClouds.lean) | [18 modules](SlopeClouds/) | — | — |
| [111](../papers/staircase/) | [`Staircase`](Staircase.lean) | [13 modules](Staircase/) | — | — |
| [112](../papers/cluster-pressure/) | [`ClusterPressure`](ClusterPressure.lean) | [single file](ClusterPressure.lean) | — | — |
| [113](../papers/analytic-craters/) | [`PowerCrust`](PowerCrust.lean) | [13 modules](PowerCrust/) | — | — |
| [114](../papers/guarded-words/) | [`GuardedWords`](GuardedWords.lean) | [single file](GuardedWords.lean) | — | — |
| [115](../papers/sparse-markers/) | [`SparseMarkers`](SparseMarkers.lean) | [14 modules](SparseMarkers/) | — | — |
| [116](../papers/dependent-clock/) | [`DependentClock`](DependentClock.lean) | [single file](DependentClock.lean) | — | — |
| [117](../papers/analytic-thickness/) | [`AnalyticThickness`](AnalyticThickness.lean) | [11 modules](AnalyticThickness/) | — | — |
| [118](../papers/smooth-scales/) | [`SmoothScales`](SmoothScales.lean) | [single file](SmoothScales.lean) | — | — |
| [119](../papers/rare-cylinders/) | [`RareCylinders`](RareCylinders.lean) | [11 modules](RareCylinders/) | — | — |
| [120](../papers/schubert-flags/) | [`SchubertFlags`](SchubertFlags.lean) | [single file](SchubertFlags.lean) | — | — |
| [121](../papers/prefix-colours/) | [`PrefixColours`](PrefixColours.lean) | [12 modules](PrefixColours/) | — | — |
| [122](../papers/nilpotent-hull/) | [`NilpotentHull`](NilpotentHull.lean) | [single file](NilpotentHull.lean) | — | — |
| [123](../papers/product-flags/) | [`ProductFlags`](ProductFlags.lean) | [14 modules](ProductFlags/) | — | [121](../papers/prefix-colours/) |
| [124](../papers/symbolic-minima/) | [`SymbolicMinima`](SymbolicMinima.lean) | [single file](SymbolicMinima.lean) | — | — |
| [125](../papers/channel-flags/) | [`ChannelFlags`](ChannelFlags.lean) | [14 modules](ChannelFlags/) | [ProductFlags](ProductFlags.lean) | [123](../papers/product-flags/) |
| [126](../papers/sparse-switches/) | [`SparseSwitches`](SparseSwitches.lean) | [single file](SparseSwitches.lean) | — | — |
| [127](../papers/binary-hyperplanes/) | [`BinaryHyperplanes`](BinaryHyperplanes.lean) | [16 modules](BinaryHyperplanes/) | — | — |
| [128](../papers/sidon-log/) | [`SidonLog`](SidonLog.lean) | [single file](SidonLog.lean) | — | — |
