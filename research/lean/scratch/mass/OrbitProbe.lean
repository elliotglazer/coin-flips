import Prognostics.Borel.CompressionOrbit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory Filter Set Topology
open Prognostics.Borel
open scoped ENNReal
#synth CompactSpace Board
#synth BorelSpace Board
#synth CompactSpace (ProbabilityMeasure Board)
#synth FirstCountableTopology (ProbabilityMeasure Board)
#synth T2Space (ProbabilityMeasure Board)
#check ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
#check ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
#check ProbabilityMeasure.toMeasure
#check ProbabilityMeasure.map
#check ProbabilityMeasure.continuous_map
#check ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
#check MeasureTheory.Measure.map_apply
#check Measure.ext_of_generateFrom_of_iUnion
#check Measure.ext_of_generateFrom_of_finite
#check MeasurableSpace.induction_on_inter
#check generateFrom_measurableCylinders
#check mem_measurableCylinders
#check isPiSystem_measurableCylinders
#check cylinder
#check IsClopen.frontier_eq
#check isClopen_discrete
#check continuous_restrict
#check Finset.continuous_restrict
#check isCompact_univ
#check IsCompact.clusterPt
#check IsCompact.tendsto_subseq
#check CompactSpace.tendsto_subseq
#check MapClusterPt
#check mapClusterPt_iff
#check tendsto_nhds_unique
#check tendsto_nhds_unique_of_eventuallyEq
#check ENNReal.tendsto_toReal
#check tendsto_measure_iUnion_atTop
#check tendsto_measure_iUnion_accumulate
#check measureReal_iUnion
#check measureReal_compl
#check measureReal_diff
#check measureReal_union
#check measureReal_nonneg
#check measureReal_mono
#check measureReal_le_one
#check measureReal_pos
#check measureReal_nonneg
#check tendsto_order
#check Filter.Tendsto.mono_left
#check tendsto_finset_sum
#check Filter.eventually_atTop
#check Finset.sum_measure
#check measure_biUnion_finset
#check measureReal_biUnion_finset
#check directed_of_linearOrder
