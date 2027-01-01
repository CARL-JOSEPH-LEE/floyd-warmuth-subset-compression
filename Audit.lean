module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper

@[expose] public section

/- Every public theorem in the proof modules, including the upstream files. -/

-- Conjectures/SampleCompression/LabelSensitivity/Forced.lean
#print axioms PairRule.triple
#print axioms PairRule.forced

-- Conjectures/SampleCompression/LabelSensitivity/Rule.lean
#print axioms PairRule.Rich.ne
#print axioms PairRule.Rich.symm
#print axioms PairRule.Active.symm

-- Conjectures/SampleCompression/LabelSensitivity/SixCover.lean
#print axioms PairCover.g_symm
#print axioms PairCover.cover
#print axioms PairCover.bound
#print axioms PairCover.achieves

-- Conjectures/SampleCompression/LabelSensitivity/SixLower.lean
#print axioms PairSix.lower

-- Conjectures/SampleCompression/LabelSensitivity/SubsetSix.lean
#print axioms PairSix.zero_mem
#print axioms PairSix.rigidity
#print axioms PairSix.card_H
#print axioms PairSix.seven
#print axioms PairSix.H_vc
#print axioms PairSix.all_slices
#print axioms PairSix.lone
#print axioms PairSix.zero_slice
#print axioms PairSix.pair_full
#print axioms PairSix.maximal
#print axioms PairSix.augmented_vc

-- Conjectures/SampleCompression/MissingWordDefect/Decoder.lean
#print axioms GapFaces.locked_bit
#print axioms GapFaces.locked_agree
#print axioms GapFaces.Box.switch
#print axioms GapFaces.Fits.in_max_projection
#print axioms GapFaces.Locks.box
#print axioms GapFaces.recover
#print axioms GapFaces.recover_sample

-- Conjectures/SampleCompression/MissingWordDefect/Extension.lean
#print axioms GapFaces.gap_layers_old
#print axioms GapFaces.gap_layers_new
#print axioms GapFaces.sharp_layers
#print axioms GapFaces.layers_mono
#print axioms GapFaces.maximal_layers
#print axioms GapFaces.Flag.raise
#print axioms GapFaces.bad_horizontal
#print axioms GapFaces.bad_vertical
#print axioms GapFaces.Seed.horizontal
#print axioms GapFaces.Seed.vertical
#print axioms GapFaces.exists_seed

-- Conjectures/SampleCompression/MissingWordDefect/Faces.lean
#print axioms GapFaces.gap_iff
#print axioms GapFaces.no_gap
#print axioms GapFaces.gap_anti
#print axioms GapFaces.mem_small
#print axioms GapFaces.Low.restrict
#print axioms GapFaces.Low.owned
#print axioms GapFaces.Low.sauer
#print axioms GapFaces.Sharp.low
#print axioms GapFaces.Low.zero
#print axioms GapFaces.MaximalSize.closed
#print axioms GapFaces.mem_layers
#print axioms GapFaces.away
#print axioms GapFaces.layer_sub
#print axioms GapFaces.layer_card
#print axioms GapFaces.peel_row
#print axioms GapFaces.split_row
#print axioms GapFaces.small_sub
#print axioms GapFaces.small_card
#print axioms GapFaces.mem_twin
#print axioms GapFaces.inter_layer
#print axioms GapFaces.mem_project
#print axioms GapFaces.split_card
#print axioms GapFaces.project_sub
#print axioms GapFaces.project_self
#print axioms GapFaces.project_project
#print axioms GapFaces.project_gap
#print axioms GapFaces.Low.project
#print axioms GapFaces.inter_both
#print axioms GapFaces.gap_twin
#print axioms GapFaces.Low.twin
#print axioms GapFaces.Low.twin_bound
#print axioms GapFaces.Low.deficit
#print axioms GapFaces.MaximalSize.project
#print axioms GapFaces.small_of_short
#print axioms GapFaces.small_of_eq
#print axioms GapFaces.MaximalSize.sharp
#print axioms GapFaces.MaximalSize.twin

-- Conjectures/SampleCompression/MissingWordDefect/Sandwich.lean
#print axioms GapFaces.Box.center
#print axioms GapFaces.Box.project
#print axioms GapFaces.Box.twin
#print axioms GapFaces.Box.lift
#print axioms GapFaces.rich_of_twins
#print axioms GapFaces.MaximalSize.rich
#print axioms GapFaces.Rich.count
#print axioms GapFaces.MaximalSize.through
#print axioms GapFaces.max_deletion
#print axioms GapFaces.Chosen.low
#print axioms GapFaces.Chosen.fits
#print axioms GapFaces.opposite
#print axioms GapFaces.Box.outside
#print axioms GapFaces.MaximalSize.bad_of_outside

-- Conjectures/SampleCompression/MissingWordDefect/Seed.lean
#print axioms GapFaces.five_seed
#print axioms GapFaces.Seed.map
#print axioms GapFaces.five_on

-- Conjectures/SampleCompression/MissingWordDefect.lean
#print axioms Conjectures.SampleCompression.MissingWordDefect

-- Paper/Decoder.lean
#print axioms SubsetRule.printed_rule
#print axioms SubsetRule.singleton_rule
#print axioms SubsetRule.fails_iff
#print axioms SubsetRule.fill_gap
#print axioms SubsetRule.saturated
#print axioms SubsetRule.one_short
#print axioms SubsetRule.bad_fails
#print axioms SubsetRule.two_short

-- Paper/Fallback.lean
#print axioms SubsetRule.seven_sites

-- Paper/Lift.lean
#print axioms SubsetRule.punctured
#print axioms SubsetRule.inject_gaps
#print axioms SubsetRule.lift_witness
#print axioms SubsetRule.all_witnesses
#print axioms SubsetRule.fallback_failure

-- Paper/Repair.lean
#print axioms SubsetRule.coordinates
#print axioms SubsetRule.table_check
#print axioms SubsetRule.optimal_table
#print axioms SubsetRule.full_rows

-- Paper/Six.lean
#print axioms SubsetRule.same_design
#print axioms SubsetRule.six_sites

-- Paper/Sizes.lean
#print axioms SubsetRule.singleton_cover
#print axioms SubsetRule.partial_samples

-- Paper.lean
#print axioms SubsetRule.maximum_success
#print axioms SubsetRule.separation
#print axioms SubsetRule.deficiency_split
