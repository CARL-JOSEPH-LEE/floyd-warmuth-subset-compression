module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Decoder
public import Conjectures.SampleCompression.LabelSensitivity.SubsetSix

@[expose] public section

namespace SubsetRule

open Finset GapFaces

/-- The ten blocks in the coordinates of Frankl et al., Claim 6. -/
def blocks : Finset (Finset (Fin 6)) :=
  (univ.powersetCard 3).filter fun t => (∑ i ∈ t, i.val) % 6 ∈ ([1,3,4] : List ℕ)

/-- Flip bits 0, 2 and 4 and relabel the six sites. -/
def renamed (n : ℕ) : Finset (Fin 6) :=
  (univ.filter fun i : Fin 6 => PairSix.row (n ^^^ 21) i).image
    ![0,1,4,2,5,3]

theorem same_design : PairSix.masks.toFinset.image renamed = blocks := by
  decide +kernel

theorem six_sites :
    blocks.card = 10 ∧ Sharp univ 3 blocks ∧ Saturated univ 3 blocks ∧
      ∀ h ∈ blocks, Fails blocks univ 2 h := by
  have sh : Sharp univ 3 blocks := by
    unfold Sharp
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  have bad : ∀ h ∈ blocks, Bad univ 3 blocks h := by
    unfold Bad
    decide +kernel
  exact ⟨by decide +kernel,sh,saturated sh,fun h hh => bad_fails sh (bad h hh)⟩

end SubsetRule
