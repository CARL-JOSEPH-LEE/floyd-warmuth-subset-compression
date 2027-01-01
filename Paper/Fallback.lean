module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Decoder

@[expose] public section

/-! Failure with a single exceptional face. The base is checked by the Lean
kernel. Each lift places the old example in the upper layer. -/

namespace SubsetRule

open Finset GapFaces

/-- A certificate with a distinguished absent row a and exceptional set E. -/
def Witness (U : Finset ℕ) (d : ℕ) (H : Finset (Finset ℕ)) (h a E : Finset ℕ) : Prop :=
  U.card = d+2 ∧ H ⊆ U.powerset ∧ H.card + 1 = (small U (d+1)).card ∧
  h ∈ H ∧ a ⊆ U ∧ a ∉ H ∧ E ⊆ U ∧ E.card = d+1 ∧
  (∀ T ⊆ U, T.card ≤ d → gaps H T = ∅) ∧
  (∀ T ⊆ U, T.card = d+1 → (gaps H T).card = if T = E then 2 else 1) ∧
  (∀ r ⊆ U, r ∉ H → ∃ T ⊆ U, T.card = d+1 ∧ gaps H T = {T ∩ r}) ∧
  Fails H U d h

def mask (n : ℕ) : Finset ℕ := (range 7).filter fun i => n.testBit i

def seven : Finset (Finset ℕ) :=
  (range 7).powerset \ ({49,48,50,54,62,46,14,12,76} : Finset ℕ).image mask

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16000 in
theorem seven_sites : Witness (range 7) 5 seven (mask 60) (mask 49) (mask 125) := by
  unfold Witness Fails
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end SubsetRule
