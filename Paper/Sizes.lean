module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Six

@[expose] public section

/-! A boundary on interpretation. Admitting additional signed singletons can
repair the six-point example without changing any of its pair predictions. -/

namespace SubsetRule

open Finset

def single (x : Fin 6) (b : Bool) : Finset (Fin 6) :=
  match x.val,b with
  | 0,true => {0,1,2}
  | 1,true => {0,1,3}
  | 2,true => {0,2,5}
  | 3,true => {0,3,4}
  | 4,true => {0,4,5}
  | 0,false => {1,2,4}
  | 2,false => {1,3,5}
  | 5,true => {1,4,5}
  | 1,false => {2,3,4}
  | 4,false => {2,3,5}
  | _,_ => ∅

theorem singleton_cover :
    ∀ B ∈ blocks, ∃ x : Fin 6, single x (decide (x ∈ B)) = B := by
  decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem partial_samples :
    ∀ B ∈ blocks, ∀ S ⊆ (univ : Finset (Fin 6)), 2 ≤ S.card → S.card < 6 →
      Works blocks S 2 B := by
  unfold Works
  decide +kernel

end SubsetRule
