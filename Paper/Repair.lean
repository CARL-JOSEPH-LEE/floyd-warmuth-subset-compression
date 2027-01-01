import Paper.Six
import Conjectures.SampleCompression.LabelSensitivity.SixLower
import Conjectures.SampleCompression.LabelSensitivity.SixCover

namespace SubsetRule

open PairSix

/-- The coordinates used in the paper. -/
def pos : X → X := ![0,1,4,2,5,3]

def recode (i : X) (b : Bool) : Bool :=
  if i.val % 2 = 0 then !b else b

/-- New exterior sets. All other pairs keep their two block completions. -/
def exterior (i j : X) (b c : Bool) : Finset X :=
  let k := (if b then 1 else 0) + (if c then 2 else 0)
  match i.val, j.val with
  | 0, 1 => {2,3,5}
  | 0, 2 => ([{1,3,5},{1,5},{1,4},{1}] : List (Finset X))[k]!
  | 0, 5 => ([{2,3,4},{1,3},{1,4},{2}] : List (Finset X))[k]!
  | 1, 5 => ([{0,3,4},{3,4},{0,4},{3,4}] : List (Finset X))[k]!
  | 2, 5 => {3}
  | _, _ => Finset.univ.filter fun z => z ≠ i ∧ z ≠ j ∧
      (i.val + j.val + z.val) % 6 ∈ ([1,3,4] : List ℕ)

theorem coordinates : (∀ v : X, ∃ i : X, pos i = v) ∧
    (∀ n ∈ masks, ∀ i : X, pos i ∈ renamed n ↔ recode i (row n i) = true) ∧
    (∀ i : X, ∀ b, recode i (recode i b) = b) := by
  decide +kernel

/-- This is the complete output, including the copied labels. -/
theorem table_check :
    ∀ i j : X, pos i < pos j → ∀ b c : Bool, ∀ x : X,
      recode x (PairCover.g i j (recode i b) (recode j c) x) =
        if x = i then b else if x = j then c else
          decide (pos x ∈ exterior (pos i) (pos j) b c) := by
  decide +kernel

/-- Each unordered sensitive key contributes its two orientations. -/
theorem optimal_table : PairRule.Works H PairCover.g ∧
    PairRule.Count H PairCover.g = 6 ∧
    ∀ g, PairRule.Works H g → 6 ≤ PairRule.Count H g :=
  ⟨PairCover.cover, le_antisymm PairCover.bound (lower _ PairCover.cover), lower⟩

end SubsetRule
