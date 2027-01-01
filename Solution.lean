module

public import Mathlib
public import Paper.Six
public import Paper.Decoder

@[expose] public section

namespace Registry

open Finset
variable {X : Type} [DecidableEq X] {U S h : Finset X} {H : Finset (Finset X)} {d : ℕ}

/-- The subsets below size k. Their number is the Sauer bound for dimension k−1. -/
def small (U : Finset X) (k : ℕ) : Finset (Finset X) :=
  U.powerset.filter fun T => T.card < k
/-- Missing traces on T, with a binary labeling represented by its positive set. -/
def gaps (H : Finset (Finset X)) (T : Finset X) : Finset (Finset X) :=
  T.powerset \ H.image (fun h => T ∩ h)
/-- Every smaller set is shattered, each k-set misses one word, and every new row fills a gap. -/
def Sharp (U : Finset X) (k : ℕ) (H : Finset (Finset X)) : Prop :=
  H ⊆ U.powerset ∧
  (∀ T ⊆ U, T.card < k → gaps H T = ∅) ∧
  (∀ T ⊆ U, T.card = k → (gaps H T).card = 1) ∧
  (∀ h ⊆ U, h ∉ H → ∃ T ⊆ U, T.card = k ∧ T ∩ h ∈ gaps H T)
/-- The off-key prediction is one if the one-layer is full or the matching zero-extension is missing. -/
abbrev One (H : Finset (Finset X)) (I h : Finset X) (z : X) : Prop :=
  (∀ v ∈ gaps H (insert z I), z ∉ v) ∨ I ∩ h ∈ gaps H (insert z I)
/-- Some labeled d-set reconstructs the sample. -/
def Works (H : Finset (Finset X)) (S : Finset X) (d : ℕ) (h : Finset X) : Prop :=
  ∃ I ⊆ S, I.card = d ∧ ∀ z ∈ S, z ∉ I → (One H I h z ↔ z ∈ h)
/-- Every labeled d-set makes a mistake off the key. -/
def Fails (H : Finset (Finset X)) (S : Finset X) (d : ℕ) (h : Finset X) : Prop :=
  ∀ I ⊆ S, I.card = d → ∃ z ∈ S, z ∉ I ∧ ¬ (One H I h z ↔ z ∈ h)
/-- Adding any new row shatters a k-set. -/
def Saturated (U : Finset X) (k : ℕ) (H : Finset (Finset X)) : Prop :=
  ∀ a ⊆ U, a ∉ H → ∃ T ⊆ U, T.card = k ∧ gaps (insert a H) T = ∅
/-- The classical six-site design in cyclic coordinates. -/
def blocks : Finset (Finset (Fin 6)) :=
  (univ.powersetCard 3).filter fun t => (∑ i ∈ t, i.val) % 6 ∈ ([1,3,4] : List ℕ)

/-- The six-site design is maximal at VC dimension two and the prescribed rule fails for every full row. -/
theorem six_sites :
    blocks.card = 10 ∧ Sharp univ 3 blocks ∧ Saturated univ 3 blocks ∧
      ∀ h ∈ blocks, Fails blocks univ 2 h := SubsetRule.six_sites

/-- A unique gap on each (d+1)-set guarantees success for all eligible samples within one row of the Sauer bound. -/
theorem one_short (sub : H ⊆ U.powerset)
    (size : (small U (d+1)).card ≤ H.card + 1)
    (single : ∀ T ⊆ U, T.card = d+1 → (gaps H T).card = 1)
    (s : S ⊆ U) (room : d ≤ S.card) (hh : h ∈ H) : Works H S d h := SubsetRule.one_short sub size single s room hh

/-- Deficiency two already allows failure throughout the indicated dimension and size range. -/
theorem two_short (p : 3 ≤ d) (room : d+2 ≤ U.card) :
    ∃ H h, Sharp U (d+1) H ∧ Saturated U (d+1) H ∧
      H.card + 2 = (small U (d+1)).card ∧ h ∈ H ∧ Fails H U d h := SubsetRule.two_short p room

end Registry
