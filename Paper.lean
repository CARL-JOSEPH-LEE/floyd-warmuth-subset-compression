module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Lift
public import Paper.Repair
public import Paper.Sizes

@[expose] public section
/-! Extremal cases for the printed decoder. See also SubsetRule.six_sites,
SubsetRule.optimal_table, SubsetRule.two_short and GapFaces.recover_sample. -/

namespace SubsetRule

open Finset GapFaces

theorem maximum_success {X : Type} [DecidableEq X] {U S h : Finset X}
    {H : Finset (Finset X)} {d : ℕ} (m : MaximalSize U (d+1) H)
    (s : S ⊆ U) (room : d ≤ S.card) (hh : h ∈ H) : Works H S d h :=
  one_short m.1.1 (by rw [m.2]; omega) m.sharp.2.2.1 s room hh

/-- On the very row defeating the printed rule, *every* fixed selection of
one gap per face permits recovery, possibly with a different key. -/
theorem separation {d : ℕ} (p : 5 ≤ d) :
    ∃ (U : Finset ℕ) (H : Finset (Finset ℕ)) (h : Finset ℕ),
      U.card = d+2 ∧ Low U (d+1) H ∧ Saturated U (d+1) H ∧
      H.card + 1 = (small U (d+1)).card ∧ h ∈ H ∧ ¬ Works H U d h ∧
      (∃ m, Chosen U (d+1) H m) ∧
      ∀ m, Chosen U (d+1) H m → Recovers U d m h := by
  obtain ⟨U,H,h,_,n,lo,sat,c,hh,_,_,_,_,fail⟩ := fallback_failure p
  refine ⟨U,H,h,n,lo,sat,c,hh,fails_iff.mp fail,?_,fun m hm => ?_⟩
  · have ex (T) (t : T ⊆ U) (r : T.card = d+1) : ∃ v, v ∈ gaps H T :=
      lo.2 T t r
    choose! m e using ex
    exact ⟨m,e⟩
  · exact recover_sample hm lo.1 c.ge Subset.rfl (by omega) (hm.fits hh)

/-- The two terms in the deletion identity are individually nonnegative. -/
theorem deficiency_split {X : Type} [DecidableEq X] {V : Finset X}
    {i : X} {d : ℕ} {H : Finset (Finset X)} (fresh : i ∉ V)
    (lo : Low (insert i V) (d+1) H) :
    (small (insert i V) (d+1)).card - H.card =
      ((small V (d+1)).card - (project V H).card) +
      ((small V d).card - (twin i V H).card) := by
  have p := (lo.project (subset_insert i V)).sauer
  have t := (Low.twin fresh lo).sauer
  rw [small_card fresh,split_card fresh lo.1]
  omega

end SubsetRule
