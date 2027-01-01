module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Fallback

@[expose] public section

namespace SubsetRule

open Finset GapFaces

variable {U E a h T : Finset ℕ} {i d : ℕ} {H : Finset (Finset ℕ)}

theorem punctured (n : U.card = d+2) (ha : a ⊆ U) :
    MaximalSize U (d+2) (U.powerset.erase a) := by
  refine ⟨⟨erase_subset _ _,?_⟩,?_⟩
  · intro J j c
    have eq : J = U := eq_of_subset_of_card_le j (by omega)
    subst J
    refine ⟨a,gap_iff.mpr ⟨ha,?_⟩⟩
    intro r m
    rw [inter_eq_right.mpr (mem_powerset.mp (mem_erase.mp m).2)]
    exact (mem_erase.mp m).1
  · rw [small_of_eq n,card_erase_of_mem (mem_powerset.mpr ha),
      card_erase_of_mem (mem_powerset.mpr (Subset.rfl : U ⊆ U))]

theorem inject_gaps (hi : i ∉ U) (s : T ⊆ U) :
    Set.InjOn (insert i : Finset ℕ → Finset ℕ) (gaps H T : Set (Finset ℕ)) := by
  intro v hv w hw eq
  have r := congrArg (fun t : Finset ℕ => t.erase i) eq
  simpa [away hi ((gap_iff.mp hv).1.trans s),away hi ((gap_iff.mp hw).1.trans s)] using r

/-- Lift an exceptional face without creating a second one. -/
theorem lift_witness (b : Witness U d H h a E) (hi : i ∉ U) :
    Witness (insert i U) (d+1) (layers i (U.powerset.erase a) H)
      (insert i h) a (insert i E) := by
  obtain ⟨n,sub,c,hh,sa,na,se,ce,lo,counts,sat,fail⟩ := b
  let A := U.powerset.erase a
  have ma : MaximalSize U (d+2) A := punctured n sa
  have sh := ma.sharp
  have incl : H ⊆ A := by
    intro r m
    exact mem_erase.mpr ⟨fun eq => na (eq ▸ m),sub m⟩
  have new (T : Finset ℕ) (t : T ⊆ U) (ct : T.card ≤ d+1) :
      gaps (layers i A H) (insert i T) = (gaps H T).image (insert i) :=
    gap_layers_new hi sh.1 t (sh.2.1 T t (by omega))
  refine ⟨by rw [card_insert_of_notMem hi,n], layer_sub sh.1 sub, ?_,
    mem_layers.mpr (.inr ⟨h,hh,rfl⟩), sa.trans (subset_insert ..), ?_,
    insert_subset_insert _ se, by rw [card_insert_of_notMem (away hi se),ce], ?_,?_,?_,?_⟩
  · rw [layer_card hi sh.1 sub,small_card hi,ma.2,add_assoc,c]
  · intro m
    rcases mem_layers.mp m with m | ⟨r,_,e⟩
    · exact notMem_erase _ _ m
    · exact away hi sa (e ▸ mem_insert_self i r)
  · intro S s u
    rcases split_row s with t | ⟨J,t,rfl⟩
    · rw [gap_layers_old hi incl t,sh.2.1 S t (by omega)]
    · rw [card_insert_of_notMem (away hi t)] at u
      rw [new J t (by omega),lo J t (by omega),image_empty]
  · intro S s u
    rcases split_row s with t | ⟨J,t,rfl⟩
    · have ne : S ≠ insert i E := fun e => away hi t (e.symm ▸ mem_insert_self i E)
      rw [gap_layers_old hi incl t,sh.2.2.1 S t u,ite_eq_right ne]
    · rw [card_insert_of_notMem (away hi t)] at u
      have eq : insert i J = insert i E ↔ J = E := by
        refine ⟨fun e => ?_, congrArg (insert i)⟩
        have q := congrArg (fun t : Finset ℕ => t.erase i) e
        simpa [away hi t,away hi se] using q
      rw [new J t (by omega),card_image_iff.mpr (inject_gaps hi t),counts J t (by omega)]
      simp only [eq]
  · intro r s out
    rcases split_row s with t | ⟨v,t,rfl⟩
    · obtain ⟨J,j,m,g⟩ := sh.2.2.2 r t (fun u => out (mem_layers.mpr (.inl u)))
      obtain ⟨w,e⟩ := card_eq_one.mp (sh.2.2.1 J j m)
      rw [e,mem_singleton] at g
      exact ⟨J,j.trans (subset_insert ..),m,by rw [gap_layers_old hi incl j,e,g]⟩
    · obtain ⟨J,j,m,g⟩ := sat v t (fun u => out (mem_layers.mpr (.inr ⟨v,u,rfl⟩)))
      exact ⟨insert i J,insert_subset_insert i j,by rw [card_insert_of_notMem (away hi j),m],
        by rw [new J j m.le,g,image_singleton,inter_both]⟩
  · intro I t m
    rcases split_row t with s | ⟨J,s,rfl⟩
    · refine ⟨i,mem_insert_self ..,away hi s,fun eq => ?_⟩
      have o := eq.mpr (mem_insert_self i h)
      obtain ⟨v,hv⟩ : (gaps H I).Nonempty :=
        card_pos.mp (by rw [counts I s m]; split <;> decide)
      unfold One at o
      rw [new I s m.le] at o
      rcases o with f | f
      · exact f _ (mem_image_of_mem _ hv) (mem_insert_self ..)
      · obtain ⟨w,_,e⟩ := mem_image.mp f
        exact away hi s (mem_inter.mp (e ▸ mem_insert_self i w)).1
    · rw [card_insert_of_notMem (away hi s)] at m
      obtain ⟨z,zu,zj,bad⟩ := fail J s (by omega)
      have zi : z ≠ i := fun e => hi (e ▸ zu)
      refine ⟨z,mem_insert_of_mem zu,by simp [zi,zj],fun eq => bad ?_⟩
      have lifted : One (layers i A H) (insert i J) (insert i h) z ↔ One H J h z := by
        have tj := insert_subset zu s
        unfold One
        rw [insert_comm z i, new _ tj (by rw [card_insert_of_notMem zj];omega),inter_both]
        simp only [forall_mem_image,mem_insert,zi,false_or]
        apply or_congr Iff.rfl
        constructor
        · intro f
          obtain ⟨w,hw,e⟩ := mem_image.mp f
          have r := congrArg (fun t : Finset ℕ => t.erase i) e
          have nw := away hi ((gap_iff.mp hw).1.trans tj)
          have nj : i ∉ J ∩ h := fun u => away hi s (mem_inter.mp u).1
          have q : w = J ∩ h := by simpa [nw,nj] using r
          exact q ▸ hw
        · exact fun u => mem_image_of_mem _ u
      rw [← lifted,eq,mem_insert]
      simp [zi]

theorem all_witnesses (p : 5 ≤ d) :
    ∃ H h a E, Witness (range (d+2)) d H h a E := by
  induction d, p using Nat.le_induction with
  | base => exact ⟨_,_,_,_,seven_sites⟩
  | succ d _ ih =>
    obtain ⟨A,r,s,V,b⟩ := ih
    rw [show d+1+2 = d+2+1 by omega,range_add_one]
    exact ⟨_,_,_,_,lift_witness b (notMem_range_self)⟩

theorem fallback_failure (p : 5 ≤ d) :
    ∃ (U : Finset ℕ) (H : Finset (Finset ℕ)) (h E : Finset ℕ), U.card = d+2 ∧ Low U (d+1) H ∧ Saturated U (d+1) H ∧
      H.card + 1 = (small U (d+1)).card ∧ h ∈ H ∧ E ⊆ U ∧ E.card = d+1 ∧
      (∀ T ⊆ U, T.card ≤ d → gaps H T = ∅) ∧
      (∀ T ⊆ U, T.card = d+1 → (gaps H T).card = if T = E then 2 else 1) ∧
      Fails H U d h := by
  obtain ⟨H,h,a,E,n,sub,c,hh,_,_,se,ce,lo,g,sat,fail⟩ := all_witnesses p
  refine ⟨_,H,h,E,n,⟨sub,fun T t m => card_pos.mp ?_⟩,?_,c,hh,se,ce,lo,g,fail⟩
  · rw [g T t m]
    split <;> decide
  · intro r s m
    obtain ⟨T,t,q,b⟩ := sat r s m
    exact ⟨T,t,q,fill_gap b⟩

end SubsetRule
