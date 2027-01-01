module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.SampleCompression.MissingWordDefect

@[expose] public section

/-! The labeled decoder in Floyd and Warmuth, §7.2. On a retained site
the rule copies its label. We model the queries outside the key. -/

namespace SubsetRule

open Finset GapFaces

variable {X : Type} [DecidableEq X] {U S I T w h : Finset X}
  {H : Finset (Finset X)} {z : X} {d k : ℕ}

def Full (H : Finset (Finset X)) (T : Finset X) (z : X) (b : Prop) : Prop :=
  ∀ v ⊆ T, (z ∈ v ↔ b) → ∃ r ∈ H, T ∩ r = v

/-- Full one-layer or missing zero-extension. -/
abbrev One (H : Finset (Finset X)) (I h : Finset X) (z : X) : Prop :=
  (∀ v ∈ gaps H (insert z I), z ∉ v) ∨ I ∩ h ∈ gaps H (insert z I)

/-- When neither layer is full, return one only if the labels force it. -/
theorem printed_rule (hz : z ∉ I) (hh : h ∈ H) :
    One H I h z ↔ Full H (insert z I) z True ∨
      (¬ Full H (insert z I) z True ∧ ¬ Full H (insert z I) z False ∧
       (∃ r ∈ H, insert z I ∩ r = insert z (I ∩ h)) ∧
       ¬ ∃ r ∈ H, insert z I ∩ r = I ∩ h) := by
  have f : (∀ v ∈ gaps H (insert z I), z ∉ v) ↔ Full H (insert z I) z True := by
    constructor
    · intro a v sub bit
      exact (no_gap sub).mp (fun g => a v g (bit.mpr trivial))
    · intro a v g b
      exact (no_gap (gap_iff.mp g).1).mpr (a v (gap_iff.mp g).1 (iff_true_intro b)) g
  have sub : I ∩ h ⊆ insert z I := inter_subset_left.trans (subset_insert z I)
  unfold One
  rw [f]
  refine ⟨?_, fun e => e.imp_right fun a => by
    by_contra ng
    exact a.2.2.2 ((no_gap sub).mp ng)⟩
  rintro (a|g)
  · exact Or.inl a
  by_cases p : Full H (insert z I) z True
  · exact Or.inl p
  have none := (gap_iff.mp g).2
  have nz : z ∉ I ∩ h := fun x => hz (mem_inter.mp x).1
  have b : z ∈ h := by
    by_contra n
    exact none h hh (insert_inter_of_notMem n)
  refine Or.inr ⟨p, ?_, ⟨h,hh,insert_inter_of_mem b⟩, ?_⟩
  · intro zero
    obtain ⟨r,hr,e⟩ := zero (I ∩ h) sub (iff_false_intro nz)
    exact none r hr e
  · rintro ⟨r,hr,e⟩
    exact none r hr e

theorem singleton_rule (hz : z ∉ I) (g : gaps H (insert z I) = {w}) :
    One H I h z ↔ z ∉ w := by
  simp only [One, g, mem_singleton, forall_eq]
  exact or_iff_left_of_imp fun e => e ▸ (show z ∉ I ∩ h from fun a => hz (mem_inter.mp a).1)

def Works (H : Finset (Finset X)) (S : Finset X) (d : ℕ) (h : Finset X) : Prop :=
  ∃ I ⊆ S, I.card = d ∧ ∀ z ∈ S, z ∉ I → (One H I h z ↔ z ∈ h)

def Fails (H : Finset (Finset X)) (S : Finset X) (d : ℕ) (h : Finset X) : Prop :=
  ∀ I ⊆ S, I.card = d → ∃ z ∈ S, z ∉ I ∧ ¬ (One H I h z ↔ z ∈ h)

theorem fails_iff : Fails H S d h ↔ ¬ Works H S d h := by
  simp [Fails, Works]

def Saturated (U : Finset X) (k : ℕ) (H : Finset (Finset X)) : Prop :=
  ∀ a ⊆ U, a ∉ H → ∃ T ⊆ U, T.card = k ∧ gaps (insert a H) T = ∅

theorem fill_gap {a : Finset X} (g : gaps H T = {T ∩ a}) :
    gaps (insert a H) T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  have mem := gap_anti (subset_insert a H) hv
  rw [g, mem_singleton] at mem
  exact (gap_iff.mp hv).2 a (mem_insert_self a H) mem.symm

theorem saturated (sh : Sharp U k H) : Saturated U k H := by
  intro a s m
  obtain ⟨T,t,n,g⟩ := sh.2.2.2 a s m
  obtain ⟨v,e⟩ := card_eq_one.mp (sh.2.2.1 T t n)
  rw [e, mem_singleton] at g
  exact ⟨T,t,n,fill_gap (by rw [g,e])⟩

theorem one_short (sub : H ⊆ U.powerset)
    (size : (small U (d+1)).card ≤ H.card + 1)
    (single : ∀ T ⊆ U, T.card = d+1 → (gaps H T).card = 1)
    (s : S ⊆ U) (room : d ≤ S.card) (hh : h ∈ H) : Works H S d h := by
  classical
  have ex (T : Finset X) (a : T ⊆ U) (b : T.card = d+1) :
      ∃ v, gaps H T = {v} := card_eq_one.mp (single T a b)
  choose! m g using ex
  have f : Chosen U (d+1) H m := fun T a b => by rw [g T a b]; simp
  have fits : Fits S (d+1) m h := fun T a b => f.fits hh T (a.trans s) b
  obtain ⟨I,t,n,r⟩ := recover_sample f sub size s room fits
  refine ⟨I,t,n,fun z zs hz => ?_⟩
  rw [singleton_rule hz (g _ ((insert_subset zs t).trans s)
    (by rw [card_insert_of_notMem hz,n])), r z zs hz, not_not]

theorem bad_fails (sh : Sharp U (d+1) H) (bad : Bad U (d+1) H h) :
    Fails H U d h := by
  intro I t n
  obtain ⟨z,zs,hz,w,m,b⟩ := bad I t (congrArg Nat.succ n)
  obtain ⟨v,g⟩ := card_eq_one.mp (sh.2.2.1 _ (insert_subset zs t)
    (by rw [card_insert_of_notMem hz,n]))
  rw [g, mem_singleton] at m
  subst v
  refine ⟨z,zs,hz,?_⟩
  rw [singleton_rule hz g, b]
  tauto

theorem two_short (p : 3 ≤ d) (room : d+2 ≤ U.card) :
    ∃ H h, Sharp U (d+1) H ∧ Saturated U (d+1) H ∧
      H.card + 2 = (small U (d+1)).card ∧ h ∈ H ∧ Fails H U d h := by
  obtain ⟨H,h,_,sh,n,t,bad,_⟩ := exists_seed p room
  exact ⟨H,h,sh,saturated sh,n,t,bad_fails sh bad⟩

end SubsetRule
