module

public import Proof.EncodedGraph
public import Proof.FalseApprovalModel
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Connected, intersecting graph blocks and the Pauli labels supported by their outputs. -/
@[expose] public section
namespace WheelSecretSharing.Blocks

open Fusion
open scoped Classical

abbrev Pauli := Bool × Bool
abbrev I : Pauli := (false,false)
abbrev X : Pauli := (true,false)
abbrev Z : Pauli := (false,true)
abbrev Y : Pauli := (true,true)

structure Block (A : Type) where
  graph : SimpleGraph (Option A)
  connected : graph.Connected
  intersecting : Fusion.Intersecting graph none

def Offers {A : Type} (G : SimpleGraph (Option A)) (B : Finset A) (L : Pauli) (clean : Bool) : Prop :=
  ∃ x : Finset (Option A), Fusion.label G x none = L ∧
    (∀ i ∉ B, Fusion.label G x (some i) = I) ∧ (clean = true → Fusion.Clean G x)

theorem offers_identity {A : Type} (G : SimpleGraph (Option A)) (B : Finset A) (clean : Bool) :
    Offers G B I clean := by
  classical
  refine ⟨∅, by simp [Fusion.label], ?_, ?_⟩
  · simp [Fusion.label]
  · intro _ _; simp [Fusion.label]

theorem offers_mono {A : Type} {G : SimpleGraph (Option A)} {B D : Finset A} {L : Pauli}
    {c : Bool} (h : Offers G B L c) (hb : B ⊆ D) : Offers G D L c := by
  obtain ⟨x,hl,hs,hc⟩ := h
  exact ⟨x,hl, fun i hi => hs i (fun h => hi (hb h)),hc⟩

theorem offers_forget {A : Type} {G : SimpleGraph (Option A)} {B : Finset A} {L : Pauli}
    {c : Bool} (h : Offers G B L c) : Offers G B L false := by
  obtain ⟨x,hl,hs,-⟩ := h
  exact ⟨x,hl,hs, by simp⟩

/-- In a complete graph the Z bit is the parity of the other selectors. -/
private theorem complete_label {V : Type} (s : Finset V) (i : V) :
    Fusion.label (⊤ : SimpleGraph V) s i =
      (decide (i ∈ s), decide ((if i ∈ s then s.card-1 else s.card)%2=1)) := by
  classical
  by_cases h : i ∈ s <;> simp [Fusion.label, Finset.filter_ne', h, Finset.card_erase_of_mem]

theorem complete_intersecting {A : Type} [Nonempty A] :
    Fusion.Intersecting (⊤ : SimpleGraph (Option A)) none := by
  classical
  have allNonzero (s : Finset (Option A)) (hc : Fusion.Clean ⊤ s)
      (hd : Fusion.label (⊤ : SimpleGraph (Option A)) s none ≠ I) (i : Option A) :
      Fusion.label (⊤ : SimpleGraph (Option A)) s i ≠ I := by
    intro hz
    obtain ⟨hi,hpar⟩ : i ∉ s ∧ s.card%2=0 := by
      rw [complete_label] at hz
      by_cases h : i ∈ s <;> simp [h,I] at hz
      simp_all
    by_cases dn : none ∈ s
    · have hs : 0 < s.card := Finset.card_pos.mpr ⟨_,dn⟩
      have he : (s.card-1)%2=1 := by omega
      have := hc none
      simp [complete_label, dn, he] at this
    · exact hd (by simp [complete_label, dn, hpar, I])
  intro x y cx cy dx dy
  let i : Option A := some (Classical.choice ‹Nonempty A›)
  exact ⟨i, by simp [i], allNonzero x cx dx i, allNonzero y cy dy i⟩

def complete (A : Type) [Nonempty A] : Block A :=
  ⟨⊤, SimpleGraph.connected_top, complete_intersecting⟩

theorem complete_Y {A : Type} {B : Finset A} (hb : B.Nonempty) : Offers ⊤ B Y false := by
  classical
  obtain ⟨i,hi⟩ := hb
  refine ⟨{none,some i}, by simp [complete_label, Y], ?_, by simp⟩
  intro j hj
  have h : j ≠ i := fun he => hj (he ▸ hi)
  simp [complete_label, h, I]

theorem singleton_all (B : Finset (Fin 1)) (hB : B = Finset.univ) (L : Pauli) :
    Offers ⊤ B L (decide (L ≠ Y)) := by
  classical
  subst B
  obtain ⟨b,c⟩ := L
  cases b <;> cases c
  · exact offers_identity _ _ _
  · refine ⟨{some 0}, by simp [complete_label], by simp, ?_⟩
    intro _ v
    cases v with
    | none => simp [complete_label]
    | some i => have := Subsingleton.elim i 0; subst i; simp [complete_label]
  · refine ⟨{none}, by simp [complete_label], by simp, ?_⟩
    intro _ v
    cases v <;> simp [complete_label]
  · exact complete_Y ⟨0, by simp⟩

end WheelSecretSharing.Blocks
