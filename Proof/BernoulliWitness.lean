module

public import Proof.IntersectingMeasure
public import Proof.ReadoutLimit
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Probabilities of witness events on disjoint groups of players

An event is an ordinary predicate on the subset of surviving players.
The universe of a sum type represents disjoint blocks. This file builds the
wheel's recursive readout event directly from tests on its physical players.
-/

@[expose] public section
open Finset

namespace WheelSecretSharing.BernoulliWitness

abbrev Event (α : Type*) := Finset α → Prop

noncomputable def atom {α : Type*} [Fintype α] (p : ℝ) (A : Finset α) :=
  p^A.card * (1-p)^(Fintype.card α-A.card)

noncomputable def mass {α : Type*} [Fintype α] (p : ℝ) (E : Event α) : ℝ := by
  classical
  exact ∑ A, if E A then atom p A else 0

def both {α β : Type*} (E : Event α) (H : Event β) : Event (α ⊕ β) :=
  fun B => E B.toLeft ∧ H B.toRight

def either {α β : Type*} (E : Event α) (H : Event β) : Event (α ⊕ β) :=
  fun B => E B.toLeft ∨ H B.toRight

theorem mass_congr {α : Type*} [Fintype α] {E H : Event α} (p : ℝ)
    (h : ∀ B, E B ↔ H B) : mass p E = mass p H := by
  have : E = H := funext fun B => propext (h B)
  rw [this]

theorem mass_relabel {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : ℝ) (H : Event β) :
    mass p (fun B => H (B.map e.toEmbedding)) = mass p H := by
  classical
  unfold mass
  apply Fintype.sum_equiv e.finsetCongr
  intro B
  change (if H (B.map e.toEmbedding) then atom p B else 0) =
    (if H (B.map e.toEmbedding) then atom p (B.map e.toEmbedding) else 0)
  simp [atom, Fintype.card_congr e]

theorem mass_true (α : Type*) [Fintype α] (p : ℝ) :
    mass p (fun _ : Finset α => True) = 1 := by
  have h := mass_relabel (Fintype.equivFin α) p (fun _ : Finset (Fin (Fintype.card α)) => True)
  change mass p (fun _ : Finset α => True) = _ at h
  rw [h]
  simpa [mass, atom] using IntersectingMeasure.bernoulli_mass_univ (Fintype.card α) p

theorem mass_not {α : Type*} [Fintype α] (p : ℝ) (E : Event α) :
    mass p (fun B => ¬ E B) = 1 - mass p E := by
  classical
  apply eq_sub_of_add_eq
  rw [← mass_true α p]
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : E A <;> simp [h]

theorem atom_disjSum {α β : Type*} [Fintype α] [Fintype β] (p : ℝ)
    (A : Finset α) (B : Finset β) : atom p (A.disjSum B) = atom p A * atom p B := by
  have hA := A.card_le_univ
  have hB := B.card_le_univ
  have he : Fintype.card α + Fintype.card β - (A.card + B.card) =
      (Fintype.card α - A.card) + (Fintype.card β - B.card) := by omega
  simp only [atom, Finset.card_disjSum, Fintype.card_sum, he, pow_add]
  ring

theorem mass_both {α β : Type*} [Fintype α] [Fintype β] (p : ℝ) (E : Event α) (H : Event β) :
    mass p (both E H) = mass p E * mass p H := by
  classical
  unfold mass
  rw [← Finset.sumEquiv.toEquiv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  change (if both E H (A.disjSum B) then atom p (A.disjSum B) else 0) = _
  by_cases ha : E A <;> by_cases hb : H B <;> simp [both, ha, hb, atom_disjSum]

theorem mass_either {α β : Type*} [Fintype α] [Fintype β] (p : ℝ) (E : Event α) (H : Event β) :
    mass p (either E H) = mass p E + (1 - mass p E) * mass p H := by
  classical
  have hc : mass p (either E H) =
      mass p (fun B => ¬ both (fun A => ¬E A) (fun A => ¬H A) B) := by
    apply mass_congr
    intro B
    by_cases h : E B.toLeft <;> simp [either, both, h]
  rw [hc, mass_not, mass_both, mass_not, mass_not]
  ring

theorem mass_full {α : Type*} [Fintype α] (p : ℝ) :
    mass p (fun B : Finset α => B = univ) = p^(Fintype.card α) := by
  classical
  unfold mass
  rw [Fintype.sum_eq_single univ (fun B hb => by simp [hb])]
  simp [atom]

theorem mass_empty {α : Type*} [Fintype α] (p : ℝ) :
    mass p (fun B : Finset α => B = ∅) = (1-p)^(Fintype.card α) := by
  classical
  unfold mass
  rw [Fintype.sum_eq_single ∅ (fun B hb => by simp [hb])]
  simp [atom]

theorem mass_nonempty {α : Type*} [Fintype α] (p : ℝ) :
    mass p (fun B : Finset α => B.Nonempty) = 1 - (1-p)^(Fintype.card α) := by
  rw [mass_congr p (E := fun B : Finset α => B.Nonempty)
    (H := fun B => ¬ B = ∅) (fun _ => Finset.nonempty_iff_ne_empty), mass_not, mass_empty]

/-- Flip retained and erased players without changing the physical labeling. -/
theorem mass_erased {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (E : Event α) :
    mass p (fun A => E Aᶜ) = mass (1-p) E := by
  classical
  unfold mass
  apply Fintype.sum_equiv (⟨compl, compl, compl_involutive, compl_involutive⟩ : Finset α ≃ Finset α)
  intro A
  change (if E Aᶜ then atom p A else 0) = (if E Aᶜ then atom (1-p) Aᶜ else 0)
  simp [atom, Finset.card_compl, Nat.sub_sub_self A.card_le_univ, mul_comm]

section IndependentBlocks

open scoped Classical

variable {J : Type*} [Fintype J] {β : J → Type*} [∀ j, Fintype (β j)]

/-- Physical players in block j that belong to A. -/
noncomputable def blockPart (A : Finset (Sigma β)) (j : J) : Finset (β j) := by
  classical
  exact univ.filter (fun x => Sigma.mk j x ∈ A)

noncomputable def blockEquiv : (∀ j, Finset (β j)) ≃ Finset (Sigma β) where
  toFun := univ.sigma
  invFun := blockPart
  left_inv f := by
    funext j
    ext x
    simp [blockPart]
  right_inv A := by
    ext ⟨j,x⟩
    simp [blockPart]

private theorem atom_blocks (p : ℝ) (f : ∀ j, Finset (β j)) :
    atom p (univ.sigma f) = ∏ j, atom p (f j) := by
  simp only [atom, Finset.card_sigma, Fintype.card_sigma, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_tsub_distrib _ (fun j _ => (f j).card_le_univ)]

/-- Label j is marked exactly when its local block event occurs. -/
noncomputable def markers (E : ∀ j, Event (β j)) (A : Finset (Sigma β)) : Finset J := by
  classical
  exact univ.filter (fun j => E j (blockPart A j))

@[simp] theorem mem_markers {E : ∀ j, Event (β j)} {A : Finset (Sigma β)} {j : J} :
    j ∈ markers E A ↔ E j (blockPart A j) := by
  classical
  simp [markers]

omit [Fintype J] in
@[simp] theorem mem_blockPart {j : J} {x : β j} {A : Finset (Sigma β)} :
    x ∈ blockPart A j ↔ Sigma.mk j x ∈ A := by
  classical
  simp [blockPart]

private theorem markers_eq {E : ∀ j, Event (β j)} {T : Finset J} {A : Finset (Sigma β)} :
    markers E A = T ↔ ∀ j, E j (blockPart A j) ↔ j ∈ T := by
  classical
  simp only [Finset.ext_iff, markers, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A pattern of block indicators has the product probability of the specified outcomes. -/
theorem mass_pattern (p : ℝ) (E : ∀ j, Event (β j)) (T : Finset J) :
    mass p (fun A => markers E A = T) =
      ∏ j, if j ∈ T then mass p (E j) else 1 - mass p (E j) := by
  classical
  let indicator (j : J) (B : Finset (β j)) :=
    if (E j B ↔ j ∈ T) then atom p B else 0
  have localMass (j : J) : (∑ B, indicator j B) =
      if j ∈ T then mass p (E j) else 1 - mass p (E j) := by
    by_cases hj : j ∈ T
    · simp [indicator, hj, mass]
    · rw [ite_eq_right hj, ← mass_not]
      unfold mass
      apply Finset.sum_congr rfl
      intro B _
      by_cases he : E j B <;> simp [he, hj, indicator]
  simp_rw [←localMass]
  rw [Fintype.prod_sum]
  unfold mass
  rw [← (blockEquiv (β := β)).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  have hmatch : markers E (blockEquiv f) = T ↔ ∀ j, E j (f j) ↔ j ∈ T := by
    rw [markers_eq, show blockPart (blockEquiv f) = f from blockEquiv.left_inv f]
  simp only [indicator, Finset.prod_ite_zero, Finset.mem_univ, forall_const, hmatch]
  by_cases h : ∀ j, E j (f j) ↔ j ∈ T <;> simp [h, blockEquiv, atom_blocks]

private theorem mass_map_fibers {α γ : Type*} [Fintype α] [Fintype γ] (p : ℝ)
    (f : Finset α → Finset γ) (H : Event γ) :
    mass p (fun B => H (f B)) =
      ∑ T, if H T then mass p (fun A => f A = T) else 0 := by
  classical
  unfold mass
  calc
    _ = ∑ A, ∑ T, if f A = T then (if H T then atom p A else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Fintype.sum_ite_eq]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      by_cases ht : H T
      · simp only [ht, ite_true]
        apply Finset.sum_congr rfl
        intro A _
        by_cases ha : f A = T <;> simp [ha]
      · simp [ht]

/-- Exact independent-block substitution for any event on the marked blocks. -/
theorem mass_markers (p : ℝ) (E : ∀ j, Event (β j)) (H : Event J) :
    mass p (fun A => H (markers E A)) =
      ∑ T, if H T then (∏ j, if j ∈ T then mass p (E j) else 1 - mass p (E j)) else 0 := by
  classical
  rw [mass_map_fibers]
  simp_rw [mass_pattern]

/-- Identically distributed block markers reduce to ordinary homogeneous retention. -/
theorem mass_markers_identical (p a : ℝ) (E : ∀ j, Event (β j)) (H : Event J)
    (h : ∀ j, mass p (E j) = a) :
    mass p (fun A => H (markers E A)) = mass a H := by
  classical
  rw [mass_markers]
  simp_rw [h]
  unfold mass
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : H T
  · simp only [ht, ite_true, atom, Finset.prod_ite, Finset.prod_const]
    have hy : (univ.filter (fun j : J => j ∈ T)) = T := by ext; simp
    have hn : (univ.filter (fun j : J => j ∉ T)) = Tᶜ := by ext; simp
    rw [hy, hn, Finset.card_compl]
  · simp [ht]

end IndependentBlocks

def ReadoutSites (m : ℕ) : ℕ → Type
  | 0 => Fin 1
  | s + 1 => Fin 3 ⊕ (Fin m ⊕ (Fin m ⊕ ReadoutSites m s))

instance (m s : ℕ) : Fintype (ReadoutSites m s) := by
  induction s with
  | zero => exact inferInstanceAs (Fintype (Fin 1))
  | succ s ih =>
    change Fintype (Fin 3 ⊕ (Fin m ⊕ (Fin m ⊕ ReadoutSites m s)))
    letI := ih
    infer_instance

def readoutEvent (m : ℕ) : (s : ℕ) → Event (ReadoutSites m s)
  | 0 => fun B : Finset (Fin 1) => B = univ
  | s + 1 => either (fun B : Finset (Fin 3) => B = univ)
      (both (fun B : Finset (Fin m) => B.Nonempty)
        (both (fun B : Finset (Fin m) => B.Nonempty) (readoutEvent m s)))

/-- The wheel readout recurrence is the unconditional mass of its physical witness event. -/
theorem mass_readout (q : ℝ) (m s : ℕ) :
    mass q (readoutEvent m s) = FalseApprovals.readout q m s := by
  induction s with
  | zero =>
    change mass q (fun B : Finset (Fin 1) => B = univ) = q
    rw [mass_full]; simp
  | succ s ih =>
    change mass q (either _ (both _ (both _ (readoutEvent m s)))) = _
    rw [mass_either, mass_full, mass_both, mass_both, mass_nonempty, ih]
    simp only [Fintype.card_fin, FalseApprovals.readout]
    ring

end WheelSecretSharing.BernoulliWitness
