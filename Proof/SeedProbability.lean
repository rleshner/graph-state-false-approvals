module

public import Proof.BernoulliWitness
import Mathlib.Tactic.Ring

/-! Exact probabilities of the two witness predicates on the outer graph ports. -/
@[expose] public section

open Finset

namespace WheelSecretSharing.SeedProbability

open WheelSecretSharing.BernoulliWitness
open scoped Classical

abbrev SeedIndex (k : ℕ) := Fin 6 ⊕ (Fin k ⊕ Fin k)

def wheelRule (T : Finset (Fin 6)) : Prop :=
  (0 ∈ T ∧ 1 ∈ T ∧ 2 ∈ T) ∨ (3 ∈ T ∧ 4 ∈ T ∧ 5 ∈ T)

def outerRule (k : ℕ) (T : Finset (SeedIndex k)) : Prop :=
  Sum.inl 0 ∈ T ∧ Sum.inl 1 ∈ T ∧ Sum.inl 2 ∈ T ∧ Sum.inl 3 ∈ T ∧
    ∃ j, Sum.inr (Sum.inl j) ∈ T ∧ Sum.inr (Sum.inr j) ∈ T

noncomputable def law {J : Type*} [Fintype J] (w : J → ℝ) (H : Event J) : ℝ :=
  ∑ T, if H T then (∏ j, if j ∈ T then w j else 1-w j) else 0

theorem law_congr {J : Type*} [Fintype J] (w : J → ℝ) {E H : Event J}
    (h : ∀ T, E T ↔ H T) : law w E = law w H := by
  have : E = H := funext fun T => propext (h T)
  rw [this]

theorem law_const {J : Type*} [Fintype J] (p : ℝ) (E : Event J) :
    law (fun _ => p) E = mass p E := by
  classical
  unfold law mass
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : E T
  · simp only [ht, ite_true, Finset.prod_ite, Finset.prod_const, atom]
    have hy : (univ.filter (fun j : J => j ∈ T)) = T := by ext; simp
    have hn : (univ.filter (fun j : J => j ∉ T)) = Tᶜ := by ext; simp
    rw [hy, hn, Finset.card_compl]
  · simp [ht]

theorem law_union {J : Type*} [Fintype J] (w : J → ℝ) (E H : Event J) :
    law w (fun T => E T ∨ H T) = law w E + law w H - law w (fun T => E T ∧ H T) := by
  classical
  unfold law
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  by_cases he : E T <;> by_cases hh : H T <;> simp [he,hh]

private noncomputable def subsetEquiv (J : Type*) [Fintype J] : (J → Bool) ≃ Finset J where
  toFun f := Finset.univ.filter (fun j => f j)
  invFun s j := decide (j ∈ s)
  left_inv f := by funext j; cases h : f j <;> simp [h]
  right_inv s := by ext; simp

/-- Probability that all of the designated coordinates are marked. -/
theorem law_requires {J : Type*} [Fintype J] (w : J → ℝ) (S : Finset J) :
    law w (fun T => S ⊆ T) = ∏ j ∈ S, w j := by
  classical
  let test (j : J) (b : Bool) : ℝ :=
    if (j ∈ S → b = true) then (if b then w j else 1-w j) else 0
  have localSum (j : J) : (∑ b, test j b) = if j ∈ S then w j else 1 := by
    by_cases h : j ∈ S <;> simp [test, h]
  calc
    _ = ∑ f : J → Bool, ∏ j, test j (f j) := by
      unfold law
      rw [← (subsetEquiv J).sum_comp]
      apply Finset.sum_congr rfl
      intro f _
      have hiff : S ⊆ subsetEquiv J f ↔ ∀ j, j ∈ S → f j = true := by
        simp [subsetEquiv, Finset.subset_iff]
      simp only [test, Finset.prod_ite_zero, Finset.mem_univ, forall_const, hiff]
      by_cases h : ∀ j, j ∈ S → f j = true <;> simp [h,subsetEquiv]
    _ = ∏ j, (if j ∈ S then w j else 1) := by
      rw [← Fintype.prod_sum]
      simp_rw [localSum]
    _ = _ := by
      rw [Finset.prod_ite]
      simp

/-- Disjoint index types have independent marker events, also with unequal rates. -/
theorem law_both {J K : Type*} [Fintype J] [Fintype K] (w : J ⊕ K → ℝ)
    (E : Event J) (H : Event K) :
    law w (both E H) = law (fun i => w (.inl i)) E * law (fun j => w (.inr j)) H := by
  classical
  unfold law
  rw [← Finset.sumEquiv.toEquiv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  change (if both E H (A.disjSum B) then _ else 0) = _
  by_cases he : E A <;> by_cases hh : H B <;> simp [both, he, hh, Fintype.prod_sum_type]

theorem wheel_probability (q u h : ℝ) (w : Fin 6 → ℝ)
    (h0 : w 0 = q) (h1 : w 1 = q) (h2 : w 2 = q)
    (h3 : w 3 = u) (h4 : w 4 = u) (h5 : w 5 = h) :
    law w wheelRule = q^3 + (1-q^3)*u^2*h := by
  let L : Finset (Fin 6) := {0,1,2}
  let R : Finset (Fin 6) := {3,4,5}
  have he : law w wheelRule = law w (fun T => L ⊆ T ∨ R ⊆ T) := by
    apply law_congr
    intro T
    simp [L,R,wheelRule,Finset.insert_subset_iff]
  have hi : law w (fun T => L ⊆ T ∧ R ⊆ T) = law w (fun T => L ∪ R ⊆ T) := by
    apply law_congr
    intro T
    exact Finset.union_subset_iff.symm
  rw [he, law_union, hi, law_requires, law_requires, law_requires]
  have hLR : L ∪ R = {0,1,2,3,4,5} := by decide
  rw [hLR]
  norm_num [L,R,Finset.prod_insert,h0,h1,h2,h3,h4,h5]
  ring

private def pairIndex (k : ℕ) : (Σ _ : Fin k, Bool) ≃ Fin k ⊕ Fin k where
  toFun
    | ⟨j,false⟩ => .inl j
    | ⟨j,true⟩ => .inr j
  invFun
    | .inl j => ⟨j,false⟩
    | .inr j => ⟨j,true⟩
  left_inv := by rintro ⟨j,b | b⟩ <;> rfl
  right_inv := by rintro (j|j) <;> rfl

def paired (k : ℕ) (T : Finset (Fin k ⊕ Fin k)) : Prop :=
  ∃ i, .inl i ∈ T ∧ .inr i ∈ T

theorem paired_mass (k : ℕ) (p : ℝ) :
    mass p (paired k) = 1-(1-p^2)^k := by
  classical
  let E (_ : Fin k) : Event Bool := fun A => A = univ
  rw [← mass_relabel (pairIndex k) p (paired k)]
  have he : mass p (fun A => paired k (A.map (pairIndex k).toEmbedding)) =
      mass p (fun A => (markers E A).Nonempty) := by
    apply mass_congr
    intro A
    constructor
    · rintro ⟨j,hl,hr⟩
      refine ⟨j, mem_markers.mpr ?_⟩
      change blockPart A j = univ
      apply Finset.eq_univ_of_forall
      intro b
      cases b with
      | false =>
        simpa [pairIndex] using (Finset.mem_map_equiv.mp hl)
      | true =>
        simpa [pairIndex] using (Finset.mem_map_equiv.mp hr)
    · rintro ⟨j,hj⟩
      have hfull : blockPart A j = univ := mem_markers.mp hj
      have hm (b : Bool) : Sigma.mk j b ∈ A :=
        mem_blockPart.mp (show b ∈ blockPart A j by rw [hfull]; simp)
      exact ⟨j, Finset.mem_map_equiv.mpr (hm false), Finset.mem_map_equiv.mpr (hm true)⟩
  rw [he, mass_markers_identical p (p^2) E (fun T => T.Nonempty)
    (by intro j; simpa [E] using (mass_full (α := Bool) p)), mass_nonempty]
  simp

theorem outer_probability (k : ℕ) (p a y x : ℝ) (w : SeedIndex k → ℝ)
    (h0 : w (.inl 0) = a) (h1 : w (.inl 1) = y)
    (h2 : w (.inl 2) = x) (h3 : w (.inl 3) = y)
    (ht : ∀ i, w (.inr (.inl i)) = p) (hv : ∀ i, w (.inr (.inr i)) = p) :
    law w (outerRule k) = a * (1-(1-p^2)^k) * y^2 * x := by
  let S : Finset (Fin 6) := {0,1,2,3}
  have hshape : law w (outerRule k) = law w (both (fun B => S ⊆ B) (paired k)) := by
    apply law_congr
    intro T
    simp [both, S, outerRule, paired, Finset.insert_subset_iff, and_assoc]
  rw [hshape, law_both, law_requires]
  have hr : (fun j : Fin k ⊕ Fin k => w (.inr j)) = fun _ => p := by
    funext j; cases j with
    | inl i => exact ht i
    | inr i => exact hv i
  rw [hr, law_const, paired_mass]
  norm_num [S, Finset.prod_insert, h0,h1,h2,h3]
  ring

end WheelSecretSharing.SeedProbability
