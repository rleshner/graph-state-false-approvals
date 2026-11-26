module

public import Proof.FalseApprovalModel
public import Proof.IntersectingMeasure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds and endpoint results directly in the graph model of the Challenge. -/

@[expose] public section
namespace WheelSecretSharing.SharpFalseApproval

variable {n : ℕ} {G : SimpleGraph (Vertex n)}

private theorem dealer_neighbor (hn : 0 < n) (h : G.Connected) :
    ∃ i : Fin n, G.Adj none (some i) := by
  let : Nontrivial (Vertex n) := ⟨none, some ⟨0, hn⟩, by simp⟩
  obtain ⟨_ | i, hi⟩ := h.preconnected.exists_adj_of_nontrivial none
  · exact (G.loopless.irrefl _ hi).elim
  · exact ⟨i, hi⟩

theorem recovers_univ (hn : 0 < n) (h : G.Connected) :
    recovers G Finset.univ := by
  classical
  obtain ⟨i, hi⟩ := dealer_neighbor hn h
  intro a b
  cases a <;> cases b
  · exact ⟨∅, by simp [supported], by simp [label]⟩
  · exact ⟨{some i}, by simp [supported], by simp [label, Finset.filter_singleton, G.adj_symm hi]⟩
  · exact ⟨{none}, by simp [supported], by simp [label, Finset.filter_singleton]⟩
  · exact ⟨{none, some i}, by simp [supported], by simp [label, Finset.filter_insert, Finset.filter_singleton, G.adj_symm hi]⟩

theorem not_approved_empty (hn : 0 < n) (h : G.Connected) :
    ¬ approved G ∅ := by
  classical
  rintro ⟨x, sx, dx, _⟩
  obtain ⟨i, hi⟩ := dealer_neighbor hn h
  have hsub : x ⊆ {none} := by
    intro u hu
    cases u with
    | none => simp
    | some j =>
      have := congrArg Prod.fst (sx j (by simp))
      simp [label, hu] at this
  by_cases hd : none ∈ x
  · have hx : x = {none} := Finset.Subset.antisymm hsub (by simpa using hd)
    have := congrArg Prod.snd (sx i (by simp))
    simp [hx, label, Finset.filter_singleton, hi] at this
  · have hx : x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by
      have : v = none := Finset.mem_singleton.mp (hsub hv)
      exact hd (this ▸ hv))
    simp [hx, label] at dx

theorem approved_univ (n : ℕ) (G : SimpleGraph (Vertex n)) :
    approved G Finset.univ := by
  classical
  refine ⟨{none}, by simp [supported], by simp [label], ?_⟩
  intro v
  cases v <;> simp [label, Finset.filter_singleton]

theorem exists_eligible : ∃ (n : ℕ) (G : SimpleGraph (Vertex n)), 0 < n ∧ eligible G := by
  let G : SimpleGraph (Vertex 1) := ⊤
  have hc : G.Connected := SimpleGraph.connected_top
  refine ⟨1, G, by decide, hc, ⟨Finset.univ, approved_univ _ _⟩, ?_⟩
  have hnonempty (s : Finset (Fin 1)) (hs : approved G s) : 0 ∈ s := by
    have : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h =>
      not_approved_empty (by decide) hc (h ▸ hs))
    obtain ⟨j, hj⟩ := this
    exact Subsingleton.elim j 0 ▸ hj
  exact fun s t hs ht => ⟨0, hnonempty s hs, hnonempty t ht⟩

theorem falseApprovalMass_zero (hn : 0 < n) (h : G.Connected) :
    falseApprovalMass G 0 = 0 := by
  classical
  apply IntersectingMeasure.bernoulli_at_zero
  simp [not_approved_empty hn h]

theorem falseApprovalMass_one (hn : 0 < n) (h : G.Connected) :
    falseApprovalMass G 1 = 0 := by
  classical
  apply IntersectingMeasure.bernoulli_at_one
  simp [recovers_univ hn h]

theorem falseApprovalMass_nonneg (G : SimpleGraph (Vertex n)) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ falseApprovalMass G p := by
  classical
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem falseApprovalMass_le_one (G : SimpleGraph (Vertex n)) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : falseApprovalMass G p ≤ 1 := by
  classical
  exact IntersectingMeasure.bernoulli_mass_le_one _ hp₀ hp₁

theorem falseApprovalMass_le_retention (hn : 0 < n) (hG : eligible G)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1/2) : falseApprovalMass G p ≤ p := by
  classical
  apply IntersectingMeasure.bernoulli_intersecting_le hn _ _ hp₀ hp
  intro A hA B hB
  exact Finset.not_disjoint_iff.mpr (hG.2.2 A B (Finset.mem_filter.mp hA).2.1
    (Finset.mem_filter.mp hB).2.1)

/-- The actual set whose least upper bound appears in the Challenge. -/
def massSet (p : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (G : SimpleGraph (Vertex n)), 0 < n ∧ eligible G ∧ falseApprovalMass G p = r}

/-- Adjoin the full coalition to the false approvals to account for its positive mass. -/
private noncomputable def withFull (G : SimpleGraph (Vertex n)) : Finset (Finset (Fin n)) := by
  classical
  exact insert Finset.univ (Finset.univ.powerset.filter (fun B => approved G B ∧ ¬ recovers G B))

private theorem sum_withFull (hn : 0 < n) (h : G.Connected) (p : ℝ) :
    ∑ B ∈ withFull G, p^B.card * (1-p)^(n-B.card) = p^n + falseApprovalMass G p := by
  classical
  simp [withFull, Finset.sum_insert, recovers_univ hn h, falseApprovalMass]

/-- The full coalition always recovers. Its probability can be deducted from the unit bound. -/
theorem falseApprovalMass_le_one_sub_pow (hn : 0 < n) (h : G.Connected) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : falseApprovalMass G p ≤ 1-p^n := by
  have hm := IntersectingMeasure.bernoulli_mass_le_one (withFull G) hp₀ hp₁
  rw [sum_withFull hn h] at hm
  linarith

/-- At retention at most half, the full coalition also counts toward the intersecting bound. -/
theorem falseApprovalMass_le_retention_sub_pow (hn : 0 < n) (hG : eligible G) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp : p ≤ 1/2) : falseApprovalMass G p ≤ p-p^n := by
  classical
  have appr {B : Finset (Fin n)} (hB : B ∈ withFull G) : approved G B := by
    rcases Finset.mem_insert.mp hB with rfl | h
    · exact approved_univ _ _
    · exact (Finset.mem_filter.mp h).2.1
  have hi : ((withFull G : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting :=
    fun _ hB _ hD => Finset.not_disjoint_iff.mpr (hG.2.2 _ _ (appr hB) (appr hD))
  have hm := IntersectingMeasure.bernoulli_intersecting_le hn (withFull G) hi hp₀ hp
  rw [sum_withFull hn hG.1] at hm
  linarith

/-- At every interior retention probability, no single finite graph attains the sharp value. -/
theorem interior_bound_not_attained {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (if p ≤ 1/2 then p else 1) ∉ massSet p := by
  rintro ⟨n, G, hn, hG, heq⟩
  have hpos : 0 < p^n := pow_pos hp₀ _
  split_ifs at heq with hp
  · have := falseApprovalMass_le_retention_sub_pow hn hG hp₀.le hp
    linarith
  · have := falseApprovalMass_le_one_sub_pow hn hG.1 hp₀.le hp₁.le
    linarith

private theorem endpoint_of_vanishing {p : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Vertex n)), 0 < n → eligible G → falseApprovalMass G p = 0) :
    IsLUB (massSet p) 0 := by
  suffices massSet p = {0} by rw [this]; exact isLUB_singleton
  ext r
  constructor
  · rintro ⟨n, G, hn, he, rfl⟩
    exact h n G hn he
  · rintro (rfl : r = 0)
    obtain ⟨n, G, hn, he⟩ := exists_eligible
    exact ⟨n, G, hn, he, h n G hn he⟩

theorem sharp_at_zero : IsLUB (massSet 0) 0 :=
  endpoint_of_vanishing (fun _ _ hn he => falseApprovalMass_zero hn he.1)

theorem sharp_at_one : IsLUB (massSet 1) 0 :=
  endpoint_of_vanishing (fun _ _ hn he => falseApprovalMass_one hn he.1)

end WheelSecretSharing.SharpFalseApproval
