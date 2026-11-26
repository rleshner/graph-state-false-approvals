module
public import Proof.WitnessRealization
public import Proof.SharpBounds

/-! Sharp false-approval probability under independent retention of player shares. -/
@[expose] public section
namespace WheelSecretSharing.SharpFalseApproval
open Filter FalseApprovals

private theorem limit_le_upper_bound {p a : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (r : ℕ → ℕ) (hlim : Tendsto (fun t => witnessProbability p (r t) t) atTop (nhds a))
    {b : ℝ} (hb : b ∈ upperBounds (massSet p)) : a ≤ b := by
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
  obtain ⟨n, G, hn, he, hmass⟩ := constructed_lower p hp₀ hp₁ t t t (r t) ht
  exact hmass.trans (hb ⟨n, G, hn, he, rfl⟩)

/-- For each retention probability the displayed number is the least upper bound
over finite connected graph states of unrestricted size with one fixed dealer and
a nonempty intersecting circuit family. Relabeling puts the dealer at `none`. -/
theorem sharp_false_approval_probability (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsLUB {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Vertex n)),
      0 < n ∧ eligible G ∧ falseApprovalMass G p = r}
      (if p = 0 ∨ p = 1 then 0 else if p ≤ 1 / 2 then p else 1) := by
  change IsLUB (massSet p) _
  by_cases hz : p = 0
  · subst p
    simpa using sharp_at_zero
  by_cases ho : p = 1
  · subst p
    simpa using sharp_at_one
  rw [ite_eq_right (not_or_intro hz ho)]
  have hp : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hz)
  have hp' : p < 1 := lt_of_le_of_ne hp₁ ho
  by_cases hhalf : p ≤ 1 / 2
  · rw [ite_eq_left hhalf]
    constructor
    · rintro _ ⟨n, G, hn, he, rfl⟩
      exact falseApprovalMass_le_retention hn he hp₀ hhalf
    · exact fun _ hb => limit_le_upper_bound hp₀ hp₁ (fun _ => 0) (single_anchor_limit hp hp') hb
  · rw [ite_eq_right hhalf]
    constructor
    · rintro _ ⟨n, G, _, _, rfl⟩
      exact falseApprovalMass_le_one G hp₀ hp₁
    · exact fun _ hb => limit_le_upper_bound hp₀ hp₁ id (encoded_anchor_limit (lt_of_not_ge hhalf) hp') hb

end WheelSecretSharing.SharpFalseApproval
