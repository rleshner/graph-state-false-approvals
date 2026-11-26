module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the wheel readout probability

For a random subset retaining each site with probability q, a wheel level
succeeds directly with probability q³. Otherwise it can use the preceding
level when both complete-graph blocks contain a site. This file starts from
that recurrence and proves its diagonal limit as the depth and block size grow.
-/

@[expose] public section

namespace WheelSecretSharing.FalseApprovals

open Filter Topology

/-- Readout probability for depth s with m sites in each complete-graph block. -/
def readout (q : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => q
  | s + 1 => q ^ 3 + (1 - q ^ 3) * (1 - (1 - q) ^ m) ^ 2 * readout q m s

private theorem readout_mem_unitInterval {q : ℝ} (hq : q ∈ Set.Icc 0 1) (m s : ℕ) :
    readout q m s ∈ Set.Icc 0 1 := by
  obtain ⟨hq0, hq1⟩ := hq
  have hc := pow_le_one₀ hq0 hq1 (n := 3)
  have hb0 : 0 ≤ (1 - q) ^ m := pow_nonneg (sub_nonneg.mpr hq1) _
  have hb1 : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hu : (1 - (1 - q) ^ m) ^ 2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hb1) (by linarith)
  induction s with
  | zero => exact ⟨hq0, hq1⟩
  | succ s ih =>
    obtain ⟨hs0, hs1⟩ := ih
    change 0 ≤ _ ∧ q ^ 3 + (1 - q ^ 3) * (1 - (1 - q) ^ m) ^ 2 * readout q m s ≤ 1
    constructor
    · exact add_nonneg (pow_nonneg hq0 _) (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)) hs0)
    · calc
        _ ≤ q ^ 3 + (1 - q ^ 3) * 1 * 1 := by
          gcongr
        _ = 1 := by ring

/-- Finite-depth failure bound, valid also at q = 0 and q = 1. -/
theorem readout_failure_le {q : ℝ} (hq : q ∈ Set.Icc 0 1) (m s : ℕ) :
    1 - readout q m s ≤ (1 - q ^ 3) ^ s + 2 * (s : ℝ) * (1 - q) ^ m := by
  obtain ⟨hq0, hq1⟩ := hq
  have hc0 : 0 ≤ q ^ 3 := pow_nonneg hq0 _
  have hc1 : q ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1
  have hb0 : 0 ≤ (1 - q) ^ m := pow_nonneg (sub_nonneg.mpr hq1) _
  induction s with
  | zero => simpa [readout] using sub_le_self 1 hq0
  | succ s ih =>
    have hs := readout_mem_unitInterval ⟨hq0, hq1⟩ m s
    have hl : 0 ≤ (1 - q ^ 3) * readout q m s := mul_nonneg (sub_nonneg.mpr hc1) hs.1
    have hh : (1 - q ^ 3) * readout q m s ≤ 1 :=
      (mul_le_of_le_one_left hs.1 (sub_le_self 1 hc0)).trans hs.2
    have hsq : 1 - (1 - (1 - q) ^ m) ^ 2 ≤ 2 * (1 - q) ^ m := by
      nlinarith [sq_nonneg ((1 - q) ^ m)]
    have hlocal : (1 - q ^ 3) * readout q m s * (1 - (1 - (1 - q) ^ m) ^ 2) ≤
        2 * (1 - q) ^ m := calc
      _ ≤ (1 - q ^ 3) * readout q m s * (2 * (1 - q) ^ m) := mul_le_mul_of_nonneg_left hsq hl
      _ ≤ 1 * (2 * (1 - q) ^ m) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := one_mul _
    have hiter := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hc1)
    have hdiscount : (1 - q ^ 3) * (2 * (s : ℝ) * (1 - q) ^ m) ≤ 2 * (s : ℝ) * (1 - q) ^ m :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    rw [readout, pow_succ (1 - q ^ 3) s, Nat.cast_succ]
    linarith only [hlocal, hiter, hdiscount]

/-- When the block size equals the wheel depth, every fixed positive
interior sampling probability suffices for the readout to tend to one. -/
theorem readout_tendsto_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun t : ℕ => readout q t t) atTop (𝓝 1) := by
  have hq3 : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq3.le)
    (sub_lt_self 1 (pow_pos hq0 3))
  have hb := tendsto_self_mul_const_pow_of_lt_one (show 0 ≤ 1-q by linarith)
    (show 1-q < 1 by linarith)
  have hsum : Tendsto (fun t : ℕ => (1 - q ^ 3) ^ t + 2 * (t : ℝ) * (1 - q) ^ t)
      atTop (𝓝 0) := by
    simpa [mul_assoc] using ha.add (hb.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun _ : ℕ => (1 : ℝ))
    (g := fun t : ℕ => 1 - ((1 - q ^ 3) ^ t + 2 * (t : ℝ) * (1 - q) ^ t))
  · simpa using tendsto_const_nhds.sub hsum
  · exact tendsto_const_nhds
  · intro t
    linarith only [readout_failure_le ⟨hq0.le, hq1.le⟩ t t]
  · exact fun t => (readout_mem_unitInterval ⟨hq0.le, hq1.le⟩ t t).2

end WheelSecretSharing.FalseApprovals
