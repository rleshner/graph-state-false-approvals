module

public import Proof.ReadoutLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent-retention probability of the witnesses in the false-approval construction. -/

@[expose] public section
namespace WheelSecretSharing.FalseApprovals
open Filter Topology

/-- Probability that the surviving Steane shares contain a Fano line. -/
def steane (p : ℝ) : ℝ :=
  7*p^3*(1-p)^4 + 28*p^4*(1-p)^3 + 21*p^5*(1-p)^2 + 7*p^6*(1-p) + p^7

theorem steane_compl (p : ℝ) : steane (1-p) = 1 - steane p := by unfold steane; ring

private theorem steane_mem {p : ℝ} (hp : p ∈ Set.Icc 0 1) : steane p ∈ Set.Icc 0 1 := by
  obtain ⟨hp0,hp1⟩ := hp
  have pos (x : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ 1-x) : 0 ≤ steane x := by
    unfold steane; positivity
  exact ⟨pos p hp0 (sub_nonneg.mpr hp1), by
    have := pos (1-p) (sub_nonneg.mpr hp1) (by linarith)
    rw [steane_compl] at this
    linarith⟩

/-- On the upper half-interval the gap from the identity has a useful uniform lower bound. -/
private theorem steane_gap {p : ℝ} (hp0 : 1/2 ≤ p) (hp1 : p ≤ 1) :
    p*(1-p)*(2*p-1) ≤ steane p-p := by
  have h : steane p-p = p*(1-p)*(2*p-1)*(1 + 3*p*(1-p) + 3*p^2*(1-p)^2) := by
    unfold steane; ring
  rw [h]
  have hpos : 0 ≤ p := by linarith
  have hq := sub_nonneg.mpr hp1
  have htwo : 0 ≤ 2*p-1 := by linarith
  have hf : 1 ≤ 1 + 3*p*(1-p) + 3*p^2*(1-p)^2 := by
    have a := mul_nonneg hpos hq
    have b := mul_nonneg (sq_nonneg p) (sq_nonneg (1-p))
    linarith only [a, b]
  exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hpos hq) htwo) hf

def anchor (p : ℝ) : ℕ → ℝ
  | 0 => p
  | r + 1 => steane (anchor p r)

private theorem anchor_bounds {p : ℝ} (hp : 1/2 < p) (hp1 : p ≤ 1) (r : ℕ) :
    p ≤ anchor p r ∧ anchor p r ≤ 1 := by
  induction r with
  | zero => exact ⟨le_rfl,hp1⟩
  | succ r ih =>
    have hpos : 0 ≤ anchor p r := by linarith [ih.1]
    have hq := sub_nonneg.mpr ih.2
    have htwo : 0 ≤ 2*anchor p r - 1 := by linarith [ih.1]
    have hg := steane_gap (p := anchor p r) (by linarith [ih.1]) ih.2
    have hgap := mul_nonneg (mul_nonneg hpos hq) htwo
    exact ⟨by change p ≤ steane (anchor p r); linarith [ih.1],
      (steane_mem ⟨hpos,ih.2⟩).2⟩

theorem anchor_tendsto_one {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    Tendsto (anchor p) atTop (𝓝 1) := by
  let c := 1 - p*(2*p-1)
  have h0 : 0 ≤ p := by linarith
  have ht : 0 < 2*p-1 := by linarith
  have hmul : p*(2*p-1) ≤ 1 :=
    (mul_le_of_le_one_right h0 (by linarith)).trans hp1.le
  have hc0 : 0 ≤ c := sub_nonneg.mpr hmul
  have hc1 : c < 1 := sub_lt_self _ (mul_pos (by linarith) ht)
  have hbound (r : ℕ) : 1-anchor p r ≤ c^r := by
    induction r with
    | zero => simp [anchor, h0]
    | succ r ih =>
      have ⟨hlo,hhi⟩ := anchor_bounds hp hp1.le r
      have hg := steane_gap (p:=anchor p r) (by linarith) hhi
      have hcmp : p*(2*p-1) ≤ anchor p r*(2*anchor p r-1) :=
        mul_le_mul hlo (by linarith) ht.le (h0.trans hlo)
      have hh := mul_le_mul_of_nonneg_right hcmp (sub_nonneg.mpr hhi)
      have hh' := mul_le_mul_of_nonneg_right ih hc0
      rw [pow_succ]
      change 1-steane (anchor p r) ≤ _
      dsimp [c] at hh' ⊢
      linarith only [hg, hh, hh']
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g:=fun r : ℕ => 1-c^r) (h:=fun _ : ℕ => (1:ℝ))
  · simpa using tendsto_const_nhds.sub hlim
  · exact tendsto_const_nhds
  · intro r; linarith only [hbound r]
  · exact fun r => (anchor_bounds hp hp1.le r).2

/-- Probability of the explicitly chosen joint witness, with t arms, t copies, and t wheel levels. -/
def witnessProbability (p : ℝ) (r t : ℕ) : ℝ :=
  anchor p r * (1-(1-p^2)^t) * (1-p^t)^2 * readout (1-p) t t

private theorem witness_limit {p a : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (r : ℕ → ℕ) (ha : Tendsto (fun t => anchor p (r t)) atTop (𝓝 a)) :
    Tendsto (fun t => witnessProbability p (r t) t) atTop (𝓝 a) := by
  have h2 : p^2 < 1 := pow_lt_one₀ hp₀.le hp₁ (by decide)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h2.le)
    (sub_lt_self 1 (pow_pos hp₀ 2))
  have hpow' := tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le hp₁
  have h1 : Tendsto (fun t : ℕ => 1-(1-p^2)^t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have h1' : Tendsto (fun t : ℕ => 1-p^t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow'
  have hr := readout_tendsto_one (q:=1-p) (by linarith) (by linarith)
  simpa [witnessProbability] using ((ha.mul h1).mul (h1'.pow 2)).mul hr

theorem single_anchor_limit {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun t => witnessProbability p 0 t) atTop (𝓝 p) :=
  witness_limit hp₀ hp₁ _ tendsto_const_nhds

theorem encoded_anchor_limit {p : ℝ} (hp : 1/2 < p) (hp₁ : p < 1) :
    Tendsto (fun t => witnessProbability p t t) atTop (𝓝 1) :=
  witness_limit (by linarith) hp₁ _ (anchor_tendsto_one hp hp₁)

end WheelSecretSharing.FalseApprovals
