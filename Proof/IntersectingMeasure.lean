module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Product measure of an intersecting family

Under independent retention with probability at most one half, a family of
pairwise intersecting subsets has probability at most the retention probability.
Compare each complementary pair of cardinality layers with the corresponding
layers of a star, the family of sets through a fixed element.
-/

@[expose] public section
open Finset

namespace WheelSecretSharing.IntersectingMeasure

private def starCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => m.choose k

private theorem star_complement_sum (m k : ℕ) (hk : k ≤ m + 1) :
    starCount m k + starCount m (m + 1 - k) = (m + 1).choose k := by
  cases k with
  | zero => simp [starCount]
  | succ k =>
    by_cases he : k = m
    · subst k
      simp [starCount]
    · have h : k+1 ≤ m := by omega
      have e : m + 1 - (k + 1) = (m - (k+1)) + 1 := by omega
      rw [e, starCount, starCount, Nat.choose_symm h, Nat.choose_succ_succ]

private theorem layer_small (F : Finset (Finset (Fin (m+1))))
    (hf : (F : Set (Finset (Fin (m+1)))).Intersecting) {k : ℕ} (hk : k ≤ (m+1)/2) :
    (F.slice k).card ≤ starCount m k := by
  cases k with
  | zero =>
    have he : F.slice 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨ha, h0⟩ := Finset.mem_slice.mp hA
      have hempty := Finset.card_eq_zero.mp h0
      subst A
      exact hf.bot_notMem ha
    simp [he, starCount]
  | succ k =>
    have hi : ((F.slice (k+1)) : Set (Finset (Fin (m+1)))).Intersecting :=
      Set.Intersecting.mono (fun _ ha => Finset.slice_subset ha) hf
    simpa [starCount] using Finset.erdos_ko_rado hi Finset.sized_slice hk

private theorem layer_pair (F : Finset (Finset (Fin n)))
    (hf : (F : Set (Finset (Fin n))).Intersecting) {k : ℕ} (hk : k ≤ n) :
    (F.slice k).card + (F.slice (n-k)).card ≤ n.choose k := by
  classical
  let H := (F.slice (n-k)).image Compl.compl
  have hdis : Disjoint (F.slice k) H := by
    apply Finset.disjoint_left.mpr
    intro A hA hH
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hH
    exact hf (Finset.slice_subset hB) (Finset.slice_subset hA) disjoint_compl_right
  have hs : F.slice k ∪ H ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro A ha
    apply Finset.mem_powersetCard_univ.mpr
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.sized_slice h
    · obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp h
      simp [Finset.card_compl, Finset.sized_slice hb, Nat.sub_sub_self hk]
  have hcard : H.card = (F.slice (n-k)).card := Finset.card_image_of_injective _ compl_injective
  have h := Finset.card_le_card hs
  simpa only [Finset.card_union_of_disjoint hdis, hcard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] using h

private noncomputable def weight (n : ℕ) (p : ℝ) (k : ℕ) := p^k * (1-p)^(n-k)

private theorem weight_reflect {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    {k n : ℕ} (h : k ≤ n-k) (hk : k ≤ n) : weight n p (n-k) ≤ weight n p k := by
  have hq : 0 ≤ 1-p := by linarith
  have hbase : p ≤ 1-p := by linarith
  have hpow := pow_le_pow_left₀ hp hbase (n-k-k)
  have he : n-k = k + (n-k-k) := by omega
  simp only [weight, Nat.sub_sub_self hk]
  conv_lhs => arg 1; rw [he, pow_add]
  conv_rhs => arg 2; rw [he, pow_add]
  calc
    _ = (p^k * (1-p)^k) * p^(n-k-k) := by ring
    _ ≤ (p^k * (1-p)^k) * (1-p)^(n-k-k) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _))
    _ = _ := by ring

private theorem binomial_star_sum (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m+1+1), (starCount m k : ℝ) * weight (m+1) p k = p := by
  rw [Finset.sum_range_succ']
  simp only [starCount, Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = p * ∑ k ∈ range (m+1), p^k * (1-p)^(m-k) * (m.choose k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [weight, pow_succ, Nat.add_sub_add_right]
      ring
    _ = p := by rw [← add_pow]; simp

private theorem layer_sum (F : Finset (Finset (Fin n))) (p : ℝ) :
    ∑ A ∈ F, weight n p A.card = ∑ k ∈ range (n+1), ((F.slice k).card : ℝ) * weight n p k := by
  have hm (A : Finset (Fin n)) (_ : A ∈ F) : A.card ∈ range (n+1) := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff, Fintype.card_fin] using A.card_le_univ
  simpa only [Finset.slice, Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_fiberwise_of_maps_to' hm (weight n p)).symm

private theorem weighted_pair_le (F : Finset (Finset (Fin (m+1))))
    (hf : (F : Set (Finset (Fin (m+1)))).Intersecting)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) {k : ℕ} (hk : k ≤ m+1) (hl : k ≤ m+1-k) :
    ((F.slice k).card : ℝ) * weight (m+1) p k +
      ((F.slice (m+1-k)).card : ℝ) * weight (m+1) p (m+1-k) ≤
    (starCount m k : ℝ) * weight (m+1) p k +
      (starCount m (m+1-k) : ℝ) * weight (m+1) p (m+1-k) := by
  have hc : ((F.slice k).card : ℝ) ≤ starCount m k := by
    exact_mod_cast layer_small F hf (k := k) (by omega)
  have hsum : ((F.slice k).card : ℝ) + (F.slice (m+1-k)).card ≤
      (starCount m k : ℝ) + starCount m (m+1-k) := by
    exact_mod_cast (layer_pair F hf hk).trans_eq (star_complement_sum m k hk).symm
  have hdiff := sub_nonneg.mpr (weight_reflect hp hp' hl hk)
  have hw : 0 ≤ weight (m+1) p (m+1-k) :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith : 0 ≤ 1-p) _)
  nlinarith only [mul_le_mul_of_nonneg_right hc hdiff, mul_le_mul_of_nonneg_right hsum hw]

/-- Biased Erdős–Ko–Rado for independent, equally likely players. -/
theorem bernoulli_intersecting_le {n : ℕ} (hn : 0 < n)
    (F : Finset (Finset (Fin n))) (hf : (F : Set (Finset (Fin n))).Intersecting)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    ∑ A ∈ F, p^A.card * (1-p)^(n - A.card) ≤ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change ∑ A ∈ F, weight (m+1) p A.card ≤ p
  rw [layer_sum]
  let x (k : ℕ) := ((F.slice k).card : ℝ) * weight (m+1) p k
  let y (k : ℕ) := (starCount m k : ℝ) * weight (m+1) p k
  have pair (k : ℕ) (hk : k ∈ range (m+1+1)) :
      x k + x (m+1-k) ≤ y k + y (m+1-k) := by
    have hkn : k ≤ m+1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases le_total k (m+1-k) with h | h
    · exact weighted_pair_le F hf hp hp' hkn h
    · have hr := weighted_pair_le F hf hp hp' (k := m+1-k) (by omega) (by omega)
      simpa only [x, y, Nat.sub_sub_self hkn, add_comm] using hr
  have hs := Finset.sum_le_sum pair
  simp only [Finset.sum_add_distrib] at hs
  have reflect (f : ℕ → ℝ) :
      ∑ k ∈ range (m+1+1), f (m+1-k) = ∑ k ∈ range (m+1+1), f k := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (m+1+1)
  rw [reflect, reflect] at hs
  change ∑ k ∈ range (m+1+1), x k ≤ p
  have hstar : ∑ k ∈ range (m+1+1), y k = p := binomial_star_sum m p
  rw [hstar] at hs
  linarith

/-- Total probability of the independent retention experiment. -/
theorem bernoulli_mass_univ (n : ℕ) (p : ℝ) :
    ∑ A : Finset (Fin n), p^A.card * (1-p)^(n-A.card) = 1 := by
  change ∑ A : Finset (Fin n), weight n p A.card = 1
  rw [layer_sum]
  calc
    _ = ∑ k ∈ range (n+1), p^k * (1-p)^(n-k) * (n.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.slice, Finset.univ_filter_card_eq, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, weight]
      ring
    _ = 1 := by rw [← add_pow]; simp

/-- Any family of surviving-player sets has probability at most one. -/
theorem bernoulli_mass_le_one {n : ℕ} (F : Finset (Finset (Fin n)))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ A ∈ F, p^A.card * (1-p)^(n-A.card) ≤ 1 := by
  apply le_trans _ (bernoulli_mass_univ n p).le
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro A _ _
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- At zero retention every nonempty surviving set has zero probability. -/
theorem bernoulli_at_zero {n : ℕ} (F : Finset (Finset (Fin n))) (he : ∅ ∉ F) :
    ∑ A ∈ F, (0:ℝ)^A.card * (1-0)^(n-A.card) = 0 := by
  apply Finset.sum_eq_zero
  intro A hA
  have hn : A.card ≠ 0 := fun h => he (by simpa [Finset.card_eq_zero.mp h] using hA)
  simp [zero_pow hn]

/-- At full retention every proper surviving set has zero probability. -/
theorem bernoulli_at_one {n : ℕ} (F : Finset (Finset (Fin n))) (he : univ ∉ F) :
    ∑ A ∈ F, (1:ℝ)^A.card * (1-1)^(n-A.card) = 0 := by
  apply Finset.sum_eq_zero
  intro A hA
  have hlt : A.card < n := by
    simpa using (Finset.card_lt_iff_ne_univ A).mpr (fun h => he (h ▸ hA))
  simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

end WheelSecretSharing.IntersectingMeasure
