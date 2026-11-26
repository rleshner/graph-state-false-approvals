module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Sharp probability of a false circuit approval

A connected simple graph encodes one qubit with dealer `none` and players
`some i`. A selector picks graph-state generators. Its Pauli at a vertex is
the pair of its selection bit and the parity of its selected neighbours.
Ganguly, arXiv:2611.27300v2, Proposition 5 and Theorem 9, identify the
graph-word predicates below with circuit approval and perfect recovery of
the unknown qubit. These graph-word criteria are the mathematical model
in this statement.
-/

@[expose] public section

namespace WheelSecretSharing
namespace SharpFalseApproval

abbrev Vertex (n : ℕ) := Option (Fin n)

/-- Pauli exponents at `v` in the product of the generators indexed by `x`. -/
noncomputable def label {n : ℕ} (G : SimpleGraph (Vertex n)) (x : Finset (Vertex n))
    (v : Vertex n) : Bool × Bool := by
  classical
  exact (decide (v ∈ x), decide ((x.filter (fun u => G.Adj u v)).card % 2 = 1))

/-- The stabilizer word acts trivially on each player outside the coalition. -/
def supported {n : ℕ} (G : SimpleGraph (Vertex n)) (B : Finset (Fin n))
    (x : Finset (Vertex n)) : Prop :=
  ∀ i ∉ B, label G x (some i) = (false, false)

/-- An admissible word has no local Y, including at the dealer. -/
def approved {n : ℕ} (G : SimpleGraph (Vertex n)) (B : Finset (Fin n)) : Prop :=
  ∃ x, supported G B x ∧ label G x none ≠ (false, false) ∧
    ∀ v, label G x v ≠ (true, true)

/-- The supported dealer labels span the full two-dimensional binary Pauli space. -/
def recovers {n : ℕ} (G : SimpleGraph (Vertex n)) (B : Finset (Fin n)) : Prop :=
  ∀ a b : Bool, ∃ x, supported G B x ∧ label G x none = (a, b)

/-- The circuit family is nonempty, and any two approved coalitions meet. -/
def eligible {n : ℕ} (G : SimpleGraph (Vertex n)) : Prop :=
  G.Connected ∧ (∃ B, approved G B) ∧
    ∀ B D, approved G B → approved G D → ∃ i, i ∈ B ∧ i ∈ D

/-- Unconditional probability of an approved, nonrecovering set of surviving players.
Each of the `n` players survives independently with probability `p`. -/
noncomputable def falseApprovalMass {n : ℕ} (G : SimpleGraph (Vertex n)) (p : ℝ) : ℝ := by
  classical
  exact ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset.filter
      (fun B => approved G B ∧ ¬ recovers G B), p ^ B.card * (1 - p) ^ (n - B.card)

/-- For each retention probability the displayed number is the least upper bound
over finite connected graph states of unrestricted size with one fixed dealer and
a nonempty intersecting circuit family. Relabeling puts the dealer at `none`. -/
theorem sharp_false_approval_probability (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsLUB {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Vertex n)),
      0 < n ∧ eligible G ∧ falseApprovalMass G p = r}
      (if p = 0 ∨ p = 1 then 0 else if p ≤ 1 / 2 then p else 1) := by
  sorry

end SharpFalseApproval
end WheelSecretSharing
