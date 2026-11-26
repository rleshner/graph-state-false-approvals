module

public import Proof.GateLibrary
public import Proof.BernoulliWitness
public import Proof.Amplification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The seven-output Steane reference graph and its Fano-line access rule. -/
@[expose] public section
namespace WheelSecretSharing.SteaneGate

open Finset Blocks

abbrev Point := Fin 7
abbrev Vertex := Option Point

/-- Point i is labeled by the nonzero binary triple i+1. -/
def lineFamily : Finset (Finset Point) :=
  {{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}}

def qualifies (B : Finset Point) : Prop := ∃ L ∈ lineFamily, L ⊆ B

instance (B : Finset Point) : Decidable (qualifies B) := by unfold qualifies; infer_instance

def site : Vertex → Fin 8
  | none => 7
  | some i => i.castSucc

/-- Graph adjacency rows for output points 0 through 6 and the reference (row 7).
The reference touches the Fano line {2,4,5}. The bipartite output edges give
the bit-incidence matrix between the three unit columns and the four others. -/
def row : Fin 8 → Nat := ![84,100,131,112,137,138,11,52]

def edge (u v : Vertex) : Bool := (row (site u)).testBit (site v).val

def graph : SimpleGraph Vertex where
  Adj u v := edge u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem graph_connected : graph.Connected := by
  have paths : ∀ a : Vertex, a = none ∨ edge none a = true ∨
      (∃ b, edge none b = true ∧ edge b a = true) ∨
      (∃ b c, edge none b = true ∧ edge b c = true ∧ edge c a = true) := by decide
  apply graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨none, fun a => ?_⟩
  rcases paths a with h | h | ⟨b,h,h'⟩ | ⟨b,c,h,h',h''⟩
  · subst a; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (G := graph) h
  · exact (SimpleGraph.Adj.reachable (G := graph) h).trans (SimpleGraph.Adj.reachable h')
  · exact ((SimpleGraph.Adj.reachable (G := graph) h).trans
      (SimpleGraph.Adj.reachable h')).trans (SimpleGraph.Adj.reachable h'')

private def concreteLabel (s : Finset Vertex) (v : Vertex) : Pauli :=
  (decide (v ∈ s), decide ((s.filter (fun u => edge u v = true)).card % 2 = 1))

private theorem label_eq (s : Finset Vertex) (v : Vertex) :
    Fusion.label graph s v = concreteLabel s v := by
  classical
  unfold Fusion.label concreteLabel
  congr

private def playerSupport (s : Finset Vertex) : Finset Point :=
  univ.filter (fun i => concreteLabel s (some i) ≠ I)

private theorem clean_has_line : ∀ s : Finset Vertex,
    (∀ v, concreteLabel s v ≠ Y) → concreteLabel s none ≠ I → qualifies (playerSupport s) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 1000000 in
  decide

set_option maxRecDepth 100000 in
private theorem line_intersect : ∀ L ∈ lineFamily, ∀ K ∈ lineFamily, ∃ i : Point, i ∈ L ∧ i ∈ K := by
  decide

theorem graph_intersecting : Fusion.Intersecting graph none := by
  intro x y hc hd hx hy
  have hget (s : Finset Vertex) (hh : Fusion.Clean graph s) (h : Fusion.label graph s none ≠ I) :
      qualifies (playerSupport s) := by
    apply clean_has_line s
    · intro v; simpa only [← label_eq] using hh v
    · simpa only [← label_eq] using h
  obtain ⟨L,hl,hs⟩ := hget x hc hx
  obtain ⟨K,hk,ht⟩ := hget y hd hy
  obtain ⟨i,hi,hj⟩ := line_intersect L hl K hk
  refine ⟨some i, by simp, ?_, ?_⟩
  · exact (label_eq x (some i)) ▸ (mem_filter.mp (hs hi)).2
  · exact (label_eq y (some i)) ▸ (mem_filter.mp (ht hj)).2

def block : Block Point := ⟨graph, graph_connected, graph_intersecting⟩

private def realizes (L : Finset Point) (axis : Pauli) (s : Finset Vertex) : Prop :=
  concreteLabel s none = axis ∧ (∀ i ∉ L, concreteLabel s (some i) = I) ∧
    ∀ v, concreteLabel s v ≠ Y

private instance (L : Finset Point) (axis : Pauli) (s : Finset Vertex) :
    Decidable (realizes L axis s) := by unfold realizes; infer_instance

private theorem line_witnesses : ∀ L ∈ lineFamily, (∃ s, realizes L X s) ∧ (∃ s, realizes L Z s) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 1000000 in
  decide

theorem offers_XZ (B : Finset Point) (hq : qualifies B) :
    Offers graph B X true ∧ Offers graph B Z true := by
  obtain ⟨L,hL,hsub⟩ := hq
  have lift {axis : Pauli} (h : ∃ s, realizes L axis s) : Offers graph B axis true := by
    obtain ⟨s,ha,hin,hc⟩ := h
    apply offers_mono (B := L) _ hsub
    refine ⟨s, by simpa only [label_eq] using ha, ?_, ?_⟩
    · intro i hi; rw [label_eq]; exact hin i hi
    · intro _ v; rw [label_eq]; exact hc v
  exact ⟨lift (line_witnesses L hL).1, lift (line_witnesses L hL).2⟩

private def lineCount (k : ℕ) := ((univ : Finset (Finset Point)).filter
  (fun B => qualifies B ∧ B.card = k)).card

theorem mass_qualifies (p : ℝ) :
    BernoulliWitness.mass p qualifies = FalseApprovals.steane p := by
  classical
  let E := (univ : Finset (Finset Point)).filter qualifies
  let w (k : ℕ) := p^k * (1-p)^(7-k)
  have layer (k : ℕ) : (E.filter (fun B => B.card = k)).card = lineCount k := by
    simp [E, lineCount, Finset.filter_filter, and_comm]
  have hm (B : Finset Point) (_ : B ∈ E) : B.card ∈ range 8 := by
    simpa only [mem_range, Nat.lt_succ_iff, Fintype.card_fin] using B.card_le_univ
  have hsum : BernoulliWitness.mass p qualifies = ∑ k ∈ range 8, (lineCount k : ℝ) * w k := by
    unfold BernoulliWitness.mass
    calc
      _ = ∑ B ∈ E, w B.card := by
        unfold E
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro B _
        by_cases hb : qualifies B <;> simp [hb, w, BernoulliWitness.atom]
      _ = _ := by
        simpa only [Finset.sum_const, nsmul_eq_mul, layer] using
          (Finset.sum_fiberwise_of_maps_to' hm w).symm
  rw [hsum]
  have hc (k : Fin 8) : lineCount k.val = (![0,0,0,7,28,21,7,1] : Fin 8 → Nat) k := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 1000000 in
    exact (by decide : ∀ k : Fin 8, lineCount k.val = (![0,0,0,7,28,21,7,1] : Fin 8 → Nat) k) k
  have hs (k : ℕ) : (∑ j ∈ range (k+1), (lineCount j : ℝ) * w j) =
      (∑ j ∈ range k, (lineCount j : ℝ) * w j) + (lineCount k : ℝ) * w k := Finset.sum_range_succ _ _
  rw [hs 7, hs 6, hs 5, hs 4, hs 3, hs 2, hs 1, hs 0]
  have vals : lineCount 0 = 0 ∧ lineCount 1 = 0 ∧ lineCount 2 = 0 ∧ lineCount 3 = 7 ∧
      lineCount 4 = 28 ∧ lineCount 5 = 21 ∧ lineCount 6 = 7 ∧ lineCount 7 = 1 := by
    exact ⟨hc 0,hc 1,hc 2,hc 3,hc 4,hc 5,hc 6,hc 7⟩
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := vals
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [w, FalseApprovals.steane]
  ring

end WheelSecretSharing.SteaneGate
