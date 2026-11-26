module

public import Proof.EncodedGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Simultaneous graph-state encoding of all players

The dealer is retained. Each output block keeps its internal edges, with port
neighbours joined to the port neighbours in adjacent blocks. A cross-block
edge contributes exactly the selected port parity of that other block.
-/

@[expose] public section
namespace WheelSecretSharing.BlockEncoding
open scoped Classical BigOperators
open WheelSecretSharing.Fusion
variable {A : Type*} {B : A → Type*}

def adj (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a))) :
    Option (Σ a, B a) → Option (Σ a, B a) → Prop
  | none, none => False
  | none, some ⟨i,u⟩ => G.Adj none (some i) ∧ (H i).Adj none (some u)
  | some ⟨i,u⟩, none => G.Adj none (some i) ∧ (H i).Adj none (some u)
  | some ⟨i,u⟩, some ⟨j,v⟩ =>
    if h : i = j then (H j).Adj (some (h ▸ u)) (some v)
    else G.Adj (some i) (some j) ∧ (H i).Adj none (some u) ∧ (H j).Adj none (some v)

/-- The encoded graph with its original dealer at `none`. -/
def graph (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a))) :
    SimpleGraph (Option (Σ a, B a)) where
  Adj := adj G H
  symm := by
    constructor
    rintro (_|⟨i,u⟩) (_|⟨j,v⟩) h <;> try exact h
    by_cases e : i = j
    · subst j; exact (by simpa [adj] using (H i).adj_symm (by simpa [adj] using h))
    · simpa [adj,e,Ne.symm e,and_left_comm,and_comm,and_assoc,G.adj_comm] using h
  loopless := by
    constructor
    rintro (_|⟨i,u⟩)
    · exact id
    · simp [adj]

abbrev Bit := ZMod 2

noncomputable def indicator (p : Prop) : Bit := if p then 1 else 0

noncomputable def X {V : Type*} (s : Finset V) (v : V) := indicator (v ∈ s)

noncomputable def Z {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → Bit) (v : V) : Bit :=
  ∑ u, x u * indicator (G.Adj u v)

/-- Translate adjacency-count coordinates to the binary field. -/
theorem label_field {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (v : V) :
    Fusion.label G s v = (decide (X s v = 1), decide (Z G (X s) v = 1)) := by
  classical
  have hz : Z G (X s) v = (((s.filter (fun u => G.Adj u v)).card : ℕ) : Bit) := by
    unfold Z
    rw [Finset.natCast_card_filter]
    calc
      _ = ∑ u ∈ s, X s u * indicator (G.Adj u v) :=
        (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => by simp [X,indicator,hu])).symm
      _ = _ := Finset.sum_congr rfl (fun u hu => by simp [X,indicator,hu])
  by_cases h : v ∈ s <;> simp [Fusion.label,X,indicator,h,hz,ZMod.natCast_eq_one_iff_odd,Nat.odd_iff]
noncomputable def asSelector {V : Type*} [Fintype V] (x : V → Bit) : Finset V :=
  Finset.univ.filter (fun v => x v = 1)

theorem X_asSelector {V : Type*} [Fintype V] (x : V → Bit) (v : V) : X (asSelector x) v = x v := by
  have ht : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
  rcases ht (x v) with h|h <;> simp [X,asSelector,indicator,h]


variable [Fintype A] [∀ a, Fintype (B a)]

private theorem sum_option {U : Type*} [Fintype U] (f : Option U → Bit) :
    ∑ i, f i = f none + ∑ i, f (some i) := Finset.sum_insertNone f _

private theorem indicator_and (P Q : Prop) :
    indicator (P ∧ Q) = indicator P * indicator Q := by
  by_cases h : P <;> simp [indicator,h]

/-- The outer X exponent at a replaced player is the inner output's selected
port-neighbour parity. -/
noncomputable def outerX (H : (a : A) → SimpleGraph (Option (B a)))
    (x : Option (Σ a, B a) → Bit) : Option A → Bit
  | none => x none
  | some a => ∑ u, x (some ⟨a,u⟩) * indicator ((H a).Adj none (some u))

/-- The inner X exponent at its port is the outer Z exponent at that player. -/
noncomputable def innerX (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (x : Option (Σ a, B a) → Bit) (i : A) : Option (B i) → Bit
  | none => Z G (outerX H x) (some i)
  | some u => x (some ⟨i,u⟩)

theorem Z_inner_port (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (x : Option (Σ a, B a) → Bit) (i : A) :
    Z (H i) (innerX G H x i) none = outerX H x (some i) := by
  unfold Z
  rw [sum_option]
  simp [outerX,innerX,indicator,(H i).adj_comm]

theorem Z_dealer (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (x : Option (Σ a, B a) → Bit) :
    Z (graph G H) x none = Z G (outerX H x) none := by
  unfold Z
  rw [sum_option, sum_option, Fintype.sum_sigma]
  simp only [graph,adj,indicator_and]
  simp only [outerX,indicator,SimpleGraph.irrefl,ite_false,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : G.Adj none (some i) <;> simp [ha,G.adj_comm]

theorem Z_block (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (x : Option (Σ a, B a) → Bit) (i : A) (b : B i) :
    Z (graph G H) x (some ⟨i,b⟩) = Z (H i) (innerX G H x i) (some b) := by
  let L := ∑ c, x (some ⟨i,c⟩) * indicator ((H i).Adj (some c) (some b))
  have row : ∀ j, (∑ c, x (some ⟨j,c⟩) * indicator
      ((graph G H).Adj (some ⟨j,c⟩) (some ⟨i,b⟩))) =
      (if j = i then L else 0) +
      (outerX H x (some j) * indicator (G.Adj (some j) (some i))) *
         indicator ((H i).Adj none (some b)) := by
    intro j
    by_cases e : j = i
    · subst j; simp [graph,adj,L,indicator]
    · simp only [graph,adj,dite_eq_right e,ite_eq_right e,zero_add,outerX,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      simp only [indicator_and]
      ac_rfl
  unfold Z
  rw [sum_option, sum_option, Fintype.sum_sigma]
  simp_rw [row]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change x none * indicator (G.Adj none (some i) ∧ (H i).Adj none (some b)) +
    (L + _) = (Z G (outerX H x) (some i)) * indicator ((H i).Adj none (some b)) + L
  rw [show Z G (outerX H x) (some i) = _ from sum_option _, indicator_and, add_mul, Finset.sum_mul]
  change x none * _ + (L + _) = x none * _ * _ + _ + L
  ac_rfl

noncomputable def outerWord (H : (a : A) → SimpleGraph (Option (B a)))
    (s : Finset (Option (Σ a, B a))) := asSelector (outerX H (X s))

noncomputable def innerWord (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (s : Finset (Option (Σ a, B a))) (i : A) := asSelector (innerX G H (X s) i)

theorem label_asSelector {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → Bit) (v : V) :
    label G (asSelector x) v = (decide (x v = 1), decide (Z G x v = 1)) := by
  rw [label_field, X_asSelector]
  rw [show X (asSelector x) = x from funext (X_asSelector x)]

theorem dealer_label (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (s : Finset (Option (Σ a, B a))) :
    label (graph G H) s none = label G (outerWord H s) none := by
  rw [label_field,outerWord,label_asSelector,Z_dealer]; rfl

theorem output_label (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (s : Finset (Option (Σ a, B a))) (i : A) (b : B i) :
    label (graph G H) s (some ⟨i,b⟩) = label (H i) (innerWord G H s i) (some b) := by
  rw [label_field,innerWord,label_asSelector,Z_block]; rfl

theorem port_label (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (s : Finset (Option (Σ a, B a))) (i : A) :
    label G (outerWord H s) (some i) = (label (H i) (innerWord G H s i) none).swap := by
  rw [outerWord,innerWord,label_asSelector,label_asSelector,Z_inner_port]; rfl

/-- A clean physical word projects to clean graph words, including every port. -/
theorem project_clean (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (s : Finset (Option (Σ a, B a))) (h : Clean (graph G H) s) :
    Clean G (outerWord H s) ∧ ∀ i, Clean (H i) (innerWord G H s i) := by
  have hi : ∀ i, Clean (H i) (innerWord G H s i) := by
    intro i
    apply clean_of_clean_off _ _ none
    rintro (_|b) hn
    · exact (hn rfl).elim
    · rw [← output_label]; exact h _
  refine ⟨?_, hi⟩
  rintro (_|i)
  · rw [← dealer_label G H]; exact h _
  · rw [port_label G H]
    intro eq
    exact hi i _ (congrArg Prod.swap eq)

theorem intersecting (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (ho : Intersecting G none) (hi : ∀ i, Intersecting (H i) none) :
    Intersecting (graph G H) none := by
  intro u v hcu hcv hdu hdv
  obtain ⟨hu,hu'⟩ := project_clean G H u hcu
  obtain ⟨hv,hv'⟩ := project_clean G H v hcv
  rw [dealer_label] at hdu hdv
  obtain ⟨_|i, hne, ui, vi⟩ := ho _ _ hu hv hdu hdv
  · exact (hne rfl).elim
  rw [port_label G H] at ui vi
  obtain ⟨_|b, hb, ub, vb⟩ := hi i _ _ (hu' i) (hv' i)
    (fun eq => ui (congrArg Prod.swap eq)) (fun eq => vi (congrArg Prod.swap eq))
  · exact (hb rfl).elim
  exact ⟨some ⟨i,b⟩, by simp, by rwa [output_label], by rwa [output_label]⟩

private theorem eq_of_bit {r s : Bit} (he : decide (r = 1) = decide (s = 1)) : r = s :=
  (show ∀ a b : Bit, decide (a = 1) = decide (b = 1) → a = b by decide) r s he

/-- Arbitrary compatible outer and inner words lift simultaneously into one
physical graph word with these exact dealer and output labels. -/
theorem lift_words (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    (u : Finset (Option A)) (v : ∀ i, Finset (Option (B i)))
    (matching : ∀ i, label G u (some i) = (label (H i) (v i) none).swap) :
    ∃ s, label (graph G H) s none = label G u none ∧
      ∀ i b, label (graph G H) s (some ⟨i,b⟩) = label (H i) (v i) (some b) := by
  let x : Option (Σ i, B i) → Bit
    | none => X u none
    | some ⟨i,b⟩ => X (v i) (some b)
  have hm (i : A) := matching i
  simp only [label_field] at hm
  have ho : outerX H x = X u := by
    funext p
    cases p with
    | none => rfl
    | some i =>
      have he : X u (some i) = Z (H i) (X (v i)) none := eq_of_bit (congrArg Prod.fst (hm i))
      rw [he]
      unfold Z
      rw [sum_option]
      simp [outerX,x,indicator,(H i).adj_comm]
  have hi (i : A) : innerX G H x i = X (v i) := by
    funext t
    cases t with
    | none =>
      change Z G (outerX H x) (some i) = _
      rw [ho]
      exact eq_of_bit (congrArg Prod.snd (hm i))
    | some b => rfl
  refine ⟨asSelector x, ?_, ?_⟩
  · rw [label_asSelector, label_field, Z_dealer, ho]
  · intro i b
    rw [label_asSelector, label_field, Z_block, hi]

omit [Fintype A] [∀ a, Fintype (B a)] in
/-- Connected inputs with nonempty blocks give a connected encoded graph. -/
theorem connected (G : SimpleGraph (Option A)) (H : (a : A) → SimpleGraph (Option (B a)))
    [∀ i, Nonempty (B i)] (hg : G.Connected) (hh : ∀ i, (H i).Connected) :
    (graph G H).Connected := by
  classical
  have hport (i : A) : ∃ b, (H i).Adj none (some b) := by
    obtain ⟨u,hu⟩ := (hh i).preconnected.exists_adj_of_nontrivial none
    cases u with
    | none => exact ((H i).loopless.irrefl _ hu).elim
    | some b => exact ⟨b,hu⟩
  choose pick hp using hport
  let push : Option A → Option (Σ a, B a)
    | none => none
    | some i => some ⟨i, pick i⟩
  have cross (i : A) (j : Option A) (hij : G.Adj (some i) j) (b : B i)
      (hb : (H i).Adj none (some b)) : (graph G H).Adj (push j) (some ⟨i,b⟩) := by
    cases j with
    | none => exact ⟨G.adj_symm hij,hb⟩
    | some j =>
      have e : j ≠ i := by intro h; subst j; exact G.loopless.irrefl _ hij
      simp [push,graph,adj,e,G.adj_symm hij,hp,hb]
  let f : G →g graph G H := {
    toFun := push
    map_rel' := by
      rintro (_|i) (_|j) h
      · exact (G.loopless.irrefl _ h).elim
      · exact cross j none (G.adj_symm h) (pick j) (hp j)
      · exact (graph G H).adj_symm (cross i none h (pick i) (hp i))
      · exact cross j (some i) (G.adj_symm h) (pick j) (hp j) }
  have reach : ∀ v, (graph G H).Reachable none v := by
    rintro (_|⟨i,b⟩)
    · exact SimpleGraph.Reachable.rfl
    · let : Nonempty A := ⟨i⟩
      obtain ⟨j,hij⟩ := hg.preconnected.exists_adj_of_nontrivial (some i)
      let g : H i →g graph G H := {
        toFun := Option.elim' (push j) (fun c => some ⟨i,c⟩)
        map_rel' := by
          rintro (_|c) (_|e) h
          · exact ((H i).loopless.irrefl _ h).elim
          · exact cross i j hij e h
          · exact (graph G H).adj_symm (cross i j hij c ((H i).adj_symm h))
          · simpa [graph,adj] using h }
      exact ((hg none j).map f).trans (((hh i) none (some b)).map g)
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

end WheelSecretSharing.BlockEncoding
