module

public import Proof.FalseApprovalModel
public import Proof.FalseApprovals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-! The wheel construction and complementary Pauli witnesses in the graph model. -/

@[expose] public section

namespace WheelSecretSharing.ArmedWheel
open SharpFalseApproval

def scalar (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma parity_scalar (a : ℕ) : scalar (decide (a % 2 = 1)) = (a : ZMod 2) := by
  by_cases h : a % 2 = 1
  · simp only [h, decide_true, scalar, ite_true]
    exact (ZMod.natCast_eq_natCast_iff' 1 a 2).mpr (by omega)
  · simp only [h, decide_false, scalar, Bool.false_eq_true, ite_false]
    exact (ZMod.natCast_eq_natCast_iff' 0 a 2).mpr (by omega)

open Classical in
private lemma signedNeighbors {n : ℕ} (G : SimpleGraph (Vertex n)) (x : Finset (Vertex n))
    (v : Vertex n) : scalar (label G x v).2 = ∑ u ∈ x, (if G.Adj u v then 1 else 0 : ZMod 2) := by
  classical
  rw [label, parity_scalar, Finset.sum_boole]

/-- Commutation of two graph words, from symmetry of the adjacency matrix. -/
theorem word_commutation {n : ℕ} (G : SimpleGraph (Vertex n)) (x y : Finset (Vertex n)) :
    ∑ v ∈ x, scalar (label G y v).2 = ∑ v ∈ y, scalar (label G x v).2 := by
  classical
  simp_rw [signedNeighbors]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  rw [G.adj_comm v u]

private lemma dealer_term {n : ℕ} (G : SimpleGraph (Vertex n)) (x y : Finset (Vertex n))
    (h : ∀ i, some i ∈ x → label G y (some i) = (false,false)) :
    ∑ v ∈ x, scalar (label G y v).2 = scalar (label G x none).1 * scalar (label G y none).2 := by
  classical
  calc
    _ = ∑ v ∈ x, (if v = none then scalar (label G y none).2 else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      cases v with
      | none => simp
      | some i => simp [h i hv, scalar]
    _ = _ := by by_cases hd : (none : Vertex n) ∈ x <;> simp [label, scalar, hd]

/-- Disjoint supported dealer words must commute at the dealer. -/
theorem disjoint_words_commute {n : ℕ} (G : SimpleGraph (Vertex n)) {B D : Finset (Fin n)}
    {x y : Finset (Vertex n)} (hx : supported G B x) (hy : supported G D y) (hd : Disjoint B D) :
    scalar (label G x none).1 * scalar (label G y none).2 =
    scalar (label G y none).1 * scalar (label G x none).2 := by
  classical
  have member {B : Finset (Fin n)} {x : Finset (Vertex n)} (h : supported G B x)
      {i : Fin n} (hm : some i ∈ x) : i ∈ B := by
    by_contra hn
    have := congrArg Prod.fst (h i hn)
    simp [label, hm] at this
  rw [← dealer_term G x y (fun i hi => hy i (fun h => Finset.disjoint_left.mp hd (member hx hi) h)),
      ← dealer_term G y x (fun i hi => hx i (fun h => Finset.disjoint_left.mp hd h (member hy hi)))]
  exact word_commutation G x y

/-- A nonidentity dealer observable on a disjoint set rules out full recovery. -/
theorem nonrecovery_of_disjoint_signal {n : ℕ} (G : SimpleGraph (Vertex n)) {B D : Finset (Fin n)}
    {y : Finset (Vertex n)} (hy : supported G D y) (ne : label G y none ≠ (false,false))
    (hd : Disjoint B D) : ¬ recovers G B := by
  intro rec
  obtain ⟨x,hx,ax⟩ := rec true false
  obtain ⟨z,hz,az⟩ := rec false true
  have h₁ := disjoint_words_commute G hx hy hd
  have h₂ := disjoint_words_commute G hz hy hd
  rw [ax] at h₁
  rw [az] at h₂
  cases e : label G y none with
  | mk a b => cases a <;> cases b <;> simp_all [scalar]

/-- Seven wheel sites, one set of t sites, and one set of v sites. -/
abbrev Site (k : ℕ) := Fin 7 ⊕ (Fin k ⊕ Fin k)
abbrev core {k} (i : Fin 7) : Site k := Sum.inl i
abbrev tip {k} (i : Fin k) : Site k := Sum.inr (Sum.inl i)
abbrev cap {k} (i : Fin k) : Site k := Sum.inr (Sum.inr i)

def adjacent {k} : Site k → Site k → Bool
  | .inl i, .inl j => FalseApprovals.bit (FalseApprovals.row i) j
  | .inl i, .inr (.inl _) | .inr (.inl _), .inl i => FalseApprovals.bit 96 i
  | .inl i, .inr (.inr _) | .inr (.inr _), .inl i => FalseApprovals.bit 78 i
  | .inr (.inl _), .inr (.inl _) => false
  | .inr (.inl i), .inr (.inr j) | .inr (.inr j), .inr (.inl i) => decide (i = j)
  | .inr (.inr i), .inr (.inr j) => decide (i ≠ j)

lemma adjacent_sym {k} (u v : Site k) : adjacent u v = adjacent v u := by
  have h : ∀ i j : Fin 7, FalseApprovals.bit (FalseApprovals.row i) j =
      FalseApprovals.bit (FalseApprovals.row j) i := by decide
  rcases u with i | i | i <;> rcases v with j | j | j <;> simp [adjacent,h,eq_comm]
lemma adjacent_irrefl {k} (u : Site k) : adjacent u u = false := by
  have h : ∀ i : Fin 7, FalseApprovals.bit (FalseApprovals.row i) i = false := by decide
  rcases u with i | i | i <;> simp [adjacent,h]

def rawGraph (k : ℕ) : SimpleGraph (Site k) where
  Adj u v := adjacent u v = true
  symm := ⟨fun u v h => (adjacent_sym u v) ▸ h⟩
  loopless := ⟨fun u h => by simp [adjacent_irrefl] at h⟩

/-- Label the nodes so that wheel site zero is the dealer in the Challenge. -/
def numbering (k : ℕ) : Site k ≃ Vertex (6 + (k+k)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans ((finCongr (by omega)).trans (finSuccEquiv _)))

@[simp] theorem number_dealer (k : ℕ) : numbering k (core 0) = none := by
  unfold numbering core
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
    finSumFinEquiv_apply_left]
  rw [show (finCongr (by omega : 7 + (k+k) = 6+(k+k)+1)) (Fin.castAdd (k+k) (0 : Fin 7)) = 0 from Fin.ext rfl, finSuccEquiv_zero]

/-- The physical simple graph with k pairs of added players. -/
def wheel (k : ℕ) : SimpleGraph (Vertex (6+(k+k))) :=
  (rawGraph k).comap (numbering k).symm

@[simp] theorem edge_numbered {k} (u v : Site k) :
    (wheel k).Adj (numbering k u) (numbering k v) ↔ adjacent u v = true := by
  simp [wheel, SimpleGraph.comap, rawGraph]

theorem wheel_connected (k : ℕ) : (wheel k).Connected := by
  apply ((wheel k).connected_iff_exists_forall_reachable).mpr
  refine ⟨numbering k (core 6), ?_⟩
  intro v
  obtain ⟨v,rfl⟩ := (numbering k).surjective v
  by_cases h : v = core 6
  · subst v; exact SimpleGraph.Reachable.refl _
  apply SimpleGraph.Adj.reachable
  rw [edge_numbered]
  have hbase : ∀ i : Fin 7, i ≠ 6 → FalseApprovals.bit (FalseApprovals.row 6) i = true := by decide
  rcases v with i | i | i
  · exact hbase i (fun hi => h (congrArg Sum.inl hi))
  · exact (by decide : FalseApprovals.bit 96 6 = true)
  · exact (by decide : FalseApprovals.bit 78 6 = true)

def rawLabel {k} (x : Finset (Site k)) (v : Site k) : Bool × Bool :=
  (decide (v ∈ x), decide ((x.filter (fun u => adjacent u v = true)).card % 2 = 1))

/-- Transport from the three named groups of vertices to the Challenge labeling. -/
theorem label_numbered {k} (x : Finset (Site k)) (v : Site k) :
    label (wheel k) (x.map (numbering k).toEmbedding) (numbering k v) = rawLabel x v := by
  classical
  simp [label, rawLabel, Finset.filter_map]

def ticketSelector {k} (i : Fin k) : Finset (Site k) := {core 0, tip i}
def hiddenSelector (k : ℕ) : Finset (Site k) := {core 0, core 2, core 3, core 4}


def ticketLabel {k} (i : Fin k) : Site k → Bool × Bool
  | .inl j => (decide (j=0), decide (j=1))
  | .inr (.inl j) => (decide (i=j),false)
  | .inr (.inr j) => (false,decide (i=j))

def hiddenLabel {k} : Site k → Bool × Bool
  | .inl j => (decide (j=0 ∨ j=2 ∨ j=3 ∨ j=4), decide (j=2 ∨ j=4))
  | .inr _ => (false,false)

theorem ticket_word {k} (i : Fin k) (v : Site k) :
    rawLabel (ticketSelector i) v = ticketLabel i v := by
  rcases v with j | j | j
  · fin_cases j <;> simp +decide [rawLabel, ticketSelector, ticketLabel, adjacent,
      FalseApprovals.bit, FalseApprovals.row, Finset.filter_singleton, Finset.filter_insert, core, tip]
  · by_cases h : i=j <;> simp +decide [h, rawLabel, ticketSelector, ticketLabel, adjacent,
      FalseApprovals.bit, FalseApprovals.row, Finset.filter_singleton, Finset.filter_insert, core, tip]
    exact Ne.symm h
  · by_cases h : i=j <;> simp +decide [h, rawLabel, ticketSelector, ticketLabel, adjacent,
      FalseApprovals.bit, FalseApprovals.row, Finset.filter_singleton, Finset.filter_insert, core, tip]

theorem hidden_word {k} (v : Site k) : rawLabel (hiddenSelector k) v = hiddenLabel v := by
  rcases v with j | j | j
  · fin_cases j <;> simp +decide [rawLabel,hiddenSelector,hiddenLabel,adjacent,
      FalseApprovals.bit, FalseApprovals.row, Finset.filter_singleton, Finset.filter_insert, core]
  · simp +decide [rawLabel,hiddenSelector,hiddenLabel,adjacent,FalseApprovals.bit,Finset.filter_singleton, Finset.filter_insert, core]
  · simp +decide [rawLabel,hiddenSelector,hiddenLabel,adjacent,FalseApprovals.bit,Finset.filter_singleton, Finset.filter_insert, core]

private def odd (a : ℕ) : Bool := decide (a%2=1)

private lemma odd_add (a b : ℕ) : odd (a+b) = (odd a ^^ odd b) := by
  unfold odd
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb] <;> omega

private lemma card_filter_sum {α β} (s : Finset α) (t : Finset β)
    (p : α ⊕ β → Bool) : ((s.disjSum t).filter fun i => p i).card =
    (s.filter fun a => p (.inl a)).card + (t.filter fun b => p (.inr b)).card := by
  rw [←Finset.card_disjSum]
  congr 1
  ext i; cases i <;> simp

private def coreBit (b : Finset (Fin 7)) (j : Fin 7) : Bool :=
  odd ((b.filter fun (i : Fin 7) => FalseApprovals.bit (FalseApprovals.row i) j).card)

private def boundary (b : Finset (Fin 7)) (mask : ℕ) : Bool :=
  odd ((b.filter fun (i : Fin 7) => FalseApprovals.bit mask i).card)

private def coreLabel (b : Finset (Fin 7)) (t v : Bool) (j : Fin 7) : Bool × Bool :=
  (decide (j ∈ b), coreBit b j ^^ ((FalseApprovals.bit 96 j && t) ^^ (FalseApprovals.bit 78 j && v)))

private lemma odd_const {α} (s : Finset α) (b : Bool) :
    odd ((s.filter fun _ => b=true).card) = (b && odd s.card) := by cases b <;> simp [odd]

private theorem core_label_raw {k} (b : Finset (Fin 7)) (t v : Finset (Fin k)) (j : Fin 7) :
    rawLabel (b.disjSum (t.disjSum v)) (core j) = coreLabel b (odd t.card) (odd v.card) j := by
  unfold rawLabel coreLabel coreBit
  change (_, odd _) = (_, _)
  rw [card_filter_sum, card_filter_sum, odd_add, odd_add]
  simp only [adjacent,core,Finset.inl_mem_disjSum]
  change (_, _ ^^ (odd ((t.filter fun _ => FalseApprovals.bit 96 j=true).card) ^^ odd ((v.filter fun _ => FalseApprovals.bit 78 j=true).card))) = _
  simp only [odd_const]
  rfl

private def armLabel (b : Finset (Fin 7)) (vtotal t v : Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((t, boundary b 96 ^^ v), (v, (boundary b 78 ^^ vtotal) ^^ (t ^^ v)))

private lemma count_eq_true {α} [DecidableEq α] (s : Finset α) (i : α) :
    odd ((s.filter fun j => decide (j=i) = true).card) = decide (i∈s) := by
  classical
  by_cases h : i∈s
  · have he : (s.filter fun j => decide (j=i) = true) = {i} := by ext j; simp ; aesop
    rw [he]; simp [h,odd]
  · have he : (s.filter fun j => decide (j=i) = true) = ∅ := by ext j; simp; aesop
    rw [he]; simp [h,odd]

private lemma count_other {α} [DecidableEq α] (s : Finset α) (i : α) :
    odd ((s.filter fun j => decide (j≠i) = true).card) = (odd s.card ^^ decide (i∈s)) := by
  classical
  have he : (s.filter fun j => decide (j≠i) = true) = s.erase i := by ext; simp [and_comm]
  rw [he]
  by_cases h : i∈s
  · rw [Finset.card_erase_of_mem h]
    have : 0 < s.card := Finset.card_pos.mpr ⟨_,h⟩
    by_cases hh : s.card % 2 = 1 <;> simp [odd,h,hh] <;> omega
  · simp [h]

private theorem arm_label_raw {k} (b : Finset (Fin 7)) (t v : Finset (Fin k)) (i : Fin k) :
    (rawLabel (b.disjSum (t.disjSum v)) (tip i),rawLabel (b.disjSum (t.disjSum v)) (cap i)) =
    armLabel b (odd v.card) (decide (i ∈ t)) (decide (i ∈ v)) := by
  unfold rawLabel armLabel
  change ((_,odd _),(_,odd _)) = _
  rw [card_filter_sum b _ (fun u => adjacent u (tip i)), card_filter_sum t v (fun u => adjacent (.inr u) (tip i)),
    card_filter_sum b _ (fun u => adjacent u (cap i)), card_filter_sum t v (fun u => adjacent (.inr u) (cap i))]
  simp only [odd_add, tip, cap, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
    adjacent, Bool.false_eq_true,Finset.filter_false,Finset.card_empty]
  have hi : (v.filter fun j => decide (i=j)=true) = (v.filter fun j => decide (j=i)=true) := by
    ext j; simp [eq_comm]
  change ((_,boundary b 96 ^^ (false ^^ odd ((v.filter fun j => decide (i=j)=true).card))),(_,
    boundary b 78 ^^ (odd ((t.filter fun j => decide (j=i)=true).card) ^^ odd ((v.filter fun j => decide (j≠i)=true).card)))) = _
  rw [hi, count_eq_true, count_eq_true, count_other]
  cases odd v.card <;> cases decide (i∈t) <;> cases decide (i∈v) <;>
    cases boundary b 96 <;> cases boundary b 78 <;> rfl


private def state (b : Finset (Fin 7)) (t v : Bool) : FalseApprovals.State :=
  Fin.ofNat 512 ((∑ i ∈ b, 2^i.val)*4 + t.toNat + 2*v.toNat)

private def armCode (t v t' v' : Bool) : FalseApprovals.Nibble :=
  Fin.ofNat 16 (t.toNat+2*v.toNat+4*t'.toNat+8*v'.toNat)

private def harmless (p : Bool × Bool) : Bool := !(p.1 && p.2)
private def active (p : Bool × Bool) : Bool := p.1 || p.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem core_valid : ∀ (b : Finset (Fin 7)) (t v : Bool),
    active (coreLabel b t v 0) = true → (∀ i, harmless (coreLabel b t v i) = true) →
    FalseApprovals.valid (state b t v) = true := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem arm_state : ∀ (b : Finset (Fin 7)) (T V t v : Bool),
    FalseApprovals.side (state b T V) t v =
      ((harmless (armLabel b V t v).1 && harmless (armLabel b V t v).2),
      (active (armLabel b V t v).1, active (armLabel b V t v).2)) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem core_site : ∀ (b : Finset (Fin 7)) (T V : Bool) (i : Fin 7),
    FalseApprovals.bit (FalseApprovals.footprint (state b T V)) i = active (coreLabel b T V i) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem core_joint : ∀ (b : Finset (Fin 7)) (T V : Bool),
    (state b T V).val % 4 = T.toNat + 2*V.toNat := by decide

private theorem armCode_bits : ∀ (t v t' v' : Bool),
    (FalseApprovals.bit (armCode t v t' v').val 0, FalseApprovals.bit (armCode t v t' v').val 1,
    FalseApprovals.bit (armCode t v t' v').val 2, FalseApprovals.bit (armCode t v t' v').val 3)
      = (t,v,t',v') := by decide

private theorem arm_add : ∀ a b c d e f g h : Bool,
    FalseApprovals.add (armCode a b c d) (armCode e f g h) =
      armCode (a ^^ e) (b ^^ f) (c ^^ g) (d ^^ h) := by decide

private def listOdd {α} (p : α → Bool) (xs : List α) := odd ((xs.filter p).length)

private theorem listOdd_cons {α} (p : α → Bool) (i : α) (xs : List α) :
    listOdd p (i::xs) = (p i ^^ listOdd p xs) := by
  unfold listOdd
  cases h : p i <;> simp [h]
  rw [odd_add]
  cases odd (List.filter p xs).length <;> rfl

private theorem sum_codes {α} (t v t' v' : α → Bool) (xs : List α) :
    FalseApprovals.sum (xs.map fun i => armCode (t i) (v i) (t' i) (v' i)) =
    armCode (listOdd t xs) (listOdd v xs) (listOdd t' xs) (listOdd v' xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, FalseApprovals.sum, ih, listOdd_cons, arm_add]

private theorem listOdd_univ {k} (s : Finset (Fin k)) :
    listOdd (fun i => decide (i∈s)) Finset.univ.toList = odd s.card := by
  unfold listOdd
  have h : (Finset.univ.toList.filter fun i => decide (i∈s)).toFinset = s := by ext; simp
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList (Finset.univ : Finset (Fin k))).filter _),h]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem raw_intersects {k} (x y : Finset (Site k))
    (xd : active (rawLabel x (core 0)) = true) (yd : active (rawLabel y (core 0)) = true)
    (xc : ∀ j, harmless (rawLabel x j) = true) (yc : ∀ j, harmless (rawLabel y j) = true) :
    ∃ j : Site k, j ≠ core 0 ∧ active (rawLabel x j) = true ∧ active (rawLabel y j) = true := by
  obtain ⟨b,t,v,rfl⟩ : ∃ b t v, x = b.disjSum (t.disjSum v) :=
    ⟨x.toLeft,x.toRight.toLeft,x.toRight.toRight,by rw [Finset.toLeft_disjSum_toRight,Finset.toLeft_disjSum_toRight]⟩
  obtain ⟨b',t',v',rfl⟩ : ∃ b t v, y = b.disjSum (t.disjSum v) :=
    ⟨y.toLeft,y.toRight.toLeft,y.toRight.toRight,by rw [Finset.toLeft_disjSum_toRight,Finset.toLeft_disjSum_toRight]⟩
  let s := state b (odd t.card) (odd v.card)
  let s' := state b' (odd t'.card) (odd v'.card)
  let code (i : Fin k) := armCode (decide (i∈t)) (decide (i∈v)) (decide (i∈t')) (decide (i∈v'))
  let arms := Finset.univ.toList.map code
  have valid₁ : FalseApprovals.valid s = true := by
    apply core_valid
    · simpa only [core_label_raw] using xd
    · intro i; simpa only [core_label_raw] using xc (core i)
  have valid₂ : FalseApprovals.valid s' = true := by
    apply core_valid
    · simpa only [core_label_raw] using yd
    · intro i; simpa only [core_label_raw] using yc (core i)
  have totals : FalseApprovals.sum arms = FalseApprovals.joint s s' := by
    dsimp [arms, code]
    rw [sum_codes]
    simp only [listOdd_univ,FalseApprovals.joint, s,s',core_joint,armCode]
    congr 1
    omega
  by_contra! hn
  have comp : ∀ a ∈ arms, FalseApprovals.compatible s s' a = true := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have htip := hn (tip i) (by simp [tip,core])
    have hcap := hn (cap i) (by simp [cap,core])
    have p₁ := congrArg Prod.fst (arm_label_raw b t v i)
    have p₂ := congrArg Prod.snd (arm_label_raw b t v i)
    have q₁ := congrArg Prod.fst (arm_label_raw b' t' v' i)
    have q₂ := congrArg Prod.snd (arm_label_raw b' t' v' i)
    dsimp only at p₁ p₂ q₁ q₂
    have h₁ := xc (tip i); have h₂ := xc (cap i)
    have h₃ := yc (tip i); have h₄ := yc (cap i)
    rw [p₁] at h₁ htip; rw [q₁] at h₃ htip
    rw [p₂] at h₂ hcap; rw [q₂] at h₄ hcap
    let bits := armCode_bits (decide (i∈t)) (decide (i∈v)) (decide (i∈t')) (decide (i∈v'))
    unfold FalseApprovals.compatible
    dsimp only [code]
    have e0 := congrArg (fun p => p.1) bits
    have e1 := congrArg (fun p => p.2.1) bits
    have e2 := congrArg (fun p => p.2.2.1) bits
    have e3 := congrArg (fun p => p.2.2.2) bits
    dsimp only at e0 e1 e2 e3
    rw [e0,e1,e2,e3]
    rw [arm_state,arm_state]
    simp [h₁,h₂,h₃,h₄]
    grind
  have overlap := FalseApprovals.no_disjoint_approvals s s' arms valid₁ valid₂ totals comp
  have getCore : ∀ s t : FalseApprovals.State, FalseApprovals.intersects s t = true →
      ∃ j : Fin 7, j ≠ 0 ∧ FalseApprovals.bit (FalseApprovals.footprint s) j = true ∧
        FalseApprovals.bit (FalseApprovals.footprint t) j = true := by
    -- Bound the two support masks separately to avoid a 512 by 512 search.
    intro s t h
    have bounded : ∀ s : FalseApprovals.State, FalseApprovals.footprint s < 128 := by decide
    have finite : ∀ a b : Fin 128, (a.val &&& b.val)/2 ≠ 0 → ∃ j : Fin 7, j ≠ 0 ∧
         FalseApprovals.bit a.val j = true ∧ FalseApprovals.bit b.val j = true := by decide
    exact finite ⟨_,bounded s⟩ ⟨_,bounded t⟩ (by simpa [FalseApprovals.intersects] using h)
  obtain ⟨j,hj,hu,hv⟩ := getCore s s' overlap
  have hf := hn (core j) (by simpa [core] using hj)
  simp only [s,s',core_site] at hu hv
  simp only [core_label_raw] at hf
  simp [hu,hv] at hf


/-- The dealer generator on the wheel, also valid after adding arms. -/
def directLabel {k} : Site k → Bool × Bool
  | .inl j => (decide (j=0), decide (j=1 ∨ j=5 ∨ j=6))
  | .inr _ => (false,false)

theorem direct_word {k} (v : Site k) : rawLabel {core 0} v = directLabel v := by
  rcases v with j | j | j
  · fin_cases j <;> simp +decide [rawLabel,directLabel,core,Finset.filter_singleton,adjacent,
      FalseApprovals.row,FalseApprovals.bit]
  · simp +decide [rawLabel,directLabel,core,Finset.filter_singleton,adjacent,FalseApprovals.bit]
  · simp +decide [rawLabel,directLabel,core,Finset.filter_singleton,adjacent,FalseApprovals.bit]

/-- B contains this named site whenever it is a player. -/
def covers {k} (B : Finset (Fin (6+(k+k)))) (v : Site k) : Prop :=
  ∀ i, numbering k v = some i → i ∈ B

private lemma support_from_raw {k} (x : Finset (Site k)) (B : Finset (Fin (6+(k+k))))
    (hx : ∀ v, active (rawLabel x v) = true → covers B v) :
    supported (wheel k) B (x.map (numbering k).toEmbedding) := by
  intro i hi
  let v := (numbering k).symm (some i)
  have hv : numbering k v = some i := Equiv.apply_symm_apply ..
  rw [← hv, label_numbered]
  have hh : active (rawLabel x v) ≠ true := fun ha => hi (hx v ha i hv)
  cases e : rawLabel x v with
  | mk a b => cases a <;> cases b <;> simp_all [active]

theorem approved_of_ticket {k} (B : Finset (Fin (6+(k+k)))) (i : Fin k)
    (h₁ : covers B (core 1)) (ht : covers B (tip i)) (hv : covers B (cap i)) :
    approved (wheel k) B := by
  refine ⟨(ticketSelector i).map (numbering k).toEmbedding, support_from_raw _ _ ?_, ?_, ?_⟩
  · intro v hx; rw [ticket_word] at hx
    rcases v with j | j | j
    · fin_cases j <;> simp_all [ticketLabel,active,covers,core]
    · have he : i=j := by simpa [ticketLabel,active] using hx
      subst j; exact ht
    · have he : i=j := by simpa [ticketLabel,active] using hx
      subst j; exact hv
  · rw [← number_dealer k,label_numbered,ticket_word]; simp [ticketLabel]
  · intro v
    obtain ⟨v,rfl⟩ := (numbering k).surjective v
    rw [label_numbered,ticket_word]
    rcases v with j | j | j
    · fin_cases j <;> simp +decide [ticketLabel]
    · simp [ticketLabel]
    · simp [ticketLabel]

theorem not_recovers_of_hidden {k} (B : Finset (Fin (6+(k+k))))
    (h₂ : covers Bᶜ (core 2)) (h₃ : covers Bᶜ (core 3)) (h₄ : covers Bᶜ (core 4)) :
    ¬ recovers (wheel k) B := by
  apply nonrecovery_of_disjoint_signal (y := (hiddenSelector k).map (numbering k).toEmbedding)
    (D := Bᶜ) _ (support_from_raw _ _ ?_) ?_ disjoint_compl_right
  · intro v hx; rw [hidden_word] at hx
    rcases v with j | j | j
    · fin_cases j <;> simp_all [hiddenLabel,active,covers,core]
    · simp [hiddenLabel,active] at hx
    · simp [hiddenLabel,active] at hx
  · rw [← number_dealer k,label_numbered,hidden_word]; simp [hiddenLabel]

theorem wheel_eligible (k : ℕ) : eligible (wheel k) := by
  refine ⟨wheel_connected k,⟨Finset.univ, ?_⟩,?_⟩
  · refine ⟨({core 0} : Finset (Site k)).map (numbering k).toEmbedding,
      fun i hi => (hi (Finset.mem_univ i)).elim, ?_, ?_⟩
    · rw [← number_dealer k,label_numbered,direct_word]; simp [directLabel]
    · intro v; obtain ⟨v,rfl⟩ := (numbering k).surjective v
      rw [label_numbered,direct_word]
      rcases v with j | j | j
      · fin_cases j <;> simp +decide [directLabel]
      · simp [directLabel]
      · simp [directLabel]
  · rintro B D ⟨x,hx,xd,xc⟩ ⟨y,hy,yd,yc⟩
    let e := numbering k
    obtain ⟨x,rfl⟩ : ∃ a, x = a.map e.toEmbedding :=
      ⟨x.map e.symm.toEmbedding,by ext i; simp [e]⟩
    obtain ⟨y,rfl⟩ : ∃ a, y = a.map e.toEmbedding :=
      ⟨y.map e.symm.toEmbedding,by ext i; simp [e]⟩
    have act {p : Bool × Bool} (h : p ≠ (false,false)) : active p = true := by
      rcases p with ⟨a,b⟩; cases a <;> cases b <;> simp_all [active]
    have clean {p : Bool × Bool} (h : p ≠ (true,true)) : harmless p = true := by
      rcases p with ⟨a,b⟩; cases a <;> cases b <;> simp_all [harmless]
    obtain ⟨j,hj,ha,hb⟩ := raw_intersects x y
      (act (by simpa only [← label_numbered,number_dealer] using xd))
      (act (by simpa only [← label_numbered,number_dealer] using yd))
      (fun v => clean (by simpa only [← label_numbered] using xc (numbering k v)))
      (fun v => clean (by simpa only [← label_numbered] using yc (numbering k v)))
    cases hv : numbering k j with
    | none => exact (hj ((numbering k).injective (hv.trans (number_dealer k).symm))).elim
    | some i =>
      refine ⟨i, ?_, ?_⟩
      · by_contra hn
        have := hx i hn
        rw [←hv,label_numbered] at this
        simp [this,active] at ha
      · by_contra hn
        have := hy i hn
        rw [←hv,label_numbered] at this
        simp [this,active] at hb

end WheelSecretSharing.ArmedWheel
