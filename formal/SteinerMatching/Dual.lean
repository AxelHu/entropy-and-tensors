import SteinerMatching.Selection

/-! Odd-cut prices for arbitrary symmetric weights. All odd sets are allowed at
this stage; in particular there is no issue with singleton perturbations. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

abbrev Point (ι : Type*) := (ι → ℝ) × (Finset ι → ℝ)
abbrev Matrix (ι : Type*) := ι → ι → ℝ

def edge (i j : ι) : Point ι →ₗ[ℝ] ℝ where
  toFun p := p.1 i+p.1 j-price p.2 i j
  map_add' := by
    intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,price,add_mul,sum_add_distrib];ring
  map_smul' := by
    intros; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,price,mul_assoc,← mul_sum];ring

def expense : Point ι →ₗ[ℝ] ℝ where
  toFun p := (∑ i, p.1 i) - ∑ s, p.2 s
  map_add' := by
    intros;simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib];ring
  map_smul' := by
    intros;simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,← mul_sum];ring

def penalty (w : Finset ι → ℝ) : Point ι →ₗ[ℝ] ℝ where
  toFun p := ∑ s, p.2 s*w s
  map_add' := by intros;simp [add_mul,sum_add_distrib]
  map_smul' := by intros;simp [mul_assoc,← mul_sum]

def size (s : Finset ι) := (s.card:ℝ)
def load (s : Finset ι) := size s*(k-size s)

abbrev Checks (ι : Type*) := {ij : ι × ι // ij.1≠ij.2} ⊕ Finset ι ⊕
  {s : Finset ι // ¬ Odd s.card}

def atSide (s : Finset ι) : Point ι →ₗ[ℝ] ℝ where
  toFun p := p.2 s
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def constraints (D : Matrix ι) : Poly (Checks ι) (Point ι) where
  f := Sum.elim (fun ij => edge ij.val.1 ij.val.2)
    (Sum.elim atSide (fun s => -atSide s.val))
  b := Sum.elim (fun ij => D ij.val.1 ij.val.2) (fun _ => 0)

structure Valid (D : Matrix ι) (p : Point ι) : Prop where
  upper : ∀ i j, i ≠ j → D i j ≤ edge i j p
  pos : ∀ s, 0 ≤ p.2 s
  odd : ∀ s, ¬ Odd s.card → p.2 s = 0

structure Move (D : Matrix ι) (p v : Point ι) : Prop where
  upper : ∀ i j, i ≠ j → D i j = edge i j p → 0 ≤ edge i j v
  pos : ∀ s, p.2 s = 0 → 0 ≤ v.2 s
  odd : ∀ s, ¬ Odd s.card → v.2 s = 0

structure Opt (D : Matrix ι) (p : Point ι) : Prop extends Valid D p where
  test : ∀ v, Move D p v → 0 ≤ expense v ∧
    (expense v ≤ 0 → 0 ≤ penalty size v ∧ (penalty size v ≤ 0 → 0 ≤ penalty load v))

lemma edge_val (i j : ι) (p : Point ι) :
    edge i j p = p.1 i+p.1 j-price p.2 i j := rfl
omit [DecidableEq ι] in
lemma expense_val (p : Point ι) :
    expense p = (∑ i, p.1 i) - ∑ s, p.2 s := rfl
omit [DecidableEq ι] in
lemma penalty_val (w : Finset ι → ℝ) (p : Point ι) :
    penalty w p = ∑ s, p.2 s*w s := rfl

lemma edge_comm (i j : ι) (p : Point ι) : edge i j p = edge j i p := by
  rw [edge_val,edge_val,price_symm,add_comm]

variable {D : Matrix ι} {p v : Point ι}
lemma feasible : (constraints D).Feasible p ↔ Valid D p := by
  constructor
  · intro hp
    have ha (s) : 0 ≤ p.2 s := hp (.inr (.inl s))
    refine ⟨fun i j h => hp (.inl ⟨(i,j),h⟩),ha,fun s hs => ?_⟩
    have h : 0 ≤ -p.2 s := hp (.inr (.inr ⟨s,hs⟩))
    exact le_antisymm (neg_nonneg.mp h) (ha _)
  · rintro ⟨h,hn,ho⟩ (⟨⟨i,j⟩,hij⟩|s|⟨s,hs⟩)
    · exact h i j hij
    · exact hn s
    change 0 ≤ -p.2 s
    rw [ho s hs,neg_zero]

lemma Move.preserve (h : Move D p v) : (constraints D).Preserves p v := by
  rintro (⟨⟨i,j⟩,hij⟩|s|⟨s,hs⟩) he
  · exact h.upper i j hij he
  · exact h.pos s he.symm
  change 0 ≤ -v.2 s
  rw [h.odd s hs,neg_zero]

end SteinerMatching.Dual
