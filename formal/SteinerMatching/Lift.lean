import SteinerMatching.Collapse

/-! A contracted dual lifts to a feasible direction. Its coefficient on the old
priced blossom may have either sign: only a short step is needed. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

def contract (D : Matrix ι) (r : ι → ℝ) {S : Finset ι} (b : Out S → ι) : Matrix (Smaller S)
  | none, none => 0
  | none, some j => D (b j) j-r (b j)
  | some i, none => D (b i) i-r (b i)
  | some i, some j => D i j

variable {D : Matrix ι} {p : Point ι} {S : Finset ι}

lemma contract_symm (sym : ∀ i j, D i j=D j i) (r : ι → ℝ) (b : Out S → ι) :
    ∀ i j, contract D r b i j = contract D r b j i := by
  rintro (_|i) (_|j) <;> first | rfl | exact sym i j

def liftR (p : Point ι) (q : Point (Smaller S)) (i : ι) :=
  if h : i∈Sᶜ then q.1 (some ⟨i,h⟩) else p.1 i

lemma liftR_in (p : Point ι) (q : Point (Smaller S)) {i : ι} (hi : i∈S) :
    liftR p q i = p.1 i := by simp [liftR,hi]
lemma liftR_out (p : Point ι) (q : Point (Smaller S)) (i : Out S) :
    liftR p q i.val = q.1 (some i) := dif_pos i.property

def extend (p : Point ι) (q : Point (Smaller S)) : Point ι :=
  (liftR p q,0) + (-q.1 none) • cut S + pull S q

lemma extend_cost (p : Point ι) (q : Point (Smaller S)) :
    expense (extend p q) = (∑ i ∈ S, p.1 i) + expense q := by
  rw [extend,map_add,map_add,pull_expense,expense_val,map_smul,smul_eq_mul,cut_expense]
  simp only [sum_const_zero,Pi.zero_apply,sub_zero]
  rw [pull_sum S,sum_congr (s₂:=S) rfl (fun i hi => liftR_in p q hi)]
  simp only [liftR_out,expense_val,Fintype.sum_option]
  ring

lemma extend_edge (p : Point ι) (q : Point (Smaller S)) (i j : ι) :
    edge i j (extend p q)=liftR p q i+liftR p q j+q.1 none*sep S i j-
      price q.2 (collapse S i) (collapse S j) := by
  rw [extend,map_add,map_add,pull_edge,map_smul,smul_eq_mul,cut_edge,edge_val]
  simp [price,sub_eq_add_neg]

variable {b : Out S → ι} {q : Point (Smaller S)}
lemma extend_cross (hm : ∀ j, ∀ i∈S, D i j.val-p.1 i ≤ D (b j) j.val-p.1 (b j))
    (hq : Valid (contract D p.1 b) q) {i : ι} (hi : i∈S) (j : Out S) :
    D i j.val ≤ edge i j.val (extend p q) := by
  have hj := mem_compl.mp j.property
  have hu := hq.upper none (some j) (by simp)
  rw [edge_val,contract] at hu
  rw [extend_edge,collapse_in hi,collapse_out,liftR_in _ _ hi,liftR_out]
  rw [show sep S i j.val=1 by simp [sep,hi,hj]]
  linarith only [hm j i hi,hu]

lemma Valid.lift_edge (a : Valid D p) (sym : ∀ i j, D i j=D j i)
    (hm : ∀ j : Out S, ∀ i∈S, D i j.val-p.1 i ≤ D (b j) j.val-p.1 (b j))
    (hq : Valid (contract D p.1 b) q) {i j : ι} (hn : i≠j) :
    D i j ≤ edge i j (extend p q) := by
  by_cases hi : i∈S
  · by_cases hj : j∈S
    · rw [extend_edge,collapse_in hi,collapse_in hj,liftR_in _ _ hi,liftR_in _ _ hj,price_refl,
        show sep S i j=0 by simp [sep,hi,hj]]
      have hp : 0 ≤ price p.2 i j := sum_nonneg fun s _ => mul_nonneg (a.pos s) (sep_nonneg s i j)
      have ha := a.upper _ _ hn
      rw [edge_val] at ha
      linarith
    exact extend_cross hm hq hi ⟨j,mem_compl.mpr hj⟩
  by_cases hj : j∈S
  · rw [sym,edge_comm];exact extend_cross hm hq hj ⟨i,mem_compl.mpr hi⟩
  let u : Out S := ⟨i,mem_compl.mpr hi⟩
  let v : Out S := ⟨j,mem_compl.mpr hj⟩
  have hu := hq.upper (some u) (some v) (fun e => hn (congrArg Subtype.val (Option.some.inj e)))
  rw [edge_val,contract] at hu
  change D u.val v.val ≤ edge u.val v.val (extend p q)
  rw [extend_edge,collapse_out,collapse_out,liftR_out,liftR_out,
    show sep S u.val v.val=0 by change sep S i j=0;simp [sep,hi,hj],mul_zero,add_zero]
  exact hu

lemma Opt.lift (a : Opt D p) (sym : ∀ i j, D i j=D j i) (hs : 0 < p.2 S)
    (hm : ∀ j : Out S, ∀ i∈S, D i j.val-p.1 i ≤ D (b j) j.val-p.1 (b j))
    (hq : Valid (contract D p.1 b) q) :
    expense p ≤ (∑ i ∈ S, p.1 i) + expense q := by
  have hp := pull_legal (a.priced hs) p hq
  have he : Move D p (extend p q-p) := by
    constructor
    · intro i j hn he
      rw [map_sub,sub_nonneg,← he];exact a.lift_edge sym hm hq hn
    · intro t ht
      have hn : S≠t := fun e => hs.ne' (e.symm ▸ ht)
      simpa [extend,ht,hn] using hp.pos t ht
    intro t ht
    have hn : S≠t := fun e => ht (e ▸ a.priced hs)
    simp [extend,a.odd _ ht,hn,hp.odd _ ht]
  have hc := (a.test _ he).1
  rw [map_sub,extend_cost,sub_nonneg] at hc
  exact hc

end SteinerMatching.Dual
