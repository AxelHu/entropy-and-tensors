import SteinerMatching.Optimal

/-! Elementary transfers of vertex and cut prices. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

def vertex (i : ι) : Point ι := (fun j => if i=j then 1 else 0,0)
def cut (s : Finset ι) : Point ι := (0,fun u => if s=u then 1 else 0)

omit [Fintype ι] in
@[simp] lemma vertex_snd (i : ι) (s : Finset ι) : (vertex i).2 s=0 := rfl
omit [Fintype ι] in
@[simp] lemma cut_snd (s t : Finset ι) : (cut s).2 t=if s=t then 1 else 0 := rfl

@[simp] lemma vertex_expense (i : ι) : expense (vertex i) = 1 := by
  simp [expense_val,vertex]
@[simp] lemma cut_expense (s : Finset ι) : expense (cut s) = -1 := by
  simp [expense_val,cut]
@[simp] lemma vertex_penalty (w : Finset ι → ℝ) (i : ι) : penalty w (vertex i) = 0 := by
  simp [penalty_val]
@[simp] lemma cut_penalty (w : Finset ι → ℝ) (s : Finset ι) : penalty w (cut s) = w s := by
  simp [penalty_val,ite_mul]
@[simp] lemma vertex_edge (i j l : ι) : edge i j (vertex l) =
    (if l=i then 1 else 0)+(if l=j then 1 else 0) := by
  simp [edge_val,vertex,price]
@[simp] lemma cut_edge (i j : ι) (s : Finset ι) : edge i j (cut s) = -sep s i j := by
  simp [edge_val,price,cut,ite_mul]

variable {D : Matrix ι} {p v w : Point ι}
structure Legal (p v : Point ι) : Prop where
  pos : ∀ s, p.2 s = 0 → 0 ≤ v.2 s
  odd : ∀ s, ¬ Odd s.card → v.2 s = 0
omit [Fintype ι] [DecidableEq ι] in
lemma Legal.add (a : Legal p v) (b : Legal p w) : Legal p (v+w) :=
  ⟨fun s hs => add_nonneg (a.pos s hs) (b.pos s hs),
    fun s hs => by simp [a.odd s hs,b.odd s hs]⟩
omit [Fintype ι] [DecidableEq ι] in
lemma Legal.sum {α : Type*} (s : Finset α) (f : α → Point ι) (h : ∀ i ∈ s, Legal p (f i)) :
    Legal p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp;exact ⟨fun _ _ => le_rfl,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Fintype ι] in
lemma legal_vertex (p : Point ι) (i : ι) : Legal p (vertex i) :=
  ⟨fun _ _ => le_rfl,fun _ _ => rfl⟩
omit [Fintype ι] in
lemma legal_neg (p : Point ι) (i : ι) : Legal p (-vertex i) := by
  constructor <;> intros <;> simp
omit [Fintype ι] in
lemma legal_cut (p : Point ι) {s : Finset ι} (h : Odd s.card) : Legal p (cut s) := by
  constructor
  · intro t _;rw [cut_snd];split <;> norm_num
  intro t ht
  rw [cut_snd,if_neg (by rintro rfl;contradiction)]
lemma Opt.remove (a : Opt D p) {s : Finset ι} (hs : 0 < p.2 s) : Legal p (-cut s) := by
  have ho := a.priced hs
  constructor
  · intro t ht;simp [show s ≠ t by rintro rfl;exact hs.ne' ht]
  intro t ht;simp [show s ≠ t by rintro rfl;contradiction]
lemma Opt.reject (a : Opt D p) (hv : Legal p v)
    (he : ∀ i j, i≠j → D i j=edge i j p → 0 ≤ edge i j v)
    (hc : expense v < 0 ∨ expense v ≤ 0 ∧
      (penalty size v < 0 ∨ penalty size v ≤ 0 ∧ penalty load v < 0)) : False := by
  obtain ⟨h₁,ht⟩ := a.test v ⟨he,hv.pos,hv.odd⟩
  rcases hc with h|⟨h,h'|⟨h',h''⟩⟩
  · exact h.not_ge h₁
  · exact h'.not_ge (ht h).1
  exact h''.not_ge ((ht h).2 h')

end SteinerMatching.Dual
