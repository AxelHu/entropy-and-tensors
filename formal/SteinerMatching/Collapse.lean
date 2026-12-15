import SteinerMatching.Steps

/-! Contracting an odd set. Odd prices pull back along the quotient. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

abbrev Out (S : Finset ι) := ↥(Sᶜ : Finset ι)
abbrev Smaller (S : Finset ι) := Option (Out S)

def collapse (S : Finset ι) (x : ι) : Smaller S :=
  if h : x ∈ Sᶜ then some ⟨x,h⟩ else none

lemma collapse_in {S : Finset ι} {i : ι} (hi : i ∈ S) : collapse S i = none := by
  simp [collapse,hi]
lemma collapse_out {S : Finset ι} (i : Out S) : collapse S i.val = some i :=
  dif_pos i.property

def expand (S : Finset ι) (t : Finset (Smaller S)) : Finset ι :=
  univ.filter fun i => collapse S i ∈ t

lemma pull_sum {M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M) :
    (∑ i, f i) = (∑ i∈S, f i) + ∑ i : Out S, f i.val := by
  rw [sum_coe_sort,sum_add_sum_compl]

lemma expand_odd {S : Finset ι} (hs : Odd S.card) {t : Finset (Smaller S)}
    (ht : Odd t.card) : Odd (expand S t).card := by
  let f := fun i : Smaller S => if i∈t then (1:ℕ) else 0
  have he : (expand S t).card = ∑ i, f (collapse S i) := by simp [expand,f,sum_boole]
  have he' : t.card = ∑ i, f i := by simp [f]
  rw [he,pull_sum S]
  have ha (i) (hi : i ∈ S) : f (collapse S i) = f none := by rw [collapse_in hi]
  rw [sum_congr (s₂:=S) rfl ha,sum_const,smul_eq_mul]
  simp only [collapse_out]
  rw [he',Fintype.sum_option] at ht
  rw [Nat.odd_iff] at hs ht ⊢
  have hf : f none = 0 ∨ f none = 1 := by unfold f;split <;> simp
  rcases hf with h|h <;> rw [h] at ht ⊢ <;> simp only [mul_one,mul_zero] <;> omega

lemma expand_sep (S : Finset ι) (t : Finset (Smaller S)) (i j : ι) :
    sep (expand S t) i j = sep t (collapse S i) (collapse S j) := by
  simp [expand,sep]

def pull (S : Finset ι) (q : Point (Smaller S)) : Point ι :=
  ∑ t, q.2 t • cut (expand S t)

lemma pull_edge (S : Finset ι) (q : Point (Smaller S)) (i j : ι) :
    edge i j (pull S q) = -price q.2 (collapse S i) (collapse S j) := by
  simp [pull,price,expand_sep,smul_eq_mul]
lemma pull_expense (S : Finset ι) (q : Point (Smaller S)) :
    expense (pull S q) = -∑ t, q.2 t := by
  simp [pull,smul_eq_mul]

lemma pull_legal {S : Finset ι} (hs : Odd S.card) (p : Point ι)
    {D : Matrix (Smaller S)} {q : Point (Smaller S)} (h : Valid D q) : Legal p (pull S q) := by
  apply Legal.sum
  intro t _
  rcases (h.pos t).eq_or_lt with he|he
  · rw [← he,zero_smul]; exact ⟨fun _ _ => le_rfl,fun _ _ => rfl⟩
  constructor
  · intro s _
    simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,cut_snd]
    split <;> simp [he.le]
  intro s hn
  have hne : expand S t ≠ s := by rintro rfl;exact hn (expand_odd hs (h.priced he))
  simp [hne]

end SteinerMatching.Dual
