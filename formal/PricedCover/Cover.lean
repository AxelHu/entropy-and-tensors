import PricedCover.Tags

/-! General support profiles: charge the sum on any one permitted team.
Permitting all tags in the vanishing test will not reduce the optimum. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

abbrev Family (I : Type) := Finset (Finset I)

def Valid (F : Family I) : Prop := F.Nonempty ∧ ∀ s ∈ F, s.Nonempty
def gain (F : Family I) (t : I → ℕ) := F.sup fun s => ∑ i ∈ s, t i

lemma gain_achieved {F : Family I} (h : Valid F) (t : I → ℕ) :
    ∃ s ∈ F, gain F t = ∑ i ∈ s, t i :=
  exists_mem_eq_sup F h.1 _

lemma gain_monotone (F : Family I) {t u : I → ℕ} (h : ∀ i, t i ≤ u i) :
    gain F t ≤ gain F u := by
  apply Finset.sup_le
  intro s hs
  exact (sum_le_sum fun i _ => h i).trans (le_sup (f:=fun a => ∑ i ∈ a, u i) hs)

lemma focus {F : Family I} (h : Valid F) (t : I → ℕ) :
    ∃ j, ∀ (u : I → ℕ) (d : ℕ), (∀ i, t i ≤ u i) →
      t j + d ≤ u j → gain F t + d ≤ gain F u := by
  classical
  obtain ⟨s,hs,e⟩ := gain_achieved h t
  obtain ⟨j,hj⟩ := h.2 s hs
  refine ⟨j,fun u d ht hd => ?_⟩
  rw [e]
  apply le_trans _ (le_sup (f:=fun a => ∑ i ∈ a, u i) hs)
  change _ ≤ ∑ i ∈ s, u i
  rw [←sum_erase_add _ _ hj,←sum_erase_add _ u hj,add_assoc]
  exact Nat.add_le_add (sum_le_sum fun i _ => ht i) hd

def Covers (F : Family I) (c : (I → V) → ℕ) (a : I → V → ℕ) : Prop :=
  ∀ e, c e ≤ gain F fun i => a i (e i)

def cost [Fintype I] [Fintype V] (a : I → V → ℕ) := ∑ i, ∑ v, a i v

variable [Fintype I] [DecidableEq I] [Fintype V]
  (c : (I → V) → ℕ)
  {F : Family I}

lemma augment_ge (h : Valid F) (a : I → V → ℕ) (d : (I → V) → ℕ)
    (hd : ∀ e, c e ≤ gain F (fun i => a i (e i)) + d e) :
    ∃ b, Covers F c b ∧ cost b = cost a + ∑ e, d e ∧ a ≤ b := by
  classical
  choose j hj using fun e : I → V => focus h (fun i => a i (e i))
  let inc := fun (e : I → V) (i : I) (v : V) =>
    if j e = i then if e i = v then d e else 0 else 0
  let b := fun i v => a i v + ∑ e, inc e i v
  refine ⟨b,fun e => (hd e).trans ?_,?_,fun _ _ => Nat.le_add_right _ _⟩
  · apply hj e
    · exact fun _ => Nat.le_add_right _ _
    · apply Nat.add_le_add_left
      have s := single_le_sum (f:=fun f => inc f (j e) (e (j e)))
        (fun _ _ => Nat.zero_le _) (mem_univ e)
      simpa [inc] using s
  · unfold cost
    simp only [b,sum_add_distrib]
    congr 1
    calc
      _ = ∑ i, ∑ e, ∑ v, inc e i v := by
        apply sum_congr rfl;intro i _;rw [sum_comm]
      _ = ∑ e, ∑ i, ∑ v, inc e i v := sum_comm
      _ = ∑ e, d e := by
        apply sum_congr rfl
        intro e _
        rw [sum_eq_single_of_mem (j e) (mem_univ _) (by
          intro i _ hi;simp [inc,hi.symm])]
        simp [inc]

lemma augment (h : Valid F) (a : I → V → ℕ) (d : (I → V) → ℕ)
    (hd : ∀ e, c e ≤ gain F (fun i => a i (e i)) + d e) :
    ∃ b, Covers F c b ∧ cost b = cost a + ∑ e, d e := by
  obtain ⟨b,hb,eq,_⟩ := augment_ge c h a d hd
  exact ⟨b,hb,eq⟩

def volume (K : I → Obs p m V) (L : Obs p m (I → V)) :=
  (∏ i, size (K i)) * size L

end
end PricedCover
