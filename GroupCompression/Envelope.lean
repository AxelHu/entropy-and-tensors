import GroupCompression.Finish
import GroupCompression.Characteristic

/-! Adjoin the derived group to make arbitrary subgroups into normal lattice entries. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
variable {G : Type*} [Group G]

def enlarge (L : Subgroup G) : NG G := by
  have hm : (L ⊔ commutator G : Subgroup G).Normal := by
    apply commutator_top_right_le_iff.mp
    exact (commutator_mono le_top le_rfl).trans le_sup_right
  exact ⟨_,hm⟩

lemma cut_sup {L R B M : Subgroup G} [M.Normal] (h : ⁅L,B⁆ ≤ M) (k : ⁅R,B⁆ ≤ M) :
    ⁅L ⊔ R,B⁆ ≤ M := by
  have he (X : Subgroup G) : X ≤ M ↔ X.map (mk' M) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,ker_mk']
  rw [he,map_commutator,commutator_eq_bot_iff_le_centralizer] at h k ⊢
  rw [Subgroup.map_sup]
  exact sup_le h k

def comb : ℕ → Word
  | 0 => .slot
  | n+1 => .node (comb n) .slot

lemma degree_comb (n : ℕ) : (comb n).degree = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [comb,Word.degree,ih]

lemma comb_step (n : ℕ) (L : Subgroup G) :
    (comb (n+1)).on L = ⁅(comb n).on L,L⁆ := rfl

lemma comb_map {H : Type*} [Group H] (f : G →* H) (n : ℕ) (L : Subgroup G) :
    ((comb n).on L).map f = (comb n).on (L.map f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [comb_step,map_commutator,ih,comb_step]

lemma comb_mono (n : ℕ) {L K : Subgroup G} (h : L ≤ K) :
    (comb n).on L ≤ (comb n).on K := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih h

lemma comb_top (n : ℕ) : (comb n).on (⊤ : Subgroup G) = lowerCentralSeries G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [comb_step,ih]
    rfl

lemma comb_cap (n : ℕ) (L : Subgroup G) : (comb n).on L ≤ lowerCentralSeries G n :=
  (comb_mono n le_top).trans_eq (comb_top n)

lemma jump_two (n : ℕ) :
    ⁅commutator G,lowerCentralSeries G n⁆ ≤ lowerCentralSeries G (n+2) := by
  let M := lowerCentralSeries G (n+2)
  have he (X : Subgroup G) : X ≤ M ↔ X.map (mk' M) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,ker_mk']
  have h : ⁅⁅lowerCentralSeries G n,⊤⁆,⊤⁆ ≤ M := le_rfl
  change ⁅⁅⊤,⊤⁆,lowerCentralSeries G n⁆ ≤ M
  rw [he,map_commutator,map_commutator] at h ⊢
  apply commutator_commutator_eq_bot_of_rotate _ h
  rwa [commutator_comm ((⊤ : Subgroup G).map (mk' M))]

lemma down (n : ℕ) : lowerCentralSeries G (n+1) ≤ lowerCentralSeries G n :=
  commutator_le_left (lowerCentralSeries G n) ⊤

lemma comb_enlarge (n : ℕ) (L : Subgroup G) :
    (comb n).on (enlarge L).val ≤ (comb n).on L ⊔ lowerCentralSeries G (n+1) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let C := (comb (n+1)).on L ⊔ lowerCentralSeries G (n+2)
    have h : C ≤ lowerCentralSeries G (n+1) := sup_le (comb_cap _ L) (down _)
    haveI : C.Normal := commutator_top_right_le_iff.mp
      ((commutator_mono h le_rfl).trans (show lowerCentralSeries G (n+2) ≤ C from le_sup_right))
    rw [comb_step]
    change _ ≤ C
    apply (commutator_mono ih le_rfl).trans
    refine cut_sup ?_ ((commutator_mono le_rfl le_top).trans
      (show lowerCentralSeries G (n+2) ≤ C from le_sup_right))
    rw [commutator_comm]
    change ⁅L ⊔ commutator G,(comb n).on L⁆ ≤ C
    apply cut_sup
    · rw [commutator_comm]; exact le_sup_left
    exact (commutator_mono le_rfl (comb_cap n L)).trans
      ((jump_two n).trans le_sup_right)

lemma cost_enlarge (L : Subgroup G) :
    ⁅(enlarge L).val,(enlarge L).val⁆ ≤ ⁅L,L⁆ ⊔ lowerCentralSeries G 2 :=
  comb_enlarge 1 L

lemma detects {I : Type*} [Finite I] [Nonempty I] [Finite G]
    {R P : NG G} {Y : I → NG G} {u : ℝ} (hu : 0 < u)
    (h : Wide (logScale G) (nbot G) R Y u)
    (hm : P ≤ R) (hY : ∀ i, Y i ≤ P) : R ≤ P := by
  by_contra hn
  have ht := mul_pos hu (sub_pos.mpr ((logScale G).strict (lt_of_le_not_ge hm hn)))
  have he := h.2 P (zero_le P) hm
  simp_rw [inf_eq_right.mpr (hY _),sub_self,avg_const] at he
  exact ht.not_ge he

lemma law_comb {I : Type*} [Finite I] [Nonempty I] [Finite G] [Group.IsNilpotent G]
    {L : I → Subgroup G} {r : ℝ} {n : ℕ} (hr : ((n+1:ℕ):ℝ) - 1 < r * (n+1:ℕ))
    (hw : Wide (logScale G) (nbot G) (ntop G) (fun i => enlarge (L i)) r)
    (hl : ∀ i, (comb n).on (L i) = ⊥) : lowerCentralSeries G n = ⊥ := by
  have hh := (comb n).propagate (pairing G) bracket_left bracket_right hw
  rw [degree_comb] at hh
  let M : NG G := ⟨lowerCentralSeries G (n+1),
    show (lowerCentralSeries G (n+1)).Normal from inferInstance⟩
  have he : ((comb n).val bracket (ntop G)).val = lowerCentralSeries G n :=
    ((comb n).realize _).trans (comb_top n)
  have hM : M ≤ (comb n).val bracket (ntop G) := by
    change lowerCentralSeries G (n+1) ≤ ((comb n).val bracket (ntop G)).val
    rw [he]
    exact down _
  have hm (i : I) : (comb n).val bracket (enlarge (L i)) ≤ M := by
    change ((comb n).val bracket (enlarge (L i))).val ≤ lowerCentralSeries G (n+1)
    rw [Word.realize]
    have hv := comb_enlarge n (L i)
    rw [hl i,bot_sup_eq] at hv
    exact hv
  have h : lowerCentralSeries G n ≤ lowerCentralSeries G (n+1) :=
    he.symm.le.trans (detects (by linarith) hh hM hm)
  have hv (k : ℕ) : lowerCentralSeries G n ≤ lowerCentralSeries G k := by
    induction k with
    | zero => exact le_top
    | succ k ih => exact h.trans (commutator_mono ih le_rfl)
  obtain ⟨k,hk⟩ := nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  exact eq_bot_iff.mpr (hk ▸ hv k)

end GroupCompression
