import ExteriorEntropy.Purchase

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

lemma mixed_upper (s : Finset (Submodule K V)) (hr : cod H = r) (k : ℕ) :
    volume (insert H s) k ≤ r.choose k + volume s k := by
  have h1 := (strip H k).finrank_sup_add_finrank_inf_eq (bands s k)
  rw [rank_strip,hr] at h1
  rw [volume,bands_insert,volume]
  omega

lemma limited (s : Finset (Submodule K V)) (ht : uniform t r) (k : ℕ) :
    volume (s ∪ t) k ≤ volume s k + t.card * r.choose k := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [union_insert,card_insert_of_notMem hi,Nat.succ_mul]
    have := mixed_upper (s ∪ t) (ht i (mem_insert_self ..)) k
    have := ih (fun _ h => ht _ (mem_insert_of_mem h))
    omega

lemma width_limit (hs : uniform s r) : width s ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty =>
    have htop : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
    simp [width,common,htop]
  | @insert i s hi ih =>
    have h1 := ih (fun _ h => hs _ (mem_insert_of_mem h))
    have h2 := cod_lattice i (common s)
    rw [hs i (mem_insert_self ..)] at h2
    rw [width,common_insert,card_insert_of_notMem hi,Nat.succ_mul]
    unfold width at h1
    omega

lemma full_width (hs : uniform s r) (hw : width s = s.card * r) : separated s := by
  intro H hH
  have h1 := width_limit (s := s.erase H)
    (r := r) (fun _ h => hs _ (mem_of_mem_erase h))
  have h2 := cod_lattice H (common (s.erase H))
  have h3 : H ⊓ common (s.erase H) = common s := by
    rw [←common_insert,insert_erase hH]
  rw [h3,hs H hH] at h2
  have h4 : (s.erase H).card + 1 = s.card := card_erase_add_one hH
  rw [←h4,Nat.succ_mul] at hw
  unfold width at h1 hw
  apply cod_eq le_top
  have htop : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
  omega

lemma bill_if_mixed (hs : uniform s r) (hr : cod H = r)
    (hm : 0 < cod (H ⊔ common s))
    (hv : volume s (k+2) < volume (insert H s) (k+2)) :
    pressure s r (k+2) + 1 ≤ pressure (insert H s) r (k+2) := by
  have hp := pressure_eq hs (k+1)
  have hp' := pressure_eq (s := insert H s) (r := r)
    (fun A h => by rcases mem_insert.mp h with rfl|h; exact hr;exact hs A h) (k+1)
  have he : width (insert H s) + cod (H ⊔ common s) = r + width s := by
    rw [width,common_insert,cod_lattice,hr];rfl
  have hi : cod (H ⊔ common s) ≤ r := (cod_antitone le_sup_left).trans hr.le
  have hh := price s H (k+1)
  rw [hr] at hh
  rcases hi.eq_or_lt with hh' | hh'
  · have hw : width (insert H s) = width s := by omega
    rw [hw] at hp'
    have := Nat.mul_lt_mul_of_pos_left hv (hm.trans_le hi)
    nlinarith only [hp,hp',this]
  have hc : 0 < r.choose (k+2) := by
    have := mixed_upper s hr (k+2)
    omega
  have hg := step_gap hh' hm (Nat.succ_pos k)
  nlinarith only [hp,hp',hc,hg,Nat.mul_le_mul_left r hh,
    congrArg (· * r.choose (k+2)) he]


end ExteriorEntropy
end
