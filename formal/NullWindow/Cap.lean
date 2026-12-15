import FactorialThreshold.Joint
import FactorialThreshold.Fibre

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {u b : ℕ} {A S : Submodule K V} {s t : Finset (Submodule K V)}

lemma full_restriction (A S : Submodule K V) (h : ℕ) :
    (strip A (h+1)).map (pull S.subtype (h+1)) = strip (cut S A) (h+1) := by
  obtain ⟨D,hD⟩ := (A ⊔ S).exists_isCompl
  have ha : (A ⊔ D) ⊔ S = ⊤ := by rw [sup_right_comm,hD.sup_eq_top]
  have hc : cut S (A ⊔ D) = cut S A := by
    refine le_antisymm ?_ (Submodule.comap_mono le_sup_left)
    intro x hx
    obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp (show x.val ∈ A ⊔ D from hx)
    have h' : b ∈ A ⊔ S := Submodule.mem_sup.mpr
      ⟨-a,A.neg_mem ha,x,x.property,by rw [←h];abel⟩
    have he := Submodule.disjoint_def.mp hD.disjoint b h' hb
    rw [he,add_zero] at h
    exact (show x.val ∈ A from h ▸ ha)
  refine le_antisymm (band_map S A h) ?_
  rw [←hc,←band_map_eq ha]
  exact Submodule.map_mono (narrower le_sup_left)

lemma upper_delta (j b h : ℕ) :
    (j+b).choose (h+1) ≤ j.choose (h+1) + b*(j+b).choose h := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [←Nat.add_assoc,Nat.choose_succ_succ,Nat.succ_mul]
    have he := Nat.choose_le_choose h (Nat.le_succ (j+b))
    have := Nat.mul_le_mul_left b he
    simp only [Nat.succ_eq_add_one] at he this ⊢
    omega

variable [FiniteDimensional K V]

lemma common_le_cut (ht : t ⊆ s) (S A : Submodule K V) :
    cod (cut S (A ⊔ common t)) ≤ meetRank S A s := by
  refine cod_antitone (sup_le (Submodule.comap_mono le_sup_left) ?_)
  rw [cut_common]
  apply Submodule.comap_mono
  refine le_trans ?_ le_sup_right
  exact (le_iInf fun _ => le_iInf fun hx => common_le (ht hx))

lemma cap_defect (hAS : A ≤ S) (ht : t ⊆ s) (hu : cod S = u)
    (hb : cod (S ⊔ common t) = b) (h : ℕ) :
    finrank K ↥(strip A (h+1) ⊓ bands t (h+1) ⊓ (pull S.subtype (h+1)).ker) ≤
      b*(meetRank S A s + u).choose h := by
  let H := A ⊔ common t
  have hH : cod (S ⊔ H) = b := by unfold H;rw [←sup_assoc,sup_eq_left.mpr hAS,hb]
  have h1 := image_cost (pull S.subtype (h+1)) (strip H (h+1))
  rw [full_restriction,rank_strip,rank_strip,←cut_dim S H,hH] at h1
  have h2 := upper_delta (cod (cut S H)) b h
  have h3 : cod (cut S H) + b ≤ meetRank S A s + u := by
    exact Nat.add_le_add (common_le_cut ht S A)
      (by rw [←hb,←hu];exact cod_antitone le_sup_left)
  have h4 := Nat.mul_le_mul_left b (Nat.choose_le_choose h h3)
  have h5 := Submodule.finrank_mono
    (inf_le_inf_right (pull S.subtype (h+1)).ker (inf_le_inf_left (strip A (h+1)) (bands_le t h)))
  rw [strip_cap] at h5
  change _ ≤ finrank K ↥(strip H (h+1) ⊓ (pull S.subtype (h+1)).ker) at h5
  omega


end NullWindow
end
