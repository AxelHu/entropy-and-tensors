import NullWindow.Germ

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

def cluster (H : Submodule K V) (t : Finset (Submodule K V)) (k : ℕ) :=
  strip H (k+2) ⊔ (bands t (k+2) ⊓ germ H (k+1))

lemma cluster_ambient (H : Submodule K V) (t : Finset (Submodule K V)) (k : ℕ) :
    cluster H t k ≤ strip (H ⊓ common t) (k+2) :=
  sup_le (below inf_le_left _) (inf_le_left.trans ((bands_le _ _).trans (below inf_le_right _)))

lemma cluster_germ (H : Submodule K V) (t : Finset (Submodule K V)) (k : ℕ) :
    cluster H t k ≤ germ H (k+1) :=
  sup_le (pure H _) inf_le_right

lemma bands_mono (ht : t ⊆ s) (k : ℕ) : bands t k ≤ bands s k :=
  iSup_le fun A => iSup_le fun hA => le_iSup_of_le A (le_iSup_of_le (ht hA) le_rfl)

variable [FiniteDimensional K V]

lemma res_anti {X Y : Submodule K V} (R : Submodule K V) (hs : X ≤ Y) :
    residue Y R ≤ residue X R := by
  have h := Submodule.finrank_mono (inf_le_inf_left R hs)
  unfold residue
  omega

lemma cluster_gain (H A : Submodule K V) (t : Finset (Submodule K V)) (k : ℕ) :
    (cod A-cod (A ⊔ (H ⊓ common t))) * (cod (A ⊔ H)).choose (k+1) +
    finrank K (cluster H t k) ≤ finrank K (cluster H (insert A t) k) := by
  let X := strip A (k+2) ⊓ germ H (k+1)
  have h1 := (germ_growth A H _ (inf_le_left : H ⊓ common t ≤ H) k).trans
    (res_anti X (cluster_ambient H t k))
  have h2 : X ⊔ cluster H t k ≤ cluster H (insert A t) k := by
    rw [cluster,cluster,bands_insert]
    exact sup_le (le_sup_of_le_right (inf_le_inf_right _ le_sup_left))
      (sup_le_sup_left (inf_le_inf_right _ le_sup_right) _)
  refine (Nat.add_le_add_right h1 _).trans ?_
  rw [residue_eq]
  exact Submodule.finrank_mono h2

theorem cluster_price (H : Submodule K V) (hp : ∀ A ∈ t, r ≤ cod (A ⊔ H)) (k : ℕ) :
    (cod (H ⊓ common t)-cod H) * r.choose (k+1) + (cod H).choose (k+2) ≤
      finrank K (cluster H t k) := by
  induction t using Finset.induction_on with
  | empty =>
    have he : common (∅ : Finset (Submodule K V)) = ⊤ :=
      top_unique (le_iInf fun A => le_iInf fun hA => (notMem_empty A hA).elim)
    rw [he,inf_top_eq,Nat.sub_self,zero_mul,zero_add,← rank_strip]
    exact Submodule.finrank_mono le_sup_left
  | @insert A t _ ih =>
    specialize ih (fun _ hi => hp _ (mem_insert_of_mem hi))
    have h1 := cluster_gain H A t k
    have h2 := cod_lattice A (H ⊓ common t)
    have h3 := cod_antitone (le_sup_left : A ≤ A ⊔ (H ⊓ common t))
    have h4 := cod_antitone (inf_le_left : H ⊓ common t ≤ H)
    have h5 := Nat.mul_le_mul_left (cod A-cod (A ⊔ (H ⊓ common t)))
      (Nat.choose_le_choose (k+1) (hp A (mem_insert_self ..)))
    rw [common_insert,inf_left_comm H A,show cod (A ⊓ (H ⊓ common t)) - cod H =
      cod A-cod (A ⊔ (H ⊓ common t))+(cod (H ⊓ common t)-cod H) by omega,
      add_mul,add_assoc]
    exact (Nat.add_le_add h5 ih).trans h1


end NullWindow
end
