import WeakEmbeddings.Weak
import WeakEmbeddings.Open
import AffineEmbeddings
import WeakEmbeddings.Segment

/-! Cut and action identities, to state the theorem without local definitions. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {p q : Sim F} {s : ℝ}


lemma OpenCondition.clusters [FiniteDimensional ℝ F] [Fintype A]
    (h : OpenCondition ψ) (hy : Attr ψ Y) : Clusters ψ Y := by
  obtain ⟨_,_,hδ,hp⟩ := h.probe
  exact hp.clusters hδ hy

lemma cut_drop {u : List A} (h : Cut ψ s u) (hs : s < 1) :
    s < (word ψ u.dropLast).r := by
  induction u generalizing s with
  | nil => exact hs
  | cons i v ih =>
    cases v with
    | nil => exact hs
    | cons j v =>
      have ht := ih h.2 h.2.1
      change s < (word ψ (i :: (j :: v).dropLast)).r
      rw [word_r_cons,mul_comm]
      exact (div_lt_iff₀ (ψ i).pos).mp ht

lemma act_fold (ψ : A → Sim F) (u : List A) (x : F) :
    (word ψ u).act x = u.foldr (fun j y => (ψ j).act y) x := by
  induction u with
  | nil => simp
  | cons i v ih => rw [word_act_cons,ih]; rfl

lemma raw_tests [Nontrivial F] {Z : Finset F} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ u v, (word ψ u).act ≠ (word ψ v).act →
      ∃ z ∈ Z, (word ψ u).r*δ ≤ dist ((word ψ u).act z) ((word ψ v).act z)) :
    WeakSeparation ψ := by
  refine ⟨Z,δ,hd,?_⟩
  intro u v hn
  obtain ⟨z,hz,h'⟩ := h u v (fun he => hn (act_ext (congrFun he)))
  refine ⟨z,hz,?_⟩
  apply le_of_mul_le_mul_left _ (word ψ u).pos
  rw [← Sim.dist_act,Sim.act_back]
  exact h'

lemma raw_clusters [Nontrivial F] [FiniteDimensional ℝ F] {M : ℕ}
    (h : ∀ s : ℝ, 0 < s → s < 1 → ∀ x : F, ∃ T : Finset (List A), #T ≤ M ∧
      ∀ u : List A, (word ψ u).r ≤ s → s < (word ψ u.dropLast).r →
      ∀ y ∈ Y, dist ((word ψ u).act y) x ≤ s →
      ∃ v ∈ T, (word ψ u).act = (word ψ v).act) : Clusters ψ Y := by
  apply clusters_of_unit
  refine ⟨M,?_⟩
  intro s hs hl x
  obtain ⟨T,ht,h'⟩ := h s hs hl x
  refine ⟨T.image (word ψ),card_image_le.trans ht,?_⟩
  rintro u hu _ ⟨y,hy,rfl⟩ hd
  obtain ⟨v,hv,he⟩ := h' u hu.upper (cut_drop hu hl) y hy hd
  exact mem_image.mpr ⟨v,hv,act_ext (congrFun he.symm)⟩


lemma noSegment_of_totallyDisconnected (h : IsTotallyDisconnected Y) : NoSegment Y := by
  intro x v hv
  by_contra! hn
  let f : ℝ → F := fun t => x + t • v
  have hg : f '' Set.Icc 0 1 ⊆ Y := by
    rintro _ ⟨t,ht,rfl⟩
    exact hn _ ht.1 ht.2
  have hs := h _ hg (isPreconnected_Icc.image f (by unfold f; fun_prop))
  have he : f 0 = f 1 := hs ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩ ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
  exact hv (by simpa [f] using he.symm)

end WeakEmbeddings
