import AffineEmbeddings.Binary

/-! The orbit of any point is dense, and any binary subsystem has a compact subattractor. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A B : Type*} {φ : B → Sim E} {ψ : A → Sim F}
    {X : Set E} {Y : Set F} {f : Emb E F} {x y z : E}

lemma Attr.orbit_witness [Fintype B] (hX : Attr φ X)
    (hx : x ∈ X) (hz : z ∈ X) (hne : ev f x ≠ ev f z) :
    ∃ v : List B, ev f z ≠ ev f ((word φ v).act z) := by
  obtain ⟨D,hD,hd⟩ := hX.bds
  obtain ⟨_,M,_,hM,hb⟩ := hX.ratios
  let L := ‖f.1‖+1
  have hL : 0 < L := by unfold L; positivity
  have hp : 0 < D := zero_lt_one.trans_le hD
  have ht := dist_pos.mpr hne
  let r := dist (ev f x) (ev f z)/(L*D)/2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨v,hv,hc⟩ := hX.stop (fun i => (hb i).2) hM hr hx
  refine ⟨v,?_⟩
  intro he
  have h₁ := cyl.close hc ⟨z,hz,rfl⟩ hv hp.le hd
  have h₂ := (op_upper f).lip x ((word φ v).act z)
  rw [← he] at h₂
  have h₃ : L*(r*D) = dist (ev f x) (ev f z)/2 := by
    unfold r
    field_simp
  have h₄ : dist (ev f x) (ev f z) ≤ L*(r*D) :=
    h₂.trans (mul_le_mul_of_nonneg_left h₁ hL.le)
  linarith

lemma subattractor {ϕ : Bool → Sim E} (hc : IsCompact X) (hn : X.Nonempty)
    (hl : ∀ i, (ϕ i).r < 1) (hm : ∀ i, Set.MapsTo (ϕ i).act X X) :
    ∃ Z ⊆ X, Attr ϕ Z := by
  obtain ⟨z,hz,hfix⟩ := Sim.fixed (hl false) hc hn (hm false)
  let S : Set E := Set.range (fun v : List Bool => (word ϕ v).act z)
  have hS : S ⊆ X := by
    rintro _ ⟨v,rfl⟩
    exact word_maps ϕ hm v hz
  have hz' : z ∈ closure S := subset_closure (show z ∈ S from ⟨[],by simp⟩)
  have hZ := closure_minimal hS hc.isClosed
  have hcp := hc.of_isClosed_subset isClosed_closure hZ
  have hmaps : ∀ i, Set.MapsTo (ϕ i).act (closure S) (closure S) := by
    intro i
    apply Set.MapsTo.closure _ (ϕ i).continuous_act
    rintro _ ⟨v,rfl⟩
    exact ⟨i::v,word_act_cons ϕ i v z⟩
  refine ⟨closure S,hZ,hcp,⟨z,hz'⟩,hl,hmaps,?_⟩
  let U := (ϕ false).act '' closure S ∪ (ϕ true).act '' closure S
  have hcl : IsClosed U := ((hcp.image (ϕ false).continuous_act).union
    (hcp.image (ϕ true).continuous_act)).isClosed
  have hsu : S ⊆ U := by
    rintro _ ⟨v,rfl⟩
    cases v with
    | nil => exact Or.inl ⟨z,hz',by simpa using hfix⟩
    | cons i v =>
      have hv : (word ϕ v).act z ∈ closure S := subset_closure (show _ ∈ S from ⟨v,rfl⟩)
      cases i
      · exact Or.inl ⟨_,hv,(word_act_cons ϕ _ v z).symm⟩
      · exact Or.inr ⟨_,hv,(word_act_cons ϕ _ v z).symm⟩
  intro x hx
  rcases closure_minimal hsu hcl hx with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

end AffineEmbeddings
