import RankGap.Dimension

/-! # A robust characteristic test in an arbitrary arrangement -/
namespace RankGap
noncomputable section
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
local notation "S" => Submodule K V

omit [FiniteDimensional K V] in
def noise (A B C : S) : S := (A ⊓ (B ⊔ C)) ⊔ (B ⊓ (A ⊔ C)) ⊔ (C ⊓ (A ⊔ B))

def core (A B C D E F G : S) : S :=
  G ⊓ ((D ⊓ (A ⊔ B)) ⊔ C) ⊓ ((E ⊓ (A ⊔ C)) ⊔ B) ⊓ ((F ⊓ (B ⊔ C)) ⊔ A)

omit [FiniteDimensional K V] in
/-- Three ways to decompose the same vector nearly agree coordinatewise.
The ambiguity is charged to the three pairwise dependence spaces. -/
lemma double {A B C D E F G : S} {x : V} (hx : x ∈ core A B C D E F G) :
    ∃ a ∈ A, ∃ f ∈ F, f ∈ B ⊔ C ∧ x = f + a ∧
      f + (2 : K) • a ∈ (D ⊔ E) ⊔ noise A B C := by
  obtain ⟨⟨⟨_,h₁⟩,h₂⟩,h₃⟩ := hx
  obtain ⟨d,⟨hd,hab⟩,c₁,hc₁,hdx⟩ := Submodule.mem_sup.mp h₁
  obtain ⟨e,⟨he,hac⟩,b₂,hb₂,hex⟩ := Submodule.mem_sup.mp h₂
  obtain ⟨f,⟨hf,hbc⟩,a₃,ha₃,hfx⟩ := Submodule.mem_sup.mp h₃
  refine ⟨a₃,ha₃,f,hf,hbc,hfx.symm,?_⟩
  obtain ⟨a₁,ha₁,b₁,hb₁,rfl⟩ := Submodule.mem_sup.mp hab
  obtain ⟨a₂,ha₂,c₂,hc₂,rfl⟩ := Submodule.mem_sup.mp hac
  obtain ⟨b₃,hb₃,c₃,hc₃,rfl⟩ := Submodule.mem_sup.mp hbc
  have h₁' : a₃ - a₁ ∈ A ⊓ (B ⊔ C) := by
    refine ⟨A.sub_mem ha₃ ha₁, Submodule.mem_sup.mpr
      ⟨b₁-b₃,B.sub_mem hb₁ hb₃,c₁-c₃,C.sub_mem hc₁ hc₃,?_⟩⟩
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr (hdx.trans hfx.symm) using 1
    abel
  have h₂' : a₃ - a₂ ∈ A ⊓ (B ⊔ C) := by
    refine ⟨A.sub_mem ha₃ ha₂, Submodule.mem_sup.mpr
      ⟨b₂-b₃,B.sub_mem hb₂ hb₃,c₂-c₃,C.sub_mem hc₂ hc₃,?_⟩⟩
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr (hex.trans hfx.symm) using 1
    abel
  have h₃' : b₃ - b₁ ∈ B ⊓ (A ⊔ C) := by
    refine ⟨B.sub_mem hb₃ hb₁, Submodule.mem_sup.mpr
      ⟨a₁-a₃,A.sub_mem ha₁ ha₃,c₁-c₃,C.sub_mem hc₁ hc₃,?_⟩⟩
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr (hdx.trans hfx.symm) using 1
    abel
  have h₄' : c₃ - c₂ ∈ C ⊓ (A ⊔ B) := by
    refine ⟨C.sub_mem hc₃ hc₂, Submodule.mem_sup.mpr
      ⟨a₂-a₃,A.sub_mem ha₂ ha₃,b₂-b₃,B.sub_mem hb₂ hb₃,?_⟩⟩
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr (hex.trans hfx.symm) using 1
    abel
  rw [two_smul]
  refine Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hd,_,he,rfl⟩,
    _,Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr
    ⟨_,Submodule.add_mem _ h₁' h₂',_,h₃',rfl⟩,_,h₄',rfl⟩,?_⟩
  abel
/-- A bound on the codimension lost at one side of the frame. -/
lemma shrink (G D X C : S) :
    loss G ((D ⊓ X) ⊔ C) ≤ loss G (D ⊔ C) + loss D X := by
  have h := split G (D ⊔ C) ((D ⊓ X) ⊔ C)
  have u : loss (D ⊔ C) ((D ⊓ X) ⊔ C) = r (D ⊔ C) - r ((D ⊓ X) ⊔ C) := by
    rw [loss, inf_eq_right.mpr (sup_le_sup inf_le_left le_rfl)]
  have l := mono (show D ⊓ X ⊓ C ≤ D ⊓ C from inf_le_inf inf_le_left le_rfl)
  have g : loss D X = r D - r (D ⊓ X) := rfl
  linarith only [g, h, u, l, modlaw D C, modlaw (D ⊓ X) C]

def penalty (A B C D E F G : S) : ℝ :=
  r (A ⊓ (B ⊔ C)) + r (B ⊓ (A ⊔ C)) + r (C ⊓ (A ⊔ B)) +
  loss G (D ⊔ C) + loss G (E ⊔ B) + loss G (F ⊔ A) +
  loss D (A ⊔ B) + loss E (A ⊔ C) + loss F (B ⊔ C)

lemma frame_cost (A B C D E F G : S) :
    r G - r (core A B C D E F G) + r (noise A B C) ≤ penalty A B C D E F G := by
  let U := (D ⊓ (A ⊔ B)) ⊔ C
  let W := (E ⊓ (A ⊔ C)) ⊔ B
  let Y := (F ⊓ (B ⊔ C)) ⊔ A
  have h₁ : r G - r (G ⊓ U) ≤ loss G (D ⊔ C) + loss D (A ⊔ B) := shrink G D _ _
  have h₂ : r (G ⊓ U) - r (G ⊓ U ⊓ W) ≤ loss G (E ⊔ B) + loss E (A ⊔ C) :=
    (left (inf_le_left : G ⊓ U ≤ G) W).trans (shrink G E _ _)
  have h₃ : r (G ⊓ U ⊓ W) - r (core A B C D E F G) ≤ loss G (F ⊔ A) + loss F (B ⊔ C) :=
    (left (show G ⊓ U ⊓ W ≤ G from inf_le_left.trans inf_le_left) Y).trans (shrink G F _ _)
  have h₄ : r (noise A B C) ≤
      r (A ⊓ (B ⊔ C)) + r (B ⊓ (A ⊔ C)) + r (C ⊓ (A ⊔ B)) :=
    (subadd _ _).trans (add_le_add_left (subadd _ _) _)
  unfold penalty
  linarith only [h₁,h₂,h₃,h₄]

lemma estimate {Z G X Y T L : S} (hg : Z ≤ G) (hz : Z ≤ (X ⊓ (T ⊔ L)) ⊔ Y) :
    r Z ≤ r (G ⊓ Y) + r (X ⊓ T) + r L := by
  have h₁ := mono (show Z ⊔ Y ≤ X ⊓ (T ⊔ L) ⊔ Y from sup_le hz le_sup_right)
  have h₂ := mono (show Z ⊓ Y ≤ G ⊓ Y from inf_le_inf hg le_rfl)
  have h₃ := restrict_r X (T ⊔ L) T
  have h₄ : loss (T ⊔ L) T ≤ r L := by
    rw [loss,inf_eq_right.mpr le_sup_left]; linarith only [subadd T L]
  linarith only [h₁,h₂,h₃,h₄,modlaw Z Y,subadd (X ⊓ (T ⊔ L)) Y]
omit [FiniteDimensional K V] in
lemma core_le (A B C D E F G : S) : core A B C D E F G ≤ G :=
  fun _ h => h.1.1.1

lemma even_bound (ht : (2 : K) = 0) (A B C D E F G : S) :
    loss F (D ⊔ E) ≤ r F - r G + r (G ⊓ A) + penalty A B C D E F G := by
  have hh : core A B C D E F G ≤ (F ⊓ ((D ⊔ E) ⊔ noise A B C)) ⊔ A := by
    intro x hx
    obtain ⟨a,ha,f,hf,_,rfl,h⟩ := double hx
    rw [ht,zero_smul,add_zero] at h
    exact Submodule.mem_sup.mpr ⟨f,⟨hf,h⟩,a,ha,rfl⟩
  have h := estimate (core_le A B C D E F G) hh
  change r F - r (F ⊓ (D ⊔ E)) ≤ _
  linarith only [h, frame_cost A B C D E F G]

lemma odd_bound (ht : (2 : K) ≠ 0) (A B C D E F G : S) :
    -loss F (D ⊔ E) ≤ -r G + r (G ⊓ (B ⊔ C)) + r (A ⊓ (D ⊔ E)) +
      penalty A B C D E F G := by
  have hh : core A B C D E F G ≤ (A ⊓ ((D ⊔ E ⊔ F) ⊔ noise A B C)) ⊔ (B ⊔ C) := by
    intro x hx
    obtain ⟨a,ha,f,hf,hbc,rfl,h⟩ := double hx
    refine Submodule.mem_sup.mpr ⟨a,⟨ha,?_⟩,f,hbc,add_comm _ _⟩
    let J := D ⊔ E ⊔ F ⊔ noise A B C
    apply (J.smul_mem_iff ht).mp
    have h₁ : f + (2 : K) • a ∈ J := (show (D ⊔ E) ⊔ noise A B C ≤ J from sup_le_sup le_sup_left le_rfl) h
    have h₂ : f ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_right hf)
    simpa only [add_sub_cancel_left] using J.sub_mem h₁ h₂
  have h := estimate (core_le A B C D E F G) hh
  have h' := restrict_r A (D ⊔ E ⊔ F) (D ⊔ E)
  have h'' : loss (D ⊔ E ⊔ F) (D ⊔ E) = loss F (D ⊔ E) := by
    rw [loss,inf_eq_right.mpr le_sup_left,loss_sup,sup_comm F]
  linarith only [h,h',h'', frame_cost A B C D E F G]

end
end RankGap
