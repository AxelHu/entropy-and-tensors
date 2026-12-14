import MixedSubstitution.Basic

/-! A single coarse grid in the third slot provides both an order bound
and a delayed short representative, for the very same element. -/
namespace MixedSubstitution
open BiasCompression LayerPacking Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite Z] {m w t : ℕ} {C : Submodule ℤ Z}

omit [Finite Z] in
private lemma move_down {a b : ℕ} (hab : a ≤ b) {z : Z} (hz : z ∈ C) :
    ∃ u ∈ C, p^b • z = p^a • u := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨_,C.nsmul_mem hz (p^i), by rw [pow_add,mul_smul]⟩

private lemma supply (hp : p.Prime) (L : Submodule ℤ Z) {a b : ℕ}
    (hba : b ≤ a) (ha : a ≤ 32*m) :
    ∃ K : Submodule ℤ Z, cod p K ≤ 33 * cod p L ∧
    ∀ z ∈ depth p a K, ∃ c ∈ depth p m L, p^a • z = p^b • c := by
  let C := depth p m L
  let H := C.map (p^b • LinearMap.id : Z →ₗ[ℤ] Z)
  have h : C ≤ depth p a H := by
    intro z hz
    obtain ⟨u,hu,e⟩ := move_down (p:=p) hba hz
    exact mem_depth.mpr ⟨u,hu,e.symm⟩
  obtain ⟨K,_,eK,cK⟩ := cut_cost hp H a
  refine ⟨K,?_,?_⟩
  · have hu : L ≤ C := fun _ h₀ => L.nsmul_mem h₀ _
    have h₁ : cod p (depth p a H) ≤ cod p L := cod_anti (hu.trans h)
    have h₂ := mul_le_mul_of_nonneg_left (drop_anti (p:=p) h) (Nat.cast_nonneg (α:=ℝ) a)
    have h₃ := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ 32*m by exact_mod_cast ha)
      (drop_nonneg (p:=p) C)
    change cod p K ≤ 33 * cod p L
    have h₄ : ((m:ℝ)+1) * dropP p C ≤ cod p L := drop_budget L m
    linarith [drop_nonneg (p:=p) C]
  · intro z hz
    rw [eK] at hz
    obtain ⟨c,hc,ec⟩ := mem_depth.mp hz
    exact ⟨c,hc,ec.symm⟩

private lemma high_window (hp : p.Prime) (L : Submodule ℤ Z) {a : ℕ}
    (h : a+w ≤ 32*m) :
    ∃ K : Submodule ℤ Z, cod p K ≤ 66 * cod p L ∧
      ∀ t, a ≤ t → t < a+w → ∀ z ∈ depth p t K,
      ∃ c ∈ depth p m L, Deep p t w (depth p m L) (z-c) := by
  obtain ⟨K,cK,fK⟩ := supply hp L (le_refl (a+w)) h
  obtain ⟨I,cI,fI⟩ := supply hp L (Nat.sub_le a (2*w)) (show a ≤ 32*m by omega)
  refine ⟨K ⊓ I,by linarith [cod_inf (p:=p) K I],?_⟩
  intro t ht ht' z hz
  obtain ⟨c,hc,ec⟩ := fK z (depth_incr K ht'.le (mem_depth.mp hz).1)
  have hz' : p^(t-a) • z ∈ depth p a I := by
    rw [mem_depth, ← mul_smul, ← pow_add, Nat.add_sub_of_le ht]
    exact (mem_depth.mp hz).2
  obtain ⟨d,hd,ed⟩ := fI _ hz'
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le ht] at ed
  obtain ⟨d',hd',ed'⟩ := move_down (p:=p) (show t-3*w ≤ a-2*w by omega) hd
  obtain ⟨c',hc',ec'⟩ := move_down (p:=p) (Nat.sub_le t (3*w)) hc
  refine ⟨c,hc,kills.more (s:=a+w) ?_ (by omega),d'-c',(depth p m L).sub_mem hd' hc',?_⟩
  · simp only [kills,smul_sub,ec,sub_self]
  · rw [smul_sub,ed,ed',ec',smul_sub]

lemma high_windows (hp : p.Prime) (L : Submodule ℤ Z) {n : ℕ}
    (h : n*w ≤ 32*m) :
    ∃ K : Submodule ℤ Z, cod p K ≤ n * (66 * cod p L) ∧
      ∀ t, t < n*w → ∀ z ∈ depth p t K,
      ∃ c ∈ depth p m L, Deep p t w (depth p m L) (z-c) := by
  induction n with
  | zero =>
    exact ⟨⊤,by simp,fun t ht => False.elim (by simp at ht)⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨K,cK,fK⟩ := ih (by omega)
    obtain ⟨I,cI,fI⟩ := high_window hp L h
    refine ⟨K ⊓ I,by push_cast; linarith [cod_inf (p:=p) K I],?_⟩
    intro t ht z hz
    rw [Nat.succ_mul] at ht
    by_cases e : t < n*w
    · exact fK _ e _ (mem_depth.mp hz).1
    · exact fI _ (by omega) ht _ (mem_depth.mp hz).2


end
end MixedSubstitution
