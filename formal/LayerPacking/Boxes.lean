import LayerPacking.Pencils

/-! Layer covers add under union of their test sets. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

abbrev Tri (X Y Z W : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W] :=
  X →ₗ[ℤ] Pair Y Z W

def BoxZero (T : Tri X Y Z W) (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z) :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ L, T x y z = 0

def Cover (p : ℕ) (T : Tri X Y Z W) (J : ℕ → Prop) (a : ℝ) :=
  ∃ (U : Submodule ℤ X) (V : Submodule ℤ Y) (L : Submodule ℤ Z),
    cod p U + cod p V + cod p L ≤ a ∧
    ∀ t, J t → ∀ x ∈ depth p t U, ∀ y ∈ depth p t V, ∀ z ∈ depth p t L, p^t • T x y z = 0

variable {T : Tri X Y Z W} {J H R : ℕ → Prop} {a b : ℝ}

lemma Cover.weaken (h : Cover p T J a) (hj : ∀ t, H t → J t) (hc : a ≤ b) : Cover p T H b := by
  obtain ⟨U,V,L,c,e⟩ := h
  exact ⟨U,V,L,c.trans hc,fun t ht => e _ (hj t ht)⟩

lemma empty_cover (h : ∀ t, ¬J t) (hc : 0 ≤ a) : Cover p T J a :=
  ⟨⊤,⊤,⊤,by simpa using hc,fun t ht => (h t ht).elim⟩

variable [Finite X] [Finite Y] [Finite Z]
lemma Cover.join (h₁ : Cover p T J a) (h₂ : Cover p T H b)
    (hr : ∀ t, R t → J t ∨ H t) {c : ℝ} (hc : a+b ≤ c) : Cover p T R c := by
  obtain ⟨U,V,L,h,e⟩ := h₁
  obtain ⟨U',V',L',h',e'⟩ := h₂
  refine ⟨U ⊓ U',V ⊓ V',L ⊓ L',?_,?_⟩
  · linarith [cod_inf (p:=p) U U',cod_inf (p:=p) V V',cod_inf (p:=p) L L']
  · intro t ht x hx y hy z hz
    rcases hr t ht with ht|ht
    · exact e _ ht _ (mem_depth.mp hx).1 _ (mem_depth.mp hy).1 _ (mem_depth.mp hz).1
    · exact e' _ ht _ (mem_depth.mp hx).2 _ (mem_depth.mp hy).2 _ (mem_depth.mp hz).2

lemma one_layer (hp : p.Prime) {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (hz : BoxZero T U V L) (c : cod p U + cod p V + cod p L ≤ a) (t : ℕ) :
    Cover p T (fun i => i = t) (4*a) := by
  obtain ⟨A,ha,ea⟩ := short_available hp U t
  obtain ⟨B,hb,eb⟩ := short_available hp V t
  obtain ⟨C,hc,ec⟩ := short_available hp L t
  refine ⟨A,B,C,by linarith,?_⟩
  intro i hi x hx y hy z hz'
  change i = t at hi; subst i
  obtain ⟨u,hu,ex⟩ := ea _ hx
  obtain ⟨v,hv,ey⟩ := eb _ hy
  obtain ⟨w,hw,ez⟩ := ec _ hz'
  have e : p^(t/3+t/3+t/3) • T u v w = 0 := by
    have he := hz _ (mem_depth.mp hu) _ (mem_depth.mp hv) _ (mem_depth.mp hw)
    simpa only [map_nsmul,LinearMap.smul_apply,pow_add,mul_smul] using he
  calc
    p^t • T x y z = T (p^t • x) y z := by simp
    _ = T (p^t • u) y z := by rw [ex]
    _ = T u (p^t • y) z := by simp
    _ = T u (p^t • v) z := by rw [ey]
    _ = T u v (p^t • z) := by simp
    _ = T u v (p^t • w) := by rw [ez]
    _ = 0 := by
      rw [map_nsmul]
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show t/3+t/3+t/3 ≤ t by omega)
      nth_rw 1 [hd]
      rw [pow_add,mul_comm,mul_smul,e,smul_zero]

lemma low_cover (hp : p.Prime) {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (hz : BoxZero T U V L) (c : cod p U + cod p V + cod p L ≤ a) (n : ℕ) :
    Cover p T (fun t => t < n) (n*(4*a)) := by
  induction n with
  | zero => exact empty_cover (fun _ => Nat.not_lt_zero _) (by simp)
  | succ n ih =>
    exact ih.join (one_layer hp hz c n) (by intros;omega) (by push_cast;linarith)

end
end LayerPacking
