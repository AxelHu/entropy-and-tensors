import SpectralFlags.Scalar

/-! Lifting the flag to a common central ambient group. -/
noncomputable section
namespace SpectralFlags
open scoped Classical
variable {C : Type*} [AddCommGroup C] [Fintype C] {p n : ℕ} [NeZero p]

abbrev Ambient (C : Type*) [AddCommGroup C] (p n : ℕ) :=
  (i : Fin (n+1)) → AddChar C ℂ → ZMod (p^(2*n-i.val))

def powers (Z : Type*) [AddCommGroup Z] (k : ℕ) : AddSubgroup Z where
  carrier := {z | ∃ y : Z, k • y = z}
  zero_mem' := ⟨0,smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,smul_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x,smul_neg _ _⟩

omit [Fintype C] [NeZero p] in
lemma raised (ann : ∀ c : C, p^n • c = 0) (i : Fin (n+1)) (v : C) :
    p^(2*n-i.val) • v = 0 := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show n ≤ 2*n-i.val by omega)
  rw [e,pow_add,Nat.mul_comm,mul_smul,ann,smul_zero]

variable (V : ℕ → AddSubgroup C) (ann : ∀ c : C, p^n • c = 0)

def inject : C →+ Ambient C p n :=
  AddMonoidHom.mk' (fun v i (χ : AddChar C ℂ) =>
    if ∀ u : V i.val, χ u = 1 then scalar (raised ann i) χ v else 0) (by
      intro v w
      funext i χ
      simp only [Pi.add_apply]
      split <;> simp)

lemma annihilator (H : AddSubgroup C) (v : C)
    (h : ∀ χ : AddChar C ℂ, (∀ x : H, χ x = 1) → χ v = 1) : v ∈ H := by
  by_contra hv
  let q := QuotientAddGroup.mk' H
  have nz : q v ≠ 0 := fun e => hv ((QuotientAddGroup.eq_zero_iff _).mp e)
  obtain ⟨ψ,e⟩ := AddChar.exists_apply_ne_zero.mpr nz
  exact e (h (ψ.compAddMonoidHom q) (fun x =>
    (congrArg ψ (show q x.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr x.property)).trans
      ψ.map_zero_eq_one))

omit [Fintype C] [NeZero p] in
lemma down (mon : Monotone V) (flag : ∀ i < n, ∀ x ∈ V (i+1), p • x ∈ V i)
    {k : ℕ} (hk : k ≤ n) {v : C} (hv : v ∈ V k) (s : ℕ) :
    p^s • v ∈ V (k-s) := by
  induction s with
  | zero => simpa
  | succ s ih =>
    rw [pow_succ',mul_smul]
    by_cases e : s < k
    · apply flag (k-(s+1)) (by omega)
      exact mon (show k-s ≤ k-(s+1)+1 by omega) ih
    · rw [show k-(s+1)=k-s by omega]
      exact (V (k-s)).nsmul_mem ih p

theorem cut (mon : Monotone V) (full : V n = ⊤)
    (flag : ∀ i < n, ∀ x ∈ V (i+1), p • x ∈ V i) (j : ℕ) :
    (powers (Ambient C p n) (p^j)).comap (inject V ann) = V (min n (2*n-j)) := by
  ext v
  change (∃ y : Ambient C p n, p^j • y = inject V ann v) ↔ _
  constructor
  · rintro ⟨y,h⟩
    by_cases e : n ≤ 2*n-j
    · rw [min_eq_left e,full];exact AddSubgroup.mem_top _
    · let i : Fin (n+1) := ⟨min n (2*n-j),by omega⟩
      apply annihilator
      intro χ hχ
      have eq : p^j • y i χ = scalar (raised ann i) χ v :=
        (congrFun (congrFun h i) χ).trans (if_pos hχ)
      have z := (divisible j _).mp ⟨_,eq⟩
      rw [show 2*n-i.val-j=0 by dsimp [i];omega,pow_zero,one_smul] at z
      exact (scalar_zero _ _ _).mp z
  · intro hv
    have aux (i : Fin (n+1)) (χ : AddChar C ℂ) :
        ∃ y : ZMod (p^(2*n-i.val)), p^j • y = inject V ann v i χ := by
      apply (divisible _ _).mpr
      change _ • (if ∀ u : V i.val, χ u = 1 then scalar (raised ann i) χ v else 0) = _
      split
      · rename_i hχ
        rw [← map_nsmul,scalar_zero]
        exact hχ ⟨_,mon (show min n (2*n-j)-(2*n-i.val-j) ≤ i.val by omega)
          (down V mon flag (by omega) hv _)⟩
      · simp
    choose y hy using aux
    exact ⟨y,funext (fun i => funext (hy i))⟩

theorem faithful (init : V 0 = ⊥) : Function.Injective (inject V ann) := by
  suffices aux : ∀ v : C, inject V ann v = 0 → v = 0 by
    intro v w e
    exact sub_eq_zero.mp (aux _ (by rw [map_sub,e,sub_self]))
  intro v e
  have h : v ∈ V 0 := by
    apply annihilator
    intro χ hχ
    let i : Fin (n+1) := ⟨0,by omega⟩
    apply (scalar_zero (raised ann i) χ v).mp
    exact (show inject V ann v i χ = scalar (raised ann i) χ v from if_pos hχ).symm.trans
      (congrFun (congrFun e i) χ)
  rwa [init,AddSubgroup.mem_bot] at h

end SpectralFlags
