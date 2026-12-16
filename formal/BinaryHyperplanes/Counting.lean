import BinaryHyperplanes.Normals

/-! The symmetric difference has twice the number of normal incidences. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype (Dual K W)] [Fintype V]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem balanced {e : W} (ne : e ≠ 0) :
    2 * #(univ.filter fun c : Dual K W => c e = 0) = Fintype.card (Dual K W) := by
  have nz : Dual.eval K W e ≠ 0 :=
    (map_ne_zero_iff _ (Module.eval_apply_injective K)).mpr ne
  obtain ⟨u,hu⟩ := hit _ nz
  change u e = 1 at hu
  let f := fun c : Dual K W => c e = 0
  have g : #(univ.filter f) = #(univ.filter fun c => ¬f c) := by
    apply card_bij' (fun c _ => c + u) (fun c _ => c - u)
    · intro c h
      have hc : c e = 0 := (mem_filter.mp h).2
      simp [f,hc,hu]
    · intro c h
      have hc : c e = 1 := (bit _).resolve_left (mem_filter.mp h).2
      simp [f,hc,hu]
    · intro c _
      exact add_sub_cancel_right _ _
    · intro c _
      exact sub_add_cancel _ _
  have q := card_filter_add_card_filter_not (s:=univ) f
  rw [← g,card_univ] at q
  exact (two_mul _).trans q

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem Parameter.count (P : Parameter B) (s : ∀ x y, B x y = B y x) (low : Thin B)
    (b : Basis ι K V) (nt : ∃ x : V, x ≠ 0)
    (dim : finrank K V + 1 = finrank K W) {e : W} (ne : e ≠ 0) :
    #(defects (table B b) e) = 2 * #(univ.filter fun x => P.g x e = 0) := by
  let d := fun c : Dual K W => (pencil (table B b) c).det
  let g := fun c : Dual K W => d c = 0
  let h := fun c : Dual K W => c e = 0
  have bij (f : Dual K W → Prop) [DecidablePred f] :
      #(univ.filter fun x => f (P.g x)) = #((univ.filter g).filter f) := by
    apply card_bij (fun x _ => P.g x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(P.cover s b nt _).mpr ⟨x,rfl⟩⟩,
        (mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact P.inj low hxy
    · intro c hc
      obtain ⟨hg,hf⟩ := mem_filter.mp hc
      obtain ⟨x,rfl⟩ := (P.cover s b nt _).mp (mem_filter.mp hg).2
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩
  have gc : #(univ.filter g) = Fintype.card V := by
    simpa only [filter_true,card_univ] using (bij (fun _ => True)).symm
  have hc : #(univ.filter h) = Fintype.card V := by
    have u := balanced ne
    rw [card_dual, ← dim, pow_succ] at u
    rw [Module.card_eq_pow_finrank (K:=K),ZMod.card]
    change 2 * #(univ.filter h) = _ at u
    omega
  let Z := defects (table B b) e
  have a : Z.filter h = (univ.filter g).filter h := by
    ext c
    simp only [mem_filter,mem_univ,true_and,g,h,Z,mem_defects,d]
    by_cases u : c e = 0 <;> simp [u]
  have b' : Z.filter (fun c => ¬h c) =
      (univ.filter (fun c => ¬h c)).filter (fun c => ¬g c) := by
    ext c
    simp only [mem_filter,mem_univ,true_and,g,h,Z,mem_defects]
    change (d c = c e ∧ c e ≠ 0) ↔ (c e ≠ 0 ∧ d c ≠ 0)
    rcases bit (d c) with u|u <;> rcases bit (c e) with v|v <;> simp [u,v]
  have gh : (univ.filter (fun c => ¬h c)).filter g =
      (univ.filter g).filter (fun c => ¬h c) := by ext; simp [and_comm]
  have r := card_filter_add_card_filter_not (s := Z) h
  have t := card_filter_add_card_filter_not (s := univ.filter g) h
  have y := card_filter_add_card_filter_not (s := univ.filter (fun c => ¬h c)) g
  have p := card_filter_add_card_filter_not (s := univ) h
  have all := balanced ne
  change 2 * #(univ.filter h) = _ at all
  rw [a,b'] at r
  rw [gh] at y
  rw [card_univ] at p
  change #Z = 2 * #(univ.filter fun x => h (P.g x))
  rw [bij h]
  omega
end BinaryHyperplanes
