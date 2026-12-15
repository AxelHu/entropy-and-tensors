import FactorialThreshold.AffineSize

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


def polar (f : Alt K V 2) (R : Submodule K V) :=
  ((pull R.subtype 1).comp f.curryLeft).ker

def core (f : Alt K V 2) (J : Submodule K V) :=
  (rad (restrict2 J f)).map J.subtype

omit [FiniteDimensional K V] in
lemma in_polar {x : V} : x ∈ polar f S ↔
    ∀ y ∈ S, (f.curryLeft x).curryLeft y = 0 := by
  change (f.curryLeft x).compLinearMap S.subtype = 0 ↔ _
  constructor
  · intro h y hy
    apply AlternatingMap.ext
    intro w
    have hh := DFunLike.congr_fun h (fun _ => (⟨y,hy⟩ : S))
    rw [AlternatingMap.curryLeft_apply_apply]
    have e : Matrix.vecCons y w = S.subtype ∘ (fun _ => (⟨y,hy⟩ : S) : Fin 1 → S) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [e]
    exact hh
  intro h
  apply AlternatingMap.ext
  intro w
  change f.curryLeft x (S.subtype ∘ w) = 0
  rw [←cons_tail (S.subtype ∘ w),←AlternatingMap.curryLeft_apply_apply]
  rw [h ((S.subtype ∘ w) 0) (w 0).property]
  rfl

omit [FiniteDimensional K V] in
lemma polar_dual : A ≤ polar f B ↔ B ≤ polar f A := by
  suffices h : ∀ U W, U ≤ polar f W → W ≤ polar f U from ⟨h _ _,h _ _⟩
  intro U W hn y hy
  rw [in_polar]
  intro x hx
  have he := f.curryLeft_same (x+y)
  have hxy := in_polar.mp (hn hx) y hy
  rw [map_add f.curryLeft, map_add, AlternatingMap.curryLeft_add,
    LinearMap.add_apply, LinearMap.add_apply, f.curryLeft_same,
    f.curryLeft_same, hxy, zero_add, add_zero,add_zero] at he
  exact he

omit [FiniteDimensional K V] in
lemma core_eq (f : Alt K V 2) (S : Submodule K V) :
    core f S = S ⊓ polar f S := by
  have e : rad (restrict2 S f) = cut S (polar f S) := by
    ext x
    change (f.compLinearMap S.subtype).curryLeft x = 0 ↔
      (f.curryLeft (S.subtype x)).compLinearMap S.subtype = 0
    rw [AlternatingMap.curryLeft_compLinearMap]
  rw [core,e,cut_sub]

omit [FiniteDimensional K V] in
lemma core_rad (h : rad f ≤ J) : rad f ≤ core f J := by
  have ht := Submodule.map_mono (f := J.subtype) (rad_cut J f)
  rwa [cut_sub,inf_eq_right.mpr h] at ht

lemma polar_cod (h : rad f ≤ A) : cod (polar f A) + cod A ≤ arank f := by
  let b := (pull A.subtype 1).comp f.curryLeft
  have h₀ : b.range ≤ strip (cut A (rad f)) 1 := by
    rintro _ ⟨x,rfl⟩
    exact band_map A (rad f) 0 ⟨_,factor (blade f) x,rfl⟩
  have hh := Submodule.finrank_mono h₀
  rw [rank_strip,Nat.choose_one_right] at hh
  have hb : cod (polar f A) = finrank K b.range := by
    exact b.quotKerEquivRange.finrank_eq
  rw [hb]
  exact (Nat.add_le_add_right hh _).trans (cod_restrict h).le



omit [FiniteDimensional K V] in
lemma polar_restrict (h : B ≤ polar f A) :
    restrict2 B f ∈ strip (cut B A) 2 := by
  apply in_strip.mpr
  change cut B A ≤ rad (restrict2 B f)
  intro x hx
  have hy : (x : V) ∈ core f B := by
    rw [core_eq]
    exact ⟨x.property, polar_dual.mp h hx⟩
  obtain ⟨y,hy,he⟩ := hy
  rwa [← B.subtype_injective he]

omit [FiniteDimensional K V] in
lemma polar_of_core (f : Alt K V 2) (S : Submodule K V) : S ≤ polar f (core f S) := by
  apply polar_dual.mpr
  rw [core_eq]
  exact inf_le_right

lemma core_cod (h : J = S ⊔ rad f) :
    arank (restrict2 S f) + cod J ≤ cod (core f J) := by
  have h₁ : S ≤ J := h ▸ le_sup_left
  have h₂ : rad f ≤ J := h ▸ le_sup_right
  have he : S ⊔ core f J = J :=
    le_antisymm (sup_le h₁ (by rw [core_eq];exact inf_le_left))
      (h.le.trans (sup_le_sup_left (core_rad h₂) _))
  have h₃ : S ≤ polar f (core f J) := h₁.trans (polar_of_core ..)
  have h₄ : cut S (core f J) ≤ rad (restrict2 S f) := in_strip.mp (polar_restrict h₃)
  have hh := cut_dim S (core f J)
  rw [he] at hh
  exact (Nat.add_le_add_right (cod_antitone h₄) _).trans hh.le

lemma polar_half (h : J = S ⊔ rad f) :
    2 * cod (polar f (core f J)) + arank (restrict2 S f) ≤ arank f := by
  have h₁ := core_cod h
  have h₂ := cod_antitone (polar_of_core f J)
  have h₃ := polar_cod (core_rad (show rad f ≤ J by rw [h];exact le_sup_right))
  omega

end FactorialThreshold
end
