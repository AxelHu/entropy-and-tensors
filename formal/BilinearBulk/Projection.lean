import BilinearBulk.Channel

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

def post (T : X →ₗ[K] Dual K V) : (V →ₗ[K] X) →ₗ[K] Bi K V where
  toFun f := T.comp f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Read a space of maps by one alternating coordinate.
The unrecovered part lands in the kernel, still vanishing on D. -/
lemma skewed [FiniteDimensional K V] [FiniteDimensional K X]
    (A : Rect K V X) (D : Submodule K V) (R : Submodule K X) (T : X →ₗ[K] Dual K V)
    (ha : ∀ f ∈ A, ZeroDiag (T.comp f))
    (hz : ∀ f ∈ A, ∀ x ∈ D, f x = 0)
    (hr : ∀ f ∈ A, ∀ x, f x ∈ R) :
    2 * finrank K A + finrank K (R.map T) ≤
      2 * (cod D * finrank K ↥(R ⊓ LinearMap.ker T)) + finrank K (R.map T)^2 := by
  have hc := cut (A ⊓ LinearMap.ker (post T)) D (R ⊓ LinearMap.ker T)
    (by intro f hf x
        exact ⟨hr f hf.1 x,DFunLike.congr_fun (show post T f = 0 from hf.2) x⟩)
    (fun f hf => hz f hf.1)
  have hs := support_cap (A.map (post T)) (R.map T)
    (by rintro _ ⟨f,hf,rfl⟩;exact ha f hf)
    (by rintro _ ⟨f,hf,rfl⟩ x;exact ⟨_, hr f hf x, rfl⟩)
  have he := FactorialThreshold.image_cost (K:=K) (V:=V →ₗ[K] X) (W:= Bi K V) (post T) A
  unfold cod
  rw [sq]
  omega

variable [Fintype ι]
variable (U : ι → Submodule K (Dual K V)) (Y : Submodule K V)

def probe (i : ι) : (ι → Dual K V) →ₗ[K] Dual K Y :=
  Y.subtype.dualMap.comp (LinearMap.proj i)

abbrev narrowed := relations (selected U Y)
abbrev freeCost (i : ι) := narrowed U Y ⊓ LinearMap.ker (probe Y i)
abbrev view (i : ι) := (narrowed U Y).map (probe Y i)

variable (A : Submodule K (ι → Bi K V))
variable [FiniteDimensional K V]

theorem Fits.core_cost (hp : Fits U Y A) (i : ι) :
    2 * finrank K (core U Y A) + finrank K (view U Y i) ≤
       2*(cod (joined U Y)*finrank K (freeCost U Y i)) + finrank K (view U Y i)^2 := by
  refine skewed (core U Y A) (joined U Y) (narrowed U Y) (probe Y i) ?_ ?_
    (hp.inside U Y A)
  · rintro f ⟨⟨B,hB,rfl⟩,_⟩ x;exact hp.alt B hB i x
  intro f hf x hx
  exact DFunLike.congr_fun (show restrictRows (joined U Y) f = 0 from hf.2) ⟨x,hx⟩


end BilinearBulk
end
