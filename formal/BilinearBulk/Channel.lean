import BilinearBulk.Blocks

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [Fintype ι]
variable (U : ι → Submodule K (Dual K V)) (Y : Submodule K V)

abbrev channels (i : ι) := (U i).dualCoannihilator.comap Y.subtype
abbrev joined := ⨆ i, channels U Y i
abbrev capInside (i : ι) := U i ⊓ Y.dualAnnihilator
abbrev selected := capInside U ((joined U Y).map Y.subtype)

def contract : (ι → Bi K V) →ₗ[K] (Y →ₗ[K] (ι → Dual K V)) where
  toFun B := (pack B).domRestrict Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (A : Submodule K (ι → Bi K V))

structure Fits : Prop where
  alt : ∀ B ∈ A, ∀ i, ZeroDiag (B i)
  site : ∀ B ∈ A, ∀ i x, B i x ∈ U i
  cancel : ∀ B ∈ A, ∀ x ∈ Y, pack B x ∈ relations U

abbrev read := A.map (contract (ι:=ι) Y)
abbrev core := read Y A ⊓ LinearMap.ker (restrictRows (joined U Y))

lemma Fits.partial (hp : Fits U Y A) (f : Y →ₗ[K] (ι → Dual K V))
    (hf : f ∈ read Y A) (i : ι) (x : Y) (hx : x ∈ channels U Y i) :
    f x ∈ drop U i := by
  obtain ⟨B,hB,rfl⟩ := hf
  exact ⟨hp.cancel B hB _ x.2, in_radical (hp.alt B hB i) (hp.site B hB i) hx⟩

lemma Fits.inside (hp : Fits U Y A) (f : Y →ₗ[K] (ι → Dual K V))
    (hf : f ∈ core U Y A) (x : Y) : f x ∈ relations (selected U Y) := by
  obtain ⟨⟨B,hB,rfl⟩,he⟩ := hf
  refine ⟨fun i => ⟨hp.site B hB i x,?_⟩,(hp.cancel B hB x x.2).2⟩
  change B i x.val ∈ ((joined U Y).map Y.subtype).dualAnnihilator
  rw [Submodule.mem_dualAnnihilator]
  rintro _ ⟨y,hy,rfl⟩
  have hh := DFunLike.congr_fun (show restrictRows (joined U Y)
    (contract Y B) = 0 from he) ⟨y,hy⟩
  have hz : B i y.val = 0 := congrFun hh i
  change B i x.val y.val = 0
  rw [skew (hp.alt B hB i),hz]
  simp

lemma Fits.cost (hp : Fits U Y A) [FiniteDimensional K V] (hs : split (drop U)) :
    finrank K (read Y A) ≤ finrank K (core U Y A) +
        ∑ i, cod (rest (channels U Y) i) * finrank K (drop U i) := by
  have h := cross (channels U Y) (drop U) (read Y A) (hp.partial U Y A) hs univ
  have e : (⨆ i ∈ univ, channels U Y i) = joined U Y :=
    le_antisymm (iSup₂_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup₂ (f:=fun i (_ : i ∈ (univ : Finset ι)) =>
        channels U Y i) i (mem_univ _))
  rw [e] at h
  exact h


end BilinearBulk
end
