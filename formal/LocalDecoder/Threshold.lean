import LocalDecoder.Edge
import LayerPacking.Characters

/-! If the length of the other cyclic quotient is already known, lift
only the digits still visible after one multiplication by that order. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

namespace Fixed
open BiasCompression LayerPacking

variable {C D : Code ι} [NeZero p]

structure Window (C : Code ι) (d e : ℕ) : Prop where
  le : e ≤ C.B
  low : ∀ i, e ≤ C.A i + (C.N i-d)
  attained : e = C.B ∨ ∃ i, e = C.A i + (C.N i-d)

lemma some_window (C : Code ι) (d : ℕ) : ∃ e, Window C d e := by
  let S := insert C.B (univ.image fun i => C.A i + (C.N i-d))
  have h : S.Nonempty := ⟨C.B,mem_insert_self _ _⟩
  refine ⟨S.min' h,Finset.min'_le _ _ (mem_insert_self _ _),fun i =>
    Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))),?_⟩
  rcases mem_insert.mp (Finset.min'_mem S h) with b|g
  · exact Or.inl b
  obtain ⟨i,_,hi⟩ := mem_image.mp g
  exact Or.inr ⟨i,hi.symm⟩

def kept (C : Code ι) (e : ℕ) := univ.filter fun i => C.A i < e

def upgrade (p : ℕ) [NeZero p] (h : Window C d e) :
    Input p C →ₗ[ℤ] Cyc p (d+e) :=
  descend ((castLin p (d+e)).comp (raw p C.A (kept C e))) fun _ hx =>
    (dv.cast _).mpr (raw_killed (fun i hi => by
      have := h.low i
      have : C.A i < e := (mem_filter.mp hi).2
      omega) hx)

lemma upgrade_proj (h : Window C d e) (x : ι → ℤ) :
    upgrade p h (project p C.N x) = (raw p C.A (kept C e) x : Cyc p (d+e)) :=
  descend_project _ _ _

lemma residue (h : Window C d e) (x : Input p C) (z : ℤ)
    (e₁ : Code.obs p C x = (z : Cyc p C.B)) :
    dv p e (z - ((upgrade p h x).val:ℤ)) := by
  classical
  obtain ⟨x,rfl⟩ := proj_onto _ _ x
  rw [Code.obs_project] at e₁
  have u := ((dv.cast (p:=p) (a:=C.B) (z - raw p C.A univ x)).mp
    (by rw [Int.cast_sub,e₁,sub_self])).weaken h.le
  have v := ((dv.cast (p:=p) (a:=d+e)
    (raw p C.A (kept C e) x - ((upgrade p h (project p C.N x)).val:ℤ))).mp
    (by rw [Int.cast_sub,dv.uncast,upgrade_proj,sub_self])).weaken (show e ≤ d+e by omega)
  have w := raw_small (p:=p) (a:=e) (A:=C.A) (I:=(kept C e)ᶜ)
    (fun i hi => le_of_not_gt fun g => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,g⟩)) x
  have s := (u.add w).add v
  rw [raw_split p C.A (kept C e) x] at s
  convert s using 1
  abel

lemma upgrade_cost (hp : p.Prime) (h : Window C d e) :
    cod p (Code.U p C ⊓ (upgrade p h).ker) ≤ cod p (Code.U p C) + d := by
  apply cyclic_cut hp
  intro x hx
  have s := residue (p:=p) h x 0 (by rw [Int.cast_zero];exact hx)
  rw [zero_sub,dv, dvd_neg] at s
  have y := (dv.cast (p:=p) (a:=d+e) _).mpr ((show dv p e _ from s).scale d)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,dv.uncast] at y
  rwa [nsmul_eq_mul,Nat.cast_pow]

end Fixed

end
end LocalDecoder
