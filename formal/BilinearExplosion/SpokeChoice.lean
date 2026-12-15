import BilinearExplosion.SpokePair

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable [FiniteDimensional K V]

lemma row_pair (S : Submodule K V) (hs : 2 ≤ finrank K S) :
    ∃ (x y : V) (p q : Dual K V), x ∈ S ∧ y ∈ S ∧ p x = 1 ∧ q y = 1 ∧
      p y = 0 ∧ q x = 0 := by
  let i : Fin (finrank K S) := ⟨0,by omega⟩
  let j : Fin (finrank K S) := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => (by simpa [i,j] using congrArg Fin.val h)
  let L := finBasis K S
  obtain ⟨p,hp⟩ := (L.coord i).exists_extend
  obtain ⟨q',hq'⟩ := (L.coord j).exists_extend
  have h1 (z : S) : p z = L.coord i z := DFunLike.congr_fun hp z
  have h2 (z : S) : q' z = L.coord j z := DFunLike.congr_fun hq' z
  refine ⟨L i, L j,p,q',(L i).2,(L j).2,?_,?_,?_,?_⟩ <;>
    simp [h1, h2, Basis.coord_apply, hij, Ne.symm hij]

lemma row_single (hn : 0 < finrank K V) :
    ∃ (x : V) (p : Dual K V), p x = 1 := by
  let i : Fin (finrank K V) := ⟨0,hn⟩
  let L := finBasis K V
  exact ⟨L i, L.coord i, by simp [Basis.coord_apply]⟩

lemma spoke_choice {A : Submodule K (Bi K V)} {B : Bi K V}
    (hA : ∀ C ∈ A, ZeroDiag C) (hB : ZeroDiag B)
    (hpeak : ∀ C ∈ A, rk (B+C) ≤ rk B)
    (hs : rk B + 2 ≤ finrank K V) :
    ∃ (x : V) (p : Dual K V), p x = 1 ∧ 2 * finrank K (spoke A p) ≤ rk B := by
  have hc : 2 ≤ finrank K (LinearMap.ker B) := by
    have := B.finrank_range_add_finrank_ker
    unfold rk at hs
    omega
  obtain ⟨x,y,p,q',hx,hy,hp,hq,hpx,hqx⟩ := row_pair _ hc
  have hh := spoke_pair hA hB hpeak (LinearMap.mem_ker.mp hx)
    (LinearMap.mem_ker.mp hy) hp hq hpx hqx
  by_cases ht : 2 * finrank K (spoke A p) ≤ rk B
  · exact ⟨x,p,hp,ht⟩
  exact ⟨y,q',hq,by omega⟩


end BilinearExplosion
end
