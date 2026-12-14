import ClassThree.Bridge

/-! # Reversing the zero-cost saturations -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] {A B C D N : Subgroup G}
variable [N.Normal]

lemma Bridge.backC (a : N ≤ A) (b : N ≤ B)
    {t : G} (ht : t ∈ C) (h : Bridge A B (C ⊔ N) t) : Bridge A B C t := by
  obtain ⟨y,hy,z,hz,rfl⟩ := h
  obtain ⟨u,hu,n,hn,rfl⟩ := mem_sup_of_normal_right.mp hy.2
  have x : u ∈ A := by simpa using A.mul_mem hy.1 (A.inv_mem (a hn))
  have k : n*z ∈ C := by simpa [mul_assoc] using C.mul_mem (C.inv_mem hu) ht
  exact ⟨u,⟨x,hu⟩,n*z,⟨B.mul_mem (b hn) hz.1,k⟩,(mul_assoc _ _ _).symm⟩

lemma Fill.backC (a : N ≤ A) (b : N ≤ B)
    (h : Fill A B (C ⊔ N) D) : Fill A B C D := by
  intro t ht
  have e := h t ⟨(le_sup_left : C ≤ C ⊔ N) ht.1,ht.2⟩
  exact ⟨e.1.backC a b ht.1,e.2⟩

variable [Finite G]

lemma Bridge.backA {K : Subgroup G} (le : A ≤ K)
    (g : wt (K ⊓ C) - wt (A ⊓ C) ≤ wt (K ⊓ C ⊓ B) - wt (A ⊓ C ⊓ B))
    {t : G} (h : Bridge K B C t) : Bridge A B C t := by
  obtain ⟨y,hy,z,hz,rfl⟩ := h
  obtain ⟨u,hu,x,hx,rfl⟩ := fill_gain (inf_le_inf_right C le) g hy
  exact ⟨u,hu,x*z,⟨B.mul_mem hx.2 hz.1,C.mul_mem hx.1.2 hz.2⟩,(mul_assoc _ _ _).symm⟩

lemma Bridge.backX {K : Subgroup G} (le : A ≤ K)
    (g : wt (K ⊓ B) - wt (A ⊓ B) ≤ wt (K ⊓ B ⊓ C) - wt (A ⊓ B ⊓ C))
    {t : G} (h : Bridge K B C t) (k : Bridge A B D t) : Bridge A B C t := by
  obtain ⟨y,hy,z,hz,rfl⟩ := h
  obtain ⟨p,hp,q,hq,e⟩ := k
  have eq : p⁻¹*y = q*z⁻¹ := by
    rw [←mul_left_inj z,mul_assoc,←e,inv_mul_cancel_left,inv_mul_cancel_right]
  have h1 : p⁻¹*y ∈ K ⊓ B :=
    ⟨K.mul_mem (K.inv_mem (le hp.1)) hy.1,by rw [eq]; exact B.mul_mem hq.1 (B.inv_mem hz.1)⟩
  obtain ⟨u,hu,x,hx,w⟩ := fill_gain (inf_le_inf_right B le) g h1
  have ey : p*u = y*x⁻¹ := by
    rw [←mul_left_inj x,mul_assoc,w,mul_inv_cancel_left,inv_mul_cancel_right]
  refine ⟨y*x⁻¹,⟨by rw [←ey]; exact A.mul_mem hp.1 hu.1,
    C.mul_mem hy.2 (C.inv_mem hx.2)⟩,x*z,⟨B.mul_mem hx.1.2 hz.1,C.mul_mem hx.2 hz.2⟩,?_⟩
  group

theorem gainAB (h : N ≤ B) (v : score (A ⊔ N) B C D ≤ score A B C D) :
    wt ((A ⊔ N) ⊓ C) - wt (A ⊓ C) ≤ wt ((A ⊔ N) ⊓ C ⊓ B) - wt (A ⊓ C ⊓ B) := by
  have e : A ≤ A ⊔ N := le_sup_left
  have m := gain B (inf_le_inf_right D e)
  rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B] at m
  rw [inf_right_comm A C B,inf_right_comm (A ⊔ N) C B]
  unfold score at v
  linarith only [v,fullGain A h,m]

lemma Fill.backAB (h : N ≤ B) (v : score (A ⊔ N) B C D ≤ score A B C D)
    (k : Fill (A ⊔ N) B C D) : Fill A B C D := by
  intro t ht
  have r := k t ht
  exact ⟨r.1.backA le_sup_left (gainAB h v),r.2.backA le_sup_left
    (gainAB (D := C) h (by rw [swap₂,swap₂ A B C D];exact v))⟩

lemma Fill.backAC (h : N ≤ C) (v : score (A ⊔ N) B C D ≤ score A B C D)
    (k : Fill (A ⊔ N) B C D) : Fill A B C D := by
  have u := fullGain A h
  have e : A ≤ A ⊔ N := le_sup_left
  have l := gain C (inf_le_inf_right B e)
  have m := gain B (inf_le_inf_right D e)
  rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B] at m
  unfold score at v
  intro t ht
  have r := k t ht
  have hd := r.2.backA e (by
    rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B]
    linarith only [u,l,v])
  exact ⟨r.1.backX e (by linarith only [u,m,v]) hd,hd⟩

end ClassThree
