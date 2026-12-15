import ExteriorEntropy.FrameCover

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

lemma image_null {f : V →ₗ[K] W} {A : Submodule K V} :
    A.map f = ⊥ ↔ A ≤ f.ker := by
  constructor
  · intro he x hx
    have hx' : f x ∈ A.map f := ⟨x,hx,rfl⟩
    rw [he,Submodule.mem_bot] at hx'
    exact LinearMap.mem_ker.mpr hx'
  intro h
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  exact LinearMap.mem_ker.mp (h hx)

variable [FiniteDimensional K V]

lemma pull_zero (S : Submodule K V) (k : ℕ) :
    strip S (k+1) ≤ (pull S.subtype (k+1)).ker := by
  have h := project_one S S k
  have he : cut S S = ⊤ := top_unique fun x _ => x.property
  rw [he] at h
  have h0 : strip (⊤ : Submodule K S) (k+1) = ⊥ := by
    have hco : cod (⊤ : Submodule K S) = 0 := by simpa using cod_add (⊤ : Submodule K S)
    apply Submodule.finrank_eq_zero.mp
    rw [rank_strip,hco]
    exact Nat.choose_eq_zero_of_lt (Nat.succ_pos _)
  exact image_null.mp (h.trans h0)

omit [FiniteDimensional K V] in
lemma erased_bands (hH : H ∈ l) (k : ℕ) :
    bands l k = strip H k ⊔ bands (l.erase H) k := by
  simpa only [insert_erase hH] using bands_insert (l.erase H) H k

lemma misses (hH : H ∈ l) {x : V} (hx : x ∈ H) (hy : x ∈ common t) (k : ℕ) :
    (bands l (k+2) ⊔ bands t (k+2)).map (probe (k+1) x) ≤
      (pull (common (l.erase H)).subtype (k+1)).ker := by
  rw [erased_bands hH,Submodule.map_sup,Submodule.map_sup,probe_zero hx,bot_sup_eq]
  have h1 := (Submodule.map_mono (bands_le t (k+1)) (f := probe (k+1) x)).trans
    (probe_zero hy _).le
  exact sup_le ((probe_cost _ _ _).trans ((bands_le _ _).trans (pull_zero _ k)))
    (h1.trans bot_le)

lemma detect (hH : H ∈ l)
    (hc : k+2 ≤ cod (cut (common (l.erase H)) A))
    (hb : strip A (k+2) ≤ bands l (k+2) ⊔ bands t (k+2)) :
    H ⊓ common t ≤ A := by
  intro x hx
  by_contra hx'
  let S := common (l.erase H)
  have h1 := (Submodule.map_mono hb (f := probe (k+1) x)).trans (misses hH hx.1 hx.2 k)
  rw [probe_exact hx'] at h1
  have hz := image_null.mpr h1
  rw [project_one] at hz
  have hct := cut_dim S A
  have hct' := cut_dim S (axis A x)
  have hle : cod (S ⊔ axis A x) ≤ cod (S ⊔ A) := cod_antitone (sup_le_sup_left (le_sup_left : A ≤ axis A x) S)
  have ha := axis_dim hx'
  change k+2 ≤ cod (cut S A) at hc
  have hp : 0 < (cod (cut S (axis A x))).choose (k+1) := Nat.choose_pos (by omega)
  change strip (cut S (axis A x)) (k+1) = ⊥ at hz
  rw [←rank_strip,hz,finrank_bot] at hp
  omega


end ExteriorEntropy
end
