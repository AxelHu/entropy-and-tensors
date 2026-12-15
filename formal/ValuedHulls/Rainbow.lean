import ValuedHulls.Absorption
import ValuedHulls.Hulls

/-! A rainbow simplex containing an entire colour class, with no general position assumption. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B K Γ : Type*} [Fintype B] [DecidableEq B] [Field K]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}

variable {E D : Type*} [Fintype E] [Nonempty B]

def bend (w : B → E → B → K) (j : B) (x : E) (i : B) : K[X] :=
  C (w j x i) + if i = j then X else 0

omit [Fintype E] [Nonempty B] in
lemma bend_good (w : B → E → B → K) (f : B → E) :
    volume (fun j => bend w j (f j)) ≠ 0 := by
  let M := array fun j => w j (f j)
  have he : array (fun j => bend w j (f j)) = (-M).charmatrix := by
    ext i j
    by_cases h : i = j
    · subst i
      rw [Matrix.charmatrix_apply_eq]
      simp [M,bend,add_comm]
    rw [Matrix.charmatrix_apply_ne _ _ _ h]
    simp [M,bend,h]
  rw [volume,he]
  exact (-M).charpoly_monic.ne_zero

lemma rainbow_span (ν : Valuation K Γ) (w : B → E → B → K)
    (S : B → Finset E) (h : ∀ i, (S i).Nonempty) :
    ∃ f : B → E, (∀ j, f j ∈ S j) ∧ ∃ j, ∀ y ∈ S j,
      ∃ t : B → K, (∀ i, ν (t i) ≤ 1) ∧ ∀ i, ∑ k, w k (f k) i * t k = w j y i := by
  let F := univ.filter fun f : B → E => ∀ j, f j ∈ S j
  let G := fun f : B → E => volume fun j => bend w j (f j)
  have hx : F.Nonempty := by
    choose f hf using h
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  have hv : ∃ n, ∃ f ∈ F, (G f).coeff n ≠ 0 := by
    obtain ⟨f,hf⟩ := hx
    exact ⟨_,f,hf,coeff_natTrailingDegree_ne_zero.mpr (bend_good w f)⟩
  let n := Nat.find hv
  obtain ⟨g,hg,hn⟩ := Nat.find_spec hv
  obtain ⟨f,hf,hm⟩ := exists_max_image F (fun f => height ν n (G f)) hx
  have hlo (u) (hu : u ∈ F) (j) (hj : j < n) : (G u).coeff j = 0 := by
    by_contra! he
    exact Nat.find_min hv hj ⟨u,hu,he⟩
  have hp : 0 < height ν n (G f) := (ν.pos_iff.mpr hn).trans_le (hm g hg)
  have hcap (u) (hu : ∀ j, u j ∈ S j) : Cap ν n (height ν n (G f)) (G u) :=
    let h := mem_filter.mpr ⟨mem_univ _,hu⟩
    ⟨hlo u h,hm u h⟩
  have hs := (mem_filter.mp hf).2
  refine ⟨f,hs,?_⟩
  have ha := absorbs S (bend w) f hs hp (hlo _ hf) hcap
  simpa [bend,apply_ite (fun x : K[X] => x.coeff 0)] using ha

def Rainbow [Fintype D] (ν : Valuation K Γ) (v : Option D → E → D → K) (f : Option D → E)
    (y : D → K) := InHull ν (fun i => v i (f i)) univ y

theorem absorbs_colour [Fintype D] (ν : Valuation K Γ)
    (v : Option D → E → D → K) (S : Option D → Finset E) (h : ∀ i, (S i).Nonempty) :
    ∃ f : Option D → E, (∀ i, f i ∈ S i) ∧ ∃ j, ∀ e ∈ S j, Rainbow ν v f (v j e) := by
  obtain ⟨f,hf,j,hj⟩ := rainbow_span ν (fun j => lift (v j)) S h
  refine ⟨f,hf,j,?_⟩
  intro e he
  obtain ⟨t,ht,hw⟩ := hj e he
  exact ⟨t,ht,by simpa [lift] using hw none,fun i => hw (some i)⟩

#print axioms absorbs_colour

end ValuedHulls
