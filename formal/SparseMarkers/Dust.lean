import SparseMarkers.PlaneMaps

/-! A unique compact invariant set and strong separation. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

open Metric
noncomputable section

lemma mA0 : A 0 ∈ maps := by simp [maps]
lemma mA1 : A 1 ∈ maps := by simp [maps]
lemma mG : G ∈ maps := by simp [maps]
lemma mH : H ∈ maps := by simp [maps]

lemma preserve {f : E → E} (hf : f ∈ maps) : Set.MapsTo f cube cube := by
  simp only [maps,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact Amaps le_rfl zero_le_one
  · exact Amaps zero_le_one le_rfl
  · exact Bmaps le_rfl (by norm_num [r])
  · exact Bmaps (by norm_num [r]) le_rfl

inductive Reach : E → Prop
  | fixed : Reach 0
  | apply {f : E → E} {z : E} : f ∈ maps → Reach z → Reach (f z)

def seed : Set E := {x | Reach x}
def K : Set E := closure seed
def cover (S : Set E) : Set E := A 0 '' S ∪ A 1 '' S ∪ G '' S ∪ H '' S

lemma in_cover {S : Set E} {z : E} :
    z ∈ cover S ↔ ∃ f ∈ maps, ∃ u ∈ S, f u = z := by
  simp only [cover,Set.mem_union,Set.mem_image,maps,Set.mem_insert_iff,
    Set.mem_singleton_iff,or_and_right,exists_or]
  simp [or_assoc]

lemma seed_sub : seed ⊆ cube := by
  intro x hx
  change Reach x at hx
  induction hx with
  | fixed => exact origin_mem
  | apply h _ ih => exact preserve h ih

lemma K_sub : K ⊆ cube := closure_minimal seed_sub cube_compact.isClosed
lemma K_compact : IsCompact K := cube_compact.of_isClosed_subset isClosed_closure K_sub
lemma K_start : (0:E) ∈ K := subset_closure Reach.fixed
lemma K_ne : K.Nonempty := ⟨_,K_start⟩
lemma K_apply {f : E → E} (hf : f ∈ maps) : Set.MapsTo f K K :=
  Set.MapsTo.closure (s:=seed) (t:=seed) (fun _ h => Reach.apply hf h) (maps_cont hf)

lemma K_invariant : K = cover K := by
  apply Set.Subset.antisymm
  · have hc : IsCompact (cover K) :=
      (((K_compact.image (maps_cont mA0)).union (K_compact.image (maps_cont mA1))).union
        (K_compact.image (maps_cont mG))).union (K_compact.image (maps_cont mH))
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    rw [in_cover]
    change Reach x at hx
    cases hx with
    | fixed => exact ⟨_,mA0,_,K_start,by simp [A]⟩
    | apply h hy => exact ⟨_,h,_,subset_closure hy,rfl⟩
  · intro z hz
    obtain ⟨f,hf,u,hu,rfl⟩ := in_cover.mp hz
    exact K_apply hf hu

lemma K_cases {z : E} (hz : z ∈ K) :
    z ∈ A 0 '' K ∨ z ∈ A 1 '' K ∨ z ∈ G '' K ∨ z ∈ H '' K := by
  have h : z ∈ cover K := K_invariant ▸ hz
  simpa only [cover,Set.mem_union,or_assoc] using h

lemma K_nontrivial : K.Nontrivial := by
  refine ⟨_,K_start,_,K_apply mA1 K_start,?_⟩
  intro h
  have e := congrArg Prod.fst h
  norm_num [A,r] at e

lemma fixed_subset {S T : Set E} (ha : IsCompact S) (hna : S.Nonempty)
    (hia : S = cover S) (hb : IsCompact T) (hnb : T.Nonempty)
    (hib : T = cover T) : S ⊆ T := by
  obtain ⟨x,hx,hmax⟩ := ha.exists_isMaxOn hna (continuous_infDist_pt T).continuousOn
  have hzero : infDist x T ≤ 0 := by
    rw [hia] at hx
    obtain ⟨f,hf,u,hu,e⟩ := in_cover.mp hx
    obtain ⟨y,hy,hxy⟩ := hb.exists_infDist_eq_dist hnb u
    have hfy : f y ∈ T := by
      rw [hib];exact in_cover.mpr ⟨f,hf,y,hy,rfl⟩
    have h : infDist x T ≤ dist x (f y) := infDist_le_dist_of_mem hfy
    have g := contracts hf u y
    rw [e] at g
    have hh : infDist u T ≤ infDist x T := hmax hu
    linarith
  intro z hz
  by_contra hn
  have hpos := (infDist_pos_iff_notMem_closure (x:=z) hnb).mp
    (fun he => hn (hb.isClosed.closure_subset he))
  exact (not_lt_of_ge ((show infDist z T ≤ infDist x T from hmax hz).trans hzero)) hpos

lemma K_unique (S : Set E) (ha : IsCompact S) (hna : S.Nonempty)
    (hia : S = cover S) : S = K :=
  Set.Subset.antisymm (fixed_subset ha hna hia K_compact K_ne K_invariant)
    (fixed_subset K_compact K_ne K_invariant ha hna hia)

lemma disjA : Disjoint (A 0 '' K) (A 1 '' K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have e := congrArg Prod.fst h
  dsimp [A,r] at e
  linarith [(K_sub hx).1,(K_sub hy).1]

lemma disjB : Disjoint (G '' K) (H '' K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have e := Bx (1/2) (K_sub hy)
  change B (1/2) y = B r x at h
  rw [h] at e
  have g := Bx r (K_sub hx)
  dsimp [γ,r] at e g
  linarith

lemma disjAB (i c : ℝ) : Disjoint (A i '' K) (B c '' K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have e := By c (K_sub hy)
  rw [h] at e
  have b := (K_sub hx).2
  dsimp [A,r] at e
  dsimp [r] at b
  linarith

theorem K_strong : maps.Pairwise (fun f g => Disjoint (f '' K) (g '' K)) := by
  intro f hf g hg he
  simp only [maps,Set.mem_insert_iff,Set.mem_singleton_iff] at hf hg
  rcases hf with rfl|rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl|rfl
  all_goals first
    | exact False.elim (he rfl)
    | exact disjA
    | exact disjA.symm
    | exact disjB
    | exact disjB.symm
    | exact disjAB _ _
    | exact (disjAB _ _).symm
end

end SparseMarkers
