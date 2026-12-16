import Staircase.Lipschitz

/-! Closure of the orbit and uniqueness of the compact invariant set. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

open Metric
noncomputable section

inductive Reach : E → Prop
  | fixed : Reach (0,1)
  | left {z : E} : Reach z → Reach (F z)
  | right {z : E} : Reach z → Reach (G z)

def seed : Set E := {x | Reach x}
def K : Set E := closure seed

lemma seed_sub : seed ⊆ square := by
  intro x hx
  change Reach x at hx
  induction hx with
  | fixed => exact origin_mem
  | left _ ih => exact F_maps ih
  | right _ ih => exact G_maps ih

lemma K_sub : K ⊆ square := closure_minimal seed_sub square_compact.isClosed
lemma K_compact : IsCompact K := square_compact.of_isClosed_subset isClosed_closure K_sub
lemma K_start : ((0,1):E) ∈ K := subset_closure Reach.fixed
lemma K_ne : K.Nonempty := ⟨_,K_start⟩
lemma K_left : Set.MapsTo F K K :=
  Set.MapsTo.closure (s:=seed) (t:=seed) (fun _ h => Reach.left h) F_cont
lemma K_right : Set.MapsTo G K K :=
  Set.MapsTo.closure (s:=seed) (t:=seed) (fun _ h => Reach.right h) G_cont

lemma K_invariant : K = F '' K ∪ G '' K := by
  refine Set.Subset.antisymm ?_ (Set.union_subset K_left.image_subset K_right.image_subset)
  refine closure_minimal ?_
    (((K_compact.image F_cont).union (K_compact.image G_cont)).isClosed)
  intro x hx
  change Reach x at hx
  cases hx with
  | fixed =>
    exact Or.inl ⟨_,K_start,by simp [F]⟩
  | left hy => exact Or.inl ⟨_,subset_closure hy,rfl⟩
  | right hy => exact Or.inr ⟨_,subset_closure hy,rfl⟩

lemma K_strong : Disjoint (F '' K) (G '' K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have g := square_gap (K_sub hx) (K_sub hy)
  rw [h] at g
  linarith

lemma K_nontrivial : K.Nontrivial := by
  refine ⟨_,K_left K_start,_,K_right K_start,?_⟩
  intro h
  have g := square_gap origin_mem origin_mem
  rw [h] at g
  linarith

lemma fixed_subset {A B : Set E} (ha : IsCompact A) (hna : A.Nonempty)
    (hia : A = F '' A ∪ G '' A) (hb : IsCompact B) (hnb : B.Nonempty)
    (hib : B = F '' B ∪ G '' B) : A ⊆ B := by
  obtain ⟨x,hx,hmax⟩ := ha.exists_isMaxOn hna (continuous_infDist_pt B).continuousOn
  have hact (f : E → E) (hf : Set.MapsTo f B B)
      (hd : ∀ u v, dist (f u) (f v) ≤ dist u v / 8)
      {u : E} (hu : u ∈ A) (hx' : f u = x) : infDist x B ≤ 0 := by
    obtain ⟨y,hy,hxy⟩ := hb.exists_infDist_eq_dist hnb u
    have e : infDist x B ≤ dist x (f y) := infDist_le_dist_of_mem (hf hy)
    have g := hd u y
    rw [hx'] at g
    have d : infDist u B ≤ infDist x B := hmax hu
    linarith
  have hzero : infDist x B ≤ 0 := by
    rw [hia] at hx
    rcases hx with ⟨u,hu,e⟩ | ⟨u,hu,e⟩
    · refine hact F (fun z hz => ?_) F_contract hu e
      rw [hib]
      exact Or.inl ⟨z,hz,rfl⟩
    · refine hact G (fun z hz => ?_) G_contract hu e
      rw [hib]
      exact Or.inr ⟨z,hz,rfl⟩
  intro z hz
  by_contra hn
  have hpos := (infDist_pos_iff_notMem_closure (x:=z) hnb).mp
    (fun he => hn (hb.isClosed.closure_subset he))
  exact (not_lt_of_ge ((show infDist z B ≤ infDist x B from hmax hz).trans hzero)) hpos

lemma K_unique (A : Set E) (ha : IsCompact A) (hna : A.Nonempty)
    (hia : A = F '' A ∪ G '' A) : A = K :=
  Set.Subset.antisymm (fixed_subset ha hna hia K_compact K_ne K_invariant)
    (fixed_subset K_compact K_ne K_invariant ha hna hia)
end

end Staircase
