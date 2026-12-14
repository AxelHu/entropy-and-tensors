import CountableCorner.Ladder
import CountableCorner.Stalk

/-! A nonprincipal stalk would admit an infinite square-root ladder. -/
namespace CountableCorner
open LayerCriterion
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable (hm : m.IsPrime) (d : RegularPowers R) (h : ChainAt m)

include hm d in
lemma global_div {x y : R} (hx : x ∈ m) (h : Div m x y) :
    ∃ u ∈ m, Div m u x ∧ u ∣ x ∧ u ∣ y := by
  obtain ⟨e,he,b,hb⟩ := patch_dvd d hm h
  have cancel : (1-e)*e = 0 := by rw [sub_mul,one_mul,he.2,sub_self]
  let u := e*x + (1-e)
  have ue : u*e = e*x := by
    unfold u
    rw [add_mul,cancel,add_zero,mul_right_comm,he.2]
  have un : u*(1-e) = 1-e := by
    rw [mul_sub,mul_one,ue]
    exact add_sub_cancel_left _ _
  have ux : u ∣ e*x := ⟨e,ue.symm⟩
  have uy : u ∣ e*y := ⟨e*b,by rw [← mul_assoc,ue,mul_assoc,←hb,←mul_assoc,he.2]⟩
  have all (z : R) (l : u ∣ e*z) : u ∣ z := by
    have a := dvd_add l (dvd_mul_of_dvd_left (show u ∣ 1-e from ⟨_,un.symm⟩) z)
    rwa [←add_mul,add_sub_cancel,one_mul] at a
  exact ⟨u,m.add_mem (m.mul_mem_left _ hx) (in_of_off hm he),⟨e,he.1,ux⟩,all x ux,all y uy⟩

include hm d h in
lemma factor (n : ¬ Principal m) {z : R} (hz : z ∈ m) : ∃ a ∈ m, ∃ b ∈ m, z = a*b := by
  unfold Principal at n
  push Not at n
  obtain ⟨x,hx,u⟩ := n z hz
  obtain ⟨a,ha,k,_,b,hb⟩ := global_div hm d hx ((h z x).resolve_left u)
  refine ⟨a,ha,b,?_,hb⟩
  by_contra v
  apply u
  apply local_trans hm _ k
  exact ⟨b,v,by rw [hb,mul_comm]⟩

include hm d h in
lemma square_part {x y : R} (hx : x ∈ m) (hy : y ∈ m) :
    ∃ u ∈ m, u^2 ∣ x*y := by
  rcases h x y with l|l
  · obtain ⟨u,a,_,j,k⟩ := global_div hm d hx l
    exact ⟨u,a,by rw [pow_two];exact mul_dvd_mul j k⟩
  obtain ⟨u,a,_,j,k⟩ := global_div hm d hy l
  exact ⟨u,a,by rw [pow_two];exact mul_dvd_mul k j⟩

include hm d h in
lemma extract (n : ¬ Principal m) {z : R} (hz : z ∈ m) :
    ∃ a ∈ m, ∃ b ∈ m, z = a*b^2 := by
  obtain ⟨w,hw,t,ht,rfl⟩ := factor hm d h n hz
  obtain ⟨x,hx,y,hy,rfl⟩ := factor hm d h n hw
  obtain ⟨b,hb,u,j⟩ := square_part hm d h hx hy
  exact ⟨t*u,m.mul_mem_right _ ht,b,hb,by rw [j];ring⟩

include hm d h in
lemma principal (H : ∀ r a : ℕ → R, SplitImage (fun _ : Bool => q (Ladder.rows r a))) :
    Principal m := by
  by_contra n
  have bad : ¬FieldAt m := by
    intro e
    exact n ⟨0,m.zero_mem,fun r hr => by simpa [Div,GermZero] using e r hr⟩
  unfold FieldAt at bad
  push Not at bad
  obtain ⟨z,hz,nz⟩ := bad
  obtain ⟨t,_,b,hb,rfl⟩ := extract hm d h n hz
  have k (x : ↥m) : ∃ a ∈ m, ∃ y : ↥m, x.val = a*y.val^2 := by
    obtain ⟨a,ha,u,hu,e⟩ := extract hm d h n x.property
    exact ⟨a,ha,⟨u,hu⟩,e⟩
  choose coeff mem next e using k
  let seq : ℕ → ↥m := Nat.rec ⟨b,hb⟩ (fun _ x => next x)
  apply Ladder.fails (fun i => (seq i).val) (fun i => coeff (seq i))
    (fun i => e _) m hm (fun _ => mem _) _ (H _ _)
  intro s hs l
  apply nz
  exact ⟨s,hs,by rw [mul_left_comm,show s*b^2 = 0 from l,mul_zero]⟩

end
end CountableCorner
