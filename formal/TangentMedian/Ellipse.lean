import TangentMedian.Rail

/-! The estimates use projected distances at dense regular points, not a
comparison altitude for the triangle in the original metric space. -/

noncomputable section
namespace TangentMedian
open Set

private lemma leg {a x y : ℝ} (ha : 0 ≤ a) (e : a^2 = x^2+y) (h : 0 ≤ y) : x ≤ a := by
  nlinarith

private lemma ellipse {D a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : a^2=x^2+y) (g : b^2=(D-x)^2+y) (h : 0 ≤ y) (hp : D+a+b ≤ 2) :
    y ≤ 1-D ∧ y ≤ 4*(1-D)*(x+(1-D)) := by
  have key : (x*(D-x)+y)^2 ≤ (a*b)^2 := by
    rw [mul_pow,e,g]
    nlinarith only [mul_nonneg (sq_nonneg (2*x-D)) h]
  have hab : x*(D-x)+y ≤ a*b := by
    nlinarith only [key,mul_nonneg ha hb]
  have hab' : (a+b)^2 ≤ (2-D)^2 := by nlinarith
  have hb' := leg hb g h
  have ha' : a ≤ x+2*(1-D) := by linarith
  have hae : a^2 ≤ (x+2*(1-D))^2 := by nlinarith only [ha,ha']
  constructor
  · nlinarith only [e,g,hab',hab]
  · nlinarith only [e,hae]

variable {D s t : ℝ} {f : ℝ → ℝ}

/-- Three inequalities, closed as a function of the auxiliary variable. -/
def Estimate (D q h t : ℝ) : Prop :=
  D-t ≤ q ∧ h^2 ≤ (q-D+t)^2 + (1-D) ∧ h^2 ≤ (q-D+t)^2 + 4*(1-D)*(t+(1-D))

lemma Foot.right_regular (F : Foot D f s) (R : Rail D f) (ht : t ∈ Icc 0 D)
    (hs : s < t) (v : View D f t) : Estimate D (f D) (f s) t := by
  obtain ⟨u,a,b,hu,ha,hb,ea,eb,hz,h⟩ := v
  have hc : f s ^ 2 ≤ f t ^ 2 := by
    nlinarith only [F.2 t ht,R.nonneg s F.1]
  have h₀ : 0 ≤ u := by
    nlinarith only [h s F.1,hc,sq_nonneg (s-t),hs]
  have e : a^2=(t-u)^2+(f t ^ 2-u^2) := by nlinarith only [ea]
  have g : b^2=(D-(t-u))^2+(f t ^ 2-u^2) := by nlinarith only [eb]
  have h₁ := sub_nonneg.mpr hu
  have hl := leg hb g h₁
  obtain ⟨h₂,h₃⟩ := ellipse ha hb e g h₁ hz
  have hbq : b ≤ f D := by
    nlinarith only [h D R.anchor.2,eb,R.nonneg _ R.anchor.2]
  have huq : u^2 ≤ (f D-D+t)^2 := by nlinarith only [h₀,hl,hbq]
  exact ⟨by linarith,by linarith,by nlinarith only [hc,h₃,huq,mul_nonneg (sub_nonneg.mpr R.one) h₀]⟩

lemma Foot.right (F : Foot D f s) (R : Rail D f) : Estimate D (f D) (f s) s := by
  rcases F.1.2.eq_or_lt with hs | hs
  · subst s
    have h := R.nonneg _ R.anchor.2
    have l := R.len
    have d := sub_nonneg.mpr R.one
    unfold Estimate
    rw [sub_self,sub_add_cancel]
    exact ⟨h,by linarith,by linarith⟩
  have hclosed : IsClosed {t | Estimate D (f D) (f s) t} := by
    unfold Estimate
    rw [setOf_and,setOf_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · apply IsClosed.inter <;> exact isClosed_le (by fun_prop) (by fun_prop)
  change s ∈ {t | Estimate D (f D) (f s) t}
  rw [← hclosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t,⟨ht,ht'⟩,v⟩ := R.regular s (min D (s+ε)) F.1.1
    (lt_min hs (by linarith)) (min_le_left ..)
  obtain ⟨hD,hE⟩ := lt_min_iff.mp ht'
  refine ⟨t,F.right_regular R ⟨F.1.1.trans ht.le,hD.le⟩ ht v,?_⟩
  rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr ht)]
  linarith

lemma Foot.left (F : Foot D f s) (R : Rail D f) : Estimate D (f 0) (f s) (D-s) := by
  simpa using F.flip.right R.flip

end TangentMedian
