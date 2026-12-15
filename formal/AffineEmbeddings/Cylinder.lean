import AffineEmbeddings.Cuts

/-! A stopping prefix is shared by every point within the stopping gap. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : A → Sim E} {X : Set E}

variable {s M g : ℝ} {v w : List A} {x y : E}

def cyl (φ : A → Sim E) (X : Set E) (v : List A) (x : E) : Prop :=
  ∃ y ∈ X, (word φ v).act y = x

lemma cyl.back (h : cyl φ X v x) : (word φ v).back x ∈ X := by
  obtain ⟨y,hy,rfl⟩ := h
  rwa [Sim.back_act]

lemma cyl.of_back (h : (word φ v).back x ∈ X) : cyl φ X v x :=
  ⟨_,h,Sim.act_back _ _⟩

lemma cyl.mem (h : cyl φ X v x) (hc : Attr φ X) : x ∈ X := by
  obtain ⟨y,hy,rfl⟩ := h
  exact hc.maps_word v hy

lemma cyl.inj (h : cyl φ X v x) (h' : cyl φ X w y)
    (hv : Cut φ s v) (hw : Cut φ s w) (hc : Attr φ X) (hg : Gap φ X g)
    (hgp : 0 < g) (d : dist x y ≤ g*s) : v = w := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  by_contra hn
  exact d.not_gt (hv.gap hw hn hc hg hgp ha hb)

lemma cyl.near (h : cyl φ X v x) (hv : Cut φ s v) (hc : Attr φ X)
    (up : ∀ i, (φ i).r ≤ M) (hm : M < 1) (hg : Gap φ X g)
    (hgp : 0 < g) (hy : y ∈ X) (d : dist x y ≤ g*s) : cyl φ X v y := by
  obtain ⟨w,hw,hy'⟩ := hc.stop up hm ((word φ v).pos.trans_le hv.upper) hy
  rwa [h.inj hy' hv hw hc hg hgp d]

lemma cyl.close (h : cyl φ X v x) (h' : cyl φ X v y) (hv : Cut φ s v)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ D) :
    dist x y ≤ s * D := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  rw [Sim.dist_act]
  exact (mul_le_mul_of_nonneg_left (hd a ha b hb) (word φ v).pos.le).trans
    (mul_le_mul_of_nonneg_right hv.upper hD)

lemma Gap.chains (hg : Gap φ X g) (hgp : 0 < g) (hc : Attr φ X)
    (up : ∀ i, (φ i).r ≤ M) (hm : M < 1)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ z ∈ X, ∀ z' ∈ X, dist z z' ≤ D) :
    AdditiveGrowth.chainBound X (D/g) := by
  intro f n r hr hx hs
  obtain ⟨v,hv,hf⟩ := hc.stop up hm (div_pos hr hgp) (hx 0 (Nat.zero_le _))
  change cyl φ X v (f 0) at hf
  have hi (i : ℕ) (hin : i ≤ n) : cyl φ X v (f i) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      apply (ih (Nat.le_of_succ_le hin)).near hv hc up hm hg hgp (hx _ hin)
      rw [mul_div_cancel₀ _ hgp.ne']
      exact hs _ hin
  exact (hf.close (hi n le_rfl) hv hD hd).trans_eq (by ring)

end AffineEmbeddings
