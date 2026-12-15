import AffineEmbeddings.Coarse

/-! Discretized displacements contributed by one old block. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}

variable {K d a : ℕ} {l : List Bool}

def State.follow (s : m.State) (u : Bits n) (l : List Bool) :=
  word m.ψ ((s.fin u).emit l)

def effect (s : m.State) (u : Bits n) (l : List Bool) (v : Bits n) : F :=
  (s.follow u l).r⁻¹ • (s.follow u l).U.symm
    (delta (s.fin v).emb (s.fin u).emb ((word m.φ l).act m.z))

lemma dist_effect (s : m.State) (u v w : Bits n) (l : List Bool) :
    dist (ev (s.fin v).emb ((word m.φ l).act m.z))
      (ev (s.fin w).emb ((word m.φ l).act m.z)) =
      (s.follow u l).r * dist (effect s u l v) (effect s u l w) := by
  rw [effect,effect,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr (s.follow u l).pos).le,
    (s.follow u l).U.symm.isometry.dist_eq,delta,delta,dist_sub_right,mul_inv_cancel_left₀ (s.follow u l).pos.ne']

def noise (p : m.Palette δ) (s : m.State) (u : Bits n) (a K : ℕ) (l : List Bool) :=
  mesh ((choices p s (a+K) u).image (effect s u l)) (2*m.unit (4*K))

lemma signal_pos (m : Model E F A) (K : ℕ) : 0 < 2*m.unit (4*K) :=
  mul_pos (by norm_num) (m.unit_pos _)

lemma noise_ne (p : m.Palette δ) (s : m.State) (u : Bits n) (a K : ℕ) (l : List Bool) :
    (noise p s u a K l).Nonempty :=
  mesh_ne ((choices_ne p s _ u).image _) (signal_pos m K).le

lemma noise_sep (p : m.Palette δ) (s : m.State) (u : Bits n) (a K : ℕ) (l : List Bool) :
    separated (noise p s u a K l) (2*m.unit (4*K)) :=
  (mesh_spec _ (signal_pos m K).le).2.1

lemma noise_rep {x : F} (h : x ∈ noise p s u a K l) :
    ∃ v : Bits n, label p s (a+K) v = label p s (a+K) u ∧ effect s u l v = x := by
  obtain ⟨v,hv,he⟩ := mem_image.mp ((mesh_spec _ (signal_pos m K).le).1 h)
  exact ⟨v,mem_choices.mp hv,he⟩

def volume (p : m.Palette δ) (s : m.State) (u : Bits n) (a K : ℕ) (l : List Bool) :=
  Real.log #(noise p s u a K l)

lemma volume_nn (p : m.Palette δ) (s : m.State) (u : Bits n) (a K : ℕ) (l : List Bool) :
    0 ≤ volume p s u a K l := Real.log_natCast_nonneg _

lemma refine_count {Ω U V : Type*} [i : DecidableEq U] [j : DecidableEq V]
    {s : Finset Ω} {f : Ω → U} {g : Ω → V}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    #(s.image g) ≤ #(s.image f) := by
  have hi : i = Classical.typeDecidableEq U := Subsingleton.elim _ _
  have hj : j = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst i j
  exact images_le_of_refine h

omit [NormedSpace ℝ F] in
lemma mesh_cube {Ω V H : Type*} [Fintype H] [DecidableEq H]
    {I : Finset Ω} (hi : I.Nonempty) (f : H → Ω → F) (g : Ω → V)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ I, ∀ y ∈ I, (∀ j, dist (f j x) (f j y) ≤ 2*r) → g x = g y) :
    Real.log #(I.image g) ≤ ∑ j, Real.log #(mesh (I.image (f j)) r) := by
  let Z := fun j => mesh (I.image (f j)) r
  let c := fun x j => snap (I.image (f j)) r (f j x)
  have hk : #(I.image g) ≤ #(I.image c) :=
    refine_count (fun x hx y hy he => h x hx y hy (fun j =>
      snap_eq (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hr (congrFun he j)))
  have hd : I.image c ⊆ Fintype.piFinset Z :=
    image_subset_iff.mpr (fun x hx => Fintype.mem_piFinset.mpr
      (fun j => (snap_spec (mem_image_of_mem _ hx) hr).1))
  have hl := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (hi.image g)))
    (Nat.cast_le.mpr (hk.trans (card_le_card hd)))
  rw [Fintype.card_piFinset,Nat.cast_prod,Real.log_prod] at hl
  · exact hl
  exact fun j _ => (Nat.cast_pos.mpr (card_pos.mpr (mesh_ne (hi.image _) hr))).ne'

end Model
end AffineEmbeddings
