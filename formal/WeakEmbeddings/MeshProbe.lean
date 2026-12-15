import WeakEmbeddings.Codes

/-! Take the least visible continuation separately at every test cylinder. The resulting mesh is robust to arbitrary later outputs. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}


open AdditiveGrowth
def step (m : World E F A) (K : ℕ) := 2*m.α^(4*K)
def gauge (m : World E F A) (a K : ℕ) := m.α^a/m.b * m.step K

lemma step_pos (m : World E F A) (K : ℕ) : 0 < m.step K := mul_pos (by norm_num) (m.apow _)
lemma gauge_pos (m : World E F A) (a K : ℕ) : 0 < m.gauge a K :=
  mul_pos (div_pos (m.apow _) m.bp) (m.step_pos _)

def Accurate (m : World E F A) (K : ℕ) := 8*m.α^(2*K) ≤ m.b

lemma Accurate.bound {K : ℕ} (h : m.Accurate K) (a : ℕ) :
    2*(2*m.gauge a K) ≤ m.α^(a+2*K) := by
  rw [gauge,step,pow_add,show 4*K = 2*K+2*K by omega,pow_add]
  field_simp [m.bp,m.apow]
  linarith only [show 8*m.α^(2*K) ≤ m.b from h]

namespace Desk
variable (s : m.Desk n) (I : Finset (Bits n)) (a K : ℕ) (j : Bits d)

def value (z : E) (u : Bits n) := ev (s.update u) z

def cloud (z : E) := mesh (I.image (s.value z)) (m.gauge a K)

lemma cloud_ne (hi : I.Nonempty) (z : E) : (s.cloud I a K z).Nonempty :=
  mesh_ne (hi.image _) (m.gauge_pos _ _).le

def under (m : World E F A) (j : Bits d) (z : E) := (word m.φ (List.ofFn j)).act z

lemma least : ∃ z ∈ m.X, ∀ y ∈ m.X,
    #(s.cloud I a K (under (m:=m) j z)) ≤ #(s.cloud I a K (under (m:=m) j y)) := by
  let P (r : ℕ) := ∃ z ∈ m.X, #(s.cloud I a K (under (m:=m) j z)) = r
  have hx : ∃ r, P r := ⟨_,m.z,m.hz,rfl⟩
  obtain ⟨z,hz,he⟩ := Nat.find_spec hx
  exact ⟨z,hz,fun y hy => he.le.trans (Nat.find_min' hx ⟨y,hy,rfl⟩)⟩

def testPoint := under (m:=m) j (s.least I a K j).choose

def low := Real.log #(s.cloud I a K (s.testPoint I a K j))

lemma low_nn : 0 ≤ s.low I a K j := Real.log_natCast_nonneg _

lemma low_le {z : E} (hz : z ∈ m.X) (hi : I.Nonempty) :
    s.low I a K j ≤ Real.log #(s.cloud I a K (under (m:=m) j z)) :=
  Real.log_le_log (real_card_pos (s.cloud_ne I _ _ hi _))
    (Nat.cast_le.mpr ((s.least I a K j).choose_spec.2 z hz))

def rounded (u : Bits n) :=
  snap (I.image (s.value (s.testPoint I a K j))) (m.gauge a K)
    (s.value (s.testPoint I a K j) u)

lemma rounded_mem {u : Bits n} (hu : u ∈ I) :
    s.rounded I a K j u ∈ s.cloud I a K (s.testPoint I a K j) :=
  (snap_spec (mem_image_of_mem _ hu) (m.gauge_pos _ _).le).1

lemma rounded_close {u v : Bits n} (hu : u ∈ I) (hv : v ∈ I)
    (he : s.rounded I a K j u = s.rounded I a K j v) :
    ∃ z ∈ m.X, dist (s.value (under (m:=m) j z) u) (s.value (under (m:=m) j z) v)
      ≤ 2*m.gauge a K :=
  ⟨_,(s.least I a K j).choose_spec.1,
    snap_eq (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (m.gauge_pos _ _).le he⟩

end Desk
end World
end WeakEmbeddings
