import WeakEmbeddings.Canvas

/-! One bit for the terminal flag and a local clustering fee on the good branch. -/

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

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {R K z J t : ℕ} {δ : ℝ}

local instance (priority := high) {X Y : Type*} : DecidableEq (X × Y) :=
  fun _ _ => Classical.propDecidable _
open AdditiveGrowth
variable {b : Page B T} {L M : ℕ}

lemma board_count (hM : ClusterAt m.ψ m.Y m.width M)
    (ha : l ≤ t) (ht : t+4*K ≤ T) (H W L : ℕ) :
    #((e.peers a l H W L t).image (e.history l (t+4*K))) ≤
        #(e.canvas a l H W L t K)*M := by
  apply mesh_cover (e.pin l t) _ (m.step_pos K).le
  intro b hb
  obtain ⟨C,hc,h⟩ := hM _ (e.band.lev_pos (t+4*K-l)) (e.y b)
  refine ⟨C.image (fun p => (b.2,p)),card_image_le.trans hc,?_⟩
  intro c h' hd
  have he := (e.relates a h').1.trans (e.relates a hb).1.symm
  have hz := e.pin_near b he ha ht hd
  have hm := e.valid c (i:=t+4*K-l) (by omega)
  obtain ⟨v,hv,hq⟩ := hm.1
  have hh : cyl m.ψ m.Y v (e.y c) :=
    cyl.of_back (by rw [hq];exact hm.2)
  exact mem_image.mpr ⟨_,h v hv _ hh hz,Prod.ext ((e.equiv_history b).mp he).1.symm hq⟩

def ticket (l H W L t : ℕ) (a : Page B T) :=
  (e.history l t a, decide (e.Clear a l H W L t))

lemma fee (l H W L t : ℕ) : reveal univ (e.history l t) (e.ticket l H W L t) a ≤ Real.log 2 := by
  let f := fun b : Bool => (e.history l t a,b)
  have hh : (e.group a l t).image (e.ticket l H W L t) ⊆ univ.image f := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mem_univ _,Prod.ext ((e.member a).mp hb).symm rfl⟩
  apply Real.log_le_log (real_card_pos (show ((e.group a l t).image _).Nonempty from
    ⟨_,mem_image_of_mem _ (e.joined a _ _)⟩))
  have hi := (card_le_card hh).trans card_image_le
  simpa using Nat.cast_le (α:=ℝ) |>.mpr hi

lemma ticket_good (ha : e.Clear a l H W L t) :
    fibre univ (e.ticket l H W L t) (e.ticket l H W L t a) = e.peers a l H W L t := by
  ext b
  simp [peers,ha,group,fibre,ticket]

lemma price_good (hM : ClusterAt m.ψ m.Y m.width M) (hp : 0 < M)
    (ha : e.Clear a l H W L t) (ht : t+4*K ≤ T) :
    reveal univ (e.ticket l H W L t) (e.history l (t+4*K)) a ≤
      Real.log #(e.canvas a l H W L t K) + Real.log M := by
  rw [reveal,e.ticket_good a ha]
  apply (Real.log_le_log (real_card_pos
    ((show (e.peers a l H W L t).Nonempty from ⟨_,e.copeer a _ _ _ _ _⟩).image _))
    (Nat.cast_le.mpr (e.board_count a hM ha.1 ht H W L))).trans
  rw [Nat.cast_mul, Real.log_mul (real_card_pos (e.canvas_ne _ _ _ _ _ _ _)).ne'
    (by exact_mod_cast hp.ne')]

end Book
end World
end WeakEmbeddings
