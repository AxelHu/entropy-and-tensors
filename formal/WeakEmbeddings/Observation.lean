import WeakEmbeddings.Validity
import WeakEmbeddings.Invoice
import WeakEmbeddings.GuardCost

/-! The quoted price of changing an old block, before rotating to the terminal coordinates. -/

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

def Live (l H W n i : ℕ) :=
  e.OpenAt a l H W i ∧ (e.desk a l i H n).many

def Uses (l H W n i : ℕ) :=
  e.Live a l H W n i ∧ block a.2 i n ∈ (e.desk a l i H n).U

def vault (l H n i : ℕ) (δ : ℝ) (q : ℕ) :=
  (e.desk a l i H n).room δ q (block a.2 i n)

def view (m : World E F A) (a : Page B T) (i n z : ℕ) := (word m.φ (frag a.2 (i+n) z)).act m.z

def fund (l H n i : ℕ) (δ : ℝ) (K z : ℕ) :=
  (e.desk a l i H n).cloud (e.vault a l H n i δ (z+K)) z K (view (m:=m) a i n z)

def amount (l H W n i : ℕ) (δ : ℝ) (K z : ℕ) :=
  if e.Uses a l H W n i then Real.log #(e.fund a l H n i δ K z) else 0

lemma amount_nn (l H W n i : ℕ) (δ : ℝ) (K z : ℕ) :
    0 ≤ e.amount a l H W n i δ K z := by
  unfold amount
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

lemma same_live {b : Page B T} (h : e.Same a b i H) (ha : e.Live a l H W n i) :
    e.Live b l H W n i :=
  ⟨e.same_open h ha.1,by
    rw [e.same_desk a h ha.1.2.2.1 (by have := ha.1.2.1;omega)]
    exact ha.2⟩

lemma fund_ne (ha : e.Uses a l H W n i) (δ : ℝ) (K z : ℕ) :
    (e.fund a l H n i δ K z).Nonempty :=
  (e.desk a l i H n).cloud_ne _ _ _ ((e.desk a l i H n).room_ne _ _ ha.2) _

lemma pays_low (ha : e.Uses a l H W n i) (δ : ℝ) (K : ℕ) (hd : d ≤ z) :
    (e.desk a l i H n).low (e.vault a l H n i δ (z+K)) z K (block a.2 (i+n) d)
      ≤ e.amount a l H W n i δ K z := by
  rw [amount,if_pos ha,fund]
  have he : view (m:=m) a i n z = Desk.under (m:=m) (block a.2 (i+n) d)
      ((word m.φ (frag a.2 (i+n+d) (z-d))).act m.z) := by
    rw [view,← Nat.add_sub_of_le hd,frag_cat,word_act_cat,Nat.add_sub_of_le hd];rfl
  rw [he]
  exact (e.desk a l i H n).low_le _ _ _ _ (m.src.maps_word _ m.hz)
    ((e.desk a l i H n).room_ne _ _ ha.2)

end Book
end World
end WeakEmbeddings
