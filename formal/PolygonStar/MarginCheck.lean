import PolygonStar.Margins
namespace PolygonStar.Margins
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 500000

lemma signs : ∀ v k : Bool, Pass (F v k) ∧ Pass (G v k) ∧ Pass (J v k) ∧ Pass (D v k) := by
  decide +kernel

theorem accepts (v k : Bool) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < value (F v k) x y ∧ 0 < value (G v k) x y ∧
    0 < value (J v k) x y ∧ 0 < value (D v k) x y := by
  obtain ⟨hf,hg,hj,hd⟩ := signs v k
  exact ⟨positive _ hf hx hy,positive _ hg hx hy,positive _ hj hx hy,positive _ hd hx hy⟩

end PolygonStar.Margins
