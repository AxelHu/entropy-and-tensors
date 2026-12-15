import PlanarStar.Raw
namespace PolygonStar
open PlanarStar
@[simp] lemma val5 (p : Site) : Poly.real p 5 = 5 := by
  change ((5:ℕ):ℝ) = _; norm_num
@[simp] lemma val8 (p : Site) : Poly.real p 8 = 8 := by
  change ((8:ℕ):ℝ) = _; norm_num
@[simp] lemma val9 (p : Site) : Poly.real p 9 = 9 := by
  change ((9:ℕ):ℝ) = _; norm_num
@[simp] lemma val16 (p : Site) : Poly.real p 16 = 16 := by
  change ((16:ℕ):ℝ) = _; norm_num
@[simp] lemma val31 (p : Site) : Poly.real p 31 = 31 := by
  change ((31:ℕ):ℝ) = _; norm_num
@[simp] lemma val36 (p : Site) : Poly.real p 36 = 36 := by
  change ((36:ℕ):ℝ) = _; norm_num
@[simp] lemma val256 (p : Site) : Poly.real p 256 = 256 := by
  change ((256:ℕ):ℝ) = _; norm_num
@[simp] lemma val563 (p : Site) : Poly.real p 563 = 563 := by
  change ((563:ℕ):ℝ) = _; norm_num
@[simp] lemma val880 (p : Site) : Poly.real p 880 = 880 := by
  change ((880:ℕ):ℝ) = _; norm_num
@[simp] lemma val925 (p : Site) : Poly.real p 925 = 925 := by
  change ((925:ℕ):ℝ) = _; norm_num
@[simp] lemma val1120 (p : Site) : Poly.real p 1120 = 1120 := by
  change ((1120:ℕ):ℝ) = _; norm_num
@[simp] lemma val1155 (p : Site) : Poly.real p 1155 = 1155 := by
  change ((1155:ℕ):ℝ) = _; norm_num
@[simp] lemma val1320 (p : Site) : Poly.real p 1320 = 1320 := by
  change ((1320:ℕ):ℝ) = _; norm_num
@[simp] lemma val1569 (p : Site) : Poly.real p 1569 = 1569 := by
  change ((1569:ℕ):ℝ) = _; norm_num
@[simp] lemma val1683 (p : Site) : Poly.real p 1683 = 1683 := by
  change ((1683:ℕ):ℝ) = _; norm_num
@[simp] lemma val2640 (p : Site) : Poly.real p 2640 = 2640 := by
  change ((2640:ℕ):ℝ) = _; norm_num
@[simp] lemma val3171 (p : Site) : Poly.real p 3171 = 3171 := by
  change ((3171:ℕ):ℝ) = _; norm_num
@[simp] lemma val4725 (p : Site) : Poly.real p 4725 = 4725 := by
  change ((4725:ℕ):ℝ) = _; norm_num
@[simp] lemma val4970 (p : Site) : Poly.real p 4970 = 4970 := by
  change ((4970:ℕ):ℝ) = _; norm_num
@[simp] lemma val5355 (p : Site) : Poly.real p 5355 = 5355 := by
  change ((5355:ℕ):ℝ) = _; norm_num
@[simp] lemma val6600 (p : Site) : Poly.real p 6600 = 6600 := by
  change ((6600:ℕ):ℝ) = _; norm_num
@[simp] lemma val8800 (p : Site) : Poly.real p 8800 = 8800 := by
  change ((8800:ℕ):ℝ) = _; norm_num
@[simp] lemma val9240 (p : Site) : Poly.real p 9240 = 9240 := by
  change ((9240:ℕ):ℝ) = _; norm_num
@[simp] lemma val19750 (p : Site) : Poly.real p 19750 = 19750 := by
  change ((19750:ℕ):ℝ) = _; norm_num
@[simp] lemma val21600 (p : Site) : Poly.real p 21600 = 21600 := by
  change ((21600:ℕ):ℝ) = _; norm_num
@[simp] lemma real_u (p : Site) : Poly.u.real p = p.u := rfl
@[simp] lemma real_t (p : Site) : Poly.t.real p = p.t := rfl
end PolygonStar
