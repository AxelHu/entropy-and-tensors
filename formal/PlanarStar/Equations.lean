import PlanarStar.Scene

open Finset
namespace PlanarStar.Panel.Scales
noncomputable section
set_option maxHeartbeats 900000

variable {D : Panel} {S : Scene} (h : Scales D S) (f : Vec 4) (z : Vec 2)
include h

lemma fourth_zero (i : Fin 3) : D.fourth f z (D.aux S f z) (D.discr f) i = 0 := by
  have he : D.aux S f z i.succ = S.tail f z i := rfl
  rw [fourth,h.delta,he,Scene.tail,h.proj_eq,← h.gap_eq]
  ring

lemma third_zero : D.third f z (D.aux S f z) (D.discr f) = 0 := by
  have h0 : D.r 0^2*D.aux S f z 0 = D.H*S.head f z := by
    have ht := h.aux_eq f z 0
    change D.o 0*D.r 0^2*D.aux S f z 0 = D.H*S.head f z at ht
    rwa [h.o,one_mul] at ht
  have hj (i : Fin 3) :
      D.o i.succ * (10560 * D.r 0 ^ 3 * D.r i.succ ^ 3 * D.discr f i -
        D.delta i.succ * f i.succ) =
      -(13200*D.r 0^2*D.H) * (S.w i * (S.cross i*f i.succ - 4/5*S.gap f i)) := by
    rw [h.delta,← h.gap_eq]
    calc
      _ = -(13200*D.r 0^2) * (D.o i.succ*D.r i.succ^2) *
        (S.cross i*f i.succ - 4/5*(D.r 0*D.r i.succ*D.discr f i)) := by ring
      _ = _ := by rw [h.w]; ring
  have hp : (∑ k : Fin 2, D.X 0 k*z k) = D.r 0^2*S.proj z 0 := h.proj_eq z 0
  rw [third,hp]
  simp only [hj,← mul_sum]
  rw [show 13200*D.r 0^4*D.aux S f z 0 = 13200*D.r 0^2*(D.r 0^2*D.aux S f z 0) by ring,
      h0,Scene.head]
  ring

lemma first_zero (hc : S.Critical f z) (i : Fin 4) :
    D.first f z (D.aux S f z) i = 0 := by
  have hk (j : Fin 4) : D.o j * D.G i j * D.aux S f z j =
      1320*D.r i^2*D.H * (S.K i j * S.charge f z j) := by
    rw [h.k]
    calc
      _ = 1320*D.r i^2*S.K i j * (D.o j * D.r j^2 * D.aux S f z j) := by ring
      _ = _ := by rw [h.aux_eq]; ring
  rw [first,h.A,h.proj_eq]
  simp only [hk,← mul_sum]
  rw [← hc.first]
  ring

lemma second_zero (hc : S.Critical f z) (k : Fin 2) :
    D.second f z (D.aux S f z) k = 0 := by
  have hk (i : Fin 4) : D.o i * D.X i k * D.aux S f z i =
      D.H * (S.X i k * S.charge f z i) := by
    rw [h.x]
    calc
      _ = S.X i k*(D.o i * D.r i^2 * D.aux S f z i) := by ring
      _ = _ := by rw [h.aux_eq]; ring
  have hw (i : Fin 3) : D.o i.succ * D.X i.succ k * f i.succ =
      D.H * (S.w i * S.X i.succ k * f i.succ) := by
    rw [h.x,← mul_assoc,h.w]
    ring
  have hz : D.X 0 k = D.r 0^2*S.X 0 k := h.x 0 k
  rw [second,h.B,hz]
  simp only [hk,hw,← mul_sum]
  calc
    _ = 66*D.r 0^2*D.H *
      (S.B*z k + (2/3)*(∑ i, S.X i k*S.charge f z i)+S.spring f k) := by
        unfold Scene.spring
        ring
    _ = 0 := by rw [hc.second,mul_zero]

end
end PlanarStar.Panel.Scales
