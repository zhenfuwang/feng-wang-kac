import FengWangKac.MomentFarIntegral
import FengWangKac.MomentNearYoung

/-!
# The short-range moment estimate after integration

Choosing the Young parameter from the high moment leaves exactly
the lower moment controlled by the far-field estimate.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {K M : ℝ} {n : ℕ}

theorem Data.near_bound (h : Data n K f) (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hi : Integrable (fun v => bracket v ^ (n+4) * f v))
    (hD : Integrable (landauDissipationDensity f))
    (hs : Integrable (weighted f (nearScore n f)) (volume.prod volume))
    (hM : M = ∫ v, bracket v ^ (n+4) * f v) (hm : 0 < M) :
    (∫ p, weighted f (nearScore n f) p ∂volume.prod volume) ≤
      (∫ v, bracket v ^ (n+1) * f v)/8 + nearFactor n * M * landauEntropyDissipation f := by
  let ε := (4 * nearFactor n * M)⁻¹
  have hb := nearFactor_pos n
  have hε : 0 < ε := by unfold ε; positivity
  have hj := h.lower_moment (by omega : n+1 ≤ n+3)
  rw [Measure.volume_eq_prod] at hD
  have ht := (hi.mul_prod hj).const_mul (ε * nearFactor n)
  have hu := hD.const_mul (4*ε)⁻¹
  have hs' : Integrable (fun p => weighted f (nearScore n f) p.swap)
      (volume.prod volume) := hs.swap
  have hh := integral_mono (hs.add'' hs') (ht.add'' hu)
  rw [swap_sum_integral hs,integral_add ht hu,integral_const_mul,integral_const_mul,
    integral_prod_mul (fun v => bracket v^(n+4) * f v) (fun w => bracket w^(n+1) * f w),
    ← hM] at hh
  have hy (p : Velocity × Velocity) := near_young n p.1 p.2 hd hp hε
  have he : (∫ p, landauDissipationDensity f p ∂volume.prod volume) =
      2 * landauEntropyDissipation f := by
    rw [landauEntropyDissipation,Measure.volume_eq_prod]
    ring
  rw [he] at hh
  apply le_of_mul_le_mul_left _ zero_lt_two
  refine (hh ?_).trans_eq ?_
  · rintro ⟨v,w⟩
    simp only [weighted,Prod.swap_prod_mk]
    have h' := hy (v,w)
    dsimp only at h'
    linarith only [h']
  · unfold ε
    field_simp
    ring

theorem Data.split_bound (h : Data n K f) (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hi : Integrable (fun v => bracket v ^ (n+4) * f v))
    (hD : Integrable (landauDissipationDensity f))
    (hN : Integrable (weighted f (nearDirected n)) (volume.prod volume))
    (hs : Integrable (weighted f (nearScore n f)) (volume.prod volume))
    (he : (∫ p, weighted f (nearDirected n) p ∂volume.prod volume) =
      ∫ p, weighted f (nearScore n f) p ∂volume.prod volume) :
    (∫ p, weighted f (directed n) p ∂volume.prod volume) ≤
      farCost n + nearFactor n * (∫ v, bracket v ^ (n+4) * f v) * landauEntropyDissipation f := by
  have hm : 0 < ∫ v, bracket v ^ (n+4) * f v := by
    refine zero_lt_one.trans_le ?_
    rw [← h.mass]
    exact integral_mono h.integrable hi fun v =>
      le_mul_of_one_le_left (h.nonneg v) (one_le_pow₀ (bracket_ge_one _))
  linarith only [h.far_bound hN,h.near_bound hd hp hi hD hs rfl hm,he]

end FengWangKac.MomentGrowth
