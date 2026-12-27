import FengWangKac.SharpDualDivIntegral

/-! # Inverse fourth moments under the interacting particle law -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux.Split
open Rosenthal Ghost

variable {N n m r : ℕ} {P R : Configuration N → ℝ} {l L p : ℝ} {f : Velocity → ℝ}

theorem active_moment (e : Split N n m) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (h : Likelihood hf.toPositiveDensity P R)
    (hi : Integrable (powerDensity P (tensorDensity f) p))
    (hp : 0 ≤ 2-p) (hr : 0 < r) (har : 2-p + (r:ℝ)⁻¹ ≤ 1)
    (hm : 8*(8*(r:ℝ)+4) ≤ m) :
    Integrable (fun V => ((ell (active e V))⁻¹)^4 * P V) := by
  have hu := eigen_moment (k := 8) (n := m) hl hL (by decide) hr
    (by simpa using hm) hf
  have hv := hu.pull (subsample_law (hf.toPositiveDensity.law : Measure Velocity) (right e))
  obtain ⟨it,ht⟩ := hv.anchor h.pos h.int hp hr har
  have hx : Measurable (fun V => ((ell (active e V))⁻¹)^4) :=
    (measurable_ell.comp (active_smooth e).continuous.measurable).inv.pow_const _
  have he (V : Configuration N) : (((ell (active e V))⁻¹)^4)^2 =
      ((ell (V ∘ right e))⁻¹)^8 := by rw [← pow_mul]; rfl
  simp only [← he] at it ht
  exact (h.weighted hi le_rfl hx it ht).1

end FengWangKac.Sharp.DualFlux.Split
