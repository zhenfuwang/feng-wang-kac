import FengWangKac.BoltzmannGreatCircleDerivative

/-! # Parseval bound for translations by a fixed angular separation -/

noncomputable section
open MeasureTheory Real Set Filter AddCircle
open scoped ENNReal InnerProductSpace Topology
namespace FengWangKac.Boltzmann
namespace Fisher.GreatCircle

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

variable {s t : ℝ} {H J : ℝ → ℝ} {g h : C(AddCircle π, ℂ)}

theorem parseval (g : C(AddCircle π, ℂ)) :
    HasSum (fun n => ‖fourierCoeff g n‖^2)
      (∫ t, ‖g t‖^2 ∂haarAddCircle) := by
  let G := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ g
  have he : ∀ n, fourierCoeff G n = fourierCoeff g n := fourierCoeff_toLp g
  have hs : Summable (fun n => ‖fourierCoeff G n‖^2) := by
    simp_rw [← fourierBasis_repr]
    have h := Memℓp.summable (by norm_num : 0 < (2:ℝ≥0∞).toReal) (lp.memℓp (fourierBasis.repr G))
    simpa using h
  have h := hs.hasSum
  rw [tsum_sq_fourierCoeff] at h
  have ha : (∫ t, ‖G t‖^2 ∂haarAddCircle) = ∫ t, ‖g t‖^2 ∂haarAddCircle := by
    apply integral_congr_ae
    have hh : G =ᵐ[haarAddCircle] g := ContinuousMap.coeFn_toLp (𝕜 := ℂ) haarAddCircle g
    filter_upwards [hh] with t ht using by rw [ht]
  simp_rw [he,ha] at h
  exact h

theorem translated (hd : Derivative g h) (s : ℝ) :
    (∫ t, ‖shift g s t‖^2 ∂haarAddCircle) ≤ sin s^2 * ∫ t, ‖h t‖^2 ∂haarAddCircle :=
  hasSum_le (fun n => hd.multiplier n s) (parseval _) ((parseval _).mul_left _)

end Fisher.GreatCircle

end FengWangKac.Boltzmann
