import FengWangKac.BoltzmannAppendixRayMajorant

/-! # An integrable majorant for each term in the second transfer -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

theorem RayDecay.second_unit (h : RayDecay Φ M) (v : Velocity) (x : Spin)
    (hy : ‖y₁‖ = 1) (hz : ‖y₂‖ = 1) :
    |fderiv ℝ (fderiv ℝ Φ) (node v x) y₁ y₂| ≤ M*reserve v x := by
  refine (ray_eval _ hz).trans ?_
  simpa only [hy,mul_one] using ContinuousLinearMap.le_of_opNorm_le _ (h.reserve_second v x) y₁

theorem RayDecay.twice_fixed (h : RayDecay Φ M) (v : Velocity) (x : Spin)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |fixed (fixed Φ η) ξ (node v x)| ≤ M*reserve v x := by
  rw [fixed,fixed_derivative h.smooth]
  exact h.second_unit v x ((translate_norm ξ).trans hξ) ((translate_norm η).trans hη)

theorem RayDecay.mixed_bound (h : RayDecay Φ M) (hf : Flat Φ) (hγ : VerySoft γ)
    (v : Velocity) (hx : 0 < z₀.1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |moving (fixed Φ η) γ ξ (node v z₀)| ≤ 4*M*reserve v z₀ := by
  have hi := (ray_eval _ ((translate_norm η).trans hη)).trans
    (h.vanishing_derivative hf v hx)
  have he := cancel_speed hx hi (radialOne_le hγ hx hξ)
  have hh := h.second_unit v z₀ ((steerVector_norm v ξ hx).trans hξ) ((translate_norm η).trans hη)
  rw [moving_node _ _ _ _ hx,steered,fixed_derivative h.smooth,mul_comm (radialOne _ _ _)]
  exact (abs_add_le _ _).trans ((add_le_add hh he).trans_eq (by ring))

theorem RayDecay.twice_steered (h : RayDecay Φ M) (hf : Flat Φ)
    (v : Velocity) (hx : 0 < z₀.1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |twiceSteered Φ v ξ η z₀| ≤ 3*M*reserve v z₀ := by
  have hh := h.second_unit v z₀ ((steerVector_norm v ξ hx).trans hξ)
    ((steerVector_norm v η hx).trans hη)
  have hd : ‖((0,0,z₀.1⁻¹ • curvature z₀.2 ξ η) : RayPoint)‖ ≤ 2/z₀.1 := by
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    rw [norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hx).le,inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hx.le
    simpa only [hξ,hη,mul_one] using curvature_le z₀.2 ξ η
  have hb := h.vanishing_derivative hf v hx
  have h₀ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hb hd (norm_nonneg _) ((norm_nonneg _).trans hb))
  rw [Real.norm_eq_abs] at h₀
  rw [twiceSteered]
  exact (abs_add_le _ _).trans ((add_le_add hh h₀).trans_eq (by field_simp;ring))

theorem RayDecay.twice_bound (h : RayDecay Φ M) (hz : Vanishes Φ) (hf : Flat Φ)
    (hγ : VerySoft γ) (v : Velocity) (hx : 0 < z₀.1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |moving (moving Φ γ ξ) γ η (node v z₀)| ≤ 27*M*reserve v z₀ := by
  have hi := h.vanishing_derivative hf v hx
  have h₀ := h.twice_steered hf v hx hξ hη
  have h₁ := cancel_speed hx ((ray_eval _ ((steerVector_norm v η hx).trans hη)).trans hi)
    (radialOne_le hγ hx hξ)
  have h₂ := cancel_speed hx ((ray_eval _ ((steerVector_norm v ξ hx).trans hξ)).trans hi)
    (radialOne_le hγ hx hη)
  have h₃ := cancel_speed (pow_pos hx 2) (h.quadratic hz hf v hx) (radialTwo_le hγ z₀ hξ hη)
  rw [twice_moving h.smooth _ _ _ _ hx,mul_comm (radialOne _ _ ξ),
    mul_comm (radialOne _ _ η),mul_comm (radialTwo _ _ _ _)]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃).trans_eq (by ring))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
