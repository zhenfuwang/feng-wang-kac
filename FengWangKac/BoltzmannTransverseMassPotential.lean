import FengWangKac.BoltzmannTransverseMassLine

/-! # A dyadic increment of the potential of a line -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def truncated (g : Velocity → ℝ) (x : Velocity) (e : Direction) (r : ℝ) (w : Velocity) :=
  (max r ‖side e (x-w)‖)⁻¹ * g w

theorem Distribution.coarse (h : Distribution g x D B j ρ)
    (hr : 0 < r) (e : Direction) : Expected volume (truncated g x e r) r⁻¹ := by
  have hu := h.mass.scale (inv_nonneg.mpr hr.le)
  rw [mul_one] at hu
  refine hu.mono (((Continuous.measurable (show Continuous
    (fun w => max r ‖side e (x-w)‖) by unfold side; fun_prop)).inv).mul h.measurable)
    (fun _ => mul_nonneg (by positivity) (h.nonneg _))
    (fun _ => mul_le_mul_of_nonneg_right (inv_anti₀ hr (le_max_left _ _)) (h.nonneg _))

def stepCost (D B j : ℝ) := tubeCost D B j * 2^(j-1)

theorem Distribution.step (h : Distribution g x D B j ρ)
    (hr : 0 < r) (hu : 2*r ≤ 1) (hρ : ρ ≤ r) (e : Direction) :
    (∫ w, truncated g x e r w) ≤ (∫ w, truncated g x e (2*r) w) +
      stepCost D B j * r^(j-2) := by
  have hr' : 0 < 2*r := by positivity
  have h₀ := h.tube_bound (show 2*r ∈ Ioc (0:ℝ) 1 from ⟨hr',hu⟩) (by linarith) e
  have h₁ := (h.mass.integrable.indicator (tube_meas x e (2*r))).const_mul r⁻¹
  have h₂ := (h.coarse hr' e).integrable
  refine le_trans (integral_mono (h.coarse hr e).integrable (h₂.add h₁) ?_) ?_
  · intro w
    simp only [Pi.add_apply,truncated]
    by_cases hw : w ∈ tube x e (2*r)
    · rw [indicator_of_mem hw]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ hr (le_max_left _ _)) (h.nonneg w)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (h.nonneg _)))
    have hh : 2*r < ‖side e (x-w)‖ := lt_of_not_ge hw
    rw [indicator_of_notMem hw,mul_zero,add_zero,max_eq_right hh.le,
      max_eq_right (show r ≤ ‖side e (x-w)‖ by linarith)]
  simp only [Pi.add_apply]
  rw [integral_add h₂ h₁,integral_const_mul,integral_indicator (tube_meas x e _)]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_)
  rw [stepCost,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
    show j-2 = j-1-1 by ring,Real.rpow_sub hr (j-1) 1,Real.rpow_one,div_eq_mul_inv]
  ring

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
