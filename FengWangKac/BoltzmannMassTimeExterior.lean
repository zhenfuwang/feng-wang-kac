import FengWangKac.BoltzmannMassTimeField

/-! # A truncated inverse moment without smaller-scale control -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

open LocalMass.Interior

theorem truncated_dom (hf : Density f) (hr : 0 < r) (hs : r ≤ s) (w v : Velocity) (κ : ℝ) :
    outer f w κ s v ≤ r^(-κ) * (truncated r w v ^ κ * f v) := by
  rw [outer]
  by_cases hv : v ∈ (closedBall w s)ᶜ
  · have hh : s < ‖v-w‖ := by
      simpa only [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] using hv
    have hd := hr.trans (hs.trans_lt hh)
    rw [indicator_of_mem hv,LocalMass.Interior.kernel,truncated,field,min_eq_left ((div_le_one hd).mpr
      (hs.trans hh.le)),Real.div_rpow hr.le hd.le,Real.rpow_neg hr.le,Real.rpow_neg hd.le]
    have hp : 0 < r^κ := by positivity
    field_simp
    exact le_rfl
  rw [indicator_of_notMem hv]
  exact mul_nonneg (by positivity) (mul_nonneg
    (Real.rpow_nonneg (truncated_nn hr w v) _) (hf.nonneg _))

theorem exterior (hf : Density f) (hr : 0 < r) (hs : r ≤ s) (hC : 0 ≤ C)
    (ha : 0 ≤ α) (ha' : α < θ) (ht : θ < 1)
    (hm : ∀ R ≥ r, (∫ v in closedBall w R, f v) ≤ C*R^2*(R/r)^α) :
    Expected volume (outer f w (2+θ) s) (spatial C α θ * r^(-θ)) := by
  have hp := RightPeak.power (G₁ := truncated r w) ((field_meas r w).min measurable_const) (truncated_nn hr w)
    hf.integrable hf.nonneg (by linarith : 0 < 2+θ) (by positivity : 0 ≤ C*r^2)
    (by linarith : 2+α < 2+θ) (by linarith : 2+θ < 3)
    (fun _ hL => truncated_low hf hr hm hL)
    (fun _ hL => truncated_high hL (by positivity) w r f)
  refine ((hp.scale (by positivity : 0 ≤ r^(-(2+θ)))).mono
    ((LocalMass.Interior.kernel_meas hf w _).indicator measurableSet_closedBall.compl)
    (outer_nonneg hf w _ _) (truncated_dom hf hr hs w · _)).trans (le_of_eq ?_)
  rw [show -(2+θ) = -2 + -θ by ring,Real.rpow_add hr,
    Real.rpow_neg hr.le,Real.rpow_two,spatial]
  field_simp

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
