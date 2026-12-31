import FengWangKac.BoltzmannCriticalCollision

/-! # An integrable radial majorant at the critical exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Critical

/-- The exponent is fixed by the collision scaling. -/
structure Balance (γ ν₀ ρ : ℝ) : Prop where
  soft : VerySoft γ
  angular : 0 < ν₀
  power : 1 < ρ
  scale : ρ * (3 + γ + ν₀) = 3

theorem balance (hγ : VerySoft γ) (hν : 0 < ν₀) (hs : γ + ν₀ ≤ -2) :
    Balance γ ν₀ (3 / (3+γ+ν₀)) := by
  have hp : 0 < 3+γ+ν₀ := by linarith [hγ.1]
  exact ⟨hγ,hν,(lt_div_iff₀ hp).mpr (by linarith),div_mul_cancel₀ _ hp.ne'⟩

def dualPower (γ ρ : ℝ) := γ * ρ / (ρ - 1)

theorem Balance.outer (h : Balance γ ν₀ ρ) : dualPower γ ρ < -3 := by
  have hp := h.power
  rw [dualPower,div_lt_iff₀ (by linarith : 0 < ρ - 1)]
  linarith only [h.scale,mul_pos (show 0 < ρ by linarith) h.angular]

def exterior (κ : ℝ) (z : Velocity) :=
  (Ioi (1/2)).indicator (fun r : ℝ => r ^ κ) ‖z‖

theorem exterior_nonneg (κ : ℝ) (z : Velocity) : 0 ≤ exterior κ z := by
  unfold exterior
  by_cases h : ‖z‖ ∈ Ioi ((1:ℝ)/2)
  · rw [indicator_of_mem h]
    positivity
  rw [indicator_of_notMem h]

theorem exterior_integrable (hκ : κ < -3) : Integrable (exterior κ) := by
  let g := (Ioi (1/2)).indicator (fun r : ℝ => r ^ κ)
  change Integrable (fun z : Velocity => g ‖z‖)
  rw [integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun r : ℝ => r ^ (2+κ)) (Ioi (1/2)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  refine (hi.integrable_indicator measurableSet_Ioi).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases h : r ∈ Ioi ((1:ℝ)/2)
  · simp only [indicator_of_mem h,g,smul_eq_mul,Velocity,finrank_euclideanSpace_fin,
      Nat.reduceSub,Real.rpow_add hr',Real.rpow_two]
  · simp only [indicator_of_notMem h,g,smul_zero]

def kernel (γ ρ : ℝ) (z : Velocity) := localPower γ z + exterior (dualPower γ ρ) z

theorem kernel_nonneg (γ ρ : ℝ) (z : Velocity) : 0 ≤ kernel γ ρ z :=
  add_nonneg (localPower_nonneg _ _) (exterior_nonneg _ _)

theorem Balance.kernel_int (h : Balance γ ν₀ ρ) : Integrable (kernel γ ρ) :=
  h.soft.localPower_integrable.add (exterior_integrable h.outer)

theorem Balance.young (h : Balance γ ν₀ ρ) (hx : X ∈ Icc (0:ℝ) 1) (z : Velocity) :
    ‖z‖ ^ γ * X ≤ kernel γ ρ z + X^ρ := by
  have hx' := hx.1
  unfold kernel
  by_cases hz : ‖z‖ < 1
  · rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from hz)]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (mul_le_of_le_one_right (by positivity) hx.2) (exterior_nonneg _ _))
      (by positivity)
  have hp := h.power
  have hp' : 0 < ρ := by linarith
  have he : dualPower γ ρ * (1-1/ρ) = γ := by
    unfold dualPower
    have : 0 < ρ-1 := by linarith
    field_simp
  have hi := blend (Real.rpow_nonneg hx' ρ) (Real.rpow_nonneg (norm_nonneg z) (dualPower γ ρ))
    (show 1/ρ ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_iff₀ hp').mpr (by linarith)⟩)
  rw [← Real.rpow_mul hx',mul_one_div_cancel hp'.ne',Real.rpow_one,
    ← Real.rpow_mul (norm_nonneg z),he] at hi
  rw [exterior,indicator_of_mem (show ‖z‖ ∈ Ioi ((1:ℝ)/2) by change 1/2 < ‖z‖; linarith)]
  linarith only [hi,localPower_nonneg γ z]

end Critical
end Continuation
end FengWangKac.Boltzmann
