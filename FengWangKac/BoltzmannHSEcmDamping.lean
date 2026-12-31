import FengWangKac.BoltzmannHSEclReturn

/-! # A fixed amount of damping from the physical background near the origin -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
def center (x : Velocity) : Velocity := if ‖x‖ ≤ 2 then (4:ℝ) • (pole:Velocity) else 0

def background (x : Velocity) := closedBall (center x) (1/2)

theorem background_geometry (hw : w ∈ background x) :
    ‖w‖ ≤ 10 ∧ 1 ≤ ‖x-w‖ ∧ ‖x-w‖ ≤ 8*(1+‖x‖) := by
  have hr : ‖w-center x‖ ≤ 1/2 := by rwa [background,mem_closedBall,dist_eq_norm] at hw
  have hh := norm_sub_norm_le w (center x)
  have hh' := norm_sub_norm_le (center x) w
  rw [norm_sub_rev (center x)] at hh'
  have hu := norm_sub_le x w
  by_cases hx : ‖x‖ ≤ 2
  · have he : ‖center x‖ = 4 := by norm_num [center,hx,norm_smul]
    have hl := norm_sub_norm_le w x
    rw [norm_sub_rev] at hl
    exact ⟨by linarith,by linarith,by linarith [norm_nonneg x]⟩
  have he : ‖center x‖ = 0 := by simp [center,hx]
  exact ⟨by linarith,by linarith [norm_sub_norm_le x w],by linarith⟩

theorem background_weight (hw : w ∈ background x) (hX : X = 1+‖x‖)
    (hκ : 0 < κ) (hγ : VerySoft γ) (hf : ‖w‖ ≤ 10 → κ ≤ f w) :
    κ/(8*X)^3 ≤ f w * ‖x-w‖^γ := by
  obtain ⟨h₁,h₂,h₃⟩ := background_geometry hw
  have h₄ := Real.rpow_le_rpow_of_exponent_le h₂ hγ.1.le
  have h₅ : 0 < ‖x-w‖ := zero_lt_one.trans_le h₂
  rw [← hX] at h₃
  have h₆ := Real.rpow_le_rpow_of_nonpos h₅ h₃ (by norm_num : (-3:ℝ) ≤ 0)
  rw [Real.rpow_neg (h₅.trans_le h₃).le,Real.rpow_ofNat] at h₆
  rw [div_eq_mul_inv]
  exact mul_le_mul (hf h₁) (h₆.trans h₄) (inv_nonneg.mpr (pow_nonneg (h₅.trans_le h₃).le 3)) (hκ.le.trans (hf h₁))

def loss (l ν₀ K r Z : ℝ) (x : Velocity) :=
  (background x).indicator (fun _ => bandFloor l ν₀ * (K*r)^(-ν₀) * Z)

theorem loss_int (l ν₀ K r Z : ℝ) (x : Velocity) :
    Integrable (loss l ν₀ K r Z x) :=
  (show IntegrableOn (fun _ => bandFloor l ν₀ * (K*r)^(-ν₀) * Z) (background x) volume from
    integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall

theorem contact (hx : ∀ y, sample ψ f y ≤ sample ψ f x) (w : Velocity) (σ : Direction) :
    step (1+‖x‖) ψ f x w σ ≤ 0 := by
  rw [step,gate_unit,one_mul]
  exact sub_nonpos.mpr (hx _)

theorem grazing_sign (hx : ∀ y, sample ψ f y ≤ sample ψ f x) (w : Velocity)
    (b : Angular) (γ s : ℝ) :
    grazing b γ s ψ f x w ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
    (integral_nonpos fun σ => mul_nonpos_of_nonneg_of_nonpos (brief_nn _ _ _ _) (contact hx w σ))

theorem reserved (hg : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hx : ∀ y, sample ψ f y ≤ sample ψ f x)
    (hs : 0 < s) (ht : 2*s ≤ t) (hD : 0 ≤ D)
    (hh : D ≤ f w*‖x-w‖^γ) :
    f w * grazing b γ t ψ f x w ≤ D *
      ∫ σ, ribbon b (incoming (x,w)) s σ * step (1+‖x‖) ψ f x w σ ∂surface := by
  rw [grazing,← mul_assoc]
  have hi := step_short hg hp hf (1+‖x‖) x w (by linarith : 0 < t)
  have hj := step_ribbon hg hp hf (1+‖x‖) x w hs
  refine (mul_le_mul_of_nonpos_right hh (integral_nonpos fun σ =>
    mul_nonpos_of_nonneg_of_nonpos (brief_nn _ _ _ _) (contact hx _ σ))).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_mono hi hj fun σ =>
    mul_le_mul_of_nonpos_right (ribbon_brief ht _ _ _) (contact hx _ σ)) hD

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
