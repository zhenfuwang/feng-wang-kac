import FengWangKac.BoltzmannHSEceLimit

/-! # Uniform compact estimates on the physical time derivative -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem mean_time (hf : Signal f) (hg : Signal g) (hL : 0 ≤ L) (hr : 0 < r)
    (ht : velocityL1 f g ≤ L*r^(3+δ)) (x : Velocity) :
    |mean r f x - mean r g x| ≤ L/unitArea * r^δ := by
  have ha := unitArea_pos
  rw [mean,mean,← sub_div,abs_div,abs_of_pos (area_pos hr)]
  refine le_trans (div_le_div₀ (by positivity)
    ((sample_dist (probe_cone hr) hf.integrable hg.integrable x).trans ht) (by positivity) (area_lower hr)) ?_
  rw [Real.rpow_add hr,show r^(3:ℝ) = r^3 by norm_num]
  exact le_of_eq (by field_simp)

theorem parabolic_step (hf : Signal f) (hg : Signal g)
    (h₁ : Flat f (X+2) C R δ) (h₂ : Flat g (X+2) C R δ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hr : r ∈ Ioc 0 R) (hu : r ≤ 1) (ht : velocityL1 f g ≤ L*r^(3+δ))
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) (he : ‖x-y‖ ≤ r) :
    |value f x - value g y| ≤ (2*sumCost C δ + C + L/unitArea)*r^δ := by
  have h₃ := Signal.approx h₁ hf hC hδ hr hu hx
  have h₄ := Signal.approx h₂ hg hC hδ hr hu hy
  have h₅ := h₁ _ hr x (by linarith) y (by linarith) he
  have h₆ := mean_time hf hg hL hr.1 ht y
  rw [abs_sub_comm] at h₄
  refine (abs_sub_le _ (mean r f x) _).trans (le_trans (add_le_add h₃
    ((abs_sub_le _ (mean r f y) _).trans (add_le_add h₅
      ((abs_sub_le _ (mean r g y) _).trans (add_le_add h₆ h₄))))) ?_)
  exact le_of_eq (by ring)

theorem sample_abs (hi : Integrable f) (hr : 0 < r) (x : Velocity) :
    |sample (cone r) f x| ≤ ∫ v, ‖f v‖ := by
  refine abs_integral_le_integral_abs.trans
    (integral_mono (sample_int hi (probe_cone hr) x).abs hi.norm fun v => ?_)
  rw [abs_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) ((probe_cone hr).bound _)

theorem radius_le : radius ≤ 1 := by unfold radius; norm_num

def pointCost (C η F : ℝ) := sumCost C η * radius^η + F / area radius

theorem point_abs (hf : Signal f) (hF : (∫ v, ‖f v‖) ≤ F)
    (ho : Flat f (X+2) C radius η) (hC : 0 ≤ C) (hη : 0 < η)
    (hx : ‖x‖ ≤ X) : |value f x| ≤ pointCost C η F := by
  have hp := radius_pos
  have ha := Signal.approx ho hf hC hη ⟨hp,le_rfl⟩ radius_le hx
  have he : |mean radius f x| ≤ F / area radius := by
    rw [mean,abs_div,abs_of_pos (area_pos hp)]
    exact div_le_div_of_nonneg_right ((sample_abs hf.integrable hp _).trans hF) (area_pos hp).le
  exact (by simpa using abs_sub_le (value f x) (mean radius f x) (0:ℝ) :
    |value f x| ≤ |value f x - mean radius f x| + |mean radius f x|).trans (add_le_add ha he)

def moduleCost (C η F L : ℝ) :=
  max (2*sumCost C η + C + L/unitArea) (2*pointCost C η F / radius^η)

theorem point_modulus (hf : Signal f) (hg : Signal g)
    (h₁ : Flat f (X+2) C radius η) (h₂ : Flat g (X+2) C radius η)
    (hF : (∫ v, ‖f v‖) ≤ F) (hG : (∫ v, ‖g v‖) ≤ F)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hη : 0 < η)
    (hr : 0 < r) (ht : velocityL1 f g ≤ L*r^(3+η))
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) (he : ‖x-y‖ ≤ r) :
    |value f x - value g y| ≤ moduleCost C η F L * r^η := by
  have hp := radius_pos
  rcases le_total r radius with hh|hh
  · exact (parabolic_step hf hg h₁ h₂ hC hL hη ⟨hr,hh⟩
      (hh.trans radius_le) ht hx hy he).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hu := point_abs hf hF h₁ hC hη hx
  have hv := point_abs hg hG h₂ hC hη hy
  have hm : 0 ≤ pointCost C η F := (abs_nonneg _).trans hu
  have hd : 2*pointCost C η F / radius^η ≤ moduleCost C η F L := le_max_right _ _
  have hs := (div_le_iff₀ (by positivity : 0 < radius^η)).mp hd
  refine (abs_sub _ _).trans ((add_le_add hu hv).trans ?_)
  rw [← two_mul]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp.le hh hη.le) ((by positivity : 0 ≤ 2*pointCost C η F / radius^η).trans hd))

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
