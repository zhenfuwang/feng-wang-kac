import FengWangKac.BoltzmannHSEcaShift

/-! # Absolute grazing control for the unsmoothed flux variation -/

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
theorem holder_scale (hγ : γ = -2-2*ν₀) (hr : 0 < r) (hA : 0 < A)
    (hd : 0 < d) (δ : ℝ) :
    r^ν₀ * d^γ * (d^δ * (A*r/d)^(δ-ν₀)) =
      A^(δ-ν₀) * r^δ * d^(-(2+ν₀)) := by
  have hh := wide_scale hγ hr hA hd
  have ht : d^δ * (A*r/d)^δ = A^δ*r^δ := by
    rw [← Real.mul_rpow hd.le (by positivity),mul_div_cancel₀ _ hd.ne',
      Real.mul_rpow hA.le hr.le]
  rw [sub_eq_add_neg δ ν₀,Real.rpow_add (by positivity : 0 < A*r/d),Real.rpow_add hA]
  calc
    _ = (r^ν₀*d^γ*(A*r/d)^(-ν₀))*(d^δ*(A*r/d)^δ) := by ring
    _ = _ := by rw [hh,ht]; ring

def freeze (A D ν₀ M δ r : ℝ) :=
  measureCost*M*r^3*(D/(δ-ν₀))*A^(δ-ν₀)*r^δ

theorem freeze_nn (hA : 1 ≤ A) (hD : 0 < D)
    (hd : ν₀ < δ) (hM : 0 ≤ M) (hr : 0 < r) :
    0 ≤ freeze A D ν₀ M δ r := by
  have ht := measureCost_pos
  have hh := sub_pos.mpr hd
  unfold freeze
  positivity

theorem frozen_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Stock f ν₀ X B P M δ) (hp : Probe r ψ) (hv : ν₀ < δ)
    (hs : Separation K A L r) (hx : ‖x‖ ≤ X) (hd : L*r ≤ ‖x-w‖)
    (hγ : γ = -2-2*ν₀) :
    f w * (r^ν₀ * |fixedRate b γ (A*r/‖x-w‖) X ψ f x w|) ≤
      freeze A D ν₀ M δ r * kernel f x (2+ν₀) w := by
  have hr := hp.radius
  have hA := zero_lt_one.trans_le hs.mid
  have hd' := (mul_pos (zero_lt_one.trans_le hs.long) hr).trans_le hd
  have hθ : 0 < A*r/‖x-w‖ := by positivity
  have hu : A*r/‖x-w‖ ≤ 1 := (div_le_one hd').mpr
    ((mul_le_mul_of_nonneg_right (by linarith [hs.gap] : A ≤ L) hr.le).trans hd)
  have ht := measureCost_pos
  have hm := hf.nn
  have hb' := (brief_moment hb hv hθ hu (incoming (x,w))).scale
    (show 0 ≤ measureCost*M*r^3*‖x-w‖^δ by positivity)
  have hi := step_short hg hp hf.basic X x w hθ
  have he := (integral_mono hi.abs hb'.integrable (fun σ => by
    simp only [abs_mul,abs_of_nonneg (brief_nn _ _ _ _),mul_left_comm
      (measureCost*M*r^3*‖x-w‖^δ) (brief _ _ _ _)]
    by_cases hz : brief b (incoming (x,w)) (A*r/‖x-w‖) σ = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (step_holder hf hp hs hx hd' (brief_of_ne hz).1)
      (brief_nn _ _ _ _))).trans hb'.le
  rw [fixed_formula hg hp hf.basic γ X x w hθ,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖x-w‖^γ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans he) (by positivity))
    (by positivity)) (hf.basic.nonneg w)).trans_eq ?_
  rw [kernel,norm_sub_rev w x,freeze]
  linear_combination (f w * measureCost*M*r^3*(D/(δ-ν₀))) *
    holder_scale hγ hr hA hd' δ

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
