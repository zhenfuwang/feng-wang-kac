import FengWangKac.BoltzmannCapMassNear

/-! # An angular upper bound on loss of local mass to distant collisions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

open Fisher.LocalCap

theorem loss_scale (hs : 0 < s) (hr : 0 < r) (γ ν₀ G : ℝ) :
    r^ν₀ * (s^(γ+1)/r * (G * (r/s)^(1-ν₀))) = G*s^(γ+ν₀) := by
  rw [Real.div_rpow hr.le hs.le,Real.rpow_sub hr,Real.rpow_sub hs,
    Real.rpow_one,Real.rpow_one,Real.rpow_add_one hs.ne',Real.rpow_add hs]
  field_simp

theorem angular_loss (hb : Charges b ν₀ G) (hr : 0 < r) (hs : 0 < speed p)
    (x : Velocity) (γ : ℝ) :
    r^ν₀ * -effect b γ (cap r) x p ≤ G * speed p^(γ+ν₀) := by
  have h := (hb.minimum (incoming p) (r/speed p) (by positivity)).scale
    (show 0 ≤ fee γ p/r from div_nonneg (fee_nn _ _) hr.le)
  rw [← loss_scale hs hr, effect,← integral_neg]
  refine mul_le_mul_of_nonneg_left ((integral_mono
    (hb.action_int (probe_cap hr) γ x p).neg h.integrable ?_).trans h.le) (by positivity)
  intro σ
  change -LocalMass.action b γ (cap r) x p σ ≤ _
  dsimp only
  rw [LocalMass.action,← mul_neg,mul_left_comm (fee γ p/r)]
  apply mul_le_mul_of_nonneg_left _ (b.nonneg _)
  rw [mul_min_of_nonneg _ _ (div_nonneg (fee_nn _ _) hr.le)]
  refine le_min ((neg_le_abs _).trans (swing_bound (probe_cap hr) _ _ _ _)) ?_
  have hm : -move (cap r) x p σ ≤ 1 := by
    rw [move,neg_sub]
    exact (sub_le_self _ (cap_mem _ _).1).trans (cap_mem _ _).2
  rw [LocalMass.swing,← mul_neg,fee,Real.rpow_add_one hs.ne',
    show speed p^γ*speed p/r*(r/speed p) = speed p^γ by field_simp]
  exact mul_le_of_le_one_right (by positivity) hm

theorem outside_loss (b : Angular) (hr : 0 < r) (hv : r ≤ ‖p.1-x‖)
    (γ : ℝ) : 0 ≤ effect b γ (cap r) x p := by
  apply integral_nonneg
  intro σ
  rw [LocalMass.action,LocalMass.swing,move,cap_zero hr hv,sub_zero]
  exact mul_nonneg (b.nonneg _) (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _)
    (cap_mem _ _).1)

theorem partner_loss (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hr : 0 < r) (hw : 4*r ≤ ‖x-p.2‖) (hv : ‖p.1-x‖ ≤ r) :
    r^ν₀ * -effect b γ (cap r) x p ≤
      G*(1/2:ℝ)^(γ+ν₀)*‖x-p.2‖^(γ+ν₀) := by
  have ht : ‖x-p.2‖ ≤ ‖p.1-x‖+speed p := by
    rw [norm_sub_rev p.1 x]
    exact norm_sub_le_norm_sub_add_norm_sub x p.1 p.2
  have hd : 0 < ‖x-p.2‖ := by linarith
  have hs : 1/2*‖x-p.2‖ ≤ speed p := by linarith
  refine (angular_loss hb hr (by linarith : 0 < speed p) x γ).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hd.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hs
    (by linarith [hγ.2])) (zero_le_one.trans hb.size)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
