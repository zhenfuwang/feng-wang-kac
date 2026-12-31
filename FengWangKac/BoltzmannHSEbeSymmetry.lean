import FengWangKac.BoltzmannHSEbdPair

/-! # Estimating an interaction on a common velocity set by symmetry -/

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

variable {E F₁ : Set Velocity} {V : Pair → ℝ} {W₀ : Velocity → Velocity → ℝ}

theorem sub_prod (hi : Integrable V) (E F₁ : Set Velocity) :
    Integrable V ((volume.restrict E).prod (volume.restrict F₁)) := by
  rw [Measure.prod_restrict]
  exact hi.integrableOn

theorem symmetric_box (hf : Density f) (hE : MeasurableSet E) (hi : Integrable V)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hw : ∀ v ∈ E, Expected (volume.restrict E) (W₀ v) M)
    (he : ∀ v ∈ E, ∀ w ∈ E, V (v,w) + V (w,v) ≤ K*f v * W₀ v w) :
    (∫ w in E, ∫ v in E, V (v,w)) ≤ K * M * ∫ v in E, f v := by
  have hs := sub_prod hi E E
  have hc := mul_nonneg (mul_nonneg hK hM)
    (show 0 ≤ ∫ v in E, f v from integral_nonneg hf.nonneg)
  have hj : (∫ v in E, ∫ w in E, V (v,w)) + (∫ v in E, ∫ w in E, V (w,v)) ≤
      K*M*∫ v in E, f v := by
    rw [← integral_add hs.integral_prod_left hs.integral_prod_right,← integral_const_mul]
    refine integral_mono_ae (hs.integral_prod_left.add hs.integral_prod_right)
      (hf.integrable.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem hE,hs.prod_right_ae,hs.prod_left_ae] with v hv h₁ h₂
    have hh := (hw v hv).scale (mul_nonneg hK (hf.nonneg v))
    rw [← integral_add h₁ h₂]
    refine (integral_mono_ae (h₁.add h₂) hh.integrable ?_).trans (hh.le.trans_eq (by ring))
    filter_upwards [ae_restrict_mem hE] with w h
    exact he v hv w h
  have hswap : (∫ v in E, ∫ w in E, V (v,w)) = ∫ w in E, ∫ v in E, V (v,w) :=
    integral_integral_swap hs
  rw [hswap] at hj
  linarith

theorem smooth_box (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hr : 0 < r) (hc : 0 ≤ C)
    (hm : (∫ v in closedBall x (L*r), f v) ≤ C*r^α) :
    (∫ w in closedBall x (L*r), ∫ v in closedBall x (L*r),
      tested b γ (smooth r) f x (v,w)) ≤
        64*L^2*G/r^2 * ((invCost B 2 (2*ν₀)+C) * r^(α*(1-ν₀))) *
        ∫ v in closedBall x (L*r), f v := by
  have hG := hb.size
  have hμ := invCost_nn (zero_le_one.trans hf.one) (by linarith [hf.below] : 2*ν₀ < 2)
  refine symmetric_box hf.basic measurableSet_closedBall
    (tested_int hb hγ hf (smooth_probe hr) x) (by positivity) (by positivity)
    (fun v _ => Slice.kernel_small hf v hr hm) fun v hv w hw => ?_
  rw [mem_closedBall,dist_eq_norm] at hv hw
  exact paired_tested hb hγ hf.basic hr hv hw

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
