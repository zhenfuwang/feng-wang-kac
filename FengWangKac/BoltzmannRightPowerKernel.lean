import FengWangKac.BoltzmannRightPowerIterate

/-! # Trading a spatial power for the time weight on an observation interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

def weighted (s δ q : ℝ) (Z : ℝ → ℝ) (t : ℝ) :=
  Z t * (max δ (t-s))^(-q)

theorem weighted_nn (hd : 0 < δ) (hz : ∀ t, 0 ≤ Z₁ t) (s q t : ℝ) :
    0 ≤ weighted s δ q Z₁ t :=
  mul_nonneg (hz _) (Real.rpow_nonneg (hd.le.trans (le_max_left _ _)) _)

theorem weighted_int (hd : 0 < δ) (hq : 0 ≤ q)
    (hi : IntegrableOn Z₁ (Ioc s T)) :
    IntegrableOn (weighted s δ q Z₁) (Ioc s T) := by
  have hm : Measurable (fun t : ℝ => (max δ (t-s))^(-q)) := by fun_prop
  refine (hi.mul_const (δ^(-q))).mono (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  change ‖Z₁ t * (max δ (t-s))^(-q)‖ ≤ ‖Z₁ t * δ^(-q)‖
  rw [norm_mul,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have ht : 0 < max δ (t-s) := hd.trans_le (le_max_left _ _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),Real.norm_of_nonneg (Real.rpow_nonneg hd.le _)]
  exact Real.rpow_le_rpow_of_nonpos hd (le_max_left _ _) (neg_nonpos.mpr hq)

def cutoff (ν d M : ℝ) (n : ℕ) := ratio ν*waitAt ν d M n

theorem cutoff_pos (hν : 0 < ν) (hd : 0 < d) (hM : 0 < M) (n : ℕ) :
    0 < cutoff ν d M n :=
  mul_pos (ratio_mem hν).1 (wait_pos hd hM ν n)

theorem shift_bound (hν : 0 < ν) (hd : d ∈ Ioc (0:ℝ) 1) (hM : 0 < M)
    (hi : i < n) (hK : K ∈ Icc (1:ℝ) M) (ht : t ≤ s+waitAt ν d K i) :
    max (cutoff ν d M n) (t-s) ≤ (MassTime.radius i)^ν/K := by
  have hk := one_pos.trans_le hK.1
  have hr := radius_pos i
  have ha : waitAt ν d K i ≤ MassTime.radius i^ν/K :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hd.2) hk.le
  refine le_trans (max_le ?_ (by linarith only [ht] : t-s ≤ waitAt ν d K i)) ha
  refine (mul_le_of_le_one_left (wait_pos hd.1 hM ν n).le (ratio_mem hν).2.le).trans ?_
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos n).le (MassTime.radius_anti hi.le)
      hν.le) hd.1.le) hM.le) (div_le_div_of_nonneg_left
        (mul_nonneg hd.1.le (Real.rpow_nonneg hr.le _)) hk hK.2)

theorem convert (hν : 0 < ν) (hd : d ∈ Ioc (0:ℝ) 1) (hM : 0 < M)
    (hi : i < n) (hK : K ∈ Icc (1:ℝ) M) (ht : t ≤ s+waitAt ν d K i)
    (hq : 0 < q) (hz : 0 ≤ Z₁ t) (κ : ℝ) :
    Z₁ t*MassTime.radius i^(κ+ν-ν*q) ≤
      weighted s (cutoff ν d M n) q Z₁ t / K^q * MassTime.radius i^(κ+ν) := by
  have hk := one_pos.trans_le hK.1
  have hr := radius_pos i
  have ha := Real.rpow_le_rpow_of_nonpos ((cutoff_pos hν hd.1 hM n).trans_le (le_max_left _ _))
    (shift_bound hν hd hM hi hK ht) (neg_nonpos.mpr hq.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hz) (by positivity : 0 ≤ K^q))
    (by positivity : 0 ≤ MassTime.radius i^(κ+ν)))
  rw [Real.div_rpow (by positivity) hk.le,← Real.rpow_mul hr.le,mul_neg,
    Real.rpow_neg hr.le,Real.rpow_neg hk.le,Real.rpow_sub hr]
  exact le_of_eq (by field_simp)

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
