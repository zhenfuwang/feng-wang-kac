import FengWangKac.BoltzmannRightPowerIntegral

/-! # The observation intervals avoid the singular endpoint by a dyadic distance -/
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

theorem cutoff_large (hν : ν ∈ Ioo (0:ℝ) 1) (hd : 0 < d) (α : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      MassTime.radius n ≤ cutoff ν d ((-Real.log (MassTime.radius n))^α) n := by
  have ht : Tendsto MassTime.radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨MassTime.radius_limit,Eventually.of_forall radius_pos⟩
  have hh := (isLittleO_log_rpow_rpow_atTop α (sub_pos.mpr hν.2)).tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero.comp ht)
  have ha := mul_pos (ratio_mem hν.1).1 hd
  filter_upwards [hh.eventually (ge_mem_nhds ha),log_size] with n hn hl
  let r := MassTime.radius n
  have hr : 0 < r := radius_pos n
  have hm : 0 < (-Real.log r)^α := Real.rpow_pos_of_pos hl.1 _
  change (Real.log r⁻¹)^α / (r⁻¹)^(1-ν) ≤ ratio ν*d at hn
  rw [Real.log_inv,Real.inv_rpow hr.le,div_inv_eq_mul,Real.rpow_sub hr,Real.rpow_one,
    ← mul_div_assoc,div_le_iff₀ (by positivity)] at hn
  change r ≤ ratio ν*(d*r^ν/(-Real.log r)^α)
  rw [← mul_div_assoc,le_div_iff₀ hm]
  linarith only [hn]

def integral (s d q : ℝ) (n : ℕ) (Z : ℝ → ℝ) :=
  ∫ t in Ioc (s+MassTime.radius n) (s+d), Z t*(t-s)^(-q)

theorem expense (s d q : ℝ) (n : ℕ) (Z : ℝ → ℝ) :
    RightEnd.primitive s (away s d (MassTime.radius n) q Z) d -
      RightEnd.primitive s (away s d (MassTime.radius n) q Z) 0 = integral s d q n Z := by
  simp only [RightEnd.primitive,add_zero,Ioc_self,setIntegral_empty,sub_zero,away]
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
    (Ioc_subset_Ioc_left (le_add_of_nonneg_right (radius_pos n).le))]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [weighted,max_eq_right (by linarith only [ht.1])]

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
