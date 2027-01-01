import FengWangKac.BoltzmannSpatialOrders

/-! # Simultaneous selection of the radii, time delay, and polynomial tails -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

namespace Scales
variable (Δ : Scales γ ν₀ α)

theorem ready (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : δ ≤ α) (hc : 0 < c) (M : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Coupled b γ l ν₀ c M δ Δ.q (r^Δ.a) (r^(-Δ.η))
      (r^(-Δ.k)) r (Δ.level δ r) (Δ.pull c l r) := by
  have hf := force_pos hc hb.lower_pos ν₀
  have he := Δ.cost_low hd b M _ (half_pos hf)
  have hh := Δ.return_low hd M _ (half_pos core_pos)
  have ha := ((Power.const 2).mul ((Power.base (-Δ.k)).mul Power.linear)).small
    (δ := 0) (by linarith only [Δ.slide.2])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    ha _ (half_pos pi_pos),he,hh] with r hr hu hA hE hH
  have hp := mem_Ioi.mp hr
  change r ≤ 1 at hu
  rw [Real.rpow_zero,mul_one] at hA
  refine ⟨hp,hu,Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hu (neg_nonpos.mpr Δ.gain.le),
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hu (neg_nonpos.mpr Δ.slide.1.le),hA,
    ⟨by positivity,Real.rpow_le_one hp.le hu Δ.cutoff.le⟩,
    ⟨hd.trans (Δ.target.2.trans Δ.order.1.le),Δ.order.2⟩,Δ.order.1,by unfold level; positivity,
    by unfold pull; positivity,hH,hE.trans_eq ?_,(Δ.damping_eq hp c l).le⟩
  rw [Real.rpow_sub hp,pull,level,Real.rpow_neg hp.le]
  ring

theorem waited (hf : 0 < force c l ν₀) (ht : 0 < τ) (δ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ≥ τ, exp (-(Δ.pull c l r*a)) ≤ Δ.level δ r := by
  have he := (exponential_small (show 0 < Δ.pace from Δ.wait)
    (by positivity : 0 < force c l ν₀/2*τ) (3+δ+Δ.η)).unit
  filter_upwards [self_mem_nhdsWithin,he] with r hr hh
  have hp := mem_Ioi.mp hr
  intro a ha
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans hh
  rw [pull,mul_right_comm (force c l ν₀/2) τ]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem outside (hl : S.Limit φ u) (δ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ≥ 0, Exterior (u a) r (r^(-Δ.η)) (Δ.level δ r/2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((3+δ+Δ.η)/Δ.η))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast h₁
  obtain ⟨B,_,hm⟩ := hl.moment n hn'
  have he := ((Power.const (4^n*B)).small (δ := -Δ.η*n+(3+δ+Δ.η))
    (by linarith only [(div_lt_iff₀ Δ.gain).mp h₂])) (1/2) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    he] with r hr hu hh
  have hp := mem_Ioi.mp hr
  change r ≤ 1 at hu
  intro a ha
  refine exterior (hl.density a ha) hu (hm a ha)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hu (neg_nonpos.mpr Δ.gain.le))
    (by unfold level; positivity) (hh.trans_eq ?_)
  rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,level]
  ring

end Scales

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
