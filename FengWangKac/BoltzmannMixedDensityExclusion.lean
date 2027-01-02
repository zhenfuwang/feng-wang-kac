import FengWangKac.BoltzmannMixedDensityScale

/-! # A large peak over a short interval forces a superlevel event of long duration -/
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
namespace MixedDensity
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch Superlevel FisherRate

theorem Tail.exclusion (h : Tail u s T P α q X)
    (hl : S.Limit φ u) (hs : 0 ≤ s) (he : α+(κ-3)*(1-P) = κ+ν/q)
    (hq : 0 < q) (hp : 1 < P*q) : Exclusion u s T κ ν := by
  intro d hd
  let c := (4*(π*4/3))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : π*4/3*c = 1/4 := by unfold c; have := Real.pi_pos; field_simp
  let Y := 4*c^(1-P)
  have hY : 0 < Y := by unfold Y; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),large_cost (sub_pos.mpr hp)
    (half_pos hd) (X*Y^q)] with K hk hcost
  intro r hr t ht hst _ hpeak
  have hr' := hr.1
  let a := t-d*r^ν/K
  have hi : Ioo a t ⊆ layers u s T (1*r) (c*K*r^(κ-3)) (K/4*r^κ) := by
    intro z hz
    have hz' := hs.trans (hst.trans hz.1.le)
    obtain ⟨x,hx⟩ := exists_peak hl hz' hr' hr.2
    have hh := hpeak z hz
    rw [CapMass.path,hx.eq] at hh
    have hf := hl.density z hz'
    have hb := (hh.trans_le (sample_ball hf hr' x)).trans_le
      (ball_excess hf (by positivity : 0 < c*K*r^(κ-3)) hr' x)
    rw [scaled_volume hr',← mul_assoc,hc'] at hb
    refine ⟨Ioo_subset_Ioo hst ht hz,x,?_⟩
    rw [one_mul]
    unfold excessOn
    linarith only [hb]
  have hv := measureReal_mono (μ := volume) hi
    (measure_ne_top_of_subset (s := Ioo s T) (fun _ hz => hz.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le (show a ≤ t from sub_le_self _ (by positivity)),
    show t-a = d*r^ν/K from sub_sub_cancel _ _] at hv
  have h₁ := h.scale he hq one_pos hr' (mul_pos hc hk) (by positivity : 0 < K/4)
  have h₂ := (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (K/4/(1^α*(c*K)^(1-P)))^q)).trans h₁
  have h₃ : K/4/(1^α*(c*K)^(1-P)) = K^P/Y := by
    unfold Y
    rw [Real.one_rpow,one_mul,Real.mul_rpow hc.le hk.le,Real.rpow_sub hk,Real.rpow_one]
    field_simp
  rw [h₃,Real.div_rpow (by positivity) hY.le,← Real.rpow_mul hk.le] at h₂
  have h₄ : d ≤ X*Y^q*K^(-(P*q-1)) := by
    rw [neg_sub,Real.rpow_sub hk,Real.rpow_one]
    field_simp at h₂ ⊢
    linarith only [h₂]
  linarith

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
