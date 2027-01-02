import FengWangKac.BoltzmannFisherRateControl

/-! # A high cap sustained on its natural time scale forces a large weak norm -/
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
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

theorem choose_ratio (hk : κ < 3) :
    ∃ J ≥ (2:ℝ), 1024*J^κ ≤ J^3 := by
  obtain ⟨J,hJ,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (large_cost (sub_pos.mpr hk) one_pos 1024)).exists
  have hp : 0 < J := by linarith
  rw [neg_sub,Real.rpow_sub hp,Real.rpow_ofNat,← mul_div_assoc,div_le_one (by positivity)] at h
  exact ⟨J,hJ,h⟩

theorem jump_at_cap (hf : Density f) (hk : 0 < K) (hr : 0 < r)
    (hJ : 2 ≤ J) (h : 1024*J^κ ≤ J^3) (hc : CapMass.peak f (J*r) ≤ K*(J*r)^κ)
    (hx : K*r^κ/2 < sample (CapMass.cap r) f x) :
    ∃ z : Velocity, ‖z‖ ≤ J*r ∧
      K/(8*J^κ)*(J*r)^κ < ∫ v in closedBall x (1*(J*r)), squareGap f z v := by
  have hj : 0 < J := by linarith
  have he := mul_pos hj hr
  rw [one_mul,Real.mul_rpow hj.le hr.le,
    show K/(8*J^κ)*(J^κ*r^κ) = K*r^κ/2/4 by field_simp; norm_num]
  refine (alternative hf hr hJ (by positivity) (hx.trans_le (sample_ball hf hr x))).resolve_right ?_
  rintro ⟨y,hy⟩
  have hu := hy.trans_le ((peak_ball hf he y).trans (mul_le_mul_of_nonneg_left hc (by norm_num)))
  rw [Real.mul_rpow hj.le hr.le] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ K*r^κ)]

theorem Control.pulse (hl : S.Limit φ u) (h : Control u s T κ ν q α X)
    (hs : 0 ≤ s) (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < K)
    (hJ : 2 ≤ J) (he : 1024*J^κ ≤ J^3)
    (hs₀ : s ≤ s₀) (hst : s₀ < t) (ht : t ≤ T)
    (hc : ∀ z ∈ Ioo s₀ t, CapMass.path u (J*r) z ≤ K*(J*r)^κ)
    (hp : ∀ z ∈ Ioo s₀ t, K*r^κ/2 < CapMass.path u r z) :
    (K/(8*J^κ))^q * (t-s₀) ≤ X*J^ν*r^ν := by
  have hj : 0 < J := by linarith
  let A := K/(8*J^κ)
  have ha : 0 < A := by unfold A; positivity
  have hi : Ioo s₀ t ⊆ jumps u s T (J*r) 1 (A*(J*r)^κ) := by
    intro z hz
    have hz' := (hs.trans hs₀).trans hz.1.le
    obtain ⟨x,hx⟩ := exists_peak hl hz' hr hu
    refine ⟨Ioo_subset_Ioo hs₀ ht hz,x,jump_at_cap (hl.density _ hz') hk hr hJ he (hc z hz) ?_⟩
    rw [← hx.eq]
    exact hp z hz
  have hm := measureReal_mono (μ := volume) hi (measure_ne_top_of_subset
    (s := Ioo s T) (fun _ hz => hz.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le hst.le] at hm
  have hv := h (J*r) (by positivity) 1 le_rfl A ha
  rw [Real.one_rpow,mul_one,Real.mul_rpow hj.le hr.le (z := ν),← mul_assoc X] at hv
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A^q)).trans hv

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
