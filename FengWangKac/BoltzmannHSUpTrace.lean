import FengWangKac.BoltzmannHSUpCusp

/-! # A sharp necessary modulus of Fisher information on the left -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Fisher

theorem ratio_unbounded (hρ : ρ < 1) (hα : ρ < α) (hR : 0 < R)
    (hc : 0 < c) (hK : 0 < K)
    (he : ∀ r ∈ Ioo 0 R, c*(r/2)^ρ ≤ K*(r+2*J r)) :
    Tendsto (fun r => J r / r^α) (𝓝[>] (0:ℝ)) atTop := by
  have ht (p : ℝ) (hp : 0 < p) : Tendsto (fun r : ℝ => r^p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hp.ne'] using hh.rpow_const (p := p) (Or.inr hp.le)
  refine Filter.tendsto_atTop.mpr fun M => ?_
  have ha := ((ht (1-ρ) (sub_pos.mpr hρ)).add
    ((ht (α-ρ) (sub_pos.mpr hα)).const_mul (2*M))).const_mul K
  rw [mul_zero,add_zero,mul_zero] at ha
  filter_upwards [Ioo_mem_nhdsGT hR,ha.eventually (gt_mem_nhds
    (show 0 < c*(1/2:ℝ)^ρ by positivity))] with r hr hh
  have hr' := hr.1
  have h₀ := he r hr
  rw [show r/2 = r*(1/2) by ring,Real.mul_rpow hr'.le (by norm_num)] at h₀
  have hi := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hr' ρ)
  rw [Real.rpow_sub hr',Real.rpow_sub hr',Real.rpow_one] at hi
  have hx : K*(r+2*M*r^α) < c*(r^ρ*(1/2)^ρ) := by
    convert hi using 1
    · have hp := Real.rpow_pos_of_pos hr' ρ
      field_simp
    ring
  have hm := lt_of_mul_lt_mul_left (hx.trans_le h₀) hK.le
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hr' α)).mpr (by linarith only [hm])

/-- At every finite endpoint, the decrease of Fisher information on the last
interval of length r dominates every power above the dimension exponent. -/
theorem FiniteLife.necessary (he : FiniteLife b γ f T) (hf : Datum f C a L)
    (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hα : σ/ν₀ < α) :
    Tendsto (fun r => (information (branch b γ f (T-r))-leftInformation b γ f T) / r^α)
      (𝓝[>] 0) atTop := by
  obtain ⟨p,q,hp,hq,hu,ha⟩ := ratio_below H hα
  obtain ⟨R,hR,c,hc,K,hK,hm⟩ := he.cusp hf H hb hg hd hp hq hu
  have hp' := (mul_pos H.positive H.exponent).trans hp
  exact ratio_unbounded (J := fun r => information (branch b γ f (T-r))-leftInformation b γ f T)
    ((div_lt_one (hp'.trans hq)).mpr hq) ha hR hc hK hm

end FengWangKac.Boltzmann.Continuation.Partial
