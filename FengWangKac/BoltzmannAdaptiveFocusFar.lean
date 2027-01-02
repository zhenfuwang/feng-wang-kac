import FengWangKac.BoltzmannAdaptiveFocusDiscount
import FengWangKac.BoltzmannAccumulatedShell

/-! # Integrating the adaptive bound at distant partners -/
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
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

theorem far (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hr : 0 < r) (hz : 16 ≤ Z)
    (hL : L = 16^6) (hu : L*r ≤ 1) (ha : 6*α = ν₀)
    (hx : Peak n (Z^3*r) r y f x) (hs : Slope n C)
    (hi : Integrable (test f x r) (full b γ).law) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x L r)ᶜ ≤
      FarDecay.factor G C * (K*r^κ) *
        (FarDecay.toll K κ α * L^(-α) + Z^(-ν₀)*pressure f r κ x) := by
  have hf := hm.density
  have hl : 1 ≤ L := by rw [hL]; norm_num
  have hl' := one_pos.trans_le hl
  have hZ : 0 < Z := by linarith
  have hc (A : ℝ) (hA : A ∈ Icc (16:ℝ) Z) :
      Allowance (CapMass.cap r) f x r A (Z^3) (C*(K*r^κ)) (K*r^κ) (K*r^κ) := by
    apply (hm.watch hr x _).allowance hf hr le_rfl (by linarith [hA.1]) _ hx hs
    have h₁ := pow_le_pow_right₀ (show 1 ≤ Z by linarith) (by decide : 2 ≤ 3)
    nlinarith [hA.2,hA.1]
  have hP : CapMass.Growth f (L*r) K κ :=
    fun R hR _ _ => CapMass.peak_le (hm.cap hR)
  obtain ⟨h₀,h₀'⟩ := FarDecay.sum hf hm.bound hk (show 0 < α by linarith [hν.1])
    hP hr hl' le_rfl hu x
  have h₁ := potential_int hf (mul_pos hl' hr) (show γ+ν₀ ≤ 0 by linarith) x
  have h₂ := outer_int hi
  have h₃ : (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ pressure f r κ x := by
    refine le_trans ?_ (Accumulated.pressure_mono hf hk hr (le_mul_of_one_le_left hr.le hl) x)
    rw [CapMass.outer_eq he,pressure_eq hf hk (mul_pos hl' hr)]
    exact le_add_of_nonneg_left (mul_nonneg (integral_nonneg hf.nonneg) (by positivity))
  have hc' := zero_le_one.trans hs.size
  have hG := FarDecay.factor_pos (one_pos.trans_le hg.size) hc'
  have hK := hm.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add h₀' (mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hZ.le (-ν₀)))) (by positivity))
  rw [far_eq hi L]
  unfold test
  rw [Frozen.outer_eq hi,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (h₀.const_mul _) (h₁.const_mul _),← integral_const_mul]
  refine integral_mono_ae (h₂.integrableOn.const_mul _)
    (((h₀.const_mul _).add (h₁.const_mul _)).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hd
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le,hL] at hd
  exact partner hg hν hγ hf (probe_cap hr) he ha hc hc' hz hd.le

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
