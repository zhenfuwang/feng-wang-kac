import FengWangKac.BoltzmannMixedDensityDistribution

/-! # From one excess violation to a dyadic family of superlevel events -/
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

theorem dyadic (hf : Density f) (hM : 0 < M) (hp : 1 < P) (hX : 0 ≤ X)
    (h : ∀ n : ℕ, (2^n*M)^P*volume.real (closedBall x R ∩ {v | 2^n*M < f v}) ≤ X) :
    excessOn f x R M ≤ sumFactor P*X*M^(1-P) := by
  have hc := sumFactor_pos hp
  let C := sumFactor P*X
  have hC : 0 ≤ C := by unfold C; positivity
  have he (n : ℕ) : excessOn f x R M + C*(2^n*M)^(1-P) ≤
      C*M^(1-P) + excessOn f x R (2^n*M) := by
    induction n with
    | zero => simp only [pow_zero,one_mul,add_comm,le_refl]
    | succ n ih =>
      have hn : 0 < 2^n*M := by positivity
      rw [pow_succ',mul_assoc (2:ℝ) (2^n) M]
      unfold C at ih ⊢
      linarith only [ih,layer hf hn x R,RibbonPatch.step hn hp (h n)]
  have ht := (HighTail.tail_tendsto hf hM).const_add (C*M^(1-P))
  rw [add_zero] at ht
  refine ge_of_tendsto' ht fun n => ?_
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ C*(2^n*M)^(1-P))).trans
    ((he n).trans (add_le_add le_rfl (setIntegral_le_integral
      (excess_int hf (by positivity : 0 ≤ 2^n*M)) (ae_of_all _ (excess_nn _ _)))))

theorem cover (hl : S.Limit φ u) (hs : 0 ≤ s) (hM : 0 < M) (hr : 0 < R)
    (hp : 1 < P) (hA : 0 < A) (p' α : ℝ) :
    layers u s T R M (sumFactor P*A*R^α*M^(1-p')) ⊆
      ⋃ n : ℕ, above u s T p' R (2^n*M) (A*(2^(p'-P))^n*R^α) := by
  rintro t ⟨ht,x,hx⟩
  by_contra! h
  apply hx.not_ge
  let Y := A*R^α*M^(P-p')
  have hY : 0 ≤ Y := by unfold Y; positivity
  have he (n : ℕ) : (2^n*M)^P*volume.real (closedBall x R ∩ {v | 2^n*M < u t v}) ≤ Y := by
    have hh : (2^n*M)^p'*volume.real (closedBall x R ∩ {v | 2^n*M < u t v}) ≤
        A*(2^(p'-P))^n*R^α :=
      le_of_not_gt fun hh => h (mem_iUnion.mpr ⟨n,ht,x,hh⟩)
    have hn : 0 < (2:ℝ)^n*M := by positivity
    have h₀ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hn.le (P-p'))
    rw [← mul_assoc,← Real.rpow_add hn,sub_add_cancel] at h₀
    refine h₀.trans_eq ?_
    unfold Y
    rw [Real.mul_rpow (by positivity) hM.le,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (p'-P)*(n:ℝ) = -((n:ℝ)*(P-p')) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  refine (dyadic (hl.density _ (hs.trans ht.1.le)) hM hp hY he).trans_eq ?_
  unfold Y
  rw [mul_assoc (sumFactor P),mul_assoc (A*R^α),← Real.rpow_add hM,show P-p'+(1-P)=1-p' by ring]
  ring

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
