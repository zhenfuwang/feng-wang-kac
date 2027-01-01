import FengWangKac.BoltzmannLeftPeakSplit
import FengWangKac.BoltzmannLeftPeakCubic

/-! # Vanishing of the clipped loss on the backward time scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}

theorem choose_regions (hγ : VerySoft γ) (hA : 0 < A) (hε : 0 < ε) (C I : ℝ) :
    ∃ a > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ η > (0:ℝ),
      C*a^(γ+3)*Morrey.price γ+a^γ*η*R^2+R^(-A)*I ≤ ε := by
  have hp : 0 < γ+3 := by linarith only [hγ.1]
  have ht : Tendsto (fun a : ℝ => C*a^(γ+3)*Morrey.price γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero,zero_mul] using
      (((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).continuousWithinAt
        (s := Ioi (0:ℝ))).tendsto.const_mul C).mul_const (Morrey.price γ)
  have ht' : Tendsto (fun R : ℝ => R^(-A)*I) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop hA).mul_const I
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨a,ha,ha'⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds h₃))).exists
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht'.eventually (gt_mem_nhds h₃))).exists
  change 0 < a at ha
  have hq : 0 < R := one_pos.trans_le hR
  let η := ε/3/(a^γ*R^2)
  have hm : a^γ*η*R^2 = ε/3 := by unfold η; field_simp
  refine ⟨a,ha,R,hR,η,by unfold η; positivity,?_⟩
  linarith only [ha',hR',hm]

theorem scaled (he : γ+2 = -A) (ha : 0 < a) (hR : 0 < R) (hr : 0 < r)
    (C η I : ℝ) :
    C/r*(a*r)^γ*((a*r)^3*Morrey.price γ)+(a*r)^γ*(η*(R*r)^2)+(R*r)^(-A)*I =
      (C*a^(γ+3)*Morrey.price γ+a^γ*η*R^2+R^(-A)*I)*r^(-A) := by
  have hh : r^(-A) = r^γ*r^2 := by rw [← he,Real.rpow_add hr,Real.rpow_two]
  have hi : a^(γ+3) = a^γ*a^3 := by
    rw [Real.rpow_add ha]
    norm_cast
  rw [Real.mul_rpow ha.le hr.le,Real.mul_rpow hR.le hr.le,hh,hi]
  field_simp

/-- Clipping at any fixed multiple of the inverse radius makes the loss
uniformly little-o of the reciprocal duration in a backward cone. -/
theorem loss (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hT : 0 ≤ T) (hH : 0 < H) (hC : 0 < C) (hε : 0 < ε) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ t ∈ Icc (0:ℝ) T, T-t ≤ H*r^A →
      CappedLoss.Bound (u t) γ (C/r) (ε*r^(-A)) := by
  obtain ⟨a,ha,R,hR,η,hη,he⟩ := choose_regions S.soft P₂.pos hε C (Fisher.information f)
  have hv := one_pos.trans_le hR
  obtain ⟨d,hd,hm⟩ := backward_mass hl hb P₂ hT hH hη
  refine ⟨d/R,by positivity,fun r hr t ht hτ x => ?_⟩
  have hp := hr.1
  have hu : R*r ∈ Ioo (0:ℝ) d := ⟨by positivity,(lt_div_iff₀' hv).mp hr.2⟩
  have hw := hτ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le
    (le_mul_of_one_le_left hp.le hR) P₂.pos.le) hH.le)
  have hz := three_regions (hl.density _ ht.1) S.soft P₂.pos P₂.kinetic
    (div_pos hC hp) (mul_pos ha hp) hu.1 (inverse_of_limit hl ht.1) (hm _ hu t ht hw) x
  exact hz.trans ((scaled P₂.kinetic ha hv hp _ _ _).trans_le
    (mul_le_mul_of_nonneg_right he (by positivity)))

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
