import FengWangKac.BoltzmannCapMassInterval
import FengWangKac.BoltzmannBackwardWeight
import FengWangKac.BoltzmannTerminalAlternative

/-! # Comparing cap growth with the classical continuation criterion -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

open Partial Partial.Smoothing Terminal

theorem of_bounded (hf : Density f) (hm : ∀ᵐ v ∂volume, f v ≤ M)
    (hM : 0 ≤ M) (hj : j ≤ 3) : Growth f 0 (π*4/3*M) j := by
  intro r hr _ hu
  refine peak_le fun x => (sample_ball hf hr x).trans ?_
  have hh := integral_mono_ae (hf.integrable.integrableOn (s := closedBall x r))
    (integrableOn_const (C := M) measure_closedBall_lt_top.ne) (ae_restrict_of_ae hm)
  rw [setIntegral_const,smul_eq_mul,volume_velocity_ball x hr.le] at hh
  refine hh.trans ?_
  rw [mul_right_comm _ _ M,← Real.rpow_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu hj) (by positivity)

theorem Growth.transfer (hg : Growth f 0 K j) (hf : Density f) (he : f =ᵐ[volume] g)
    (x : Velocity) (hr : 0 < r) (hu : r ≤ 1) : Morrey.mass x r g ≤ 128*K*r^j := by
  have hh : Morrey.mass x r g = ∫ v in closedBall x r, f v := by
    rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (ae_restrict_of_ae he.symm)
  rw [hh,mul_assoc]
  exact (peak_ball hf hr x).trans
    (mul_le_mul_of_nonneg_left (hg r hr hr.le hu) (by norm_num))

theorem LeftGrowth.early (h : LeftGrowth u T j) (hl : S.Limit φ u)
    (ht : FiniteLife b γ f T) (hj : j ≤ 3) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc 0 T, Growth (u t) 0 B j := by
  obtain ⟨s,hs,K,hK,hg⟩ := h
  let b₀ := (s+T)/2
  have hb₀ : 0 < b₀ := by unfold b₀; linarith [ht.1,hs.1]
  obtain ⟨q,c,M,a,A,L,hq,hq'⟩ := (ht.2 b₀ hb₀).mpr (by unfold b₀; linarith [hs.2])
  refine ⟨max K (π*4/3*|M|),lt_max_of_lt_left hK,fun t h' => ?_⟩
  rcases le_total s t with hst|hst
  · exact fun r hr h₀ hu => (hg t ⟨hst,h'.2⟩ r hr h₀ hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h₀ : t ∈ Icc 0 b₀ := ⟨h'.1,by unfold b₀; linarith [hs.2]⟩
  have hu : ∀ᵐ v ∂volume, u t v ≤ |M| := (hl.agreement hq' hq h₀).mono fun v hv =>
    hv.trans_le (((hq'.slice _ h₀).bounds.upper_const _).trans (le_abs_self _))
  exact fun r hr h₁ h₂ =>
    (of_bounded (hl.density t h'.1) hu (abs_nonneg _) hj r hr h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
