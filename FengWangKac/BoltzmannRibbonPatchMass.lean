import FengWangKac.BoltzmannRibbonPatchLoss
import FengWangKac.BoltzmannCriticalBandMass

/-! # From almost-everywhere local tails to closed-time critical mass control -/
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
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

open CapMass Superlevel

theorem ball_excess (hf : Density f) (hM : 0 < M) (hr : 0 < r) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ π*4/3*r^3*M +
      ∫ v in closedBall x r, Superlevel.excess M f v := by
  have hu : IntegrableOn (fun _ => M) (closedBall x r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have he := excess_int hf hM.le
  have hv := integral_mono (hf.integrable.integrableOn (s := closedBall x r))
    (hu.add he.integrableOn) (fun v => show f v ≤ M + max (f v-M) 0 by
      linarith only [le_max_left (f v-M) 0])
  simp only [Pi.add_apply] at hv
  rw [integral_add hu he.integrableOn,setIntegral_const,smul_eq_mul,
    volume_velocity_ball x hr.le] at hv
  exact hv

theorem Level.peak_bound (h : Level f κ 1 1 J r) (hf : Density f) (hr : 0 < r)
    (hj : 1 ≤ J) :
    CapMass.peak f r ≤ (π*4/3+J^2)*r^κ := by
  refine CapMass.peak_le fun x => (sample_ball hf hr x).trans
    ((ball_excess hf (by positivity : 0 < 1*r^(κ-3)) hr x).trans ?_)
  rw [scaled_volume hr,mul_one,add_mul]
  have hh := h x
  rw [one_mul (J^2)] at hh
  refine add_le_add le_rfl (le_trans ?_ hh)
  exact setIntegral_mono_set (excess_int hf (by positivity : 0 ≤ 1*r^(κ-3))).integrableOn
    (ae_of_all _ (excess_nn _ _)) ((closedBall_subset_closedBall
      (by nlinarith : r ≤ 2*J*r)) : closedBall x r ⊆ closedBall x (2*J*r)).eventuallyLE

theorem close {F : ℝ → ℝ} (ht : s < T) (hc : ContinuousOn F (Icc s T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc s T), F t ≤ M) :
    ∀ t ∈ Icc s T, F t ≤ M := by
  have he : F =ᵐ[volume.restrict (Icc s T)] fun t => min (F t) M := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [h] with t ht'
    exact (min_eq_left ht').symm
  intro t ht'
  exact (Measure.eqOn_Icc_of_ae_eq volume ht.ne he hc (hc.inf continuousOn_const) ht').trans_le
    (min_le_right _ _)

theorem Thin.mass (hw : Thin u s T κ) (hl : S.Limit φ u) (hs : 0 ≤ s)
    (ht : s < T) (hk : 0 < κ) :
    ∃ K ≥ (1:ℝ), ∀ t ∈ Icc s T, Mass (u t) κ K := by
  obtain ⟨J,hj,hw'⟩ := hw 1 one_pos 1 one_pos
  let K := max 1 (π*4/3+J^2)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 1 ≤ 128*K := by linarith
  refine ⟨128*K,hK',fun t ht' => ?_⟩
  have hf := hl.density _ (hs.trans ht'.1)
  have hG : CapMass.Growth (u t) 0 K κ := by
    intro r hr _ hu
    have h := (CapMass.path_lip hl hr hu).continuousOn.mono
      (show Icc s T ⊆ Ici (0:ℝ) from fun _ h => hs.trans h.1)
    refine close ht h ?_ t ht'
    filter_upwards [hw' _ hr,ae_restrict_mem measurableSet_Ioc] with z hz hz'
    exact (hz.peak_bound (hl.density _ (hs.trans hz'.1.le)) hr hj).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact ⟨hf,hK',fun r hr x => hG.ball hf hK hk x r hr hr.le⟩

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
