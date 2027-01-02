import FengWangKac.BoltzmannFixedBallDistribution

/-! # Fixed spatial centers in a weak endpoint test with one logarithmic factor -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

theorem to_stationary (h : FixedBall.Test u T κ ν) :
    Stationary u T κ ν := by
  obtain ⟨s,hs,a,ha,hh⟩ := h
  have hR := one_pos.trans_le reach_big
  have hw := one_pos.trans_le (width_one reach)
  let L := 4*reach^κ
  have hL : 0 < L := by unfold L; positivity
  refine ⟨s,hs,min 1 (a/reach),⟨lt_min one_pos (by positivity),min_le_left _ _⟩,?_⟩
  intro ε hε
  let δ := ε/(L*width reach*reach^ν)
  have hδ : 0 < δ := by unfold δ; positivity
  apply frequently_atTop.2
  intro B
  obtain ⟨A,⟨hA,hA'⟩,hlevel⟩ := (((hh δ hδ).and_eventually
    ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop (B/L)))).mono
    (fun _ hv => And.intro hv.2 hv.1)).exists
  refine ⟨A*L,(div_le_iff₀ hL).mp hA',?_⟩
  intro r hr x s₀ t h₁ h₂ h₃ hv
  have hr' := hr.1
  have hu : reach*r ≤ a := (le_div_iff₀' hR).mp (hr.2.trans (min_le_right _ _))
  have hi : Ioo s₀ t ⊆ high u s T κ (reach*r) A x := by
    intro z hz
    refine ⟨Ioo_subset_Ioo h₁ h₃ hz,?_⟩
    have hh' := hv z (Ioo_subset_Icc_self hz)
    rw [Real.mul_rpow hR.le hr'.le]
    unfold L at hh'
    linarith only [hh']
  have hm := measureReal_mono (μ:=volume) hi (measure_ne_top_of_subset
    (s:=Ioo s T) (fun _ h => h.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le h₂.le] at hm
  have hw' := one_pos.trans_le (width_one (reach*r))
  have h₄ := (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ A*width (reach*r) by positivity)).trans (hlevel _ ⟨by positivity,hu⟩ x)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ L*width reach by positivity)
  have h₆ := mul_le_mul_of_nonneg_right (FixedBall.split hr')
    (show 0 ≤ A*L*(t-s₀) from mul_nonneg (by positivity) (sub_nonneg.mpr h₂.le))
  rw [Real.mul_rpow hR.le hr'.le,
    show L*width reach*(δ*(reach^ν*r^ν)) = ε*r^ν by unfold δ; field_simp] at h₅
  linarith only [h₅,h₆]

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    FixedBall.Test u T (-γ-ν₀) ν₀ ↔ Partial.LocallyBounded u T :=
  ⟨fun h => (stationary_iff hl hb hc ht).mp (to_stationary h),
    fun h => from_mass ((Landing.criterion hl hb hc ht).mpr h) _⟩

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
