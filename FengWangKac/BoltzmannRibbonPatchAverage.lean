import FengWangKac.BoltzmannRibbonPatchLatitude

/-! # An azimuthal factor for arbitrary measurable subsets of the angular interval -/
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

theorem average (hI : MeasurableSet I₁) (hs : 0 < s) (hu : 2*s ≤ 1)
    (hc : arccos (dot e e₁') ∈ Ioc s (2*s)) (b : Angular) (r : ℝ) :
    rays b e (patch I₁ e e₁' r) * ENNReal.ofReal (s/2) ≤
      ENNReal.ofReal (2*r) * rays b pole (directions pole I₁) := by
  let J := Icc (0:ℝ) (s/2)
  let ρ := (volume : Measure ℝ).restrict J
  let X := {p : ℝ × Direction | p.2 ∈ patch I₁ pole (latitude (dot e e₁') p.1) r}
  let Y := directions pole I₁
  have hm : MeasurableSet X := by
    have he : MeasurableSet {p : ℝ × Direction | arccos (dot pole p.2) ∈ I₁} :=
      (directions_meas pole hI).preimage measurable_snd
    have hn : Measurable (fun p : ℝ × Direction =>
        ‖(p.2:Velocity)-latitude (dot e e₁') p.1‖) :=
      ((measurable_subtype_coe.comp measurable_snd).sub
        ((latitude_continuous _).measurable.comp measurable_fst)).norm
    exact he.inter (measurableSet_le hn measurable_const)
  have hY : MeasurableSet Y := directions_meas _ hI
  refine le_trans (b := (ρ.prod (rays b pole)) X) ?_ ?_
  · rw [Measure.prod_apply hm]
    have hρ : ρ univ = ENNReal.ofReal (s/2) := by
      rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    rw [← hρ,← lintegral_const]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with t ht
    exact move hI hs hu hc b r ht
  rw [Measure.prod_apply_symm hm,← setLIntegral_const,← lintegral_indicator hY]
  refine lintegral_mono fun σ => ?_
  by_cases hy : σ ∈ Y
  · rw [Set.indicator_of_mem hy]
    refine le_trans (measure_mono (t := Icc (dot equator σ-r) (dot equator σ+r))
      (fun t ht => ?_)) ?_
    swap
    refine le_trans (Measure.restrict_le_self _) ?_
    rw [Real.volume_Icc,show dot equator σ+r - (dot equator σ-r) = 2*r by ring]
    have hh := abs_real_inner_le_norm (equator:Velocity)
      ((σ:Velocity)-latitude (dot e e₁') t)
    rw [unit_norm,one_mul,inner_sub_right,latitude_y] at hh
    have ht' := abs_le.mp (hh.trans ht.2)
    unfold dot
    constructor <;> linarith only [ht'.1,ht'.2]
  have hz : (fun t => (t,σ)) ⁻¹' X = ∅ := Set.eq_empty_of_forall_notMem
    fun _ ht => hy ht.1
  rw [hz,measure_empty]
  exact zero_le _

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
