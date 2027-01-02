import FengWangKac.BoltzmannFisherRateLevel

/-! # A scale dependent exceptional set for plates under weak time bounds -/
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

theorem Control.shrink (h : Control u s T κ ν q α X) (hs : s ≤ τ) :
    Control u τ T κ ν q α X := by
  intro r hr H hH A hA
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_
    (measure_ne_top_of_subset (s := Ioo s T) ?_ measure_Ioo_lt_top.ne)) (by positivity))
    (h r hr H hH A hA)
  · exact fun _ ht => ⟨Ioo_subset_Ioo hs le_rfl ht.1,ht.2⟩
  exact fun _ ht => ht.1

theorem Control.often (hl : S.Limit φ u) (hs : 0 ≤ s) (hk : κ < 3)
    (hm : ∀ t ∈ Icc s T, CriticalBand.Mass (u t) κ K)
    (hα : (κ-α)*q+ν < 2*q) (h : Control u s T κ ν q α X) :
    Often u s T κ ν := by
  intro δ hd η hη ε hε
  obtain ⟨H,hH,h₁⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (large_cost (sub_pos.mpr hk) hd (2*K/(π*4/3)))).exists
  have hH' : 0 < H := by linarith
  have hδ : LocalFisher.amount H K κ ≤ δ := by
    unfold LocalFisher.amount
    rwa [neg_sub,div_mul_eq_mul_div,mul_assoc] at h₁
  let B := η*H^2/(8*H^κ)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨L,hL,h₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (large_cost (sub_pos.mpr hα) hε (X*H^ν/B^q))).exists
  have hL' := one_pos.trans_le hL
  refine ⟨H*L/2,by nlinarith,fun r hr => ?_⟩
  let F := jumps u s T (H*r) L (B*L^2*(H*r)^κ)
  refine ⟨toMeasurable volume F,measurableSet_toMeasurable _ _,?_,?_,fun t ht he =>
    level hl hs (hm t (Ioo_subset_Icc_self ht)) ht hH' hr hd hδ
      (fun hf => he (subset_toMeasurable volume F hf))⟩
  · rw [measure_toMeasurable]
    exact measure_ne_top_of_subset (s := Ioo s T) (fun _ ht => ht.1) measure_Ioo_lt_top.ne
  rw [measureReal_def,measure_toMeasurable,← measureReal_def]
  apply le_of_mul_le_mul_left _ (show 0 < (B*L^2)^q by positivity)
  refine (h _ (mul_pos hH' hr) _ hL _ (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ r^ν)) (by positivity))
  rw [Real.mul_rpow hH'.le hr.le,Real.mul_rpow hB.le (by positivity),
    ← Real.rpow_two L,← Real.rpow_mul hL'.le,neg_sub,Real.rpow_sub hL']
  field_simp

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
