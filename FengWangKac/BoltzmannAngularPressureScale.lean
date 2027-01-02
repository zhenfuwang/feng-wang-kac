import FengWangKac.BoltzmannAngularPressureSeries

/-! # Choosing an angular scale and absorbing the bounded remainder -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

theorem Estimate.angle (h : Estimate u s T κ r M)
    (hd : ∀ t ∈ Icc s T, Density (u t)) (hk : 0 < κ) (hr : 0 < r)
    (hN : 0 < N) (hMN : M ≤ N) :
    ∃ B > (0:ℝ), ∀ R > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ x,
      Transverse.AngularBound (normalize (outer (u t) x κ R) B) x r N := by
  obtain ⟨C,hC,hc⟩ := h
  let B := 1+C/N
  have hB : 0 < B := by unfold B; positivity
  have he : C ≤ B*N := by
    rw [show B = 1+C/N from rfl,add_mul,div_mul_cancel₀ _ hN.ne']; linarith
  refine ⟨B,hB,fun R hR => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hc R hR] with t ht hc'
  intro x e
  have hf := hd t (Ioc_subset_Icc_self ht)
  let g := outer (u t) x κ R
  have hn := outer_nonneg hf x κ R
  have hp : 0 < total g B := total_pos hn hB
  have hi := (coarse ((LocalMass.Interior.kernel_meas hf x κ).indicator
    measurableSet_closedBall.compl) (outer_integrable hf hk hR x) hn hr x e).integrable
  rw [show (fun w => normalize g B w * Transverse.inverse x e r w) =
    (fun w => (total g B)⁻¹ * weighted g x e r w) by
      funext w; rw [normalize,weighted,mul_assoc]]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,inv_mul_le_iff₀ hp,total,add_mul,mul_comm _ N]
  exact (hc' x e).trans (add_le_add
    (mul_le_mul_of_nonneg_right hMN (integral_nonneg hn)) he)

theorem Cones.angles (h : Cones u s T κ) (hd : ∀ t ∈ Icc s T, Density (u t))
    (hk : 0 < κ) (hk' : κ < 3) : Angles u s T κ := by
  intro μ hμ
  have hA := seriesCost_pos hk'
  let δ := (μ/2)/(seriesCost κ * (3/4:ℝ)^(κ-3))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,he⟩ := h.series hd hk hk' hδ
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hk')).const_mul_atTop
    (by positivity : 0 < μ/2)
  obtain ⟨J,hj,hj'⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (eventually_ge_atTop (2/a)))).exists
  change 2/a ≤ μ/2 * J^(3-κ) at hj'
  have hJ := zero_lt_one.trans_le hj
  refine ⟨J,hj,(he _ (by positivity : 0 < 3/(4*J))).angle hd hk (by positivity)
    (by positivity) ?_⟩
  have hx : (3/(4*J))^(κ-3) = (3/4:ℝ)^(κ-3) * J^(3-κ) := by
    rw [show 3/(4*J) = 3/4*J⁻¹ by ring,Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow hJ.le,show 3-κ = -(κ-3) by ring,Real.rpow_neg hJ.le]
  have hy : seriesCost κ * δ * (3/4:ℝ)^(κ-3) = μ/2 := by
    unfold δ
    field_simp
  rw [hx,← mul_assoc,hy]
  linarith only [hj']

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
