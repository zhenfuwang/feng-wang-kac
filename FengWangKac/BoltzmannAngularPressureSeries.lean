import FengWangKac.BoltzmannAngularPressureCone

/-! # Summing pressure on dyadic bicones below the dimension threshold -/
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

def Cones (u : ℝ → Velocity → ℝ) (s T κ : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ a > (0:ℝ), ∀ θ ∈ Ioc (0:ℝ) a, ∃ B ≥ (0:ℝ), ∀ R > (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ x e,
      (∫ w in cone x e θ, outer (u t) x κ R w) ≤
        δ*θ^(κ-2) * (∫ w, outer (u t) x κ R w) + B

def seriesCost (κ : ℝ) := (2:ℝ)^(κ-2) / (1-2^(κ-3))

theorem seriesCost_pos (hk : κ < 3) : 0 < seriesCost κ :=
  div_pos (by positivity) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (by linarith : κ-3 < 0)))

theorem seriesCost_step (hk : κ < 3) (hr : 0 < r) (δ : ℝ) :
    seriesCost κ * δ * (2*r)^(κ-3) + r⁻¹ * (δ*(2*r)^(κ-2)) =
    seriesCost κ * δ * r^(κ-3) := by
  have he : seriesCost κ * (1-2^(κ-3)) = 2^(κ-2) :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num : (1:ℝ) < 2) (by linarith : κ-3 < 0))).ne'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,← he,
    show r^(κ-2) = r^(κ-3)*r by rw [← Real.rpow_add_one hr.ne']; ring_nf]
  field_simp
  ring

def Estimate (u : ℝ → Velocity → ℝ) (s T κ r M : ℝ) : Prop :=
  ∃ B ≥ (0:ℝ), ∀ R > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ x e,
    (∫ w, weighted (outer (u t) x κ R) x e r w) ≤
      M * (∫ w, outer (u t) x κ R w) + B

theorem Cones.series (h : Cones u s T κ) (hd : ∀ t ∈ Icc s T, Density (u t))
    (hk : 0 < κ) (hk' : κ < 3) (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∀ r > (0:ℝ), Estimate u s T κ r (2/a + seriesCost κ*δ*r^(κ-3)) := by
  obtain ⟨a,ha,hc⟩ := h δ hδ
  let E := fun r : ℝ => Estimate u s T κ r (2/a + seriesCost κ*δ*r^(κ-3))
  have hA := seriesCost_pos hk'
  have h₀ (r : ℝ) (hr : 0 < r) (h₁ : a ≤ 2*r) : E r := by
    refine ⟨0,le_rfl,fun R hR => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro x e
    have hf := hd t (Ioc_subset_Icc_self ht)
    have hn := outer_nonneg hf x κ R
    rw [add_zero]
    refine (coarse ((LocalMass.Interior.kernel_meas hf x κ).indicator
      measurableSet_closedBall.compl) (outer_integrable hf hk hR x) hn hr x e).le.trans
      (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hn))
    exact (show r⁻¹ ≤ 2/a by rw [inv_le_iff_one_le_mul₀ hr]; field_simp; linarith).trans
      (le_add_of_nonneg_right (by positivity))
  have h₁ : ∀ r ∈ Ioc (0:ℝ) a, E r := by
    refine LogMorrey.descend a ?_
    intro r hr ih
    rcases le_total a (2*r) with h₂|h₂
    · exact h₀ _ hr.1 h₂
    obtain ⟨B,hB,hb⟩ := ih _ (left_mem_Icc.mpr h₂)
    obtain ⟨C,hC,hc'⟩ := hc _ ⟨by linarith only [hr.1],h₂⟩
    have hr₀ := hr.1
    refine ⟨B+r⁻¹*C,by positivity,fun R hR => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hb R hR,hc' R hR] with t ht ht₁ ht₂
    intro x e
    have hf := hd t (Ioc_subset_Icc_self ht)
    refine (step ((LocalMass.Interior.kernel_meas hf x κ).indicator
      measurableSet_closedBall.compl) (outer_integrable hf hk hR x) (outer_nonneg hf x κ R)
      hr₀ x e).trans ((add_le_add (ht₁ x e)
      (mul_le_mul_of_nonneg_left (ht₂ x e) (by positivity : 0 ≤ r⁻¹))).trans_eq ?_)
    rw [← seriesCost_step hk' hr₀ δ]
    ring
  refine ⟨a,ha,fun r hr => ?_⟩
  rcases le_total r a with h₂|h₂
  · exact h₁ _ ⟨hr,h₂⟩
  exact h₀ _ hr (by linarith)

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
