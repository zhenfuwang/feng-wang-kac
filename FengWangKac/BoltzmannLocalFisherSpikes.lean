import FengWangKac.BoltzmannLocalFisherDescent

/-! # Control the duration of large increments by the duration of Fisher concentration -/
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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

/-- The center can vary with time. Once chosen, it works for the entire tail
    of the defining sequence. -/
def spikes (S : Scheme b γ f) (φ : ℕ → ℕ) (T H ν r A : ℝ) :=
  {t ∈ Ioo (T-H*r^ν) T | ∃ x : Velocity, ∀ᶠ n in atTop,
    A < ∫ v in closedBall x (2*r), energyDensity (amplitude (S.path (φ n) t)) v}

def WeakEnergy (S : Scheme b γ f) (φ : ℕ → ℕ) (T H ν κ : ℝ) :=
  ∀ δ > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A > (0:ℝ),
    A*volume.real (spikes S φ T H ν r A) ≤ δ*r^(κ-2+ν)

theorem force (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < R)
    (hz : ‖z‖ ≤ R) (hA : 0 < A)
    (h : A < ∫ v in closedBall x R, squareGap (u t) z v) :
    ∀ᶠ n in atTop, A/R^2 <
      ∫ v in closedBall x (2*R), energyDensity (amplitude (S.path (φ n) t)) v := by
  by_contra hn
  suffices Expected (volume.restrict (closedBall x R)) (squareGap (u t) z) A from
    h.not_ge this.le
  refine expected_frequently (V := fun n => squareGap (S.path (φ n) t) z)
    (fun n => ?_) (fun _ => ae_of_all _ (fun _ => sq_nonneg _)) ?_ ?_
  · obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
    exact (LossWindow.translation hs (S.information _ ht) z).integrable.integrableOn
  · have hp := hl.pointwise t ht
    apply ae_restrict_of_ae
    filter_upwards [hp,(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae hp]
      with v hv hw
    simp only [← sub_eq_add_neg] at hw
    exact (hw.sqrt.sub hv.sqrt).pow 2
  refine (not_eventually.mp hn).mono fun n he => ?_
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  refine (local_translation hs hz (le_of_not_gt he)).le.trans ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (by positivity : 0 ≤ A/R^2)).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem WeakEnergy.gaps_bound (hl : S.Limit φ u) (ht : 0 < T) (hn : 0 < ν)
    (h : WeakEnergy S φ T H ν κ) : WeakGaps u T H ν κ := by
  intro δ hδ
  filter_upwards [h δ hδ,small_cost hn ht H,self_mem_nhdsWithin] with r hh h₀ hr
  intro A hA
  have hp := mem_Ioi.mp hr
  have hi : gaps u T H ν r A ⊆ spikes S φ T H ν r (A/r^2) := by
    rintro t ⟨ht',x,z,hz,hz'⟩
    exact ⟨ht',x,force hl ((sub_nonneg.mpr h₀).trans ht'.1.le) hp hz hA hz'⟩
  have he := measureReal_mono (μ := volume) hi (measure_ne_top_of_subset
    (show spikes S φ T H ν r (A/r^2) ⊆ Ioo (T-H*r^ν) T from fun _ h => h.1)
    measure_Ioo_lt_top.ne)
  refine (mul_le_mul_of_nonneg_left he hA.le).trans ?_
  have hv := mul_le_mul_of_nonneg_right (hh (A/r^2) (by positivity)) (sq_nonneg r)
  rw [mul_right_comm (A/r^2),div_mul_cancel₀ _ (by positivity),mul_assoc,
    ← Real.rpow_two r,← Real.rpow_add hp,show κ-2+ν+2 = κ+ν by ring] at hv
  simpa only [Real.rpow_two] using hv

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
