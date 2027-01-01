import FengWangKac.BoltzmannLocalFisherContraction

/-! # Iterate from the coarse radius down to the angular window -/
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

theorem descend (hl : S.Limit φ u) (hH : 0 < H) (ht : 0 < T) (hν : 0 < ν)
    (hj : 0 < j) (hJ : 2 ≤ J) (hd : 0 < δ) (ha : 0 < a)
    (h₁ : 4/J^3*J^P ≤ 1/2) (h₂ : 4/J^3*J^j ≤ 1)
    (h : ∀ R ∈ Ioc (0:ℝ) a, H*R^ν ≤ T ∧ ∀ A > (0:ℝ),
      A*volume.real (gaps u T H ν R A) ≤ δ/(8*J^P)*R^P) :
    ∃ B > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), controlled u T H ν r (δ*r^P+B*r^j) := by
  have hp : 0 < J := by linarith
  let b := a/J
  have hb : 0 < b := by unfold b; positivity
  let B := T/b^j
  have hB : 0 < B := by unfold B; positivity
  have hs : ∀ r ∈ Ioc (0:ℝ) b, controlled u T H ν r (δ*r^P+B*r^j) := by
    refine LogMorrey.descend b ?_
    intro r hr ih
    have hr' := hr.1
    have he : J*r ≤ a := by rw [mul_comm]; exact (le_div_iff₀ hp).mp hr.2
    have hjr : r ≤ J*r := le_mul_of_one_le_left hr'.le (by linarith)
    have hR : 0 < J*r := mul_pos hp hr'
    obtain ⟨ht',hw⟩ := h _ ⟨hR,he⟩
    have hc : controlled u T H ν (J*r) (δ*(J*r)^P+B*(J*r)^j) := by
      rcases le_total (J*r) b with hz|hz
      · exact ih _ ⟨mul_le_mul_of_nonneg_right hJ hr'.le,hz⟩
      intro A hA
      have h₀ : T ≤ B*(J*r)^j := by
        rw [show B = T/b^j from rfl,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hz hj.le) ht.le
      exact (coarse hl hH hR ht' A hA).trans
        (ht'.trans (h₀.trans (le_add_of_nonneg_left (by positivity))))
    intro A hA
    have hT := (h _ ⟨hr',hjr.trans he⟩).1
    exact (transfer hl hr' hH hν hJ hT hw hc A hA).trans (contract hr' hp hd hB.le h₁ h₂)
  refine ⟨B,hB,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hb] with r hr
  exact hs r hr

theorem WeakGaps.weak (hl : S.Limit φ u) (hH : 0 < H) (ht : 0 < T) (hν : 0 < ν)
    (hk : κ+ν ∈ Ioo (0:ℝ) 3) (h : WeakGaps u T H ν κ) : FreeCone.Weak u T H ν κ := by
  intro δ hδ
  let j := (κ+ν+3)/2
  have hj : κ+ν < j := by unfold j; linarith [hk.2]
  obtain ⟨J,hJ,h₁,h₂⟩ := ratio hj (by unfold j; linarith [hk.2])
  have hp : 0 < J := by linarith
  have hd := half_pos hδ
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((small_cost hν ht H).and (h (δ/2/(8*J^(κ+ν))) (by positivity)))
  obtain ⟨B,hB,hb⟩ := descend hl hH ht hν (hk.1.trans hj) hJ hd ha h₁ h₂ (fun _ hr => hh hr)
  filter_upwards [hb,small_cost (sub_pos.mpr hj) hd B,self_mem_nhdsWithin] with r hr h₃ hr'
  intro A hA
  have hp' := mem_Ioi.mp hr'
  refine (hr A hA).trans ?_
  have he := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hp'.le (κ+ν))
  rw [mul_assoc,← Real.rpow_add hp',sub_add_cancel] at he
  linarith only [he]

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
